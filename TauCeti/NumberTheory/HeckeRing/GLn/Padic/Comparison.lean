/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Cartan
public import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.PPrimary
public import TauCeti.NumberTheory.HeckeRing.Map.Injective
public import TauCeti.NumberTheory.HeckeRing.Map.SubgroupExtension
public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.Padics.Matrix

/-!
# The `p`-local integral Hecke ring of `GL_n` as a `p`-adic double-coset ring

Shimura's `p`-local subring `R_p` of the integral Hecke ring of `GL_n`
(`HeckeRing.GLn.pLocalSubring`) is spanned by the double cosets of `p`-primary matrices, and is
the Hecke ring `HeckeRing.GLn.PPrimaryHeckeRing` of the triple `(SL_n(ℤ), Δ_p)`. This file
identifies it with the integral local Hecke ring `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))` of
`HeckeRing.GLn.PadicIntegralHeckeRing`, sending `SL_n(ℤ) γ SL_n(ℤ)` to `GL_n(ℤ_p) γ GL_n(ℤ_p)`
(Rhodes–Shemanske, §3.1 Proposition 3.2).

A left coset `γ SL_n(ℤ)` of a `p`-primary `γ`, which has positive determinant, is determined by
the lattice `γ ℤⁿ ⊆ ℤⁿ` spanned by its columns, of `p`-power index, and `γ GL_n(ℤ_p)` by its
`ℤ_p`-completion `γ ℤ_pⁿ`. The structure constants of both rings are Shimura's multiplicities,
which count left cosets, that is intermediate lattices, in the decompositions of products; they
are matched coset by coset in two steps:

* along the injective embedding `GL_n(ℚ) → GL_n(ℚ_p)`, which carries the Hecke ring of
  `(SL_n(ℤ), Δ_p)` to that of the image triple (`HeckeCosetModule.mapHomRingEquiv`);
* from the image triple to `(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`, by
  `HeckeCosetModule.mapSubgroupRingEquiv`: `SL_n(ℤ)` is the intersection of `GL_n(ℤ_p)` with the
  group of positive-determinant matrices over `ℤ[1/p]`, and every left coset of
  `GL_n(ℤ_p) ∩ g GL_n(ℤ_p) g⁻¹` in `GL_n(ℤ_p)` meets `SL_n(ℤ)`
  (`HeckeRing.GLn.exists_mem_map_SLnZ_inv_mul_mem_conjAct`).

The last fact is strong approximation for `SL_n`
(`PadicInt.exists_mapGL_inv_mul_mem_ker_toZModPow`), together with two properties of a
conjugate `g GL_n(ℤ_p) g⁻¹`: clearing the denominators of `g` and `g⁻¹` shows that it contains a
principal congruence subgroup (`HeckeRing.GLn.exists_map_mem_conjAct_of_mem_ker`), and by the
Cartan decomposition it contains a conjugate of every diagonal matrix with unit entries
(`TauCeti.exists_conj_diagGL_mem_conjAct`), hence, in positive rank, elements of `GL_n(ℤ_p)` of
every unit determinant.

## Main definitions

* `HeckeRing.GLn.pPrimaryPadicRingEquiv n p`: the ring isomorphism
  `H(SL_n(ℤ), Δ_p) ≃+* H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`.
* `HeckeRing.GLn.pLocalSubringPadicEquiv n p`: the ring isomorphism from `R_p`.

## Main results

* `HeckeRing.GLn.pPrimaryPadicRingEquiv_single`: the double coset of a `p`-primary `γ` goes to the
  double coset of `γ` in `GL_n(ℚ_p)`.
* `HeckeRing.GLn.pLocalSubringPadicEquiv_pPrimaryEquivPLocalSubring`: on `R_p`, read through
  `HeckeRing.GLn.pPrimaryEquivPLocalSubring`, the comparison is `pPrimaryPadicRingEquiv`.
* `HeckeRing.GLn.pLocalSubringPadicEquiv_diagElem`: `T(p^{e₁}, …, p^{eₙ})` goes to the double
  coset of `diag(p^{e₁}, …, p^{eₙ})`; with `HeckeRing.GLn.exists_monotone_eq_mk_diagGL`, every
  double coset of the integral local Hecke ring is the image of a Smith representative with
  respect to `SL_n(ℤ)`.
* `HeckeRing.GLn.pLocalSubringPadicEquiv_heckeGen_rev_zero`: the generator `T(p, …, p)` inverted
  by the Laurent presentation goes to the double coset of the central scalar `p I`.
* `HeckeRing.GLn.deg_pPrimaryPadicRingEquiv`, `HeckeRing.GLn.deg_pLocalSubringPadicEquiv`: the
  comparison preserves degrees.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.2.
* [J. A. Rhodes and T. R. Shemanske,
  *Rationality theorems for Hecke operators on GL_n*][rhodes1999], §3.1, Proposition 3.2.
-/

public section

open Matrix Subgroup DoubleCoset TauCeti
open scoped Pointwise HeckeCosetModule

namespace HeckeRing.GLn

section PPowDen

/-- A rational matrix has `p`-power denominators if a power of `p` times it has integer
entries. -/
private def HasPPowDen (p : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ (k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.map (Int.cast : ℤ → ℚ) = (p : ℚ) ^ k • M

private theorem HasPPowDen.mul {p n : ℕ} {M N : Matrix (Fin n) (Fin n) ℚ}
    (hM : HasPPowDen p M) (hN : HasPPowDen p N) : HasPPowDen p (M * N) := by
  obtain ⟨k, A, hA⟩ := hM
  obtain ⟨l, B, hB⟩ := hN
  refine ⟨k + l, A * B, ?_⟩
  have h : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    map_mul (Int.castRingHom ℚ).mapMatrix A B
  rw [h, hA, hB, smul_mul_smul_comm, pow_add]

private theorem hasPPowDen_of_hasIntEntries {p n : ℕ} {g : GL (Fin n) ℚ}
    (hg : HasIntEntries n g) : HasPPowDen p (g : Matrix (Fin n) (Fin n) ℚ) := by
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hg
  exact ⟨0, A, by rw [pow_zero, one_smul, hA]⟩

/-- The positive-determinant elements of `GL_n(ℤ[1/p])` inside `GL_n(ℚ)`. -/
private def posDetPPowDen (p n : ℕ) : Subgroup (GL (Fin n) ℚ) where
  carrier := {g | 0 < (g : Matrix (Fin n) (Fin n) ℚ).det ∧
    HasPPowDen p (g : Matrix (Fin n) (Fin n) ℚ) ∧ HasPPowDen p (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ)}
  one_mem' := ⟨by simp, hasPPowDen_of_hasIntEntries (hasIntEntries_one n),
    by simpa using hasPPowDen_of_hasIntEntries (p := p) (hasIntEntries_one n)⟩
  mul_mem' := by
    rintro a b ⟨ha, ha₁, ha₂⟩ ⟨hb, hb₁, hb₂⟩
    refine ⟨by rw [Units.val_mul, det_mul]; exact mul_pos ha hb, ha₁.mul hb₁, ?_⟩
    rw [_root_.mul_inv_rev, Units.val_mul]
    exact hb₂.mul ha₂
  inv_mem' := by
    rintro a ⟨ha, ha₁, ha₂⟩
    refine ⟨?_, ha₂, by rwa [inv_inv]⟩
    rw [coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.mpr ha

variable {p n : ℕ}

private theorem mem_posDetPPowDen {g : GL (Fin n) ℚ} :
    g ∈ posDetPPowDen p n ↔ 0 < (g : Matrix (Fin n) (Fin n) ℚ).det ∧
      HasPPowDen p (g : Matrix (Fin n) (Fin n) ℚ) ∧
        HasPPowDen p (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ) :=
  Iff.rfl

private theorem mem_posDetPPowDen_of_mem_pPrimaryInt {γ : GL (Fin n) ℚ}
    (hγ : γ ∈ pPrimaryInt n p) : γ ∈ posDetPPowDen p n := by
  obtain ⟨hint, k, hk⟩ := mem_pPrimaryInt_iff.mp hγ
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hint
  have hp : (p : ℚ) ^ k ≠ 0 := hk ▸ (isUnits_det_units γ).ne_zero
  refine mem_posDetPPowDen.mpr ⟨((mem_posDetInt_iff n).mp (pPrimaryInt_le_posDetInt n p hγ)).2,
    hasPPowDen_of_hasIntEntries hint, k, A.adjugate, ?_⟩
  have h : A.adjugate.map (Int.cast : ℤ → ℚ) = (A.map Int.cast).adjugate :=
    RingHom.map_adjugate (Int.castRingHom ℚ) A
  rw [h, ← hA, coe_units_inv, inv_def, hk, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hp,
    one_smul]

/-- A rational matrix with `p`-power denominators whose entries are `p`-adic integers has integer
entries. -/
private theorem hasIntEntries_of_hasPPowDen [Fact p.Prime] {g : GL (Fin n) ℚ}
    (hg : HasPPowDen p (g : Matrix (Fin n) (Fin n) ℚ))
    (hK : GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) g ∈ padicIntEntries (Fin n) p) :
    HasIntEntries n g := by
  obtain ⟨k, A, hA⟩ := hg
  obtain ⟨B, hB⟩ := Matrix.exists_map_intCast_eq_of_pow_smul_eq hA fun i j ↦ by
    simpa [GeneralLinearGroup.map_apply] using mem_padicIntEntries_iff_norm_le_one.mp hK i j
  exact (hasIntEntries_iff n).mpr ⟨B, hB.symm⟩

end PPowDen

variable (n p : ℕ) [Fact p.Prime]

section Integrality

variable {n p}

/-- A `p`-primary matrix has entries in `ℤ_p`. -/
theorem map_mem_padicIntEntries_of_mem_pPrimaryInt {γ : GL (Fin n) ℚ}
    (hγ : γ ∈ pPrimaryInt n p) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) γ ∈ padicIntEntries (Fin n) p :=
  map_mem_padicIntEntries_of_hasIntEntries (mem_pPrimaryInt_iff.mp hγ).1

variable (n p) in
/-- For every exponent vector `e`, the diagonal matrix `diag(p^{e₁}, …, p^{eₙ})` over `ℚ` maps to
the diagonal matrix of the same powers of `p` over `ℚ_p`. -/
theorem map_natDiagGL_primePowDiag (e : Fin n → ℕ) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (natDiagGL n (primePowDiag n p e)) =
      diagGL fun i ↦ padicPrimeUnit p ^ e i := by
  have hpos (i : Fin n) : 0 < primePowDiag n p e i := by
    rw [primePowDiag_apply]
    exact pow_pos (Fact.out : p.Prime).pos _
  ext i j
  rw [GeneralLinearGroup.map_apply, natDiagGL_coe n _ hpos, diagGL_coe]
  by_cases hij : i = j
  · subst hij
    simp [primePowDiag_apply, coe_padicPrimeUnit]
  · simp [hij]

end Integrality

section Approximation

variable {n p}

/-- **`SL_n(ℤ)` meets every left coset of `GL_n(ℤ_p) ∩ g GL_n(ℤ_p) g⁻¹` in `GL_n(ℤ_p)`**, for
every `g ∈ GL_n(ℚ_p)`: each `u ∈ GL_n(ℤ_p)` is `x y` with `x ∈ SL_n(ℤ)` and
`y ∈ g GL_n(ℤ_p) g⁻¹`. This is the stabilizer condition of
`HeckeCosetModule.mapSubgroupRingEquiv` for the `p`-adic comparison. -/
theorem exists_mem_map_SLnZ_inv_mul_mem_conjAct (g : GL (Fin n) ℚ_[p]) {u : GL (Fin n) ℚ_[p]}
    (hu : u ∈ GLPadicInt (Fin n) p) :
    ∃ x ∈ (SLnZ n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])),
      x⁻¹ * u ∈ ConjAct.toConjAct g • GLPadicInt (Fin n) p := by
  obtain ⟨N, hN⟩ := exists_map_mem_conjAct_of_mem_ker g
  obtain ⟨k, hk⟩ := TauCeti.exists_conj_diagGL_mem_conjAct (R := ℤ_[p]) g
  rw [← integralGL, ← glPadicInt_eq_integralGL] at hk
  rw [glPadicInt_eq_integralGL] at hu
  obtain ⟨U, rfl⟩ := MonoidHom.mem_range.mp hu
  obtain ⟨t, ht⟩ := exists_det_mul_diagGL_eq_one U
  have hdet : GeneralLinearGroup.det (U * (k * diagGL t * k⁻¹)) = 1 := by
    simpa only [map_mul, map_inv, mul_inv_cancel_comm] using ht
  obtain ⟨σ, hσ⟩ := PadicInt.exists_mapGL_inv_mul_mem_ker_toZModPow hdet N
  refine ⟨SpecialLinearGroup.mapGL ℚ_[p] σ, ⟨SpecialLinearGroup.mapGL ℚ σ, coe_mem_SLnZ n σ,
    SpecialLinearGroup.map_mapGL_int _ σ⟩, ?_⟩
  convert mul_mem (hN _ hσ) (inv_mem (hk t)) using 1
  simp only [map_mul, map_inv, SpecialLinearGroup.map_mapGL_int]
  group

/-- Right-coset surjectivity for the comparison: every right coset `GL_n(ℤ_p) δ` of an integral `δ`
contains a `p`-primary matrix. -/
private theorem exists_mul_mem_map_pPrimaryInt (δ : padicIntEntries (Fin n) p) :
    ∃ u ∈ GLPadicInt (Fin n) p, u * (δ : GL (Fin n) ℚ_[p]) ∈
      (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) := by
  obtain ⟨δ, hδ⟩ := δ
  obtain ⟨e, -, hδ'⟩ := exists_monotone_mem_doubleCoset_diagGL_pow hδ
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hδ'
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hx⟩ :=
    exists_mem_map_SLnZ_inv_mul_mem_conjAct (diagGL fun i ↦ padicPrimeUnit p ^ e i)⁻¹
      (inv_mem hk₂)
  rw [mem_conjAct_smul_iff, inv_inv] at hx
  refine ⟨_, mul_mem hx (inv_mem hk₁), natDiagGL n (primePowDiag n p e) * σ⁻¹,
    mul_mem (natDiagGL_primePowDiag_mem_pPrimaryInt n p e)
      (SLnZ_le_pPrimaryInt n p (Subgroup.inv_mem _ hσ)), ?_⟩
  rw [map_mul, map_inv, map_natDiagGL_primePowDiag]
  group

end Approximation

section Comparison

/-- The entrywise embedding `GL_n(ℚ) → GL_n(ℚ_p)` is injective. -/
private theorem map_algebraMap_injective :
    Function.Injective (GeneralLinearGroup.map (n := Fin n) (algebraMap ℚ ℚ_[p])) :=
  GeneralLinearGroup.map_injective (algebraMap ℚ ℚ_[p]).injective

/-- `SL_n(ℤ)` is the intersection of `GL_n(ℤ_p)` with the positive-determinant elements of
`GL_n(ℤ[1/p])`. -/
private theorem map_SLnZ_eq_inf :
    (SLnZ n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) = GLPadicInt (Fin n) p ⊓
      (posDetPPowDen p n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨?_, g, mem_posDetPPowDen_of_mem_pPrimaryInt (SLnZ_le_pPrimaryInt n p hg), rfl⟩
    obtain ⟨σ, rfl⟩ := (mem_SLnZ_iff n).mp hg
    rw [SpecialLinearGroup.map_mapGL_int,
      ← SpecialLinearGroup.map_mapGL_int (PadicInt.Coe.ringHom (p := p))]
    exact GLPadicInt.map_mem _
  · rintro _ ⟨hK, g, hg, rfl⟩
    obtain ⟨hdet, h₁, h₂⟩ := mem_posDetPPowDen.mp hg
    refine ⟨g, mem_SLnZ_of_hasIntEntries n hdet
      (hasIntEntries_of_hasPPowDen h₁ (glPadicInt_le_padicIntEntries hK))
      (hasIntEntries_of_hasPPowDen h₂ ?_), rfl⟩
    rw [map_inv]
    exact glPadicInt_le_padicIntEntries (Subgroup.inv_mem _ hK)

private theorem map_pPrimaryInt_le_padicIntEntries :
    (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) ≤
      padicIntEntries (Fin n) p := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact map_mem_padicIntEntries_of_mem_pPrimaryInt hγ

private theorem map_pPrimaryInt_le_map_posDetPPowDen :
    (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) ≤
      ((posDetPPowDen p n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]))).toSubmonoid := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨γ, mem_posDetPPowDen_of_mem_pPrimaryInt hγ, rfl⟩

/-- The stabilizer condition for the comparison, `exists_mem_map_SLnZ_inv_mul_mem_conjAct` stated
with the binders of `HeckeCosetModule.mapSubgroupRingEquiv`. -/
-- Stating it separately keeps the elaboration of `pPrimaryPadicRingEquiv` fast.
private theorem padicComparison_stab
    (g : (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])))
    (u : GL (Fin n) ℚ_[p]) (hu : u ∈ GLPadicInt (Fin n) p) :
    ∃ x ∈ (SLnZ n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])),
      x⁻¹ * u ∈ ConjAct.toConjAct (g : GL (Fin n) ℚ_[p]) • GLPadicInt (Fin n) p :=
  exists_mem_map_SLnZ_inv_mul_mem_conjAct (n := n) (p := p) g.val hu

/-- **The `p`-adic comparison** (Rhodes–Shemanske, §3.1 Proposition 3.2): the Hecke ring of
`(SL_n(ℤ), Δ_p)` is isomorphic to `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`, the double coset of a
`p`-primary `γ` going to the double coset of `γ` in `GL_n(ℚ_p)`
(`pPrimaryPadicRingEquiv_single`). -/
noncomputable def pPrimaryPadicRingEquiv : PPrimaryHeckeRing n p ≃+* PadicIntegralHeckeRing n p :=
  (HeckeCosetModule.mapHomRingEquiv ℤ (map_algebraMap_injective n p)).trans
    (HeckeCosetModule.mapSubgroupRingEquiv ℤ (map_SLnZ_eq_inf n p)
      (map_pPrimaryInt_le_padicIntEntries n p) (map_pPrimaryInt_le_map_posDetPPowDen n p)
      exists_mul_mem_map_pPrimaryInt (padicComparison_stab n p))

/-- `pPrimaryPadicRingEquiv` sends the double coset `SL_n(ℤ) γ SL_n(ℤ)` of a `p`-primary `γ` to
`GL_n(ℤ_p) γ GL_n(ℤ_p)`. -/
@[simp]
theorem pPrimaryPadicRingEquiv_single (γ : pPrimaryInt n p) (b : ℤ) :
    pPrimaryPadicRingEquiv n p
        (HeckeCosetModule.single ℤ (HeckeCoset.mk (SLnZ n) (SLnZ n) γ) b) =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) γ,
          map_mem_padicIntEntries_of_mem_pPrimaryInt γ.property⟩) b := by
  rw [pPrimaryPadicRingEquiv, RingEquiv.trans_apply, HeckeCosetModule.mapHomRingEquiv_single,
    HeckeCoset.mapHom_mk, HeckeCosetModule.mapSubgroupRingEquiv_single, HeckeCoset.map_mk]
  exact congrArg (HeckeCosetModule.single ℤ · b)
    (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))

/-- **`pPrimaryPadicRingEquiv` preserves degrees.** -/
@[simp]
theorem deg_pPrimaryPadicRingEquiv (f : PPrimaryHeckeRing n p) :
    LeftCosetModule.deg (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) ℤ
        (pPrimaryPadicRingEquiv n p f) =
      LeftCosetModule.deg (pPrimaryInt n p) (SLnZ n) ℤ f := by
  rw [pPrimaryPadicRingEquiv, RingEquiv.trans_apply, HeckeCosetModule.deg_mapSubgroupRingEquiv,
    HeckeCosetModule.deg_mapHomRingEquiv]

/-- **The `p`-local integral Hecke ring as a `p`-adic double-coset ring**: Shimura's `p`-local
subring `R_p` of the integral Hecke ring of `GL_n` is isomorphic to
`H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`. -/
noncomputable def pLocalSubringPadicEquiv : pLocalSubring n p ≃+* PadicIntegralHeckeRing n p :=
  (pPrimaryEquivPLocalSubring n p).symm.trans (pPrimaryPadicRingEquiv n p)

/-- On `R_p`, read through the identification `pPrimaryEquivPLocalSubring` of the `p`-primary
Hecke ring with `R_p`, the comparison is `pPrimaryPadicRingEquiv`. -/
@[simp]
theorem pLocalSubringPadicEquiv_pPrimaryEquivPLocalSubring (f : PPrimaryHeckeRing n p) :
    pLocalSubringPadicEquiv n p (pPrimaryEquivPLocalSubring n p f) =
      pPrimaryPadicRingEquiv n p f := by
  rw [pLocalSubringPadicEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]

/-- `pLocalSubringPadicEquiv` sends `T(p^{e₁}, …, p^{eₙ})` to the double coset of
`diag(p^{e₁}, …, p^{eₙ})` in `GL_n(ℚ_p)`, for every exponent vector `e`. -/
@[simp]
theorem pLocalSubringPadicEquiv_diagElem (e : Fin n → ℕ) :
    pLocalSubringPadicEquiv n p ⟨diagElem (primePowDiag n p e),
        diagElem_primePowDiag_mem_pLocalSubring_of_prime n p e⟩ =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨diagGL fun i ↦ padicPrimeUnit p ^ e i,
          diagGL_padicPrimeUnit_pow_mem_padicIntEntries n p e⟩) 1 := by
  have h : (⟨diagElem (primePowDiag n p e),
      diagElem_primePowDiag_mem_pLocalSubring_of_prime n p e⟩ : pLocalSubring n p) =
        pPrimaryEquivPLocalSubring n p (HeckeCosetModule.single ℤ
          (HeckeCoset.mk (SLnZ n) (SLnZ n)
            ⟨natDiagGL n (primePowDiag n p e), natDiagGL_primePowDiag_mem_pPrimaryInt n p e⟩) 1) :=
    Subtype.ext (by rw [coe_pPrimaryEquivPLocalSubring, pPrimaryToIntegral_single_natDiagGL])
  rw [h, pLocalSubringPadicEquiv_pPrimaryEquivPLocalSubring, pPrimaryPadicRingEquiv_single]
  exact congrArg (HeckeCosetModule.single ℤ · 1)
    (HeckeCoset.mk_congr_val (map_natDiagGL_primePowDiag n p e))

/-- `pLocalSubringPadicEquiv` sends the last Shimura generator `T(p, …, p)`, the element that the
Laurent presentation `laurentPolynomialRingEquiv` inverts, to the double coset of the central
scalar `p I`, whose image in the rational local Hecke ring is the unit `padicScalarUnit`. -/
theorem pLocalSubringPadicEquiv_heckeGen_rev_zero [NeZero n] :
    pLocalSubringPadicEquiv n p ⟨heckeGen n p (Fin.rev 0), heckeGen_mem_pLocalSubring n p _⟩ =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩) 1 := by
  have h : primePowDiag n p (fun _ ↦ 1) = fun _ ↦ p := by
    funext i
    simp [primePowDiag_apply]
  have hT : (⟨heckeGen n p (Fin.rev 0), heckeGen_mem_pLocalSubring n p _⟩ : pLocalSubring n p) =
      ⟨diagElem (primePowDiag n p fun _ ↦ 1),
        diagElem_primePowDiag_mem_pLocalSubring_of_prime n p _⟩ :=
    Subtype.ext ((heckeGen_rev_zero n p).trans (congrArg diagElem h.symm))
  rw [hT, pLocalSubringPadicEquiv_diagElem]
  exact congrArg (HeckeCosetModule.single ℤ · 1) (HeckeCoset.mk_congr_val (Units.ext (by
    rw [diagGL_coe, coe_padicScalar, Matrix.scalar_apply, pow_one, coe_padicPrimeUnit])))

/-- **`pLocalSubringPadicEquiv` preserves degrees**: an element of `R_p` and its image have the
same degree. -/
@[simp]
theorem deg_pLocalSubringPadicEquiv (x : pLocalSubring n p) :
    LeftCosetModule.deg (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) ℤ
        (pLocalSubringPadicEquiv n p x) =
      LeftCosetModule.deg (posDetInt n) (SLnZ n) ℤ (x : IntegralHeckeRing n) := by
  obtain ⟨f, rfl⟩ := (pPrimaryEquivPLocalSubring n p).surjective x
  rw [pLocalSubringPadicEquiv_pPrimaryEquivPLocalSubring, deg_pPrimaryPadicRingEquiv,
    coe_pPrimaryEquivPLocalSubring, deg_pPrimaryToIntegral]

end Comparison

end HeckeRing.GLn
