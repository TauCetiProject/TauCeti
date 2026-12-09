/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic
public import TauCeti.NumberTheory.HeckeRing.GLn.PPrimary
public import TauCeti.NumberTheory.HeckeRing.Map.Injective
public import TauCeti.NumberTheory.HeckeRing.Map.SubgroupExtension
public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.Padics.Matrix

/-!
# The `p`-local integral Hecke ring of `GL_n` as a `p`-adic double-coset ring

Shimura's `p`-local subring `R_p` of the integral Hecke ring of `GL_n`
(`HeckeRing.GLn.pLocalSubring`) is spanned by the double cosets of `p`-primary matrices, and is
the Hecke ring `HeckeRing.GLn.PPrimaryHeckeRing` of the triple `(SL_n(ℤ), Δ_p)`. This file
identifies it with the integral local Hecke ring `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))` of
`HeckeRing.GLn.PadicIntegralHeckeRing`, sending `SL_n(ℤ) γ SL_n(ℤ)` to `GL_n(ℤ_p) γ GL_n(ℤ_p)`
(Rhodes–Shemanske, §3.1 Proposition 3.2).

A left coset `SL_n(ℤ) γ` of a `p`-primary `γ` is the lattice `ℤⁿ γ ⊆ ℤⁿ`, of `p`-power index,
and `GL_n(ℤ_p) γ` is its `ℤ_p`-completion `ℤ_pⁿ γ`. The structure constants of both rings are
Shimura's multiplicities, which count the left cosets, that is the intermediate lattices, in the
decompositions of products; they are matched coset by coset in two steps:

* along the injective embedding `GL_n(ℚ) → GL_n(ℚ_p)`, which carries the Hecke ring of
  `(SL_n(ℤ), Δ_p)` to that of the image triple (`HeckeCosetModule.mapHomRingEquiv`);
* from the image triple to `(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`, by
  `HeckeCosetModule.mapSubgroupRingEquiv`: `SL_n(ℤ)` is the intersection of `GL_n(ℤ_p)` with the
  group of positive-determinant matrices over `ℤ[1/p]`, and every left coset of
  `GL_n(ℤ_p) ∩ g GL_n(ℤ_p) g⁻¹` in `GL_n(ℤ_p)` meets `SL_n(ℤ)`
  (`HeckeRing.GLn.exists_mem_map_SLnZ_inv_mul_mem_conjAct`).

The last fact is strong approximation for `SL_n`
(`HeckeRing.GLn.exists_mapGL_inv_mul_mem_ker_toZModPow`), together with two properties of a
conjugate `g GL_n(ℤ_p) g⁻¹`: clearing the denominators of `g` and `g⁻¹` shows that it contains a
principal congruence subgroup (`HeckeRing.GLn.exists_map_mem_conjAct_of_mem_ker`), and by the
Cartan decomposition it contains elements of `GL_n(ℤ_p)` of every unit determinant.

## Main definitions

* `HeckeRing.GLn.pPrimaryPadicRingEquiv n p`: the ring isomorphism
  `H(SL_n(ℤ), Δ_p) ≃+* H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`.
* `HeckeRing.GLn.pLocalSubringPadicEquiv n p`: the ring isomorphism from `R_p`.

## Main results

* `HeckeRing.GLn.pPrimaryPadicRingEquiv_single`: the double coset of a `p`-primary `γ` goes to the
  double coset of `γ` in `GL_n(ℚ_p)`.
* `HeckeRing.GLn.pLocalSubringPadicEquiv_diagElem`: `T(p^{e₁}, …, p^{eₙ})` goes to the double
  coset of `diag(p^{e₁}, …, p^{eₙ})`.
* `HeckeRing.GLn.deg_pPrimaryPadicRingEquiv`, `HeckeRing.GLn.deg_pLocalSubringPadicEquiv`: the
  comparison preserves degrees.
* `HeckeRing.GLn.exists_monotone_eq_mk_diagGL`: every double coset of the integral local Hecke
  ring has the positive representative `diag(p^{e₁}, …, p^{eₙ})` with `e` monotone, which is the
  image of the Smith representative with respect to `SL_n(ℤ)`.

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

section PIntegral

/-- A rational matrix is `p`-integral if a power of `p` times it has integer entries. -/
private def IsPIntegral (p : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ (k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.map (Int.cast : ℤ → ℚ) = (p : ℚ) ^ k • M

private theorem IsPIntegral.mul {p n : ℕ} {M N : Matrix (Fin n) (Fin n) ℚ}
    (hM : IsPIntegral p M) (hN : IsPIntegral p N) : IsPIntegral p (M * N) := by
  obtain ⟨k, A, hA⟩ := hM
  obtain ⟨l, B, hB⟩ := hN
  refine ⟨k + l, A * B, ?_⟩
  have h : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    map_mul (Int.castRingHom ℚ).mapMatrix A B
  rw [h, hA, hB, smul_mul_smul_comm, pow_add]

private theorem isPIntegral_of_hasIntEntries {p n : ℕ} {g : GL (Fin n) ℚ}
    (hg : HasIntEntries n g) : IsPIntegral p (g : Matrix (Fin n) (Fin n) ℚ) := by
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hg
  exact ⟨0, A, by rw [pow_zero, one_smul, hA]⟩

/-- The positive-determinant elements of `GL_n(ℤ[1/p])` inside `GL_n(ℚ)`. -/
private def posDetPIntegral (p n : ℕ) : Subgroup (GL (Fin n) ℚ) where
  carrier := {g | 0 < (g : Matrix (Fin n) (Fin n) ℚ).det ∧
    IsPIntegral p (g : Matrix (Fin n) (Fin n) ℚ) ∧ IsPIntegral p (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ)}
  one_mem' := ⟨by simp, isPIntegral_of_hasIntEntries (hasIntEntries_one n),
    by simpa using isPIntegral_of_hasIntEntries (p := p) (hasIntEntries_one n)⟩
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

private theorem mem_posDetPIntegral {g : GL (Fin n) ℚ} :
    g ∈ posDetPIntegral p n ↔ 0 < (g : Matrix (Fin n) (Fin n) ℚ).det ∧
      IsPIntegral p (g : Matrix (Fin n) (Fin n) ℚ) ∧
        IsPIntegral p (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ) :=
  Iff.rfl

variable [Fact p.Prime]

private theorem mem_posDetPIntegral_of_mem_pPrimaryInt {γ : GL (Fin n) ℚ}
    (hγ : γ ∈ pPrimaryInt n p) : γ ∈ posDetPIntegral p n := by
  obtain ⟨hint, k, hk⟩ := mem_pPrimaryInt_iff.mp hγ
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hint
  have hp : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine mem_posDetPIntegral.mpr ⟨hk ▸ pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) k,
    isPIntegral_of_hasIntEntries hint, k, A.adjugate, ?_⟩
  have h : A.adjugate.map (Int.cast : ℤ → ℚ) = (A.map Int.cast).adjugate :=
    RingHom.map_adjugate (Int.castRingHom ℚ) A
  rw [h, ← hA, coe_units_inv, inv_def, hk, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hp,
    one_smul]

/-- A rational matrix with `p`-power denominators and `p`-adically integral entries is integral. -/
private theorem hasIntEntries_of_isPIntegral {g : GL (Fin n) ℚ}
    (hg : IsPIntegral p (g : Matrix (Fin n) (Fin n) ℚ))
    (hK : GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) g ∈ padicIntEntries (Fin n) p) :
    HasIntEntries n g := by
  obtain ⟨k, A, hA⟩ := hg
  rw [mem_padicIntEntries_iff_norm_le_one] at hK
  have hent (i j : Fin n) :
      ((A i j : ℤ) : ℚ) = (p : ℚ) ^ k * (g : Matrix (Fin n) (Fin n) ℚ) i j := by
    simpa using congrFun (congrFun hA i) j
  have hdvd (i j : Fin n) : (p : ℤ) ^ k ∣ A i j := by
    rw [← Padic.norm_int_le_pow_iff_dvd]
    have h := hK i j
    rw [GeneralLinearGroup.map_apply] at h
    calc ‖((A i j : ℤ) : ℚ_[p])‖ =
          ‖(p : ℚ_[p]) ^ k‖ * ‖algebraMap ℚ ℚ_[p] ((g : Matrix (Fin n) (Fin n) ℚ) i j)‖ := by
          rw [← norm_mul, ← map_intCast (algebraMap ℚ ℚ_[p]), hent, map_mul, map_pow,
            map_natCast]
      _ ≤ (p : ℝ) ^ (-k : ℤ) * 1 := by rw [Padic.norm_p_pow]; gcongr
      _ = _ := mul_one _
  choose B hB using hdvd
  refine (hasIntEntries_iff n).mpr ⟨Matrix.of B, ?_⟩
  ext i j
  have h := hent i j
  rw [hB, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
  rw [Matrix.map_apply, Matrix.of_apply]
  exact (mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    h).symm

omit [Fact p.Prime] in
/-- An element of `GL_n(ℚ)` of positive determinant which, with its inverse, has integer entries
lies in `SL_n(ℤ)`. -/
private theorem mem_SLnZ_of_hasIntEntries {g : GL (Fin n) ℚ}
    (hdet : 0 < (g : Matrix (Fin n) (Fin n) ℚ).det) (hg : HasIntEntries n g)
    (hg' : HasIntEntries n g⁻¹) : g ∈ SLnZ n := by
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hg
  obtain ⟨B, hB⟩ := (hasIntEntries_iff n).mp hg'
  have hAB : A.det * B.det = 1 := by
    have h : (g : Matrix (Fin n) (Fin n) ℚ).det * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ).det = 1 := by
      rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
    rw [hA, hB, ← Int.cast_det, ← Int.cast_det] at h
    exact_mod_cast h
  have hA1 : A.det = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hAB with h | h
    · exact h
    · rw [hA, ← Int.cast_det, h] at hdet
      norm_num at hdet
  rw [SLnZ_eq_GLnZ_inf_glpos, Subgroup.mem_inf]
  refine ⟨(mem_GLnZ_iff_hasIntEntries_and_det n).mpr ⟨hg, Or.inl ?_⟩, (mem_glpos g).mpr ?_⟩
  · rw [hA, ← Int.cast_det, hA1, Int.cast_one]
  · rwa [GeneralLinearGroup.val_det_apply]

end PIntegral

variable (n p : ℕ) [Fact p.Prime]

section Integrality

variable {n p}

/-- A rational matrix with integer entries has entries in `ℤ_p`. -/
theorem map_mem_padicIntEntries_of_hasIntEntries {g : GL (Fin n) ℚ} (hg : HasIntEntries n g) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) g ∈ padicIntEntries (Fin n) p := by
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hg
  refine mem_padicIntEntries_iff_norm_le_one.mpr fun i j ↦ ?_
  rw [GeneralLinearGroup.map_apply, hA, Matrix.map_apply, map_intCast]
  exact Padic.norm_int_le_one _

/-- A `p`-primary matrix has entries in `ℤ_p`. -/
theorem map_mem_padicIntEntries_of_mem_pPrimaryInt {γ : GL (Fin n) ℚ}
    (hγ : γ ∈ pPrimaryInt n p) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) γ ∈ padicIntEntries (Fin n) p :=
  map_mem_padicIntEntries_of_hasIntEntries (mem_pPrimaryInt_iff.mp hγ).1

variable (n p) in
/-- The Smith representative `diag(p^{e₁}, …, p^{eₙ})` over `ℚ` maps to the diagonal matrix of
the same powers of `p` over `ℚ_p`. -/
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

variable (n p) in
/-- `diag(p^{e₁}, …, p^{eₙ})` has entries in `ℤ_p`. -/
theorem diagGL_padicPrimeUnit_pow_mem_padicIntEntries (e : Fin n → ℕ) :
    (diagGL fun i ↦ padicPrimeUnit p ^ e i) ∈ padicIntEntries (Fin n) p :=
  map_natDiagGL_primePowDiag n p e ▸
    map_mem_padicIntEntries_of_mem_pPrimaryInt (natDiagGL_primePowDiag_mem_pPrimaryInt n p e)

end Integrality

section Approximation

variable {n p}

/-- **Strong approximation for `SL_n`**: every element of `GL_n(ℤ_p)` of determinant one is
congruent modulo `p^N` to an element of `SL_n(ℤ)`. -/
theorem exists_mapGL_inv_mul_mem_ker_toZModPow {V : GL (Fin n) ℤ_[p]}
    (hV : GeneralLinearGroup.det V = 1) (N : ℕ) :
    ∃ σ : SpecialLinearGroup (Fin n) ℤ, (SpecialLinearGroup.mapGL ℤ_[p] σ)⁻¹ * V ∈
      (GeneralLinearGroup.map (PadicInt.toZModPow (p := p) N)).ker := by
  let V' : SpecialLinearGroup (Fin n) (ZMod (p ^ N)) :=
    ⟨(PadicInt.toZModPow N).mapMatrix (V : Matrix (Fin n) (Fin n) ℤ_[p]), by
      rw [← RingHom.map_det, ← GeneralLinearGroup.val_det_apply, hV, Units.val_one, map_one]⟩
  obtain ⟨σ, hσ⟩ := SpecialLinearGroup.map_intCast_zmod_surjective V'
  have h (i j : Fin n) : (((σ : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ZMod (p ^ N)) =
      PadicInt.toZModPow N ((V : Matrix (Fin n) (Fin n) ℤ_[p]) i j) := by
    simpa [V'] using congrArg (fun M : SpecialLinearGroup (Fin n) (ZMod (p ^ N)) ↦
      (M : Matrix (Fin n) (Fin n) (ZMod (p ^ N))) i j) hσ
  refine ⟨σ, ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  ext i j
  simp [GeneralLinearGroup.map_apply, SpecialLinearGroup.mapGL_coe_matrix, h]

/-- **Every conjugate of `GL_n(ℤ_p)` contains a principal congruence subgroup**: for
`g ∈ GL_n(ℚ_p)` there is `N` such that every element of `GL_n(ℤ_p)` congruent to `1` modulo
`p^N` lies in `g GL_n(ℤ_p) g⁻¹`. -/
theorem exists_map_mem_conjAct_of_mem_ker (g : GL (Fin n) ℚ_[p]) :
    ∃ N : ℕ, ∀ γ ∈ (GeneralLinearGroup.map (PadicInt.toZModPow (p := p) N)).ker,
      GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) γ ∈
        ConjAct.toConjAct g • GLPadicInt (Fin n) p := by
  obtain ⟨m, A, hA⟩ := exists_map_padicInt_eq_pow_smul (p := p) (g : Matrix (Fin n) (Fin n) ℚ_[p])
  obtain ⟨k, B, hB⟩ :=
    exists_map_padicInt_eq_pow_smul (p := p) (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ_[p])
  refine ⟨m + k, fun γ hγ ↦ ?_⟩
  obtain ⟨C, hC⟩ := PadicInt.exists_eq_one_add_pow_smul_of_mem_ker hγ
  rw [mem_conjAct_smul_iff, glPadicInt_eq_integralGL]
  refine inv_mul_map_mul_mem_integralGL_of_map_eq (IsFractionRing.injective ℤ_[p] ℚ_[p])
    (map_one_add_mul_mul_eq_inv_mul_map_mul (b := (p : ℤ_[p]) ^ m) (c := (p : ℤ_[p]) ^ k)
      (A := A) (B := B) ?_ ?_ (by rw [hC, pow_add]))
  · rw [← algebraMap_smul ℚ_[p], map_pow, map_natCast]
    exact hA
  · rw [← algebraMap_smul ℚ_[p], map_pow, map_natCast]
    exact hB

/-- By the Cartan decomposition `g = k₁ d k₂`, the conjugates by `k₁` of the diagonal matrices
over `ℤ_p` lie in `g GL_n(ℤ_p) g⁻¹`, since they commute with `d`. -/
private theorem exists_conj_diagGL_mem_conjAct (g : GL (Fin n) ℚ_[p]) :
    ∃ k : GL (Fin n) ℤ_[p], ∀ t : Fin n → ℤ_[p]ˣ,
      GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (k * diagGL t * k⁻¹) ∈
        ConjAct.toConjAct g • GLPadicInt (Fin n) p := by
  obtain ⟨a, -, hg⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow
    (PadicInt.irreducible_p (p := p)) (π := padicPrimeUnit p)
    (by rw [coe_padicPrimeUnit, map_natCast]) g
  obtain ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, rfl⟩ := mem_doubleCoset.mp hg
  refine ⟨k₁, fun t ↦ ?_⟩
  rw [mem_conjAct_smul_iff, glPadicInt_eq_integralGL]
  refine ⟨k₂⁻¹ * diagGL t * k₂, ?_⟩
  have hc : Commute (diagGL fun i ↦ padicPrimeUnit p ^ a i)
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (diagGL t)) := by
    rw [map_diagGL]
    exact (Commute.all _ _).map diagGL
  simp only [map_mul, map_inv]
  calc _ = (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) k₂)⁻¹ *
        ((diagGL fun i ↦ padicPrimeUnit p ^ a i)⁻¹ *
          GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (diagGL t) *
            diagGL fun i ↦ padicPrimeUnit p ^ a i) *
        GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) k₂ := by
        rw [hc.inv_mul_cancel]
    _ = _ := by group

/-- **`SL_n(ℤ)` meets every left coset of `GL_n(ℤ_p) ∩ g GL_n(ℤ_p) g⁻¹` in `GL_n(ℤ_p)`**, for
every `g ∈ GL_n(ℚ_p)`: each `u ∈ GL_n(ℤ_p)` is `x y` with `x ∈ SL_n(ℤ)` and
`y ∈ g GL_n(ℤ_p) g⁻¹`. This is the stabilizer condition of
`HeckeCosetModule.mapSubgroupRingEquiv` for the `p`-adic comparison. -/
theorem exists_mem_map_SLnZ_inv_mul_mem_conjAct (g : GL (Fin n) ℚ_[p]) {u : GL (Fin n) ℚ_[p]}
    (hu : u ∈ GLPadicInt (Fin n) p) :
    ∃ x ∈ (SLnZ n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])),
      x⁻¹ * u ∈ ConjAct.toConjAct g • GLPadicInt (Fin n) p := by
  obtain ⟨N, hN⟩ := exists_map_mem_conjAct_of_mem_ker g
  obtain ⟨k, hk⟩ := exists_conj_diagGL_mem_conjAct g
  rw [glPadicInt_eq_integralGL] at hu
  obtain ⟨U, rfl⟩ := MonoidHom.mem_range.mp hu
  obtain ⟨t, ht⟩ := exists_det_mul_diagGL_eq_one U
  have hdet : GeneralLinearGroup.det (U * (k * diagGL t * k⁻¹)) = 1 := by
    simpa only [map_mul, map_inv, mul_inv_cancel_comm] using ht
  obtain ⟨σ, hσ⟩ := exists_mapGL_inv_mul_mem_ker_toZModPow hdet N
  refine ⟨SpecialLinearGroup.mapGL ℚ_[p] σ, ⟨SpecialLinearGroup.mapGL ℚ σ, coe_mem_SLnZ n σ,
    SpecialLinearGroup.map_mapGL_int _ σ⟩, ?_⟩
  convert mul_mem (hN _ hσ) (inv_mem (hk t)) using 1
  simp only [map_mul, map_inv, SpecialLinearGroup.map_mapGL_int]
  group

/-- **Positive Cartan representatives of integral matrices**: an invertible matrix with entries
in `ℤ_p` lies in `GL_n(ℤ_p) diag(p^{e₁}, …, p^{eₙ}) GL_n(ℤ_p)` for a monotone `e : Fin n → ℕ`. -/
theorem exists_monotone_mem_doubleCoset_diagGL_pow {δ : GL (Fin n) ℚ_[p]}
    (hδ : δ ∈ padicIntEntries (Fin n) p) :
    ∃ e : Fin n → ℕ, Monotone e ∧ δ ∈ doubleCoset (diagGL fun i ↦ padicPrimeUnit p ^ e i)
      (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p) := by
  obtain ⟨a, ha, hδ'⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow
    (PadicInt.irreducible_p (p := p)) (π := padicPrimeUnit p)
    (by rw [coe_padicPrimeUnit, map_natCast]) δ
  have hK : (GeneralLinearGroup.map (n := Fin n) (algebraMap ℤ_[p] ℚ_[p])).range =
      GLPadicInt (Fin n) p :=
    glPadicInt_eq_integralGL.symm
  rw [hK] at hδ'
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hδ'
  have hd : (diagGL fun i ↦ padicPrimeUnit p ^ a i) ∈ padicIntEntries (Fin n) p := by
    have := (padicIntEntries (Fin n) p).mul_mem
      ((padicIntEntries (Fin n) p).mul_mem
        (glPadicInt_le_padicIntEntries (Subgroup.inv_mem _ hk₁)) hδ)
      (glPadicInt_le_padicIntEntries (Subgroup.inv_mem _ hk₂))
    convert this using 1
    group
  have hnonneg (i : Fin n) : 0 ≤ a i := by
    have h := mem_padicIntEntries_iff_norm_le_one.mp hd i i
    rw [diagGL_coe, diagonal_apply_eq, Units.val_zpow_eq_zpow_val, coe_padicPrimeUnit,
      Padic.norm_p_zpow] at h
    exact neg_nonpos.mp ((zpow_le_one_iff_right₀ (Nat.one_lt_cast.mpr
      (Fact.out : p.Prime).one_lt)).mp h)
  refine ⟨fun i ↦ (a i).toNat, fun i j hij ↦ Int.toNat_le_toNat (ha hij), ?_⟩
  have hdiag : (diagGL fun i ↦ padicPrimeUnit p ^ (a i).toNat) =
      diagGL fun i ↦ padicPrimeUnit p ^ a i := by
    congr 1
    funext i
    rw [← zpow_natCast, Int.toNat_of_nonneg (hnonneg i)]
  rw [hdiag]
  exact mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩

/-- Left-coset surjectivity for the comparison: every left coset `GL_n(ℤ_p) δ` of an integral `δ`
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
      (posDetPIntegral p n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨?_, g, mem_posDetPIntegral_of_mem_pPrimaryInt (SLnZ_le_pPrimaryInt n p hg), rfl⟩
    obtain ⟨σ, rfl⟩ := (mem_SLnZ_iff n).mp hg
    rw [SpecialLinearGroup.map_mapGL_int,
      ← SpecialLinearGroup.map_mapGL_int (PadicInt.Coe.ringHom (p := p))]
    exact GLPadicInt.map_mem _
  · rintro _ ⟨hK, g, hg, rfl⟩
    obtain ⟨hdet, h₁, h₂⟩ := mem_posDetPIntegral.mp hg
    refine ⟨g, mem_SLnZ_of_hasIntEntries hdet
      (hasIntEntries_of_isPIntegral h₁ (glPadicInt_le_padicIntEntries hK))
      (hasIntEntries_of_isPIntegral h₂ ?_), rfl⟩
    rw [map_inv]
    exact glPadicInt_le_padicIntEntries (Subgroup.inv_mem _ hK)

private theorem map_pPrimaryInt_le_padicIntEntries :
    (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) ≤
      padicIntEntries (Fin n) p := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact map_mem_padicIntEntries_of_mem_pPrimaryInt hγ

private theorem map_pPrimaryInt_le_map_posDetPIntegral :
    (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) ≤
      ((posDetPIntegral p n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]))).toSubmonoid := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨γ, mem_posDetPIntegral_of_mem_pPrimaryInt hγ, rfl⟩

/-- The stabilizer condition for the comparison, `exists_mem_map_SLnZ_inv_mul_mem_conjAct` stated
with the binders of `HeckeCosetModule.mapSubgroupRingEquiv`, which keeps the elaboration of
`pPrimaryPadicRingEquiv` fast. -/
private theorem padicComparison_stab
    (g : (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])))
    (u : GL (Fin n) ℚ_[p]) (hu : u ∈ GLPadicInt (Fin n) p) :
    ∃ x ∈ (SLnZ n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])),
      x⁻¹ * u ∈ ConjAct.toConjAct (g : GL (Fin n) ℚ_[p]) • GLPadicInt (Fin n) p :=
  exists_mem_map_SLnZ_inv_mul_mem_conjAct (n := n) (p := p) g.val hu

/-- **The `p`-adic comparison** (Rhodes–Shemanske, §3.1 Proposition 3.2): the Hecke ring of
`(SL_n(ℤ), Δ_p)` is isomorphic to `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`, the double coset of a
`p`-primary `γ` going to the double coset of `γ` in `GL_n(ℚ_p)`
(`pPrimaryPadicRingEquiv_single`). The multiplicities defining the structure constants are
matched through the left cosets in each double coset, the lattices `ℤⁿ γ` and their
`ℤ_p`-completions `ℤ_pⁿ γ`. -/
noncomputable def pPrimaryPadicRingEquiv : PPrimaryHeckeRing n p ≃+* PadicIntegralHeckeRing n p :=
  (HeckeCosetModule.mapHomRingEquiv ℤ (map_algebraMap_injective n p)).trans
    (HeckeCosetModule.mapSubgroupRingEquiv ℤ (map_SLnZ_eq_inf n p)
      (map_pPrimaryInt_le_padicIntEntries n p) (map_pPrimaryInt_le_map_posDetPIntegral n p)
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
  rfl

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

/-- `pLocalSubringPadicEquiv` sends `T(p^{e₁}, …, p^{eₙ})` to the double coset of
`diag(p^{e₁}, …, p^{eₙ})` in `GL_n(ℚ_p)`. For monotone `e` the membership `he` is
`diagElem_primePowDiag_mem_pLocalSubring`. -/
theorem pLocalSubringPadicEquiv_diagElem (e : Fin n → ℕ)
    (he : diagElem (primePowDiag n p e) ∈ pLocalSubring n p) :
    pLocalSubringPadicEquiv n p ⟨diagElem (primePowDiag n p e), he⟩ =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨diagGL fun i ↦ padicPrimeUnit p ^ e i,
          diagGL_padicPrimeUnit_pow_mem_padicIntEntries n p e⟩) 1 := by
  have h : (pPrimaryEquivPLocalSubring n p).symm ⟨diagElem (primePowDiag n p e), he⟩ =
        HeckeCosetModule.single ℤ (HeckeCoset.mk (SLnZ n) (SLnZ n)
          ⟨natDiagGL n (primePowDiag n p e), natDiagGL_primePowDiag_mem_pPrimaryInt n p e⟩) 1 := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [coe_pPrimaryEquivPLocalSubring, pPrimaryToIntegral_single_natDiagGL]
  rw [pLocalSubringPadicEquiv, RingEquiv.trans_apply, h, pPrimaryPadicRingEquiv_single]
  exact congrArg (HeckeCosetModule.single ℤ · 1)
    (HeckeCoset.mk_congr_val (map_natDiagGL_primePowDiag n p e))

/-- **`pLocalSubringPadicEquiv` preserves degrees**: an element of `R_p` and its image have the
same degree. -/
theorem deg_pLocalSubringPadicEquiv (x : pLocalSubring n p) :
    LeftCosetModule.deg (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) ℤ
        (pLocalSubringPadicEquiv n p x) =
      LeftCosetModule.deg (posDetInt n) (SLnZ n) ℤ (x : IntegralHeckeRing n) := by
  obtain ⟨f, rfl⟩ := (pPrimaryEquivPLocalSubring n p).surjective x
  rw [pLocalSubringPadicEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    deg_pPrimaryPadicRingEquiv, coe_pPrimaryEquivPLocalSubring, deg_pPrimaryToIntegral]

/-- **Positive Smith representatives** of the integral local Hecke ring: every double coset of
`(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))` is that of `diag(p^{e₁}, …, p^{eₙ})` for a monotone `e`, the
image under `pLocalSubringPadicEquiv` of `T(p^{e₁}, …, p^{eₙ})`. -/
theorem exists_monotone_eq_mk_diagGL (D : HeckeCoset (padicIntEntries (Fin n) p)
    (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)) :
    ∃ e : Fin n → ℕ, Monotone e ∧ D = HeckeCoset.mk _ _
      ⟨diagGL fun i ↦ padicPrimeUnit p ^ e i,
        diagGL_padicPrimeUnit_pow_mem_padicIntEntries n p e⟩ := by
  induction D using HeckeCoset.induction with
  | h δ =>
    obtain ⟨e, he, hδ⟩ := exists_monotone_mem_doubleCoset_diagGL_pow δ.property
    exact ⟨e, he, HeckeCoset.mk_eq_mk_of_mem hδ⟩

end Comparison

end HeckeRing.GLn
