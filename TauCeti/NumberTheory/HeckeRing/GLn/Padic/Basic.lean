/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid
public import TauCeti.NumberTheory.HeckeRing.Normalizer
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Integral
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup

import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.NumberTheory.Padics.Matrix
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# The local `p`-adic Hecke rings of `GL_n`

Inside `GL_n(ℚ_p)` consider the compact open subgroup `K = GL_n(ℤ_p)` (`TauCeti.GLPadicInt`) and
the submonoid `Δ_p = M_n(ℤ_p) ∩ GL_n(ℚ_p)` of invertible matrices with entries in `ℤ_p`. This file
shows that `(K, Δ_p)` and `(K, GL_n(ℚ_p))` are Hecke pairs, which founds the *integral* local
Hecke ring `H(GL_n(ℤ_p), Δ_p)` and the *rational* local Hecke ring `H(GL_n(ℤ_p), GL_n(ℚ_p))`, and
embeds the first into the second by enlarging the submonoid.

These are the local counterparts of the global rings `HeckeRing.GLn.IntegralHeckeRing` and
`HeckeRing.GLn.FullHeckeRing`. Rhodes and Shemanske compare the `p`-primary part of the integral
Hecke ring of `GL_n` over `ℤ` with the integral local ring, by sending a `p`-primary lattice to its
`ℤ_p`-completion; that comparison is made in `HeckeRing/GLn/Padic/Comparison.lean`. The central
scalar `p I` lies in `Δ_p` while, in positive rank, `p⁻¹ I` does not, and its double coset becomes
a unit of the rational local ring (`HeckeRing.GLn.padicScalarUnit`).

The heart is that **every element of `GL_n(ℚ_p)` commensurates `GL_n(ℤ_p)`**
(`HeckeRing.GLn.commensurator_glPadicInt_eq_top`). Since `GL_n(ℤ_p)` is the subgroup
`HeckeRing.GLn.integralGL ℤ_[p] ℚ_[p] ι` of integral points
(`HeckeRing.GLn.glPadicInt_eq_integralGL`) and the quotients of `ℤ_p` by nonzero ideals are
finite, this is the case `ℤ_p ⊂ ℚ_p` of `HeckeRing.GLn.commensurator_integralGL_eq_top`, the
congruence-subgroup argument for the fraction field of a ring with finite quotients. Made explicit,
every conjugate `g GL_n(ℤ_p) g⁻¹` contains the principal congruence subgroup of some level `p^N`
(`HeckeRing.GLn.exists_map_mem_conjAct_of_mem_ker`).

## Main definitions

* `HeckeRing.GLn.padicIntEntries ι p`: the submonoid `M_n(ℤ_p) ∩ GL_n(ℚ_p)` of `GL_n(ℚ_p)`,
  for any finite index type `ι`.
* `HeckeRing.GLn.PadicIntegralHeckeRing n p`, `HeckeRing.GLn.PadicRationalHeckeRing n p`: the
  Hecke rings of `(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))` and `(GL_n(ℤ_p), GL_n(ℚ_p))` over `ℤ`.
* `HeckeRing.GLn.padicIntegralToRationalRingHom`: the injective ring homomorphism between them,
  over any coefficient semiring.
* `HeckeRing.GLn.padicScalarElem`: the central coset `[K (p I) K]` in the integral local Hecke
  ring, over any coefficient semiring.
* `HeckeRing.GLn.padicOpenSubgroup p`: the subgroup `GL_n(ℤ_p)` of `GL_n(ℚ_[p])`, packaged
  as an open subgroup, and `HeckeRing.GLn.padicCompactOpenSubgroup p`: the same subgroup
  packaged as a compact open subgroup; membership in it is membership in
  `integralGL ℤ_[p] ℚ_[p] n` (`HeckeRing.GLn.mem_padicOpenSubgroup`).
* `HeckeRing.GLn.integralGL_normValuationSubring_eq`: the integral points at the norm
  valuation subring of `ℚ_[p]` are the integral points at `ℤ_[p]`.

## Main results

* `HeckeRing.GLn.mem_padicIntEntries_iff`, `HeckeRing.GLn.mem_padicIntEntries_iff_norm_le_one`:
  membership in `Δ_p` is integrality of the entries.
* `HeckeRing.GLn.mem_glPadicInt_iff_mem_padicIntEntries_and_inv_mem`: `g ∈ GL_n(ℤ_p)` exactly
  when `g` and `g⁻¹` lie in `Δ_p`.
* `HeckeRing.GLn.glPadicInt_eq_integralGL`: `GL_n(ℤ_p)` is the subgroup of integral points
  `HeckeRing.GLn.integralGL ℤ_[p] ℚ_[p] ι`.
* `HeckeRing.GLn.commensurator_glPadicInt_eq_top`: the commensurator of `GL_n(ℤ_p)` in `GL_n(ℚ_p)`
  is the whole group.
* `HeckeRing.GLn.exists_map_mem_conjAct_of_mem_ker`: every conjugate `g GL_n(ℤ_p) g⁻¹` contains
  the elements of `GL_n(ℤ_p)` congruent to `1` modulo some power of `p`.
* the `IsHeckeTriple` instances for `(Δ_p, GL_n(ℤ_p))` and `(GL_n(ℚ_p), GL_n(ℤ_p))`.
* `HeckeRing.GLn.padicScalar_mem_padicIntEntries`,
  `HeckeRing.GLn.padicScalar_inv_notMem_padicIntEntries`: `p I ∈ Δ_p`, and `p⁻¹ I ∉ Δ_p` in
  positive rank.
* `HeckeRing.GLn.padicScalarUnit`, `HeckeRing.GLn.val_padicScalarUnit`,
  `HeckeRing.GLn.val_inv_padicScalarUnit`: the central coset `[K (p I) K]` of the integral local
  ring is a unit of the rational one, with inverse `[K (p⁻¹ I) K]`.
* `HeckeRing.GLn.val_padicScalarUnit_pow`: its powers are the cosets `[K (p^k I) K]`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
* [J. A. Rhodes and T. R. Shemanske,
  *Rationality theorems for Hecke operators on GL_n*][rhodes1999], §3.
-/

public section

open Matrix Subgroup Subgroup.Commensurable TauCeti
open scoped Pointwise HeckeCosetModule

namespace HeckeRing.GLn

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n p : ℕ) [Fact p.Prime]

section Subgroups

/-- The submonoid `M_n(ℤ_p) ∩ GL_n(ℚ_p)` of `GL_n(ℚ_p)`: invertible matrices over `ℚ_p` whose
entries are `p`-adic integers. Membership is characterized by `mem_padicIntEntries_iff` and
`mem_padicIntEntries_iff_norm_le_one`. -/
noncomputable def padicIntEntries : Submonoid (GL ι ℚ_[p]) :=
  ((PadicInt.Coe.ringHom (p := p)).mapMatrix (m := ι)).range.toSubmonoid.comap
    (Units.coeHom _)

variable {ι p}

/-- The entrywise image of a matrix over `ℤ_p` is its image under the ring homomorphism
`M_n(ℤ_p) → M_n(ℚ_p)`, through which it is multiplicative. -/
private lemma map_coe_eq_mapMatrix (A : Matrix ι ι ℤ_[p]) :
    A.map ((↑) : ℤ_[p] → ℚ_[p]) = (PadicInt.Coe.ringHom (p := p)).mapMatrix A :=
  (rfl)

/-- Membership in `M_n(ℤ_p) ∩ GL_n(ℚ_p)`: `g` is the entrywise image of a matrix over `ℤ_p`. -/
theorem mem_padicIntEntries_iff {g : GL ι ℚ_[p]} :
    g ∈ padicIntEntries ι p ↔
      ∃ A : Matrix ι ι ℤ_[p], A.map ((↑) : ℤ_[p] → ℚ_[p]) = g := by
  simp_rw [padicIntEntries, Submonoid.mem_comap, Subring.mem_toSubmonoid, RingHom.mem_range,
    map_coe_eq_mapMatrix, Units.coeHom_apply]

/-- Membership in `M_n(ℤ_p) ∩ GL_n(ℚ_p)`: every entry has `p`-adic norm at most `1`. -/
theorem mem_padicIntEntries_iff_norm_le_one {g : GL ι ℚ_[p]} :
    g ∈ padicIntEntries ι p ↔ ∀ i j, ‖(g : Matrix ι ι ℚ_[p]) i j‖ ≤ 1 := by
  rw [mem_padicIntEntries_iff]
  refine ⟨?_, fun h ↦ ⟨Matrix.of fun i j ↦ ⟨_, h i j⟩, by ext; rfl⟩⟩
  rintro ⟨A, hA⟩ i j
  rw [← hA]
  exact (A i j).property

/-- **`GL_n(ℤ_p)` inside `GL_n(ℚ_p)`**: an invertible `p`-adic matrix lies in `GL_n(ℤ_p)`
exactly when both it and its inverse have entries in `ℤ_p`. -/
theorem mem_glPadicInt_iff_mem_padicIntEntries_and_inv_mem {g : GL ι ℚ_[p]} :
    g ∈ GLPadicInt ι p ↔ g ∈ padicIntEntries ι p ∧ g⁻¹ ∈ padicIntEntries ι p := by
  simp_rw [mem_padicIntEntries_iff_norm_le_one]
  exact GLPadicInt.mem_iff_inv

/-- `GL_n(ℤ_p) ≤ M_n(ℤ_p) ∩ GL_n(ℚ_p)`. -/
theorem glPadicInt_le_padicIntEntries :
    (GLPadicInt ι p).toSubmonoid ≤ padicIntEntries ι p :=
  fun _ hg ↦ (mem_glPadicInt_iff_mem_padicIntEntries_and_inv_mem.mp hg).1

end Subgroups

section Commensurator

variable {ι p}

/-- `GL_n(ℤ_p)` is the subgroup `integralGL ℤ_[p] ℚ_[p] ι` of integral points of `GL_n(ℚ_p)`. -/
theorem glPadicInt_eq_integralGL : GLPadicInt ι p = integralGL ℤ_[p] ℚ_[p] ι := by
  ext g
  exact GLPadicInt.mem_iff_exists_map

/-- **Every element of `GL_n(ℚ_p)` commensurates `GL_n(ℤ_p)`**: the case `ℤ_p ⊂ ℚ_p` of
`commensurator_integralGL_eq_top`. -/
theorem commensurator_glPadicInt_eq_top : commensurator (GLPadicInt ι p) = ⊤ := by
  rw [glPadicInt_eq_integralGL]
  exact commensurator_integralGL_eq_top

/-- The integral local Hecke pair `(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))`. -/
instance instIsHeckeTriplePadicIntEntriesGLPadicInt :
    IsHeckeTriple (padicIntEntries ι p) (GLPadicInt ι p) (GLPadicInt ι p) :=
  IsHeckeTriple.of_diagonal glPadicInt_le_padicIntEntries
    (by rw [commensurator_glPadicInt_eq_top]; exact le_top)

/-- The rational local Hecke pair `(GL_n(ℤ_p), GL_n(ℚ_p))`. -/
instance instIsHeckeTripleTopGLPadicInt :
    IsHeckeTriple (⊤ : Submonoid (GL ι ℚ_[p])) (GLPadicInt ι p) (GLPadicInt ι p) :=
  IsHeckeTriple.of_diagonal le_top (by rw [commensurator_glPadicInt_eq_top]; exact le_top)

end Commensurator

section Congruence

variable {ι p}

/-- **Every conjugate of `GL_n(ℤ_p)` contains a principal congruence subgroup**: for
`g ∈ GL_n(ℚ_p)` there is `N` such that every element of `GL_n(ℤ_p)` congruent to `1` modulo
`p^N` lies in `g GL_n(ℤ_p) g⁻¹`. -/
theorem exists_map_mem_conjAct_of_mem_ker (g : GL ι ℚ_[p]) :
    ∃ N : ℕ, ∀ γ ∈ (GeneralLinearGroup.map (PadicInt.toZModPow (p := p) N)).ker,
      GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) γ ∈
        ConjAct.toConjAct g • GLPadicInt ι p := by
  obtain ⟨m, A, hA⟩ := exists_map_padicInt_eq_pow_smul (p := p) (g : Matrix ι ι ℚ_[p])
  obtain ⟨k, B, hB⟩ := exists_map_padicInt_eq_pow_smul (p := p) (↑g⁻¹ : Matrix ι ι ℚ_[p])
  refine ⟨m + k, fun γ hγ ↦ ?_⟩
  obtain ⟨C, hC⟩ := PadicInt.exists_eq_one_add_pow_smul_of_mem_ker hγ
  rw [mem_conjAct_smul_iff, glPadicInt_eq_integralGL]
  refine inv_mul_map_mul_mem_integralGL_of_eq_one_add_smul (IsFractionRing.injective ℤ_[p] ℚ_[p])
    (b := (p : ℤ_[p]) ^ m) (c := (p : ℤ_[p]) ^ k) (A := A) (B := B) ?_ ?_ (by rw [hC, pow_add])
  · rw [← algebraMap_smul ℚ_[p], map_pow, map_natCast]
    exact hA
  · rw [← algebraMap_smul ℚ_[p], map_pow, map_natCast]
    exact hB

end Congruence

section Rings

/-- The integral local Hecke ring `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))` over `ℤ`. -/
abbrev PadicIntegralHeckeRing := 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) ℤ

/-- The rational local Hecke ring `H(GL_n(ℤ_p), GL_n(ℚ_p))` over `ℤ`. -/
abbrev PadicRationalHeckeRing := 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) ℤ

/-- **The integral local Hecke ring inside the rational one**: enlarging
`M_n(ℤ_p) ∩ GL_n(ℚ_p)` to `GL_n(ℚ_p)` embeds `H(GL_n(ℤ_p), M_n(ℤ_p) ∩ GL_n(ℚ_p))` into
`H(GL_n(ℤ_p), GL_n(ℚ_p))`, over any coefficient semiring `R`. -/
noncomputable def padicIntegralToRationalRingHom (R : Type*) [Semiring R] :
    𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) R →+*
      𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) R :=
  HeckeCosetModule.mapSubmonoidRingHom R le_top

/-- `padicIntegralToRationalRingHom` sends a basis element to the basis element of the same
double coset. -/
@[simp]
theorem padicIntegralToRationalRingHom_single (R : Type*) [Semiring R]
    (D : HeckeCoset (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p))
    (b : R) :
    padicIntegralToRationalRingHom n p R (HeckeCosetModule.single R D b) =
      HeckeCosetModule.single R (D.map le_top le_rfl le_rfl) b :=
  HeckeCosetModule.mapSubmonoidRingHom_single R le_top D b

/-- `padicIntegralToRationalRingHom` is injective. -/
theorem padicIntegralToRationalRingHom_injective (R : Type*) [Semiring R] :
    Function.Injective (padicIntegralToRationalRingHom n p R) :=
  HeckeCosetModule.mapSubmonoidRingHom_injective R le_top

end Rings

section Scalar

/-- The central scalar matrix `p I` in `GL_n(ℚ_p)`. -/
noncomputable def padicScalar : GL (Fin n) ℚ_[p] :=
  GeneralLinearGroup.scalar (Fin n)
    (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

/-- Defining equation for `padicScalar`: the scalar element of the unit `p` of `ℚ_p`. -/
theorem padicScalar_def :
    padicScalar n p = GeneralLinearGroup.scalar (Fin n)
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) :=
  (rfl)

/-- The underlying matrix of `padicScalar` is the scalar matrix `p I`. -/
@[simp]
theorem coe_padicScalar :
    (padicScalar n p : Matrix (Fin n) (Fin n) ℚ_[p]) = Matrix.scalar (Fin n) (p : ℚ_[p]) :=
  (rfl)

/-- The underlying matrix of the inverse of `padicScalar` is the scalar matrix `p⁻¹ I`. -/
-- Not a simp lemma: `Matrix.coe_units_inv` and `coe_padicScalar` already rewrite the left-hand
-- side to the matrix inverse of `p I`, so the simpNF linter rejects it.
theorem coe_inv_padicScalar :
    (↑(padicScalar n p)⁻¹ : Matrix (Fin n) (Fin n) ℚ_[p]) =
      Matrix.scalar (Fin n) (p : ℚ_[p])⁻¹ := by
  rw [padicScalar, ← map_inv, GeneralLinearGroup.coe_scalar, Units.val_inv_eq_inv_val,
    Units.val_mk0]

/-- `p I` is central in `GL_n(ℚ_p)`. -/
theorem padicScalar_mem_center : padicScalar n p ∈ center (GL (Fin n) ℚ_[p]) := by
  rw [GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨_, rfl⟩

/-- `p I` has entries in `ℤ_p`. -/
theorem padicScalar_mem_padicIntEntries : padicScalar n p ∈ padicIntEntries (Fin n) p := by
  refine mem_padicIntEntries_iff_norm_le_one.mpr fun i j ↦ ?_
  rw [coe_padicScalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le)
  · simp

/-- In positive rank, `p⁻¹ I` does not have entries in `ℤ_p`: the coset `[K (p⁻¹ I) K]`, the
inverse of `[K (p I) K]` in the rational local Hecke ring, is not a double coset of the integral
local Hecke pair. -/
theorem padicScalar_inv_notMem_padicIntEntries [NeZero n] :
    (padicScalar n p)⁻¹ ∉ padicIntEntries (Fin n) p := by
  rw [mem_padicIntEntries_iff_norm_le_one]
  intro h
  have h00 := h 0 0
  rw [coe_inv_padicScalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq, norm_inv, Padic.norm_p,
    inv_inv] at h00
  exact (Fact.out : p.Prime).one_lt.not_ge (mod_cast h00)

/-- Right multiplication by `(p I)^k` multiplies a matrix by `p^k`. -/
theorem coe_mul_padicScalar_pow (g : GL (Fin n) ℚ_[p]) (k : ℕ) :
    ((g * padicScalar n p ^ k : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) =
      (p : ℚ_[p]) ^ k • (g : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  rw [padicScalar, ← map_pow, GeneralLinearGroup.coe_mul_scalar, Units.val_pow_eq_pow_val,
    Units.val_mk0]

variable (S : Type*) [Semiring S]

/-- The central coset `[K (p I) K]` as an element of the integral local Hecke ring over `S`. -/
noncomputable def padicScalarElem : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S :=
  HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
    ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩) 1

/-- Defining equation for the sealed definition `padicScalarElem`. -/
theorem padicScalarElem_def :
    padicScalarElem n p S = HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p)
      (GLPadicInt (Fin n) p) ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩) 1 :=
  (rfl)

/-- **The central coset `[K (p I) K]` is a unit of the rational local Hecke ring** over `S`, with
inverse `[K (p⁻¹ I) K]`, since `p I` is central. -/
noncomputable def padicScalarUnit :
    (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S)ˣ :=
  HeckeCosetModule.unitOfMemNormalizer S (Submonoid.mem_top _) (Submonoid.mem_top _)
    (center_le_normalizer _ (padicScalar_mem_center n p))

/-- The underlying element of `padicScalarUnit` is the basis element `[K (p I) K]` of the rational
local Hecke ring. -/
theorem val_padicScalarUnit_eq_single :
    (padicScalarUnit n p S : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) =
      HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨padicScalar n p, Submonoid.mem_top _⟩) 1 :=
  HeckeCosetModule.val_unitOfMemNormalizer _ _ _ _

/-- The underlying element of `padicScalarUnit` is the image of the central coset
`padicScalarElem` of the integral local Hecke ring. -/
@[simp]
theorem val_padicScalarUnit :
    (padicScalarUnit n p S : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) =
      padicIntegralToRationalRingHom n p S (padicScalarElem n p S) := by
  rw [val_padicScalarUnit_eq_single, padicScalarElem_def]
  simp only [padicIntegralToRationalRingHom_single, HeckeCoset.map_mk]
  exact congrArg (HeckeCosetModule.single S · 1)
    (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion le_top _).symm)

/-- The inverse of `padicScalarUnit` is the central coset `[K (p⁻¹ I) K]`. -/
@[simp]
theorem val_inv_padicScalarUnit :
    (↑(padicScalarUnit n p S)⁻¹ : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) =
      HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨(padicScalar n p)⁻¹, Submonoid.mem_top _⟩) 1 :=
  HeckeCosetModule.val_inv_unitOfMemNormalizer _ _ _ _

/-- The `k`-th power of the central unit `[K (p I) K]` is the coset `[K (p^k I) K]`. -/
theorem val_padicScalarUnit_pow (k : ℕ) :
    (↑(padicScalarUnit n p S ^ k) : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) =
      HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨padicScalar n p ^ k, Submonoid.mem_top _⟩) 1 :=
  HeckeCosetModule.val_unitOfMemNormalizer_pow _ _ _ _ k

/-- The central coset `[K (p I) K]` of the integral local Hecke ring becomes a unit in the rational
one. -/
@[simp]
theorem isUnit_padicIntegralToRationalRingHom_padicScalarElem :
    IsUnit (padicIntegralToRationalRingHom n p S (padicScalarElem n p S)) :=
  val_padicScalarUnit n p S ▸ (padicScalarUnit n p S).isUnit

end Scalar

universe u

noncomputable section PadicInfrastructure

/-- The subgroup `GL n ℤ_[p]` of `GL n ℚ_[p]`, packaged as an open subgroup. -/
noncomputable def padicOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] : OpenSubgroup (GL n ℚ_[p]) where
  toSubgroup := TauCeti.GLPadicInt n p
  isOpen' := TauCeti.GLPadicInt.isOpen n p

/-- The subgroup underlying `padicOpenSubgroup p` is `integralGL ℤ_[p] ℚ_[p] n`. -/
@[simp]
theorem coe_padicOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] :
    (padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p])) = integralGL ℤ_[p] ℚ_[p] n :=
  glPadicInt_eq_integralGL

/-- Membership in `padicOpenSubgroup p` is membership in `integralGL ℤ_[p] ℚ_[p] n`. -/
@[simp]
theorem mem_padicOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] {g : GL n ℚ_[p]} :
    g ∈ padicOpenSubgroup (n := n) p ↔ g ∈ integralGL ℤ_[p] ℚ_[p] n := by
  rw [← OpenSubgroup.mem_toSubgroup, coe_padicOpenSubgroup]

/-- The subgroup `GL n ℤ_[p]` of `GL n ℚ_[p]`, packaged as a compact open subgroup:
`padicOpenSubgroup p` together with its compactness. Its underlying open subgroup is
`padicOpenSubgroup p`, its compactness is `TauCeti.CompactOpenSubgroup.isCompact`, and the
subtype of its underlying subgroup is a compact space by
`TauCeti.CompactOpenSubgroup.compactSpace_toSubgroup`. The definition is `@[expose]`d so
downstream modules retain the definitional equality between the packaged subgroup and
`padicOpenSubgroup p`, which the `.isCompact` transport at the use sites relies on. -/
@[expose]
noncomputable def padicCompactOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] : TauCeti.CompactOpenSubgroup (GL n ℚ_[p]) where
  toOpenSubgroup := padicOpenSubgroup (n := n) p
  isCompact' := by exact TauCeti.GLPadicInt.isCompact n p

/-- The subtype of `padicOpenSubgroup p` is a compact space. This is the packaged subgroup's
own compact-space instance (`TauCeti.CompactOpenSubgroup.compactSpace_toSubgroup` of
`padicCompactOpenSubgroup p`), transported to the subtype of the underlying open subgroup:
the packaged instance is stated for the subtype of the underlying *subgroup*, and
typeclass resolution does not fire it for the open subgroup's subtype, although the two
subtypes are definitionally equal. -/
instance instCompactSpacePadicOpenSubgroup {n : Type u} [Fintype n]
    [DecidableEq n] (p : ℕ) [Fact p.Prime] :
    CompactSpace ↥(padicOpenSubgroup (n := n) p) :=
  TauCeti.CompactOpenSubgroup.compactSpace_toSubgroup
    (U := padicCompactOpenSubgroup (n := n) p)

/-- The integral points of `GL n ℚ_[p]` at the norm valuation subring of `ℚ_[p]` are the
integral points at `ℤ_[p]`. The two subgroups are definitionally equal: the carrier of the
norm valuation subring is definitionally `ℤ_[p]`, so this is proved by `rfl`; the lemma
exists so that transports between the two forms can cite the identification explicitly
instead of relying on the definitional unfolding. -/
theorem integralGL_normValuationSubring_eq {n : Type u} [Fintype n] [DecidableEq n] :
    integralGL (NormedField.valuation (K := ℚ_[p])).valuationSubring ℚ_[p] n =
      integralGL ℤ_[p] ℚ_[p] n :=
  rfl

end PadicInfrastructure

end HeckeRing.GLn
