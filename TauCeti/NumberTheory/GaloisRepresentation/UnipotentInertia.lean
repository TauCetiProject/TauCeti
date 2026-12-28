/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo.Intertwining
public import TauCeti.NumberTheory.LocalField.Tame.Presentation
public import TauCeti.RingTheory.Deformation.Problem.Unipotent
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.RingTheory.Henselian.Basic

/-!
# Rank-two lifts with unipotent inertia

Let `K` be a nonarchimedean local field with residue field of order `q`, and let `σ`, `τ` be the
marked generators of the tame quotient `⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩` of its absolute Galois group: an
arithmetic Frobenius lift and a generator of tame inertia. Let `k` be a field in which `2` is
invertible and `ρbar` a two-dimensional representation of the tame quotient over `k`, continuous for
the discrete topology on `k`, with `ρbar(τ) = !![1, 1; 0, 1]`. So residual inertia is unipotent and
nontrivial, and `k` has positive characteristic.

This file determines the lifts `ρ` of `ρbar` to Artinian local coefficient algebras `A` with
`(ρ(τ) - 1) ^ 2 = 0` and a fixed determinant `χ` trivial at `τ`. The matrix `N = ρ(τ) - 1` is
`!![a, b; -a² / b, -a]` with `b` a unit, and in the basis `(N e₂, e₂)` the matrix `ρ(σ)` is
`!![q * δ, c; 0, δ]`, where `δ` is the unique square root of `χ(σ) / q` lifting the residual one.
Conversely `a`, `b` and `c` are arbitrary lifts of the residual values `0`, `1` and `z`. So the
lifts are parametrised, naturally in `A`, by three free elements `a`, `b - 1` and `c - z` of the
maximal ideal, and the lifting problem is unobstructed.

The residual representation is taken on the presented group `TauCeti.IwasawaGroup K`;
`TauCeti.tameQuotientEquiv` identifies it with the tame quotient of the absolute Galois group.

## Main definitions

* `TauCeti.Deformation.IsUnipotentInertiaNormalForm ρbar χ δ z`: the residual representation, the
  determinant and the elements `δ`, `z` of the coefficient ring are in the above normal form.
* `TauCeti.Deformation.unipotentInertiaProblem χ hτ hχ`: the deformation problem of lifts `ρ` with
  `(ρ(τ) - 1) ^ 2 = 0` and determinant `χ`. It does not involve `δ` and `z`.
* `TauCeti.Deformation.unipotentInertiaEquiv h A`: for a residual representation in normal form,
  the lifts to `A` satisfying this problem correspond to triples of elements of the maximal ideal
  of `A`.

## Main results

* `TauCeti.IwasawaGroup.mem_intertwiningPairsFinTwo_of_sub_one_sq_eq_zero`: over any commutative
  ring, the pair `(ρ(τ) - 1, ρ(σ))` has the coordinates of `Matrix.intertwiningPairsFinTwoEquiv` as
  soon as `(ρ(τ) - 1) ^ 2 = 0` and the upper right entry of `ρ(τ)` is a unit.
* `TauCeti.IsArithFrobeniusLift.natCard_mul_trace_sq_eq`: the trace relation
  `q * (tr r(φ))² = (1 + q)² * det r(φ)` for a two-dimensional representation `r` of the absolute
  Galois group that is trivial on wild inertia, with `(r(τ) - 1) ^ 2 = 0` and a unit off-diagonal
  entry of `r(τ)` for some inertia element `τ`, and for every arithmetic Frobenius lift `φ`.
* `TauCeti.Deformation.exists_isUnipotentInertiaNormalForm`: over a Henselian local coefficient
  ring, suitable `δ` and `z` exist.
* `TauCeti.Deformation.coe_unipotentInertiaEquiv_symm_apply_iwasawaTau`,
  `TauCeti.Deformation.coe_unipotentInertiaEquiv_symm_apply_iwasawaSigma`: the matrices `ρ(τ)` and
  `ρ(σ)` of the lift with given coordinates.
* `TauCeti.Deformation.coe_unipotentInertiaEquiv_map_apply`: the coordinates are natural.
* `TauCeti.Deformation.exists_map_eq_of_mem_unipotentInertiaProblem`: lifts satisfying the problem
  lift along surjections of coefficient algebras.
* `TauCeti.Deformation.natCard_mul_trace_sq_eq_of_mem_unipotentInertiaProblem`: the Frobenius trace
  satisfies `q * (tr ρ(σ))² = (1 + q)² * χ(σ)`.

## References

* CaptainSude, *Every elliptic curve over a CM number field is modular* (v1.0.0, 2026), Lemma 3.1
  and its proof, for coefficients of residue characteristic five, `q ≡ 1 mod 5` and `ρbar(σ) = 1`.
-/

public section

open CategoryTheory IsLocalRing Matrix ValuativeRel

universe u v w

namespace TauCeti

/-- Let `r` be a two-dimensional representation of the Iwasawa group over a commutative ring. If
`r(τ) - 1` has square zero and a unit as upper right entry, then `(r(τ) - 1, r(σ))` is an
intertwining pair `(N, Φ)`: it satisfies `Φ * N = q • (N * Φ)`. -/
theorem IwasawaGroup.mem_intertwiningPairsFinTwo_of_sub_one_sq_eq_zero {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R]
    {r : IwasawaGroup K →* GL (Fin 2) R}
    (hr : ((r (iwasawaTau K) : Matrix (Fin 2) (Fin 2) R) - 1) ^ 2 = 0)
    (hu : IsUnit ((r (iwasawaTau K) : Matrix (Fin 2) (Fin 2) R) 0 1)) :
    ((r (iwasawaTau K) : Matrix (Fin 2) (Fin 2) R) - 1,
      (r (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) R)) ∈
      intertwiningPairsFinTwo (Nat.card 𝓀[K] : R) := by
  refine mem_intertwiningPairsFinTwo_iff.mpr ⟨hr, by simpa using hu, ?_⟩
  have hrel := congrArg (fun g ↦ (r g : Matrix (Fin 2) (Fin 2) R))
    (mul_inv_eq_iff_eq_mul.mp (iwasawaSigma_mul_iwasawaTau_mul_inv K))
  simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val] at hrel
  rwa [Nat.cast_smul_eq_nsmul, ← semiconjBy_one_add_one_add_pow_iff_of_sq_eq_zero hr,
    add_sub_cancel, SemiconjBy]

/-- Let `r : G_K → GL₂(R)` be trivial on wild inertia, and let `τ` be an inertia element with
`(r(τ) - 1) ^ 2 = 0` such that some off-diagonal entry of `r(τ)` is a unit. Then every arithmetic
Frobenius lift `φ` satisfies `q * (tr r(φ))² = (1 + q)² * det r(φ)`. -/
theorem IsArithFrobeniusLift.natCard_mul_trace_sq_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {φ : Field.absoluteGaloisGroup K}
    (hφ : IsArithFrobeniusLift K φ) {R : Type*} [CommRing R]
    {r : Field.absoluteGaloisGroup K →* GL (Fin 2) R} (hr : wildInertiaSubgroup K ≤ r.ker)
    {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ inertiaSubgroup K)
    (hN : ((r τ : Matrix (Fin 2) (Fin 2) R) - 1) ^ 2 = 0) {i j : Fin 2} (hij : i ≠ j)
    (hu : IsUnit ((r τ : Matrix (Fin 2) (Fin 2) R) i j)) :
    (Nat.card 𝓀[K] : R) * (r φ : Matrix (Fin 2) (Fin 2) R).trace ^ 2 =
      (1 + Nat.card 𝓀[K]) ^ 2 * (r φ : Matrix (Fin 2) (Fin 2) R).det := by
  have hw : φ * τ * φ⁻¹ * (τ ^ Nat.card 𝓀[K])⁻¹ ∈ wildInertiaSubgroup K := by
    rw [← toTameQuotient_eq_one_iff]
    simp only [map_mul, map_inv, map_pow, hφ.toTameQuotient_mul_toTameQuotient_mul_inv hτ,
      mul_inv_cancel]
  have hrel : SemiconjBy (r φ) (r τ) (r τ ^ Nat.card 𝓀[K]) := by
    simpa [SemiconjBy, mul_inv_eq_iff_eq_mul] using MonoidHom.mem_ker.mp (hr hw)
  refine mul_trace_sq_eq_of_mul_eq_smul_mul_fin_two (N := (r τ : Matrix (Fin 2) (Fin 2) R) - 1)
    hN (i := i) (j := j) (by simpa [one_apply_ne hij] using hu) ?_
  rw [Nat.cast_smul_eq_nsmul, ← semiconjBy_one_add_one_add_pow_iff_of_sq_eq_zero hN,
    add_sub_cancel, ← Units.val_pow_eq_pow_val]
  exact hrel.units_val

namespace Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ρbar : IwasawaGroup K →* GL (Fin 2) k} {χ : IwasawaGroup K →* Λˣ} {δ z : Λ}
  {A B : ArtinLocalAlg Λ k}

/-- The normal form of a residual representation with nontrivial unipotent inertia, together with a
lift `χ` of its determinant that is trivial on inertia. The element `δ` of the coefficient ring is a
square root of `χ(σ) / q`, and `δ` and `z` lift the entries of `ρbar(σ)`. The upper left entry
`q * δ` of `ρbar(σ)` is forced by the relation `σ τ σ⁻¹ = τ ^ q`
(`TauCeti.Deformation.exists_isUnipotentInertiaNormalForm`). -/
structure IsUnipotentInertiaNormalForm (ρbar : IwasawaGroup K →* GL (Fin 2) k)
    (χ : IwasawaGroup K →* Λˣ) (δ z : Λ) : Prop where
  /-- The residue characteristic of the coefficients is not two. -/
  two_ne_zero : (2 : k) ≠ 0
  /-- The residual representation is continuous for the discrete topology on `k`. -/
  isLocallyConstant : IsLocallyConstant ρbar
  /-- The residual representation sends `τ` to the standard transvection. -/
  coe_apply_iwasawaTau : (ρbar (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) = !![1, 1; 0, 1]
  /-- The residual representation sends `σ` to an upper triangular matrix with entries lifted by
  `δ` and `z`. -/
  coe_apply_iwasawaSigma : (ρbar (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) k) =
    !![Nat.card 𝓀[K] * algebraMap Λ k δ, algebraMap Λ k z; 0, algebraMap Λ k δ]
  /-- The character `χ` is continuous for the discrete topology on every Artinian coefficient
  algebra. -/
  isLocallyConstant_char (A : ArtinLocalAlg Λ k) :
    IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ)
  /-- The character `χ` is trivial at `τ`. -/
  char_iwasawaTau : χ (iwasawaTau K) = 1
  /-- The element `δ` is a square root of `χ(σ) / q`. -/
  coe_char_iwasawaSigma : (χ (iwasawaSigma K) : Λ) = Nat.card 𝓀[K] * δ ^ 2

namespace IsUnipotentInertiaNormalForm

variable (h : IsUnipotentInertiaNormalForm ρbar χ δ z)
include h

/-- The matrix `ρbar(τ) - 1` has square zero. -/
theorem coe_apply_iwasawaTau_sub_one_sq_eq_zero :
    ((ρbar (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0 := by
  rw [h.coe_apply_iwasawaTau, upperUnitriangular_sub_one_sq_eq_zero_fin_two]

/-- The determinant `q * δ ^ 2` of `ρbar(σ)` is nonzero in `k`; in particular `q` is invertible in
`k`. -/
theorem natCard_mul_sq_ne_zero : (Nat.card 𝓀[K] : k) * algebraMap Λ k δ ^ 2 ≠ 0 := by
  have hdet := (isUnit_iff_isUnit_det _).mp (ρbar (iwasawaSigma K)).isUnit
  rw [h.coe_apply_iwasawaSigma, det_fin_two_of] at hdet
  convert hdet.ne_zero using 1
  ring

/-- The character `χ` lifts the determinant of `ρbar`. -/
theorem det_residual_eq (g : IwasawaGroup K) :
    GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g) := by
  -- The hypothesis on `χ` is used for `residue Λ k`, whose underlying ring is `k` by definition.
  refine DFunLike.congr_fun (IwasawaGroup.monoidHom_ext_of_isLocallyConstant
    (φ := GeneralLinearGroup.det.comp ρbar)
    (ψ := (Units.map (algebraMap Λ k : Λ →* k)).comp χ)
    (h.isLocallyConstant.comp GeneralLinearGroup.det) (h.isLocallyConstant_char (residue Λ k))
    ?_ ?_) g
  · ext
    simp [h.coe_apply_iwasawaSigma, h.coe_char_iwasawaSigma]
    ring
  · ext
    simp [h.coe_apply_iwasawaTau, h.char_iwasawaTau]

/-- The values of `ρbar` have finite order: a locally constant map on the compact group
`IwasawaGroup K` has finite range. -/
theorem isOfFinOrder_apply (g : IwasawaGroup K) : IsOfFinOrder (ρbar g) :=
  ρbar.isOfFinOrder_of_finite_range h.isLocallyConstant.range_finite g

/-- The field `k` has positive characteristic: the transvection `ρbar(τ)` has finite order. -/
theorem exists_natCast_eq_zero : ∃ m : ℕ, m ≠ 0 ∧ (m : k) = 0 := by
  obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.isOfFinOrder_apply (iwasawaTau K))
  refine ⟨m, hm.ne', ?_⟩
  have hpow := one_add_pow_of_sq_eq_zero h.coe_apply_iwasawaTau_sub_one_sq_eq_zero m
  rw [add_sub_cancel, ← Units.val_pow_eq_pow_val, h1, h.coe_apply_iwasawaTau] at hpow
  simpa [-nsmul_eq_mul] using congrFun (congrFun hpow.symm 0) 1

end IsUnipotentInertiaNormalForm

variable (χ) in
/-- The deformation problem of lifts `ρ` with unipotent inertia, `(ρ(τ) - 1) ^ 2 = 0`, and with
determinant `χ`, for a residual representation `ρbar` which satisfies both conditions. -/
noncomputable def unipotentInertiaProblem
    (hτ : ((ρbar (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0)
    (hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    DeformationProblem Λ ρbar :=
  .unipotentAt Λ (iwasawaTau K) 2 hτ ⊓ .fixedDet χ hχ

/-- A lift satisfies the unipotent-inertia problem exactly when `(ρ(τ) - 1) ^ 2 = 0` and it has
determinant `χ`. -/
@[simp]
theorem mem_unipotentInertiaProblem_obj_iff
    {hτ : ((ρbar (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0}
    {hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)}
    {ρ : Lift ρbar A} :
    ρ ∈ (unipotentInertiaProblem χ hτ hχ).obj A ↔
      ((ρ (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) - 1) ^ 2 = 0 ∧
        ρ ∈ fixedDetLifts ρbar χ A := by
  simp [unipotentInertiaProblem]

section Coordinates

variable (h : IsUnipotentInertiaNormalForm ρbar χ δ z)

variable {ρ ρ' : Lift ρbar A}
  (hρ : ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
    h.det_residual_eq).obj A)
  (hρ' : ρ' ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
    h.det_residual_eq).obj A)

include h in
private theorem isUnit_apply_iwasawaTau_apply (ρ : Lift ρbar A) :
    IsUnit ((ρ (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1) := by
  rw [isUnit_iff_augmentation_ne_zero, Lift.augmentation_apply_apply, h.coe_apply_iwasawaTau]
  simp

include h hρ in
/-- The pair `(ρ(τ) - 1, ρ(σ))` attached to a lift satisfying the unipotent-inertia problem. -/
private theorem pair_mem : ((ρ (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) - 1,
    (ρ (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) A.obj.left)) ∈
      intertwiningPairsFinTwo (Nat.card 𝓀[K] : A.obj.left) := by
  rw [← Lift.coe_toMonoidHom]
  apply IwasawaGroup.mem_intertwiningPairsFinTwo_of_sub_one_sq_eq_zero <;>
    rw [Lift.coe_toMonoidHom]
  exacts [(mem_unipotentInertiaProblem_obj_iff.mp hρ).1, isUnit_apply_iwasawaTau_apply h ρ]

/-- The coordinates `(a, b, δ, z)` of the intertwining pair `(ρ(τ) - 1, ρ(σ))` attached to a lift
satisfying the unipotent-inertia problem. -/
private noncomputable def pairCoords : A.obj.left × A.obj.leftˣ × A.obj.left × A.obj.left :=
  intertwiningPairsFinTwoEquiv (Nat.card 𝓀[K] : A.obj.left)
    ⟨_, pair_mem h hρ⟩

private theorem pairCoords_fst :
    (pairCoords h hρ).1 = (ρ (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 0 - 1 := by
  simp [pairCoords]

private theorem coe_pairCoords_snd_fst :
    ((pairCoords h hρ).2.1 : A.obj.left) =
      (ρ (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1 := by
  simp [pairCoords]

private theorem pairCoords_snd_snd_snd :
    (pairCoords h hρ).2.2.2 =
      Ring.inverse ((ρ (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1) *
        (ρ (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1 := by
  simp [pairCoords]

private theorem augmentation_pairCoords_snd_snd_snd :
    A.augmentation (pairCoords h hρ).2.2.2 = algebraMap Λ k z := by
  rw [pairCoords_snd_snd_snd, map_mul, (isUnit_apply_iwasawaTau_apply h ρ).map_ringInverse]
  simp [h.coe_apply_iwasawaTau, h.coe_apply_iwasawaSigma]

/-- The coordinate `δ` of a lift with determinant `χ` is the image of `δ`. -/
private theorem pairCoords_snd_snd_fst :
    (pairCoords h hρ).2.2.1 = algebraMap Λ A.obj.left δ := by
  have hd : A.augmentation (pairCoords h hρ).2.2.1 = algebraMap Λ k δ := by
    rw [pairCoords, intertwiningPairsFinTwoEquiv_apply_snd_snd_fst]
    simp [h.coe_apply_iwasawaTau, h.coe_apply_iwasawaSigma]
  have hdet : (ρ (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) A.obj.left).det =
      Nat.card 𝓀[K] * (pairCoords h hρ).2.2.1 ^ 2 := by
    rw [pairCoords, ← det_snd_eq_mul_intertwiningPairsFinTwoEquiv_sq]
  have hq : IsUnit (Nat.card 𝓀[K] : A.obj.left) := by
    rw [isUnit_iff_augmentation_ne_zero, map_natCast]
    exact left_ne_zero_of_mul h.natCard_mul_sq_ne_zero
  have hχ : (ρ (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) A.obj.left).det =
      Nat.card 𝓀[K] * algebraMap Λ A.obj.left δ ^ 2 := by
    have := congrArg Units.val (mem_fixedDetLifts_iff.mp
      (mem_unipotentInertiaProblem_obj_iff.mp hρ).2 (iwasawaSigma K))
    simpa [h.coe_char_iwasawaSigma] using this
  -- The two square roots agree modulo the maximal ideal, and twice either of them is a unit.
  have hsum : IsUnit ((pairCoords h hρ).2.2.1 + algebraMap Λ A.obj.left δ) := by
    rw [isUnit_iff_augmentation_ne_zero, map_add, hd, AlgHom.commutes, ← two_mul]
    exact mul_ne_zero h.two_ne_zero
      ((pow_ne_zero_iff two_ne_zero).mp (right_ne_zero_of_mul h.natCard_mul_sq_ne_zero))
  rw [← sub_eq_zero, ← hsum.mul_right_eq_zero, ← sq_sub_sq, sub_eq_zero]
  exact hq.mul_left_cancel (hdet.symm.trans hχ)

variable {h hρ hρ'} in
/-- A lift satisfying the unipotent-inertia problem is determined by its coordinates. -/
private theorem eq_of_pairCoords_eq (hc : pairCoords h hρ = pairCoords h hρ') : ρ = ρ' := by
  rw [pairCoords, pairCoords, Equiv.apply_eq_iff_eq, Subtype.mk.injEq, Prod.mk.injEq,
    sub_left_inj, Units.val_inj, Units.val_inj] at hc
  have hρρ' : ρ.toMonoidHom = ρ'.toMonoidHom := IwasawaGroup.monoidHom_ext_of_isLocallyConstant
    ρ.isLocallyConstant' ρ'.isLocallyConstant' (by simpa using hc.2) (by simpa using hc.1)
  exact DFunLike.coe_injective (by rw [← Lift.coe_toMonoidHom, hρρ', Lift.coe_toMonoidHom])

include h in
/-- An intertwining pair `(N, Φ)` with the right reduction and determinant comes from a lift `ρ`
with `ρ(τ) = 1 + N` and `ρ(σ) = Φ`. -/
private theorem exists_lift_of_intertwiningPair
    (p : intertwiningPairsFinTwo (Nat.card 𝓀[K] : A.obj.left))
    (hτ : (1 + p.val.1).map A.augmentation = ρbar (iwasawaTau K))
    (hσ : p.val.2.map A.augmentation = ρbar (iwasawaSigma K))
    (hdet : p.val.2.det = algebraMap Λ A.obj.left (χ (iwasawaSigma K))) :
    ∃ ρ : Lift ρbar A,
      ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
        h.det_residual_eq).obj A ∧
      (ρ (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) = 1 + p.val.1 ∧
      (ρ (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) A.obj.left) = p.val.2 := by
  obtain ⟨hN, -, hΦ⟩ := mem_intertwiningPairsFinTwo_iff.mp p.property
  obtain ⟨T, hT⟩ : IsUnit (1 + p.val.1) :=
    (isUnit_iff_isUnit_det _).mpr (det_one_add_fst_of_intertwiningPairsFinTwo p ▸ isUnit_one)
  obtain ⟨F, hF⟩ : IsUnit p.val.2 :=
    (isUnit_iff_isUnit_det _).mpr (hdet ▸ (χ _).isUnit.map _)
  have hrel : F * T * F⁻¹ = T ^ Nat.card 𝓀[K] := mul_inv_eq_iff_eq_mul.mpr (Units.ext (by
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, hT, hF]
    exact (semiconjBy_one_add_one_add_pow_iff_of_sq_eq_zero hN _ _).mpr
      (by rw [hΦ, Nat.cast_smul_eq_nsmul])))
  have hTτ : GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) T = ρbar (iwasawaTau K) :=
    Units.ext (by rw [GeneralLinearGroup.val_map_apply, hT, RingHom.coe_coe, hτ])
  have hFσ : GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) F =
      ρbar (iwasawaSigma K) :=
    Units.ext (by rw [GeneralLinearGroup.val_map_apply, hF, RingHom.coe_coe, hσ])
  -- The elements `T` and `F` have finite order because their reductions do.
  obtain ⟨m, hm₀, hm⟩ := h.exists_natCast_eq_zero
  obtain ⟨φ, hφ, hφσ, hφτ⟩ := IwasawaGroup.exists_isLocallyConstant_monoidHom K
    ((isOfFinOrder_map_augmentation_iff hm₀ hm).mp (hTτ ▸ h.isOfFinOrder_apply _))
    ((isOfFinOrder_map_augmentation_iff hm₀ hm).mp (hFσ ▸ h.isOfFinOrder_apply _)) hrel
  have hred : (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)).comp φ = ρbar :=
    IwasawaGroup.monoidHom_ext_of_isLocallyConstant
      (hφ.comp (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k))) h.isLocallyConstant
      (by rw [MonoidHom.comp_apply, hφσ, hFσ]) (by rw [MonoidHom.comp_apply, hφτ, hTτ])
  have hχ : GeneralLinearGroup.det.comp φ =
      (Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ :=
    IwasawaGroup.monoidHom_ext_of_isLocallyConstant
      (hφ.comp GeneralLinearGroup.det) (h.isLocallyConstant_char A)
      (Units.ext (by simp [hφσ, hF, hdet]))
      (Units.ext (by simp [hφτ, hT, h.char_iwasawaTau, det_one_add_fst_of_intertwiningPairsFinTwo]))
  refine ⟨⟨φ, hφ, hred⟩, mem_unipotentInertiaProblem_obj_iff.mpr
    ⟨?_, mem_fixedDetLifts_iff_comp_eq.mpr hχ⟩, ?_, ?_⟩
  · rw [Lift.coe_mk, hφτ, hT, add_sub_cancel_left, hN]
  · rw [Lift.coe_mk, hφτ, hT]
  · rw [Lift.coe_mk, hφσ, hF]

variable (A) in
/-- Every choice of coordinates reducing to the residual ones comes from a lift. -/
private theorem exists_pairCoords_eq (a : A.obj.left) (b : A.obj.leftˣ)
    (c : A.obj.left) (ha : A.augmentation a = 0) (hb : A.augmentation b = 1)
    (hc : A.augmentation c = algebraMap Λ k z) :
    ∃ (ρ : Lift ρbar A)
      (hρ : ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
        h.det_residual_eq).obj A),
      pairCoords h hρ = (a, b, algebraMap Λ A.obj.left δ, c) := by
  obtain ⟨p, hp⟩ := (intertwiningPairsFinTwoEquiv (Nat.card 𝓀[K] : A.obj.left)).surjective
    (a, b, algebraMap Λ A.obj.left δ, c)
  have hp' := congrArg Subtype.val ((Equiv.eq_symm_apply _).mpr hp)
  rw [coe_intertwiningPairsFinTwoEquiv_symm_apply, Prod.ext_iff] at hp'
  obtain ⟨hN, hΦ⟩ := hp'
  have hb' : A.augmentation (↑b⁻¹ : A.obj.left) = 1 := by
    have := congrArg A.augmentation b.mul_inv
    rwa [map_mul, hb, one_mul, map_one] at this
  obtain ⟨ρ, hρ, hτ, hσ⟩ := exists_lift_of_intertwiningPair h p
    (by
      rw [h.coe_apply_iwasawaTau, hN, one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, -augmentation_eq_zero_iff])
    (by
      rw [h.coe_apply_iwasawaSigma, hΦ]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hb', hc, -augmentation_eq_zero_iff])
    (by
      rw [det_snd_eq_mul_intertwiningPairsFinTwoEquiv_sq, hp, h.coe_char_iwasawaSigma]
      simp)
  refine ⟨ρ, hρ, ?_⟩
  simp only [pairCoords, hτ, hσ, add_sub_cancel_left, Prod.mk.eta, Subtype.coe_eta, hp]

/-- The three coordinates of a lift, as elements of the maximal ideal. -/
private noncomputable def coords
    (ρ : {ρ : Lift ρbar A //
      ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
        h.det_residual_eq).obj A}) :
    Fin 3 → maximalIdeal A.obj.left :=
  ![⟨(pairCoords h ρ.property).1, augmentation_eq_zero_iff.mp (by
      simp [pairCoords_fst, h.coe_apply_iwasawaTau, -augmentation_eq_zero_iff])⟩,
    ⟨(pairCoords h ρ.property).2.1 - 1, augmentation_eq_zero_iff.mp (by
      simp [coe_pairCoords_snd_fst, h.coe_apply_iwasawaTau, -augmentation_eq_zero_iff])⟩,
    ⟨(pairCoords h ρ.property).2.2.2 - algebraMap Λ A.obj.left z, augmentation_eq_zero_iff.mp (by
      rw [map_sub, augmentation_pairCoords_snd_snd_snd, AlgHom.commutes, sub_self])⟩]

private theorem coords_injective : Function.Injective (coords h (A := A)) := by
  intro ρ ρ' hc
  have h0 := congrArg Subtype.val (congrFun hc 0)
  have h1 := congrArg Subtype.val (congrFun hc 1)
  have h2 := congrArg Subtype.val (congrFun hc 2)
  simp only [coords, cons_val_zero, cons_val_one, cons_val, sub_left_inj] at h0 h1 h2
  exact Subtype.ext (eq_of_pairCoords_eq (Prod.ext h0 (Prod.ext (Units.ext h1) (Prod.ext
    ((pairCoords_snd_snd_fst h _).trans (pairCoords_snd_snd_fst h _).symm) h2))))

private theorem coords_surjective : Function.Surjective (coords h (A := A)) := by
  intro x
  have hx (i : Fin 3) : A.augmentation (x i) = 0 := augmentation_eq_zero_iff.mpr (x i).property
  obtain ⟨b, hb⟩ : IsUnit (1 + (x 1 : A.obj.left)) := by
    rw [isUnit_iff_augmentation_ne_zero, map_add, hx, map_one, add_zero]
    exact one_ne_zero
  obtain ⟨ρ, hρ, hc⟩ := exists_pairCoords_eq A h (x 0) b
    ((x 2 : A.obj.left) + algebraMap Λ A.obj.left z) (hx 0)
    (by rw [hb, map_add, hx, map_one, add_zero])
    (by rw [map_add, hx, AlgHom.commutes, zero_add])
  refine ⟨⟨ρ, hρ⟩, funext fun i ↦ Subtype.ext ?_⟩
  fin_cases i <;> simp [coords, hc, hb]

/-- **The three coordinates of a lift with unipotent inertia.** The lifts satisfying the
unipotent-inertia problem over `A` correspond to triples of elements of the maximal ideal of `A`:
with `ρ(τ) - 1 = !![a, b; -a² / b, -a]` and `ρ(σ) = !![q * δ, c; 0, δ]` in the basis
`((ρ(τ) - 1) e₂, e₂)`, the triple is `(a, b - 1, c - z)`. The correspondence is natural in `A`
(`TauCeti.Deformation.coe_unipotentInertiaEquiv_map_apply`). -/
noncomputable def unipotentInertiaEquiv (A : ArtinLocalAlg Λ k) :
    {ρ : Lift ρbar A //
      ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
        h.det_residual_eq).obj A} ≃
      (Fin 3 → maximalIdeal A.obj.left) :=
  Equiv.ofBijective (coords h) ⟨coords_injective h, coords_surjective h⟩

private theorem unipotentInertiaEquiv_apply (ρ : {ρ : Lift ρbar A //
    ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
      h.det_residual_eq).obj A}) :
    unipotentInertiaEquiv h A ρ = coords h ρ := by
  rw [unipotentInertiaEquiv]
  exact Equiv.ofBijective_apply _ _ ρ

variable (ρ : {ρ : Lift ρbar A //
  ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
    h.det_residual_eq).obj A})

/-- The first coordinate is the upper left entry of `ρ(τ) - 1`. -/
@[simp]
theorem coe_unipotentInertiaEquiv_apply_zero :
    (unipotentInertiaEquiv h A ρ 0 : A.obj.left) =
      (ρ.val (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 0 - 1 := by
  simp [unipotentInertiaEquiv_apply, coords, pairCoords_fst]

/-- The second coordinate is the upper right entry of `ρ(τ)`, minus one. -/
@[simp]
theorem coe_unipotentInertiaEquiv_apply_one :
    (unipotentInertiaEquiv h A ρ 1 : A.obj.left) =
      (ρ.val (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1 - 1 := by
  simp [unipotentInertiaEquiv_apply, coords, coe_pairCoords_snd_fst]

/-- The third coordinate is the quotient of the upper right entries of `ρ(σ)` and `ρ(τ)`, minus
`z`. Here the upper right entry of `ρ(τ)` is a unit. -/
@[simp]
theorem coe_unipotentInertiaEquiv_apply_two :
    (unipotentInertiaEquiv h A ρ 2 : A.obj.left) =
      Ring.inverse ((ρ.val (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1) *
          (ρ.val (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1 -
        algebraMap Λ A.obj.left z := by
  simp [unipotentInertiaEquiv_apply, coords, pairCoords_snd_snd_snd]

omit ρ in
/-- The pair `(ρ(τ) - 1, ρ(σ))` of the lift with coordinates `x`. -/
private theorem coe_unipotentInertiaEquiv_symm_pair (x : Fin 3 → maximalIdeal A.obj.left) :
    ∃ b : A.obj.leftˣ, (b : A.obj.left) = 1 + x 1 ∧
      ((((unipotentInertiaEquiv h A).symm x).val (iwasawaTau K) :
            Matrix (Fin 2) (Fin 2) A.obj.left) - 1,
          (((unipotentInertiaEquiv h A).symm x).val (iwasawaSigma K) :
            Matrix (Fin 2) (Fin 2) A.obj.left)) =
        ((intertwiningPairsFinTwoEquiv (Nat.card 𝓀[K] : A.obj.left)).symm
          (x 0, b, algebraMap Λ A.obj.left δ, x 2 + algebraMap Λ A.obj.left z)).val := by
  obtain ⟨ρ, rfl⟩ := (unipotentInertiaEquiv h A).surjective x
  have hc : ((unipotentInertiaEquiv h A ρ 0 : A.obj.left), (pairCoords h ρ.property).2.1,
      algebraMap Λ A.obj.left δ,
      (unipotentInertiaEquiv h A ρ 2 : A.obj.left) + algebraMap Λ A.obj.left z) =
        pairCoords h ρ.property := by
    ext <;> simp [pairCoords_fst, pairCoords_snd_snd_fst, pairCoords_snd_snd_snd]
  refine ⟨(pairCoords h ρ.property).2.1, by simp [coe_pairCoords_snd_fst], ?_⟩
  rw [hc, pairCoords, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

omit ρ in
/-- The value at `τ` of the lift with coordinates `x`. Here `1 + x 1` is a unit. -/
@[simp]
theorem coe_unipotentInertiaEquiv_symm_apply_iwasawaTau (x : Fin 3 → maximalIdeal A.obj.left) :
    (((unipotentInertiaEquiv h A).symm x).val (iwasawaTau K) :
        Matrix (Fin 2) (Fin 2) A.obj.left) =
      !![1 + (x 0 : A.obj.left), 1 + x 1;
        -((x 0 : A.obj.left) ^ 2 * Ring.inverse (1 + x 1 : A.obj.left)), 1 - x 0] := by
  obtain ⟨b, hb, hp⟩ := coe_unipotentInertiaEquiv_symm_pair h x
  rw [coe_intertwiningPairsFinTwoEquiv_symm_apply, Prod.mk.injEq, sub_eq_iff_eq_add] at hp
  rw [hp.1, ← hb, Ring.inverse_unit, one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm, sub_eq_add_neg]

omit ρ in
/-- The value at `σ` of the lift with coordinates `x`. In the basis `((ρ(τ) - 1) e₂, e₂)` it is the
matrix `!![q * δ, x 2 + z; 0, δ]`. -/
@[simp]
theorem coe_unipotentInertiaEquiv_symm_apply_iwasawaSigma (x : Fin 3 → maximalIdeal A.obj.left) :
    letI a : A.obj.left := x 0
    letI c : A.obj.left := x 2 + algebraMap Λ A.obj.left z
    letI d : A.obj.left := algebraMap Λ A.obj.left δ
    (((unipotentInertiaEquiv h A).symm x).val (iwasawaSigma K) :
        Matrix (Fin 2) (Fin 2) A.obj.left) =
      !![Nat.card 𝓀[K] * d + a * c, (1 + x 1) * c;
        Ring.inverse (1 + x 1 : A.obj.left) * (a * (1 - Nat.card 𝓀[K]) * d - a ^ 2 * c),
          d - a * c] := by
  obtain ⟨b, hb, hp⟩ := coe_unipotentInertiaEquiv_symm_pair h x
  rw [coe_intertwiningPairsFinTwoEquiv_symm_apply, Prod.mk.injEq] at hp
  rw [hp.2, ← hb, Ring.inverse_unit]

/-- The coordinates are natural in the coefficient algebra. -/
theorem coe_unipotentInertiaEquiv_map_apply (f : A ⟶ B) (i : Fin 3) :
    (unipotentInertiaEquiv h B ⟨ρ.val.map f, DeformationProblem.map_mem _ f ρ.property⟩ i :
        B.obj.left) = f.hom.left.hom (unipotentInertiaEquiv h A ρ i) := by
  fin_cases i <;> simp [(isUnit_apply_iwasawaTau_apply h ρ.val).map_ringInverse]

omit ρ in
/-- **Lifts with unipotent inertia are unobstructed.** Along a surjection `f : A ⟶ B` of
coefficient algebras, every lift to `B` satisfying the unipotent-inertia problem is the image of
one to `A`. -/
theorem exists_map_eq_of_mem_unipotentInertiaProblem (f : A ⟶ B)
    (hf : Function.Surjective f.hom.left.hom) {ρ : Lift ρbar B}
    (hρ : ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
      h.det_residual_eq).obj B) :
    ∃ ρ' ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
      h.det_residual_eq).obj A,
      Lift.map f ρ' = ρ := by
  choose x hx using fun i ↦ hf (unipotentInertiaEquiv h B ⟨ρ, hρ⟩ i)
  have hx' (i : Fin 3) : x i ∈ maximalIdeal A.obj.left := by
    rw [← augmentation_eq_zero_iff, ← augmentation_hom_apply f, hx, augmentation_eq_zero_iff]
    exact Subtype.property _
  refine ⟨((unipotentInertiaEquiv h A).symm fun i ↦ ⟨x i, hx' i⟩).val, Subtype.property _,
    congrArg Subtype.val ((unipotentInertiaEquiv h B).injective
      (a₁ := ⟨_, DeformationProblem.map_mem _ f (Subtype.property _)⟩) (a₂ := ⟨ρ, hρ⟩)
      (funext fun i ↦ Subtype.ext ?_))⟩
  rw [coe_unipotentInertiaEquiv_map_apply, Equiv.apply_symm_apply, hx]

omit ρ in
include h in
/-- The Frobenius trace of a lift with unipotent inertia and determinant `χ` satisfies
`q * (tr ρ(σ))² = (1 + q)² * χ(σ)`. -/
theorem natCard_mul_trace_sq_eq_of_mem_unipotentInertiaProblem {ρ : Lift ρbar A}
    (hρ : ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
      h.det_residual_eq).obj A) :
    (Nat.card 𝓀[K] : A.obj.left) *
        (ρ (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) A.obj.left).trace ^ 2 =
      (1 + Nat.card 𝓀[K]) ^ 2 * algebraMap Λ A.obj.left (χ (iwasawaSigma K)) := by
  obtain ⟨hN, hu, hΦ⟩ := mem_intertwiningPairsFinTwo_iff.mp (pair_mem h hρ)
  rw [mul_trace_sq_eq_of_mul_eq_smul_mul_fin_two hN hu hΦ]
  congr 1
  simpa using congrArg Units.val (mem_fixedDetLifts_iff.mp
    (mem_unipotentInertiaProblem_obj_iff.mp hρ).2 (iwasawaSigma K))

end Coordinates

/-- **Existence of the normal form.** Over a Henselian local coefficient ring `Λ` with residue field
`k` of characteristic not two, let `ρbar(τ) = !![1, 1; 0, 1]` and let `χ` be a character trivial at
`τ` with `χ(σ)` lifting `det ρbar(σ)`. Then `ρbar(σ)` is upper triangular with diagonal entries of
ratio `q`, and `δ` and `z` can be chosen in `Λ`. -/
theorem exists_isUnipotentInertiaNormalForm [HenselianLocalRing Λ]
    (hk : Function.Surjective (algebraMap Λ k)) (h2 : (2 : k) ≠ 0)
    (hρ : IsLocallyConstant ρbar)
    (hτ : (ρbar (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) = !![1, 1; 0, 1])
    (hχ : ∀ A : ArtinLocalAlg Λ k,
      IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp χ))
    (hχτ : χ (iwasawaTau K) = 1)
    (hdet : (ρbar (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) k).det =
      algebraMap Λ k (χ (iwasawaSigma K))) :
    ∃ δ z : Λ, IsUnipotentInertiaNormalForm ρbar χ δ z := by
  have : IsLocalHom (algebraMap Λ k) := .of_surjective _ hk
  -- Over `k` the coordinates of `(ρbar(τ) - 1, ρbar(σ))` are `(0, 1, d, c)`.
  obtain ⟨p, hp⟩ : ∃ p : intertwiningPairsFinTwo (Nat.card 𝓀[K] : k),
      p.val = ((ρbar (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) - 1,
        (ρbar (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) k)) :=
    ⟨⟨_, IwasawaGroup.mem_intertwiningPairsFinTwo_of_sub_one_sq_eq_zero
      (by rw [hτ, upperUnitriangular_sub_one_sq_eq_zero_fin_two]) (by simp [hτ])⟩, rfl⟩
  obtain ⟨⟨a, b, d, c⟩, rfl⟩ := (intertwiningPairsFinTwoEquiv _).symm.surjective p
  rw [coe_intertwiningPairsFinTwoEquiv_symm_apply, hτ, Prod.mk.injEq] at hp
  obtain ⟨hN, hσ⟩ := hp
  have ha : a = 0 := by simpa using congrFun (congrFun hN 0) 0
  have hb : (b : k) = 1 := by simpa using congrFun (congrFun hN 0) 1
  simp only [ha, hb, zero_mul, add_zero, one_mul, sub_zero, zero_pow two_ne_zero, mul_zero] at hσ
  have hqd : (Nat.card 𝓀[K] : k) * d ^ 2 = algebraMap Λ k (χ (iwasawaSigma K)) := by
    rw [← hdet, ← hσ, det_fin_two_of]
    ring
  have hne : (Nat.card 𝓀[K] : k) * d ^ 2 ≠ 0 := hqd ▸ ((χ _).isUnit.map _).ne_zero
  -- Lift the square root `d` of `χ(σ) / q` by Hensel's lemma.
  obtain ⟨z, hz⟩ := hk c
  obtain ⟨d', hd'⟩ := hk d
  obtain ⟨q, hq⟩ : IsUnit (Nat.card 𝓀[K] : Λ) :=
    isUnit_of_map_unit (algebraMap Λ k) _ (by simpa using left_ne_zero_of_mul hne)
  have hres {x y : Λ} : residue Λ x = residue Λ y ↔ algebraMap Λ k x = algebraMap Λ k y := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← ker_eq_maximalIdeal _ hk,
      RingHom.mem_ker, map_sub, sub_eq_zero]
  have hd2 : algebraMap Λ k (↑q⁻¹ * χ (iwasawaSigma K)) = d ^ 2 := by
    have hqk : algebraMap Λ k q = Nat.card 𝓀[K] := by rw [hq, map_natCast]
    refine mul_left_cancel₀ (left_ne_zero_of_mul hne) ?_
    rw [hqd, ← hqk, ← map_mul, q.mul_inv_cancel_left]
  obtain ⟨δ, hδ, hδd⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq (R := Λ)
    (n := 2) (x₀ := d') (u := ↑q⁻¹ * χ (iwasawaSigma K))
    (isUnit_of_map_unit (algebraMap Λ k) _ (by rw [Nat.cast_ofNat, map_ofNat]; exact h2.isUnit))
    (isUnit_of_map_unit (algebraMap Λ k) _ (by
      simpa [hd'] using (pow_ne_zero_iff two_ne_zero).mp (right_ne_zero_of_mul hne)))
    (by rw [← map_pow, hres, map_pow, hd', hd2])
  refine ⟨δ, z, h2, hρ, hτ, ?_, hχ, hχτ, ?_⟩
  · rw [hres.mp hδd, hd', hz, ← hσ]
  · rw [hδ, ← hq, q.mul_inv_cancel_left]

end Deformation

end TauCeti
