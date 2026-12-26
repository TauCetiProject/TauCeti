/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Prod
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.Algebra.Order.Monoid.Submonoid

/-!
# Laurent gluing of positive cones in additive monoid algebras

For a linearly ordered additive commutative group `G` and `G₊ = AddSubmonoid.nonneg G`, gluing two
copies of `R[G₊]` along `R[G]` via `Tᵃ ↦ T⁻ᵃ` and `Tᵃ ↦ Tᵃ` gives an `R`-linear equivalence
`R[G₊] × R[G₊] ≃ₗ[R] R × R[G]` sending `(y₀, y₁)` to `(y₀.coeff 0, y₀(T⁻¹) - y₁(T))`. We prove
evaluation formulas for both `laurentGluing` and its inverse, show that `laurentGluing` is
equivariant for the character-twist endomorphism `AddMonoidAlgebra.charTwistAlgHom`, and prove that
`R[G₊] → R[G]` is an epimorphism of rings and algebras.

## Main definitions and results

* `AddMonoidAlgebra.ringHom_ext_of_comp_nonneg`, `algHom_ext_of_comp_nonneg`: ring and algebra
  homomorphisms out of `R[G]` are determined by their restriction to `R[G₊]`.
* `AddMonoidAlgebra.evalZeroNonneg`, `evalZeroNonneg_single`, `evalZeroNonneg_apply`,
  `comp_evalZeroNonneg`,
  `evalZeroNonneg_comp_charTwistAlgHom`: evaluation at `0` as an `R`-algebra homomorphism
  `R[G₊] →ₐ[R] B`, its naturality, and its invariance under `charTwistAlgHom`.
* `AddMonoidAlgebra.laurentGluing`, `laurentGluing_apply`, `laurentGluing_symm_apply_inl`,
  `laurentGluing_symm_apply_single`, `laurentGluing_charTwistAlgHom`:
  the gluing equivalence `R[G₊] × R[G₊] ≃ₗ[R] R × R[G]`, its forward and inverse formulas, and
  its twist equivariance.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean` (`New.Variety.PerfectLine.bijective_glueLinear`
and `instMonoGluing`).
-/

public section

namespace AddMonoidAlgebra

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Two ring homomorphisms out of `R[G]` that agree on `R[AddSubmonoid.nonneg G]` are equal. -/
theorem ringHom_ext_of_comp_nonneg {R B : Type*} [Semiring R] [Semiring B]
    {f g : AddMonoidAlgebra R G →+* B}
    (h : f.comp (mapDomainRingHom R (AddSubmonoid.nonneg G).subtype) =
      g.comp (mapDomainRingHom R (AddSubmonoid.nonneg G).subtype)) : f = g := by
  have hnonneg (a : AddSubmonoid.nonneg G) (r : R) : f (single (a : G) r) = g (single (a : G) r) :=
    by simpa only [RingHom.comp_apply, mapDomainRingHom_apply, mapDomain_single,
      AddSubmonoid.coe_subtype] using RingHom.congr_fun h (single a r)
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ hnonneg 0 r) fun s ↦ ?_
  rcases le_total 0 s with hs | hs
  · exact hnonneg ⟨s, hs⟩ 1
  · have hns : f (single (-s) 1) = g (single (-s) 1) := hnonneg ⟨-s, neg_nonneg.mpr hs⟩ 1
    have hmulR : g (single (-s) 1) * g (single s 1) = 1 := by
      rw [← map_mul, single_neg_mul_single, map_one]
    exact left_inv_eq_right_inv
      (by rw [← map_mul, single_mul_single_neg, map_one])
      (hns ▸ hmulR)

/-- Two `R`-algebra homomorphisms out of `R[G]` agreeing on `R[AddSubmonoid.nonneg G]` are equal. -/
theorem algHom_ext_of_comp_nonneg {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    {f g : AddMonoidAlgebra R G →ₐ[R] B}
    (h : f.comp (mapDomainAlgHom R R (AddSubmonoid.nonneg G).subtype) =
      g.comp (mapDomainAlgHom R R (AddSubmonoid.nonneg G).subtype)) : f = g :=
  AlgHom.toRingHom_injective <| ringHom_ext_of_comp_nonneg <|
    RingHom.ext fun x ↦ AlgHom.congr_fun h x

variable (G) in
/-- The Laurent gluing `R`-linear equivalence `R[G₊] × R[G₊] ≃ₗ[R] R × R[G]` sending
`(y₀, y₁)` to `(y₀.coeff 0, y₀(T⁻¹) - y₁(T))`. -/
noncomputable def laurentGluing (R : Type*) [Ring R] :
    (AddMonoidAlgebra R (AddSubmonoid.nonneg G) ×
      AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ≃ₗ[R] R × AddMonoidAlgebra R G :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod
      (((FunLike.evalLinearMap _ _ (0 : AddSubmonoid.nonneg G)).comp
          (coeffLinearEquiv R).toLinearMap).comp (LinearMap.fst R _ _))
      ((mapDomainLinearMap R R (-(AddSubmonoid.nonneg G).subtype)).comp (LinearMap.fst R _ _) -
        (mapDomainLinearMap R R (AddSubmonoid.nonneg G).subtype).comp (LinearMap.snd R _ _)))
    (LinearMap.coprod (LinearMap.prod (lsingle (R := R) 0) (lsingle (R := R) 0))
      ((Finsupp.linearCombination R fun t : G ↦
          if h : 0 ≤ t then (0, -single ⟨t, h⟩ (1 : R))
          else (single ⟨-t, neg_nonneg.mpr (le_of_not_ge h)⟩ (1 : R), 0)).comp
        (coeffLinearEquiv R).toLinearMap))
    (by
      ext x : 3
      · simp
      · simp
      · by_cases h : 0 ≤ x
        · simp [h, mapDomainLinearMap_single]
        · have hx : (⟨-x, neg_nonneg.mpr (le_of_not_ge h)⟩ : AddSubmonoid.nonneg G) ≠ 0 :=
            Subtype.coe_ne_coe.mp (neg_ne_zero.mpr (ne_of_lt (lt_of_not_ge h)))
          simp [h, mapDomainLinearMap_single, Finsupp.single_eq_of_ne hx.symm])
    (by
      ext a : 3
      · by_cases ha : a = 0
        · subst ha; simp [add_neg_eq_zero]; congr 1
        · have hlt : ¬ (a : G) ≤ 0 := not_le.mpr
            (lt_of_le_of_ne a.property (Ne.symm (Subtype.coe_ne_coe.mpr ha)))
          simp [mapDomainLinearMap_single, ha, hlt]
      · have ha : 0 ≤ (a : G) := a.property; simp [mapDomainLinearMap_single, ha])

/-- Evaluation formula for `laurentGluing`. -/
@[simp]
theorem laurentGluing_apply {R : Type*} [Ring R]
    (y : AddMonoidAlgebra R (AddSubmonoid.nonneg G) × AddMonoidAlgebra R (AddSubmonoid.nonneg G)) :
    laurentGluing G R y = (y.fst.coeff 0,
      mapDomain (-(AddSubmonoid.nonneg G).subtype) y.fst -
        mapDomain (AddSubmonoid.nonneg G).subtype y.snd) := by
  ext <;> simp [laurentGluing]

/-- The inverse of `laurentGluing` sends `(r, 0)` to `(single 0 r, single 0 r)`. -/
@[simp]
theorem laurentGluing_symm_apply_inl {R : Type*} [Ring R] (r : R) :
    (laurentGluing G R).symm (r, 0) = (single 0 r, single 0 r) := by
  rw [LinearEquiv.symm_apply_eq]
  simp [mapDomain_single]

/-- The inverse of `laurentGluing` on `(0, single t r)` sends nonnegative exponents `t ≥ 0` to the
second copy `(0, -single ⟨t, h⟩ r)` and negative exponents `t < 0` to the first copy
`(single ⟨-t, _⟩ r, 0)`. -/
@[simp]
theorem laurentGluing_symm_apply_single {R : Type*} [Ring R] (t : G) (r : R) :
    (laurentGluing G R).symm (0, single t r) =
      if h : 0 ≤ t then (0, -single ⟨t, h⟩ r)
      else (single ⟨-t, neg_nonneg.mpr (le_of_not_ge h)⟩ r, 0) := by
  rw [LinearEquiv.symm_apply_eq]
  split_ifs with h
  · simp [← single_neg, mapDomain_single]
  · have ht : (⟨-t, neg_nonneg.mpr (le_of_not_ge h)⟩ : AddSubmonoid.nonneg G) ≠ 0 :=
      Subtype.coe_ne_coe.mp (neg_ne_zero.mpr (ne_of_lt (lt_of_not_ge h)))
    simp [mapDomain_single, Finsupp.single_eq_of_ne ht.symm]

/-- `laurentGluing` intertwines the twisted actions by `χ ∘ (-subtype)` and `χ ∘ subtype` on
`R[G₊] × R[G₊]` with `(id, charTwistAlgHom χ)` on `R × R[G]`. -/
theorem laurentGluing_charTwistAlgHom {R : Type*} [CommRing R] (χ : Multiplicative G →* R)
    (y₀ y₁ : AddMonoidAlgebra R (AddSubmonoid.nonneg G)) :
    laurentGluing G R
        (charTwistAlgHom (χ.comp (-(AddSubmonoid.nonneg G).subtype).toMultiplicative) y₀,
          charTwistAlgHom (χ.comp (AddSubmonoid.nonneg G).subtype.toMultiplicative) y₁) =
      ((laurentGluing G R (y₀, y₁)).fst, charTwistAlgHom χ (laurentGluing G R (y₀, y₁)).snd) := by
  have hneg := AlgHom.congr_fun
    (mapDomainAlgHom_comp_charTwistAlgHom (-(AddSubmonoid.nonneg G).subtype) χ) y₀
  have hpos := AlgHom.congr_fun
    (mapDomainAlgHom_comp_charTwistAlgHom (AddSubmonoid.nonneg G).subtype χ) y₁
  simp only [laurentGluing_apply, coeff_charTwistAlgHom, ofAdd_zero, map_one, one_mul, map_sub]
  exact Prod.ext rfl (by
    simpa only [AlgHom.comp_apply, mapDomainAlgHom_apply] using congrArg₂ (· - ·) hneg hpos)


section EvalZero

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- Evaluation at `0`: the `R`-algebra homomorphism `R[M₊] →ₐ[R] B` sending `T⁰` to `1` and `Tᵃ`
to `0` for `a ≠ 0`. -/
noncomputable def evalZeroNonneg (R B : Type*) [CommSemiring R] [Semiring B] [Algebra R B] :
    AddMonoidAlgebra R (AddSubmonoid.nonneg M) →ₐ[R] B := by
  classical
  exact AddMonoidAlgebra.lift R B (AddSubmonoid.nonneg M)
    { toFun := fun s ↦ if s = 1 then 1 else 0
      map_one' := ite_eq_left rfl
      map_mul' := fun x y ↦ by
        have hmul : x * y = 1 ↔ x = 1 ∧ y = 1 := by
          simpa only [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_one] using
            (AddSubmonoid.nonneg_add_eq_zero_iff
              (a := Multiplicative.toAdd x) (b := Multiplicative.toAdd y))
        by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hmul, hx, hy] }

open Classical in
/-- Evaluation of `evalZeroNonneg` on a monomial `single a r`. -/
@[simp]
theorem evalZeroNonneg_single {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    (a : AddSubmonoid.nonneg M) (r : R) :
    evalZeroNonneg (M := M) R B (single a r) = if a = 0 then algebraMap R B r else 0 := by
  simp only [evalZeroNonneg, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
    ofAdd_eq_one]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Postcomposing `evalZeroNonneg` with an `R`-algebra map gives `evalZeroNonneg` into the
target. -/
@[simp]
theorem comp_evalZeroNonneg {R B B' : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    [Semiring B'] [Algebra R B'] (g : B →ₐ[R] B') :
    g.comp (evalZeroNonneg (M := M) R B) = evalZeroNonneg R B' := by
  classical
  ext a
  simp only [AlgHom.comp_apply, evalZeroNonneg_single]
  split_ifs <;> simp

/-- Evaluation at `0` of an element of `R[M₊]` in an `R`-algebra `B` is the image of its
coefficient at `0`. -/
theorem evalZeroNonneg_apply {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    (y : AddMonoidAlgebra R (AddSubmonoid.nonneg M)) :
    evalZeroNonneg R B y = algebraMap R B (y.coeff 0) := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a r =>
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]

/-- Evaluation at `0` on `R[M₊]` is invariant under any character twist `charTwistAlgHom χ`. -/
@[simp]
theorem evalZeroNonneg_comp_charTwistAlgHom {R B : Type*} [CommSemiring R] [Semiring B]
    [Algebra R B] (χ : Multiplicative (AddSubmonoid.nonneg M) →* R) :
    (evalZeroNonneg (M := M) R B).comp (charTwistAlgHom χ) = evalZeroNonneg R B := by
  classical
  ext a
  simp only [AlgHom.comp_apply, charTwistAlgHom_single, evalZeroNonneg_single]
  split_ifs with h
  · subst h; simp
  · rfl

end EvalZero

end AddMonoidAlgebra
