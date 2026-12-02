/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Prod

/-!
# Laurent gluing of positive cones in additive monoid algebras

For a linearly ordered additive commutative group `G` and `G₊ = AddSubmonoid.nonneg G`, gluing two
copies of `R[G₊]` along `R[G]` via `Tᵃ ↦ T⁻ᵃ` and `Tᵃ ↦ Tᵃ` gives an `R`-linear equivalence
`R[G₊] × R[G₊] ≃ₗ[R] R × R[G]` sending `(y₀, y₁)` to `(y₀.coeff 0, y₀(T⁻¹) - y₁(T))`. We also
define the character-twist algebra endomorphism `charTwistAlgHom` for `χ : Multiplicative M →* R`,
prove its compatibility with `mapDomainAlgHom` and `laurentGluing`, and prove `R[G₊] → R[G]` is an
epimorphism.

## Main definitions and results

* `AddMonoidAlgebra.charTwistAlgHom`, `charTwistAlgHom_single`, `coeff_charTwistAlgHom`,
  `mapDomainAlgHom_comp_charTwistAlgHom`: character-twist endomorphism `Tᵐ ↦ χ(m) Tᵐ`.
* `AddMonoidAlgebra.ringHom_ext_of_comp_nonneg`, `algHom_ext_of_comp_nonneg`: ring and algebra
  homomorphisms out of `R[G]` are determined by their restriction to `R[G₊]`.
* `AddMonoidAlgebra.laurentGluing`, `laurentGluing_apply`, `laurentGluing_charTwistAlgHom`:
  the gluing equivalence `R[G₊] × R[G₊] ≃ₗ[R] R × R[G]` and its twist equivariance.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean` (`New.Variety.PerfectLine.charTwist`,
`charTwist_comp_discToTorus`, `bijective_glueLinear`, and `instMonoGluing`).
-/

public section

namespace AddMonoidAlgebra

section Twist

variable {R M : Type*} [CommSemiring R] [AddMonoid M]

/-- The algebra endomorphism of `R[M]` scaling each monomial `single m r` by
`χ (Multiplicative.ofAdd m)`. -/
noncomputable def charTwistAlgHom (χ : Multiplicative M →* R) :
    AddMonoidAlgebra R M →ₐ[R] AddMonoidAlgebra R M :=
  lift R (AddMonoidAlgebra R M) M
    { toFun := fun m ↦ single m.toAdd (χ m)
      map_one' := by rw [toAdd_one, map_one, one_def]
      map_mul' := fun a b ↦ by rw [toAdd_mul, map_mul, single_mul_single] }

/-- `charTwistAlgHom χ` scales `single m r` by `χ (Multiplicative.ofAdd m)`. -/
@[simp]
theorem charTwistAlgHom_single (χ : Multiplicative M →* R) (m : M) (r : R) :
    charTwistAlgHom χ (single m r) = single m (χ (Multiplicative.ofAdd m) * r) := by
  simp only [charTwistAlgHom, lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    smul_single, smul_eq_mul]
  rw [mul_comm]

/-- The `m`-th coefficient of `charTwistAlgHom χ x` is `χ (Multiplicative.ofAdd m) * x.coeff m`. -/
@[simp]
theorem coeff_charTwistAlgHom (χ : Multiplicative M →* R) (x : AddMonoidAlgebra R M) (m : M) :
    (charTwistAlgHom χ x).coeff m = χ (Multiplicative.ofAdd m) * x.coeff m := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single a r =>
    simp only [charTwistAlgHom_single, coeff_single, Finsupp.single_apply]
    by_cases h : a = m <;> simp [h]

/-- `charTwistAlgHom` commutes with `mapDomainAlgHom`. -/
theorem mapDomainAlgHom_comp_charTwistAlgHom {N : Type*} [AddMonoid N] (f : M →+ N)
    (χ : Multiplicative N →* R) :
    (mapDomainAlgHom R R f).comp (charTwistAlgHom (χ.comp f.toMultiplicative)) =
      (charTwistAlgHom χ).comp (mapDomainAlgHom R R f) := by
  ext m; simp

end Twist

section OrderedGroup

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
      rw [← map_mul, single_mul_single, neg_add_cancel, mul_one, ← one_def, map_one]
    exact left_inv_eq_right_inv
      (by rw [← map_mul, single_mul_single, add_neg_cancel, mul_one, ← one_def, map_one])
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
      (((Finsupp.lapply (0 : AddSubmonoid.nonneg G)).comp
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
        · subst ha; have h0 : (⟨0, le_rfl⟩ : AddSubmonoid.nonneg G) = 0 := rfl; simp [h0]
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

end OrderedGroup

end AddMonoidAlgebra
