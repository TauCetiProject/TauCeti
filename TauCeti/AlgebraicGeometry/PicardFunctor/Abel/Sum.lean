/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Ordered.Cover
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# Ordered Abel–Jacobi morphisms

The represented ordered Abel–Jacobi morphism sums the coordinate classes in the degree-zero
Picard fppf sheaf. It is invariant under permutations and recovers the original Abel–Jacobi
morphism when all but one coordinate is the marked point. The class of an ordered tuple equals
the value of the normalized degree-`n` Abel map on the sum of its graph divisors.

## Main declarations

* `orderedAbelJacobi` constructs the represented morphism from the ordered product.
* `homEquiv_lift_comp_orderedAbelJacobi` evaluates it as a sum of coordinate classes.
* `homEquiv_lift_comp_orderedAbelJacobi_eq_app_prod_graphDivisor` identifies that sum with the
  normalized Abel map of the sum of graph divisors.
* `lift_π_comp_orderedAbelJacobi` expresses this comparison as an equality of morphisms.
* `lift_π_comp_orderedAbelJacobi_eq_prod` and
  `orderedDivisorCover_comp_abelJacobiMorphismOfDegree_eq_prod` express both morphisms as a
  product when the representation identifies multiplication with addition of classes.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry*, Springer, 1986, Section 5.
-/

public section

open CategoryTheory Opposite Limits
open scoped BigOperators
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
  [SmoothOfRelativeDimension 1 f]
  {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

variable [GeometricallyConnected f]

variable {J : Over S}
  (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- The Abel–Jacobi sum from a finite ordered power of a pointed relative curve to a
representative of its degree-zero Picard fppf sheaf. -/
def orderedAbelJacobi (n : ℕ) : (∏ᶜ fun _ : Fin n ↦ Over.mk f) ⟶ J :=
  hPic.homEquiv.symm
    (∑ i : Fin n, hPic.homEquiv (Pi.π (fun _ : Fin n ↦ Over.mk f) i ≫ abelJacobi f hx₀ hPic))

/-- The ordered Abel–Jacobi sum is classified by the sum of the classes of the projections. -/
-- Compute the value before simplifying the coerced representing equivalence.
@[simp↓]
theorem homEquiv_orderedAbelJacobi (n : ℕ) :
    hPic.homEquiv (orderedAbelJacobi f hx₀ hPic n) =
      ∑ i : Fin n, hPic.homEquiv (Pi.π (fun _ : Fin n ↦ Over.mk f) i ≫
        abelJacobi f hx₀ hPic) :=
  hPic.homEquiv.apply_symm_apply _

/-- On every test scheme, composition with the ordered Abel–Jacobi map sums the
classes of the coordinate maps. -/
-- Compute the value before simplifying the coerced representing equivalence.
@[simp↓]
theorem homEquiv_comp_orderedAbelJacobi (n : ℕ) {T : Over S}
    (t : T ⟶ ∏ᶜ fun _ : Fin n ↦ Over.mk f) :
    hPic.homEquiv (t ≫ orderedAbelJacobi f hx₀ hPic n) =
      ∑ i : Fin n, hPic.homEquiv (t ≫ Pi.π (fun _ : Fin n ↦ Over.mk f) i ≫
        abelJacobi f hx₀ hPic) := by
  rw [Functor.RepresentableBy.homEquiv_comp, homEquiv_orderedAbelJacobi]
  -- Expose the additive restriction map hidden by the forgetful functor.
  change ((relativePicardDegreeZeroFppfSheaf f).obj.map t.op)
    (∑ i : Fin n, hPic.homEquiv (Pi.π (fun _ : Fin n ↦ Over.mk f) i ≫
      abelJacobi f hx₀ hPic)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hPic.homEquiv_comp t _).symm

/-- A tuple over a test scheme maps to the sum of the Abel–Jacobi classes of its entries. -/
-- Simplify explicit tuples before the formula for an arbitrary map to the product.
@[simp↓ high]
theorem homEquiv_lift_comp_orderedAbelJacobi (n : ℕ) {T : Over S}
    (x : Fin n → (T ⟶ Over.mk f)) :
    hPic.homEquiv (Pi.lift x ≫ orderedAbelJacobi f hx₀ hPic n) =
      ∑ i : Fin n, hPic.homEquiv (x i ≫ abelJacobi f hx₀ hPic) := by
  rw [homEquiv_comp_orderedAbelJacobi]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Category.assoc, Pi.lift_comp_π]

/-- The ordered Abel–Jacobi map is invariant under coordinate permutations. -/
theorem lift_π_perm_comp_orderedAbelJacobi (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Pi.lift (fun i ↦ Pi.π (fun _ : Fin n ↦ Over.mk f) (σ i)) ≫
      orderedAbelJacobi f hx₀ hPic n = orderedAbelJacobi f hx₀ hPic n := by
  apply hPic.homEquiv.injective
  rw [homEquiv_lift_comp_orderedAbelJacobi, homEquiv_orderedAbelJacobi]
  exact Equiv.sum_comp σ (fun i : Fin n ↦ hPic.homEquiv
    (Pi.π (fun _ : Fin n ↦ Over.mk f) i ≫ abelJacobi f hx₀ hPic))

/-- Repeating the same point gives a multiple of its Abel–Jacobi class. -/
theorem homEquiv_lift_const_comp_orderedAbelJacobi (n : ℕ) {T : Over S}
    (x : T ⟶ Over.mk f) :
    hPic.homEquiv (Pi.lift (fun _ : Fin n ↦ x) ≫ orderedAbelJacobi f hx₀ hPic n) =
      n • hPic.homEquiv (x ≫ abelJacobi f hx₀ hPic) := by
  rw [homEquiv_lift_comp_orderedAbelJacobi]
  simp

/-- The ordered Abel–Jacobi morphism of the empty tuple classifies the zero class. -/
theorem homEquiv_orderedAbelJacobi_zero :
    hPic.homEquiv (orderedAbelJacobi f hx₀ hPic 0) = 0 := by
  rw [homEquiv_orderedAbelJacobi]
  exact Fin.sum_univ_zero _

/-- The ordered Abel–Jacobi map of a singleton is Abel–Jacobi after its sole projection. -/
@[simp]
theorem orderedAbelJacobi_one :
    orderedAbelJacobi f hx₀ hPic 1 =
      Pi.π (fun _ : Fin 1 ↦ Over.mk f) 0 ≫ abelJacobi f hx₀ hPic := by
  apply hPic.homEquiv.injective
  rw [homEquiv_orderedAbelJacobi]
  exact Fin.sum_univ_one _

/-- Adding marked-point coordinates to a point preserves its Abel–Jacobi morphism. -/
@[simp]
theorem lift_cases_id_basePoint_comp_orderedAbelJacobi (n : ℕ) :
    Pi.lift (Fin.cases (𝟙 (Over.mk f)) (fun _ : Fin n ↦ basePoint hx₀ (Over.mk f))) ≫
      orderedAbelJacobi f hx₀ hPic (n + 1) = abelJacobi f hx₀ hPic := by
  apply hPic.homEquiv.injective
  rw [homEquiv_lift_comp_orderedAbelJacobi, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Category.id_comp,
    homEquiv_basePoint_comp_abelJacobi, Finset.sum_const_zero, add_zero]

/-- On each test scheme, the ordered Abel–Jacobi map of an `n`-tuple classifies the degree-zero
Picard fppf class of `𝒪((∑ i : Fin n, Γₓᵢ) - n • x₀_T)`, where `x₀_T` is the marked divisor
on the test family. -/
theorem homEquiv_lift_comp_orderedAbelJacobi_eq_app_prod_graphDivisor (n : ℕ) {T : Over S}
    (x : Fin n → (T ⟶ Over.mk f)) :
    hPic.homEquiv (Pi.lift x ≫ orderedAbelJacobi f hx₀ hPic n) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ n).app (op T)
        (ULift.up ⟨∏ i : Fin n, (graphDivisor f).app (op T) (x i),
          by simpa only [Finset.card_univ, Fintype.card_fin] using
            prod_graphDivisor_mem_relativeEffectiveCartierDegreeSubfunctor_obj
              f Finset.univ x⟩) := by
  rw [homEquiv_lift_comp_orderedAbelJacobi,
    Finset.sum_congr rfl fun i _ ↦ homEquiv_comp_abelJacobi f hx₀ hPic (x i),
    ← abelJacobiMapOfDegreeToPicZeroFppf_app_prod_graphDivisor]
  exact abelJacobiMapOfDegreeToPicZeroFppf_app_congr f hx₀
    (by simp only [Finset.card_univ, Fintype.card_fin]) _ _ rfl

/-- The sum of the pointwise Abel–Jacobi maps agrees with the normalized Abel morphism
applied to the ordered tuple's graph divisor. -/
theorem lift_π_comp_orderedAbelJacobi {D : ℕ → Over S}
    (rD : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (D n))
    (d : ℕ) :
    Pi.lift (tensorPow.π (Over.mk f) d) ≫ orderedAbelJacobi f hx₀ hPic d =
      orderedDivisorCover f rD d ≫ abelJacobiMorphismOfDegree f hx₀ hPic (rD d) := by
  apply hPic.homEquiv.injective
  rw [homEquiv_lift_comp_orderedAbelJacobi_eq_app_prod_graphDivisor,
    homEquiv_comp_abelJacobiMorphismOfDegree]
  congr 1
  apply congrArg ULift.up
  apply Subtype.ext
  simpa only [tensorPow.lift_π, Category.id_comp, Equiv.toFun_as_coe] using
    (homEquiv_lift_comp_orderedDivisorCover_val f rD d (tensorPow.π (Over.mk f) d)).symm

section Product

variable [MonObj J] [IsCommMonObj J]

/-- If multiplication of represented points adds their classes, the ordered Abel–Jacobi
morphism on the tensor power is the product of the coordinate Abel–Jacobi morphisms. -/
theorem lift_π_comp_orderedAbelJacobi_eq_prod (n : ℕ)
    (hmul : ∀ a b : tensorPow (Over.mk f) n ⟶ J,
      hPic.homEquiv (a * b) = hPic.homEquiv a + hPic.homEquiv b) :
    Pi.lift (tensorPow.π (Over.mk f) n) ≫ orderedAbelJacobi f hx₀ hPic n =
      ∏ i : Fin n, tensorPow.π (Over.mk f) n i ≫ abelJacobi f hx₀ hPic := by
  apply hPic.homEquiv.injective
  rw [homEquiv_lift_comp_orderedAbelJacobi]
  exact (hPic.homEquiv_prod_of_map_mul hmul Finset.univ _).symm

/-- The normalized Abel morphism of the ordered divisor is the product of the Abel–Jacobi
morphisms of its ordered points when multiplication adds their classes. -/
theorem orderedDivisorCover_comp_abelJacobiMorphismOfDegree_eq_prod {D : ℕ → Over S}
    (rD : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (D n))
    (n : ℕ) (hmul : ∀ a b : tensorPow (Over.mk f) n ⟶ J,
      hPic.homEquiv (a * b) = hPic.homEquiv a + hPic.homEquiv b) :
    orderedDivisorCover f rD n ≫ abelJacobiMorphismOfDegree f hx₀ hPic (rD n) =
      ∏ i : Fin n, tensorPow.π (Over.mk f) n i ≫ abelJacobi f hx₀ hPic := by
  rw [← lift_π_comp_orderedAbelJacobi f hx₀ hPic rD n]
  exact lift_π_comp_orderedAbelJacobi_eq_prod f hx₀ hPic n hmul

end Product

end

end TauCeti.AlgebraicGeometry
