/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import Mathlib.Data.Finset.Max
public import TauCeti.Analysis.Convex.FiniteMean
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Walsh differences and randomized extraction of the Rademacher projection

Group each nonconstant Walsh term by its greatest coordinate. The resulting differences
sum to the function minus its mean, depend only on coordinates up to their index, and change
sign when that coordinate is flipped. These are the algebraic differences of the coordinate
martingale on a finite ordered cube.

Randomize the groups by auxiliary coordinate signs and translate the input by the auxiliary
cube point. Averaging extracts exactly the singleton terms, hence the Rademacher projection.
Jensen's inequality then compares every convex observable of the projection with the doubly
averaged observable of the randomized differences, without changing its constant.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 309–311.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup E] [Module ℝ E]

/-- The Walsh difference at `j` retains the frequencies whose greatest coordinate is `j`. -/
noncomputable def walshLastDifference (j : ι) :
    ((ι → ZMod 2) → E) →ₗ[ℝ] ((ι → ZMod 2) → E) where
  toFun f x := ∑ S : Finset ι with S.max = (j : WithBot ι), walsh S x • walshCoeff f S
  map_add' f g := by
    ext x
    simp [smul_add, sum_add_distrib]
  map_smul' c f := by
    ext x
    simp [smul_comm (walsh _ _), smul_sum]

/-- The Walsh difference as a sum over frequencies with prescribed greatest coordinate. -/
@[simp] theorem walshLastDifference_apply (j : ι) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    walshLastDifference j f x =
      ∑ S : Finset ι with S.max = (j : WithBot ι), walsh S x • walshCoeff f S := (rfl)

/-- Walsh differences retain exactly the frequencies with the specified greatest coordinate. -/
@[simp] theorem walshCoeff_walshLastDifference (j : ι) (f : (ι → ZMod 2) → E)
    (S : Finset ι) :
    walshCoeff (walshLastDifference j f) S =
      if S.max = (j : WithBot ι) then walshCoeff f S else 0 := by
  rw [funext (walshLastDifference_apply j f), walshCoeff_sum_walsh_smul_finset]
  simp

/-- The constant term together with all Walsh differences reconstructs the original function. -/
theorem mean_add_sum_walshLastDifference (f : (ι → ZMod 2) → E) :
    (fun _ ↦ walshCoeff f ∅) + ∑ j, walshLastDifference j f = f := by
  apply walshCoeff_injective
  funext S
  simp only [walshCoeff_add, walshCoeff_const, walshCoeff_sum,
    walshCoeff_walshLastDifference]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨j, hj⟩ := max_of_nonempty hS
    simp [hS.ne_empty, hj]

/-- The difference at `j` depends only on coordinates at most `j`. -/
theorem walshLastDifference_eq_of_forall_le_eq (j : ι) (f : (ι → ZMod 2) → E)
    {x y : ι → ZMod 2} (hxy : ∀ i ≤ j, x i = y i) :
    walshLastDifference j f x = walshLastDifference j f y := by
  simp only [walshLastDifference_apply]
  refine sum_congr rfl fun S hS ↦ ?_
  have hmax := (mem_filter.1 hS).2
  congr 1
  simp only [walsh_def]
  exact prod_congr rfl fun i hi ↦ by rw [hxy i (le_max_of_eq hi hmax)]

/-- Flipping the last coordinate negates its Walsh difference. In particular its two
conditional values have mean zero. -/
theorem walshLastDifference_add_single (j : ι) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    walshLastDifference j f (x + Pi.single j 1) = -walshLastDifference j f x := by
  simp only [walshLastDifference_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun S hS ↦ ?_
  have hj : j ∈ S := mem_of_max (mem_filter.1 hS).2
  simp [walsh_add, walsh_single_one, hj]

/-- Averaging the translated difference against its auxiliary coordinate sign extracts its
singleton Walsh term. -/
theorem finiteMean_walsh_smul_walshLastDifference_add (j : ι) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    finiteMean ℝ (fun ε ↦ walsh {j} ε • walshLastDifference j f (x + ε)) =
      walsh {j} x • walshCoeff f {j} := by
  have h := walshCoeff_add_right (walshLastDifference j f) x {j}
  rw [walshCoeff_walshLastDifference] at h
  simpa only [walshCoeff_eq_inv_card_smul_sum, finiteMean_eq_inv_smul_sum,
    add_comm x, max_singleton, ite_true] using h

/-- The Rademacher projection is the average of translated, randomized Walsh differences. -/
theorem rademacherProjection_eq_finiteMean_randomized_walshLastDifference
    (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    rademacherProjection f x =
      finiteMean ℝ (fun ε ↦ ∑ j, walsh {j} ε • walshLastDifference j f (x + ε)) := by
  rw [finiteMean_eq_inv_smul_sum, sum_comm, smul_sum]
  simp only [← finiteMean_eq_inv_smul_sum, finiteMean_walsh_smul_walshLastDifference_add,
    rademacherProjection_apply]

/-- Jensen's inequality for the randomized extraction of the first-order projection. -/
theorem convex_rademacherProjection_le_finiteMean (f : (ι → ZMod 2) → E)
    {Φ : E → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) (x : ι → ZMod 2) :
    Φ (rademacherProjection f x) ≤ finiteMean ℝ (fun ε ↦
      Φ (∑ j, walsh {j} ε • walshLastDifference j f (x + ε))) := by
  rw [rademacherProjection_eq_finiteMean_randomized_walshLastDifference]
  simp only [finiteMean_def]
  exact hΦ.map_centerMass_le (t := univ) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (by simp) (fun _ _ ↦ Set.mem_univ _)

/-- The averaged convex observable of the first-order projection is bounded by the
observable of the randomized Walsh differences. Translation removes the auxiliary cube
point from the arguments of the differences. -/
theorem finiteMean_convex_rademacherProjection_le (f : (ι → ZMod 2) → E)
    {Φ : E → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) :
    finiteMean ℝ (fun x ↦ Φ (rademacherProjection f x)) ≤
      finiteMean ℝ (fun ε ↦ finiteMean ℝ (fun x ↦
        Φ (∑ j, walsh {j} ε • walshLastDifference j f x))) := by
  have htrans (ε : ι → ZMod 2) :
      finiteMean ℝ (fun x ↦ Φ (∑ j, walsh {j} ε • walshLastDifference j f (x + ε))) =
        finiteMean ℝ (fun x ↦ Φ (∑ j, walsh {j} ε • walshLastDifference j f x)) := by
    simp only [finiteMean_eq_inv_smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight ε) _ _ (fun _ ↦ rfl)
  calc
    _ ≤ finiteMean ℝ (fun x ↦ finiteMean ℝ (fun ε ↦
        Φ (∑ j, walsh {j} ε • walshLastDifference j f (x + ε)))) := by
      simp only [finiteMean_eq_inv_smul_sum, smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun x _ ↦ by
        simpa only [finiteMean_eq_inv_smul_sum, smul_eq_mul] using
          convex_rademacherProjection_le_finiteMean f hΦ x
    _ = _ := by
      simp only [finiteMean_eq_inv_smul_sum, smul_sum]
      rw [sum_comm]
      simp only [← smul_sum, ← finiteMean_eq_inv_smul_sum, htrans]

/-- The averaged `p`-th power of the norm of the Rademacher projection is at most the
averaged `p`-th power of the norm of the randomized coordinate martingale differences.
This comparison has constant one and holds for every real `p ≥ 1`. -/
theorem finiteMean_norm_rademacherProjection_rpow_le
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (ι → ZMod 2) → F) {p : ℝ} (hp : 1 ≤ p) :
    finiteMean ℝ (fun x ↦ ‖rademacherProjection f x‖ ^ p) ≤
      finiteMean ℝ (fun ε ↦ finiteMean ℝ (fun x ↦
        ‖∑ j, walsh {j} ε • walshLastDifference j f x‖ ^ p)) :=
  finiteMean_convex_rademacherProjection_le f (convexOn_norm_rpow hp)

end TauCeti
