/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.HarderNarasimhan
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.Boundedness
import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.Twist
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.DimensionOne
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic

/-!
# Harder–Narasimhan slopes and vanishing of the first cohomology

Let `X` be a curve over a field `k`: an integral scheme, proper and of dimension one over `k`. This
file compares two ways to bound a coherent sheaf `F` on `X` from below: a lower bound for its
Harder–Narasimhan slopes, and the vanishing of `H¹(X, F ⊗ L)` for a line bundle `L`.

* If `H¹(X, F ⊗ L) = 0`, then the slopes of `F` are at least `-(deg L + χ(𝒪_X))`. Indeed `H¹` also
  vanishes for `Q ⊗ L` with `Q` a quotient of `F`, so `χ(Q ⊗ L)` is nonnegative.
* If `L` is ample and `μ` is a rational number, then for all large `m`, `H¹(X, F ⊗ L^m) = 0` for
  *every* coherent sheaf `F` with slopes at least `μ`.

So for `L` ample, the classes of coherent sheaves `{F | H¹(X, F ⊗ L^m) = 0}` and the classes of
coherent sheaves with slopes at least `μ` are cofinal among each other, as `m` grows and `μ`
decreases.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf`:

* `forall_le_slope_hnType_of_subsingleton_cohomology_one_tensorObj`
* `eventually_forall_subsingleton_cohomology_one_tensorObj`
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [IsLocallyNoetherian X]

/-- If `H¹(X, F ⊗ L) = 0` for a line bundle `L` on a curve `X`, then the Harder–Narasimhan slopes of
the coherent sheaf `F` are at least `-(deg L + χ(𝒪_X))`. -/
theorem forall_le_slope_hnType_of_subsingleton_cohomology_one_tensorObj
    {F : FinitelyPresentedSheaf X} {L : InvertibleSheaf X}
    (h : Subsingleton (Cohomology ((toModules X).obj F ⊗ L.obj) 1)) :
    ∀ c ∈ (hnType k F).classes,
      ((-(L.eulerDegree k + eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 : ℤ) : ℚ) :
        WithTop ℚ) ≤ c.slope := by
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  refine (forall_le_slope_hnType_iff k).2 fun Q p _ _ ↦ ?_
  -- `H¹` is right exact, so the quotient `Q` of `F` also satisfies `H¹(X, Q ⊗ L) = 0`.
  have : Epi ((toModules X).map p ▷ L.obj) := inferInstance
  have hQ : Subsingleton (Cohomology ((toModules X).obj Q ⊗ L.obj) 1) :=
    (cohomologyMap_one_surjective_of_epi_of_topologicalKrullDim_le_one hX
      ((toModules X).map p ▷ L.obj)).subsingleton
  have hχ : 0 ≤ eulerCharBelow k X (L.obj ⊗ (toModules X).obj Q) 2 := by
    rw [eulerCharBelow_congr k (β_ L.obj _), eulerCharBelow_two,
      Module.finrank_zero_of_subsingleton (M := Cohomology ((toModules X).obj Q ⊗ L.obj) 1)]
    simp
  rw [eulerCharBelow_eq_eulerDegree_add, eulerDegree_tensorObj_invertibleSheaf k hX,
    genericRank_tensorObj, L.genericRank_obj, one_mul] at hχ
  rw [slope_def, CurveSheafClass.coe_le_slope_iff, rank_curveSheafClass, degree_curveSheafClass]
  intro _
  have : (0 : ℚ) ≤ _ := Int.cast_nonneg hχ
  push_cast at this ⊢
  linarith

/-- Let `L` be an ample line bundle on a curve `X`, and `μ` a rational number. For all large `m`,
depending only on `L` and `μ`, every coherent sheaf `F` on `X` whose Harder–Narasimhan slopes are at
least `μ` satisfies `H¹(X, F ⊗ L^m) = 0`. -/
theorem eventually_forall_subsingleton_cohomology_one_tensorObj {L : InvertibleSheaf X}
    (hL : (LineBundleClass.mk L).IsAmple) (μ : ℚ) :
    ∀ᶠ m in Filter.atTop, ∀ F : FinitelyPresentedSheaf X,
      (∀ c ∈ (hnType k F).classes, (μ : WithTop ℚ) ≤ c.slope) →
        Subsingleton (Cohomology ((toModules X).obj F ⊗ (L.objTensorPow m).obj) 1) := by
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  obtain ⟨A, hA⟩ := exists_forall_acyclicallyGenerates k (X := X) μ
  filter_upwards [hL.eventually_isGloballyGenerated_mul_pow (LineBundleClass.mk A)] with m hm F hF
  have := (hA F hF).subsingleton_cohomology_one
  -- Twist `F ⊗ A^∨` by the globally generated line bundle `A ⊗ L ^ m`.
  rw [← LineBundleClass.mk_objTensorPow, ← LineBundleClass.mk_tensorObj,
    LineBundleClass.isGloballyGenerated_mk_iff] at hm
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.1
    (show LineBundleClass.mk (A.dual ⊗ (A ⊗ L.objTensorPow m)) =
      LineBundleClass.mk (L.objTensorPow m) by
        simp only [LineBundleClass.mk_tensorObj, ← LineBundleClass.inv_mk, inv_mul_cancel_left])
  simp only [ObjectProperty.tensorObj_obj] at e
  exact (subsingleton_cohomology_congr (α_ _ _ _ ≪≫ _ ◁ᵢ e) 1).1
    (hm.subsingleton_cohomology_one_tensorObj hX _)

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
