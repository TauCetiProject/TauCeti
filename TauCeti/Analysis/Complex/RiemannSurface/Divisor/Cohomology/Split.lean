/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sphere.Twist
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-!
# High twists of finite direct sums of divisor sheaves

For divisors `Aᵢ` on a compact connected Hausdorff Riemann surface, twisting the split bundle
`⨁ᵢ 𝒪(Aᵢ)` by `nD` gives the sheaf `⨁ᵢ 𝒪(Aᵢ + nD)`. The first Čech cohomology of this sheaf
vanishes for all sufficiently large `n` if `deg D > 0`. Conversely, testing all split bundles
detects positivity. This uses Riemann–Roch in negative degree and Serre duality in high degree.

## Main results

* `isZero_splitDivisorCechCohomology_iff` detects vanishing on the summands in every degree.
* `eventually_isZero_splitDivisorCechCohomology_one_add_nsmul` gives a common vanishing
  threshold for the entire finite family.
* `degree_pos_iff_forall_eventually_isZero_splitDivisorCechCohomology_one` characterizes
  divisors of positive degree by this vanishing property.
* `isZero_splitDivisorCechCohomology_one_sphere_iff` gives the sharp criterion on the sphere,
  where every summand must have degree at least `-1`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§16–17.
-/

public noncomputable section

open CategoryTheory Limits Filter
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

/-- Čech cohomology of the finite direct sum of the sheaves `𝒪(Aᵢ)`. -/
abbrev splitDivisorCechCohomology [Finite ι] (A : ι → WeilDivisor X) (q : ℕ) :
    ModuleCat.{0} ℂ :=
  (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) q).obj (⨁ fun i ↦ divisorSheaf (A i)).obj

/-- A finite sum of divisor sheaves has zero cohomology exactly when each summand does. -/
theorem isZero_splitDivisorCechCohomology_iff [Finite ι] (A : ι → WeilDivisor X) (q : ℕ) :
    IsZero (splitDivisorCechCohomology A q) ↔ ∀ i, IsZero (divisorCechCohomology (A i) q) := by
  let e := (sheafToPresheaf _ _ ⋙ cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) q).mapBiproduct
    (fun i ↦ divisorSheaf (A i))
  refine e.isZero_iff.trans ?_
  constructor
  · intro h i
    exact h.of_mono (biproduct.ι (fun j ↦ divisorCechCohomology (A j) q) i)
  · intro h
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun i ↦ (h i).eq_of_tgt _ _

variable [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]

/-- The first cohomology dimensions of a finite family of divisor sheaves add. -/
theorem finrank_splitDivisorCechCohomology_one [Fintype ι] (A : ι → WeilDivisor X) :
    Module.finrank ℂ (splitDivisorCechCohomology A 1) =
      ∑ i, Module.finrank ℂ (divisorCechCohomology (A i) 1) := by
  let e := (sheafToPresheaf _ _ ⋙ cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).mapBiproduct
    (fun i ↦ divisorSheaf (A i))
  exact e.toLinearEquiv.finrank_eq.trans
    (ModuleCat.finrank_biproduct (fun i ↦ divisorCechCohomology (A i) 1))

/-- Twisting a split sum by any positive-degree divisor eventually kills its first cohomology. -/
theorem eventually_isZero_splitDivisorCechCohomology_one_add_nsmul [PreconnectedSpace X]
    [Finite ι] (A : ι → WeilDivisor X) {D : WeilDivisor X} (hD : 0 < WeilDivisor.degree D) :
    ∀ᶠ n : ℕ in atTop, IsZero (splitDivisorCechCohomology (fun i ↦ A i + n • D) 1) := by
  obtain ⟨x, -⟩ : D.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ by simp [h] at hD
  have : ConnectedSpace X := { toNonempty := ⟨x⟩ }
  simp only [isZero_splitDivisorCechCohomology_iff, eventually_all]
  intro i
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const' hD).eventually
    (eventually_gt_atTop (2 * (analyticGenus X : ℤ) - 2 - WeilDivisor.degree (A i)))] with n hn
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_divisorCechCohomology_one_of_degree_gt
  rw [map_add, map_nsmul, nsmul_eq_mul]
  exact sub_lt_iff_lt_add'.mp hn

/-- Positive degree is necessary and sufficient for high twists to kill the first cohomology
of every finite direct sum of divisor sheaves. For necessity a single summand of degree `-2`
detects all nonpositive twisting degrees. -/
theorem degree_pos_iff_forall_eventually_isZero_splitDivisorCechCohomology_one [ConnectedSpace X]
    (D : WeilDivisor X) :
    0 < WeilDivisor.degree D ↔ ∀ {κ : Type*} [Finite κ] (A : κ → WeilDivisor X),
      ∀ᶠ n : ℕ in atTop, IsZero (splitDivisorCechCohomology (fun i ↦ A i + n • D) 1) := by
  refine ⟨fun hD _ _ A ↦ eventually_isZero_splitDivisorCechCohomology_one_add_nsmul A hD, ?_⟩
  intro h
  by_contra! hD
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨n, hn⟩ := (h (fun _ : PUnit ↦ (-2 : ℤ) • WeilDivisor.ofPoint x)).exists
  have hz := (isZero_splitDivisorCechCohomology_iff _ _).mp hn PUnit.unit
  have hd : WeilDivisor.degree ((-2 : ℤ) • WeilDivisor.ofPoint x + n • D) ≤ -2 := by
    rw [map_add, map_zsmul, WeilDivisor.degree_ofPoint, zsmul_eq_mul, mul_one, map_nsmul]
    exact add_le_of_nonpos_right (nsmul_nonpos hD n)
  have hχ := finrank_divisorCechCohomology_one_of_degree_neg (lt_of_le_of_lt hd (by decide))
  rw [ModuleCat.finrank_eq_zero_of_isZero hz] at hχ
  omega

/-- On the sphere a split sum has vanishing first cohomology exactly when every degree
is at least `-1`. -/
theorem isZero_splitDivisorCechCohomology_one_sphere_iff [Finite ι]
    (A : ι → WeilDivisor (OnePoint ℂ)) :
    IsZero (splitDivisorCechCohomology A 1) ↔ ∀ i, -1 ≤ WeilDivisor.degree (A i) := by
  rw [isZero_splitDivisorCechCohomology_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ModuleCat.isZero_iff_subsingleton, ← Module.finrank_zero_iff (R := ℂ),
    finrank_divisorCechCohomology_one_sphere]
  omega

end TauCeti.RiemannSurface
