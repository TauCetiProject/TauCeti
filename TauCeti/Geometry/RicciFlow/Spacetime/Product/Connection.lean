/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Spacetime.Product.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The Levi-Civita connection of an ordinary product spacetime

For the metric `dt² + g(t)`, the horizontal component of the covariant derivative of
time-independent horizontal lifts agrees with the Levi-Civita derivative of the time slice.
Its time component is minus one half of the time derivative of the spatial metric pairing.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 14.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Manifold Set VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

local notation "J" => ModelWithCorners.prod 𝓘(ℝ) I
local macro "lift" : term => `(prodVectorField (I := 𝓘(ℝ)) (M := ℝ) 0)
local macro "timeField" : term =>
  `(prodVectorField (I := 𝓘(ℝ)) (M := ℝ) (TauCeti.constVectorField (1 : ℝ)) 0)

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField

omit [FiniteDimensional ℝ E] in
private theorem spacetime_pair_lifts (hg : IsSmoothMetricFamilyOn g univ)
    (X Y : (x : M) → TangentSpace I x) (p : ℝ × M) :
    (productSpacetimeMetric hg).inner p (lift X p) (lift Y p) =
      (g p.1).inner p.2 (X p.2) (Y p.2) := by
  rw [productSpacetimeMetric_inner]
  simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, zero_mul, zero_add]

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_lift {p : ℝ × M} {X : (x : M) → TangentSpace I x}
    (hX : MDiffAt (T% X) p.2) : MDiffAt (T% (lift X)) p :=
  mdifferentiableAt_prodVectorField (mdifferentiableAt_zeroSection ℝ _) hX

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_spacetime_pair_lifts (hg : IsSmoothMetricFamilyOn g univ)
    {p : ℝ × M} {Y Z : (x : M) → TangentSpace I x}
    (hY : MDiffAt (T% Y) p.2) (hZ : MDiffAt (T% Z) p.2) :
    MDiffAt (fun q ↦ (productSpacetimeMetric hg).inner q (lift Y q) (lift Z q)) p := by
  let := productSpacetimeMetric.riemannianBundle hg
  let := productSpacetimeMetric.isContMDiffRiemannianBundle_one hg
  exact mdifferentiableAt_inner (mdifferentiableAt_lift hY) (mdifferentiableAt_lift hZ)

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_spacetime_pair_lifts (hg : IsSmoothMetricFamilyOn g univ)
    {p : ℝ × M} {Y Z : (x : M) → TangentSpace I x}
    (hY : MDiffAt (T% Y) p.2) (hZ : MDiffAt (T% Z) p.2)
    (X : (x : M) → TangentSpace I x) :
    mvfderiv J (fun q ↦ (productSpacetimeMetric hg).inner q (lift Y q) (lift Z q)) p (lift X p) =
      mvfderiv I (fun x ↦ (g p.1).inner x (Y x) (Z x)) p.2 (X p.2) := by
  have hd := mdifferentiableAt_spacetime_pair_lifts hg hY hZ
  rw [hd.mvfderiv_prod_eq_apply_of_fst_eq_zero (prodVectorField_fst _ _ _),
    prodVectorField_snd]
  simp only [spacetime_pair_lifts hg]

/-- Pairing the spacetime covariant derivative of horizontal lifts with a horizontal lift
gives the slice Levi-Civita pairing. -/
theorem productSpacetimeMetric_inner_leviCivitaConnection_prodVectorField_zero
    (hg : IsSmoothMetricFamilyOn g univ) {p : ℝ × M} {X Y Z : (x : M) → TangentSpace I x}
    (hX : MDiffAt (T% X) p.2) (hY : MDiffAt (T% Y) p.2) (hZ : MDiffAt (T% Z) p.2) :
    letI := productSpacetimeMetric.riemannianBundle hg
    letI := productSpacetimeMetric.isContMDiffRiemannianBundle_one hg
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g p.1).toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      (Bundle.instIsContMDiffRiemannianBundle (g p.1)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    inner ℝ (leviCivitaConnection J (ℝ × M) (lift Y) p (lift X p)) (lift Z p) =
      inner ℝ (leviCivitaConnection I M Y p.2 (X p.2)) (Z p.2) := by
  let := productSpacetimeMetric.riemannianBundle hg
  let := productSpacetimeMetric.isContMDiffRiemannianBundle_one hg
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g p.1).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    (Bundle.instIsContMDiffRiemannianBundle (g p.1)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  apply (mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num)).mp
  rw [two_inner_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_lift hX) (mdifferentiableAt_lift hY) (mdifferentiableAt_lift hZ),
    two_inner_leviCivitaConnection_eq_koszul hX hY hZ, koszul_apply, koszul_apply]
  simp only [ContMDiffRiemannianMetric.inner_riemannianBundle (productSpacetimeMetric hg),
    ContMDiffRiemannianMetric.inner_riemannianBundle (g p.1)]
  rw [mvfderiv_spacetime_pair_lifts hg hY hZ X, mvfderiv_spacetime_pair_lifts hg hZ hX Y,
    mvfderiv_spacetime_pair_lifts hg hX hY Z]
  simp only [mlieBracket_prodVectorField_vertical_vertical hX hY,
    mlieBracket_prodVectorField_vertical_vertical hX hZ,
    mlieBracket_prodVectorField_vertical_vertical hY hZ, spacetime_pair_lifts hg]

omit [FiniteDimensional ℝ E] in
private theorem spacetime_pair_time_lift (hg : IsSmoothMetricFamilyOn g univ)
    (p : ℝ × M) (X : (x : M) → TangentSpace I x) :
    (productSpacetimeMetric hg).inner p (timeField p) (lift X p) = 0 := by
  rw [← productTimeVector_eq_prodVectorField, productSpacetimeMetric_inner_productTimeVector,
    tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero]

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_spacetime_pair_lifts_time (hg : IsSmoothMetricFamilyOn g univ)
    {p : ℝ × M} {X Y : (x : M) → TangentSpace I x}
    (hX : MDiffAt (T% X) p.2) (hY : MDiffAt (T% Y) p.2) :
    mvfderiv J (fun q ↦ (productSpacetimeMetric hg).inner q (lift X q) (lift Y q)) p (timeField p) =
      deriv (fun t ↦ (g t).inner p.2 (X p.2) (Y p.2)) p.1 := by
  have hd := mdifferentiableAt_spacetime_pair_lifts hg hX hY
  rw [hd.mvfderiv_prod_eq_apply_of_snd_eq_zero (prodVectorField_snd _ _ _),
    prodVectorField_fst, TauCeti.constVectorField_eq]
  simp only [spacetime_pair_lifts hg]
  exact mvfderiv_apply_one_eq_deriv _ _

/-- The time component of the covariant derivative of two time-independent horizontal lifts
is determined by the time derivative of the spatial metric. -/
theorem productSpacetimeMetric_two_inner_leviCivitaConnection_productTimeVector
    (hg : IsSmoothMetricFamilyOn g univ) {p : ℝ × M} {X Y : (x : M) → TangentSpace I x}
    (hX : MDiffAt (T% X) p.2) (hY : MDiffAt (T% Y) p.2) :
    letI := productSpacetimeMetric.riemannianBundle hg
    letI := productSpacetimeMetric.isContMDiffRiemannianBundle_one hg
    2 * inner ℝ (leviCivitaConnection J (ℝ × M) (lift Y) p (lift X p)) (productTimeVector I p) =
      -deriv (fun t ↦ (g t).inner p.2 (X p.2) (Y p.2)) p.1 := by
  let := productSpacetimeMetric.riemannianBundle hg
  let := productSpacetimeMetric.isContMDiffRiemannianBundle_one hg
  have hT := (TauCeti.mdifferentiable_constVectorField (1 : ℝ)).mdifferentiableAt (x := p.1)
  have htime : MDiffAt (T% (timeField : (q : ℝ × M) → TangentSpace J q)) p := by
    rw [← productTimeVector_eq_prodVectorField (I := I) (M := M)]
    exact (mdifferentiable_productTimeVector (I := I) (M := M)).mdifferentiableAt
  rw [productTimeVector_eq_prodVectorField, two_inner_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_lift hX) (mdifferentiableAt_lift hY) htime, koszul_apply]
  have hzero (q : ℝ × M) (Z : (x : M) → TangentSpace I x) :
      inner ℝ (timeField q) (lift Z q) = 0 :=
    spacetime_pair_time_lift hg q Z
  have hzero_swap (q : ℝ × M) (Z : (x : M) → TangentSpace I x) :
      inner ℝ (lift Z q) (timeField q) = 0 :=
    (real_inner_comm _ _).trans (hzero q Z)
  have hbr {Z : (x : M) → TangentSpace I x} (hZ : MDiffAt (T% Z) p.2) :
      mlieBracket J (lift Z) timeField p = 0 := by
    rw [mlieBracket_swap_apply, mlieBracket_prodVectorField_horizontal_vertical hT hZ, neg_zero]
  simp only [hzero, hzero_swap, mvfderiv_const, zero_apply,
    mlieBracket_prodVectorField_vertical_vertical hX hY, hbr hX, hbr hY, inner_zero_left,
    sub_zero, add_zero, zero_sub]
  congr 1
  exact mvfderiv_spacetime_pair_lifts_time hg hX hY

end TauCeti.Manifold
