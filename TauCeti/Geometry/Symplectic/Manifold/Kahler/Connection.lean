/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis.CovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.AlmostKahler
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric

/-!
# Parallel complex structures and Kähler metrics

A torsion-free metric connection preserves an orthogonal almost complex structure exactly when
the fundamental two-form is closed and the Nijenhuis tensor vanishes.

When the fundamental two-form `ω` is closed, as on an almost Kähler manifold, the Levi-Civita
derivative of `J` still satisfies the quasi-Kähler identity `(∇_{J a} J) (J b) = -(∇_a J) b`
(`TauCeti.SmoothAlmostComplexStructure.`
`hom_apply_apply_eq_neg_of_mextDerivₗ_kahlerTwoForm_eq_zero`), equivalently
`(∇_{J a} J) b = -J ((∇_a J) b)` (`TauCeti.SmoothAlmostComplexStructure.`
`hom_apply_apply_anticomm_left_of_mextDerivₗ_kahlerTwoForm_eq_zero`).
These are the Levi-Civita cases of
`CovariantDerivative.IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero`.
-/

public noncomputable section

open Bundle FiberBundle Filter
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  (hJ : ∀ (x : M) (u v : TangentSpace I x), inner ℝ (J x u) (J x v) = inner ℝ u v)

include hJ in
/-- The covariant derivative of an orthogonal almost complex structure also has skew metric
pairing for a metric connection. -/
theorem inner_hom_apply_left_eq_neg_swap
    (hm : cov.IsMetricCompatible (M := M) (V := TangentSpace I))
    (x : M) (u v w : TangentSpace I x) :
    inner ℝ (cov.hom cov J.toEndomorphism x u v) w =
      -inner ℝ (cov.hom cov J.toEndomorphism x u w) v := by
  have h := hm.inner_hom_eq_neg (J.mdifferentiableAt_toEndomorphism x)
    (Eventually.of_forall fun y a b ↦
      (J.inner_apply_left_eq_neg_swap hJ y a b).trans
        (congrArg Neg.neg (real_inner_comm _ _))) u v w
  rwa [real_inner_comm (cov.hom cov J.toEndomorphism x u w) v] at h

private theorem mfderiv_kahlerTwoForm_pairing
    (hm : cov.IsMetricCompatible (M := M) (V := TangentSpace I))
    {x : M} {V W : Π y : M, TangentSpace I y}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ (J.kahlerTwoForm hJ).val y ![V y, W y]) x u =
      inner ℝ (cov.hom cov J.toEndomorphism x u (V x)) (W x) +
      inner ℝ (J x (cov V x u)) (W x) + inner ℝ (J x (V x)) (cov W x u) := by
  simp only [kahlerTwoForm_apply_two]
  rw [hm.mvfderiv_inner_eq (fun _ ↦ u) (J.mdifferentiableAt_apply hV) hW]
  simp only
  rw [cov.covariantDerivative_clm_apply cov (J.mdifferentiableAt_toEndomorphism x) hV u,
    inner_add_left]

/-- For a torsion-free metric connection, the exterior derivative of the fundamental form
is the cyclic sum of the metric pairings with the covariant derivative of `J`. -/
theorem mextDeriv_kahlerTwoForm_eq_cyclic
    (ht : cov.IsTorsionFree) (hm : cov.IsMetricCompatible (M := M) (V := TangentSpace I))
    (x : M) (u v w : TangentSpace I x) :
    mextDeriv (J.kahlerTwoForm hJ).val x ![u, v, w] =
      inner ℝ (cov.hom cov J.toEndomorphism x u v) w +
        inner ℝ (cov.hom cov J.toEndomorphism x v w) u +
        inner ℝ (cov.hom cov J.toEndomorphism x w u) v := by
  let U := extend E u
  let V := extend E v
  let W := extend E w
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hu : U x = u := extend_apply_self E u
  have hv : V x = v := extend_apply_self E v
  have hw : W x = w := extend_apply_self E w
  rw [← hu, ← hv, ← hw, SmoothForm.mextDeriv_apply_two hU hV hW,
    J.mfderiv_kahlerTwoForm_pairing hJ hm hV hW,
    J.mfderiv_kahlerTwoForm_pairing hJ hm hU hW,
    J.mfderiv_kahlerTwoForm_pairing hJ hm hU hV,
    ← (CovariantDerivative.isTorsionFree_iff cov).mp ht hU hV,
    ← (CovariantDerivative.isTorsionFree_iff cov).mp ht hU hW,
    ← (CovariantDerivative.isTorsionFree_iff cov).mp ht hV hW]
  simp only [kahlerTwoForm_apply_two, map_sub, inner_sub_left]
  rw [J.inner_hom_apply_left_eq_neg_swap hJ hm x (V x) (U x) (W x),
    J.inner_apply_left_eq_neg_swap hJ x (V x) (cov W x (U x)),
    J.inner_apply_left_eq_neg_swap hJ x (U x) (cov W x (V x)),
    J.inner_apply_left_eq_neg_swap hJ x (U x) (cov V x (W x))]
  abel

/-- The metric pairing with the covariant derivative of the complex structure is determined
by the exterior derivative of the fundamental form and the Nijenhuis tensor. -/
theorem two_inner_hom_eq_nijenhuis_add_mextDeriv_sub
    (ht : cov.IsTorsionFree) (hm : cov.IsMetricCompatible (M := M) (V := TangentSpace I))
    (x : M) (u v w : TangentSpace I x) :
    2 * inner ℝ (cov.hom cov J.toEndomorphism x u v) w =
      inner ℝ (J.nijenhuis x v w) (J x u) +
        mextDeriv (J.kahlerTwoForm hJ).val x ![u, v, w] -
        mextDeriv (J.kahlerTwoForm hJ).val x ![u, J x v, J x w] := by
  let A (a b c : TangentSpace I x) := inner ℝ (cov.hom cov J.toEndomorphism x a b) c
  have hanti (a b : TangentSpace I x) :
      cov.hom cov J.toEndomorphism x a (J x b) = -J x (cov.hom cov J.toEndomorphism x a b) :=
    cov.hom_apply_apply_anticomm (J.mdifferentiableAt_toEndomorphism x) J.square_neg a b
  have hboth (a b c : TangentSpace I x) : A a (J x b) (J x c) = -A a b c := by
    simp only [A, hanti, inner_neg_left, hJ]
  have hmove (a b c : TangentSpace I x) : A a b (J x c) = A a (J x b) c := by
    have h := hboth a b (J x c)
    rw [J.apply_apply] at h
    simp only [A, inner_neg_right, neg_inj] at h
    exact h.symm
  have hN : inner ℝ (J.nijenhuis x v w) (J x u) =
      A (J x v) w (J x u) - A (J x w) v (J x u) + A w v u - A v w u := by
    rw [J.nijenhuis_eq_hom_of_isTorsionFree ht]
    simp only [inner_sub_left, inner_add_left, hJ, A]
  rw [hN, J.mextDeriv_kahlerTwoForm_eq_cyclic hJ ht hm,
    J.mextDeriv_kahlerTwoForm_eq_cyclic hJ ht hm]
  -- The unexpanded pairings in the exterior-derivative terms are the trilinear function `A`.
  change 2 * A u v w =
    A (J x v) w (J x u) - A (J x w) v (J x u) + A w v u - A v w u +
      (A u v w + A v w u + A w u v) -
      (A u (J x v) (J x w) + A (J x v) (J x w) u + A (J x w) u (J x v))
  have hskew (a b c : TangentSpace I x) : A a b c = -A a c b :=
    J.inner_hom_apply_left_eq_neg_swap hJ hm x a b c
  rw [hmove (J x v) w u, hmove (J x w) v u, hboth,
    hskew (J x w) (J x v) u, hskew w v u]
  ring

/-- A torsion-free metric connection preserves an orthogonal almost complex structure if and
only if the fundamental form is closed and the Nijenhuis tensor vanishes. -/
theorem hom_eq_zero_iff_isClosed_and_nijenhuis_eq_zero
    (ht : cov.IsTorsionFree) (hm : cov.IsMetricCompatible (M := M) (V := TangentSpace I)) :
    (∀ x, cov.hom cov J.toEndomorphism x = 0) ↔
      (J.kahlerTwoForm hJ).IsClosed ∧ J.nijenhuis = 0 := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  constructor
  · intro h
    constructor
    · intro x
      apply ContinuousAlternatingMap.ext
      intro v
      have hv : v = ![v 0, v 1, v 2] := by
        funext i
        fin_cases i <;> rfl
      rw [hv, J.mextDeriv_kahlerTwoForm_eq_cyclic hJ ht hm]
      simp only [h, zero_apply, inner_zero_left, add_zero]
    · funext x
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      rw [J.nijenhuis_eq_hom_of_isTorsionFree ht]
      simp only [h, zero_apply, sub_zero, add_zero, Pi.zero_apply, map_zero]
  · rintro ⟨hc, hn⟩ x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    let w := cov.hom cov J.toEndomorphism x u v
    have h := J.two_inner_hom_eq_nijenhuis_add_mextDeriv_sub hJ ht hm x u v w
    simp only [hc x, hn, Pi.zero_apply,
      zero_apply, inner_zero_left, add_zero, sub_zero] at h
    suffices inner ℝ w w = 0 by simpa only [zero_apply] using
      (inner_self_eq_zero.mp this)
    -- The tested vector is itself the value of the covariant derivative.
    change 2 * inner ℝ w w = 0 at h
    linarith

open CovariantDerivative in
/-- **The quasi-Kähler identity on an almost Kähler manifold.** For an orthogonal smooth almost
complex structure `J` whose Kähler form `ω` is closed, the Levi-Civita derivative of `J` satisfies
`(∇_{J a} J) (J b) = -(∇_a J) b`. -/
theorem hom_apply_apply_eq_neg_of_mextDerivₗ_kahlerTwoForm_eq_zero
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJ) = 0) (x : M) (a b : TangentSpace I x) :
    (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (J x a)
        (J x b) =
      -(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x a b := by
  have hdω : mextDeriv (J.kahlerTwoForm hJ).val x = 0 := by
    have h := congrArg (fun φ : SmoothForm I M ℝ (2 + 1) ↦ φ.val x) hω
    simpa only [mextDerivₗ_apply, ZeroMemClass.coe_zero, Pi.zero_apply] using h
  exact (isMetricCompatible_leviCivitaConnection I).hom_apply_apply_eq_neg_of_mextDeriv_eq_zero
    (by simp [torsion_leviCivitaConnection_eq_zero I]) (J.mdifferentiableAt_toEndomorphism x)
    J.square_neg ((J.kahlerTwoForm hJ).mdifferentiableAt x)
    (Eventually.of_forall fun y a b ↦ kahlerTwoForm_apply_two J hJ y a b) hdω a b

open CovariantDerivative in
/-- **The quasi-Kähler identity on an almost Kähler manifold, anticommutation form.** For an
orthogonal smooth almost complex structure `J` whose Kähler form `ω` is closed, the Levi-Civita
derivative of `J` satisfies `(∇_{J a} J) b = -J ((∇_a J) b)`: it anticommutes with `J` in its
first slot, as it does in its second (`CovariantDerivative.hom_apply_apply_anticomm`). -/
theorem hom_apply_apply_anticomm_left_of_mextDerivₗ_kahlerTwoForm_eq_zero
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJ) = 0) (x : M) (a b : TangentSpace I x) :
    (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (J x a) b =
      -J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x a b) := by
  have h := J.hom_apply_apply_eq_neg_of_mextDerivₗ_kahlerTwoForm_eq_zero hJ hω x a (J x b)
  rwa [J.apply_apply, map_neg, neg_inj,
    hom_apply_apply_anticomm (J.mdifferentiableAt_toEndomorphism x) J.square_neg] at h

end Metric

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.SmoothTwoForm.Compatible

section AlmostComplex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {J : SmoothAlmostComplexStructure I M} {form : SmoothTwoForm I M}

/-- The metric induced by a compatible pair is Kähler exactly when its Levi-Civita connection
preserves the almost complex structure. -/
theorem isKahler_iff_leviCivita_hom_eq_zero (hform : form.Compatible J) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨hform.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle hform.metric
    form.IsKahler J ↔ ∀ x, (CovariantDerivative.leviCivitaConnection I M).hom
      (CovariantDerivative.leviCivitaConnection I M) J.toEndomorphism x = 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨hform.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle hform.metric
  let cov := CovariantDerivative.leviCivitaConnection I M
  have ht : cov.IsTorsionFree := by
    rw [CovariantDerivative.isTorsionFree_iff, ← CovariantDerivative.torsion_eq_zero_iff]
    exact CovariantDerivative.torsion_leviCivitaConnection_eq_zero I
  have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have hmetric := (J.hom_eq_zero_iff_isClosed_and_nijenhuis_eq_zero
    (SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hform.inner_eq_eval₂) ht hm).symm
  rw [SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq hform.inner_eq_eval₂] at hmetric
  rw [SmoothTwoForm.isKahler_iff]
  exact (and_congr_right fun _ ↦ and_iff_right hform).trans hmetric

end AlmostComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M}

/-- On a complex manifold, a compatible form is closed exactly when the Levi-Civita
connection of its metric preserves multiplication by the imaginary unit. -/
theorem isClosed_iff_leviCivita_hom_eq_zero_ofComplexManifold
    (hform : form.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hform.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hform.metric
    form.IsClosed ↔ ∀ x, (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).hom
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M)
      (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x = 0 := by
  exact (and_iff_left hform).symm.trans
    (SmoothTwoForm.isKahler_ofComplexManifold_iff.symm.trans
      hform.isKahler_iff_leviCivita_hom_eq_zero)

end TauCeti.SmoothTwoForm.Compatible
