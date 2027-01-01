/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature

/-!
# The Maurer–Cartan equation

The left Maurer–Cartan form `θ` of a Lie group `G` (`TauCeti.leftMaurerCartanForm`), with values in
the Lie algebra `𝔤 = T₁G`, satisfies the **Maurer–Cartan equation**

`dθ + ½ [θ ∧ θ] = 0`, that is `dθ (v, w) = -[θ v, θ w]`

(`TauCeti.mextDeriv_leftMaurerCartanForm_apply`). Here `[θ ∧ θ] (v, w) = [θ v, θ w] - [θ w, θ v]
= 2 [θ v, θ w]`, the determinant-style normalization of the wedge product used by
`TauCeti.gaugeCurvature`. In that language the equation says that `θ`, the connection form of `G`
regarded as a principal bundle over a point, is flat: its curvature `F_θ = dθ + ½ [θ ∧ θ]` vanishes
(`TauCeti.gaugeCurvature_leftMaurerCartanForm`).

The equation is the degree-one case of the formula `d (α^L) = (d_CE α)^L` for left-invariant forms
(`TauCeti.mextDeriv_leftInvariantForm`). The form `θ` is the left-invariant extension of the
identity of `𝔤` (`TauCeti.leftMaurerCartanForm_def`), and the Chevalley–Eilenberg differential of
a one-form `α` with trivial coefficients is `(d_CE α) (ξ, η) = -α [ξ, η]`. So on left-invariant
vector fields `dθ (ξ^L, η^L) = -[ξ, η]`
(`TauCeti.mextDeriv_leftMaurerCartanForm_apply_mulInvariantVectorField`), and the values of
left-invariant vector fields at a point exhaust its tangent space.

Pullback commutes with the curvature, so the pullback `u^* θ` of the Maurer–Cartan form by any
smooth map `u : M → G` is flat as well (`TauCeti.gaugeCurvature_mpullback_leftMaurerCartanForm`).
On the trivial bundle `M × G` this makes the connection form `pr₂^* θ` flat, and it shows that a
gauge transformation `u`, which carries the trivial potential `0` to `u^* θ = u⁻¹ du`, produces
again a flat potential.

## Main results

* `TauCeti.mextDeriv_leftMaurerCartanForm_apply_mulInvariantVectorField`:
  `dθ (ξ^L, η^L) = -[ξ, η]` on left-invariant vector fields.
* `TauCeti.mextDeriv_leftMaurerCartanForm_apply`: the Maurer–Cartan equation
  `dθ (v, w) = -[θ v, θ w]`.
* `TauCeti.mextDeriv_rightMaurerCartanForm_apply`: the equation `dθ_R (v, w) = [θ_R v, θ_R w]` for
  the right Maurer–Cartan form.
* `TauCeti.gaugeCurvature_leftMaurerCartanForm`: the curvature `dθ + ½ [θ ∧ θ]` of the Maurer–Cartan
  form vanishes.
* `TauCeti.gaugeCurvature_mpullback_leftMaurerCartanForm`: the pullback `u^* θ` by a smooth map
  into `G` is flat.
* `TauCeti.gaugeCurvature_neg_rightMaurerCartanForm`: the form `-θ_R` is flat, for the right
  Maurer–Cartan form `θ_R`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §4 (the equation of Maurer–Cartan).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equation (1.5).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **The Maurer–Cartan equation on left-invariant vector fields.** The exterior derivative of the
left Maurer–Cartan form on the left-invariant vector fields of `ξ` and `η` is `-[ξ, η]`. The
negation is taken in the model space `E`, where the form takes its values, so the right-hand side
combines with other `E`-valued expressions. -/
@[simp]
theorem mextDeriv_leftMaurerCartanForm_apply_mulInvariantVectorField (ξ η : GroupLieAlgebra I G)
    (g : G) :
    mextDeriv (leftMaurerCartanForm I G).val g
        ![mulInvariantVectorField ξ g, mulInvariantVectorField η g] =
      Neg.neg (α := E) (⁅ξ, η⁆ : GroupLieAlgebra I G) := by
  have hX : ![mulInvariantVectorField ξ g, mulInvariantVectorField η g] =
      fun i ↦ mulInvariantVectorField (![ξ, η] i) g := by
    ext i
    fin_cases i <;> rfl
  rw [leftMaurerCartanForm_def, leftInvariantSmoothForm_val, mextDeriv_leftInvariantForm, hX,
    leftInvariantForm_apply_mulInvariantVectorField, LieModule.Cohomology.trivialD_succ_apply]
  -- The Chevalley–Eilenberg sum has the single term `(-1) • id (![⁅ξ, η⁆])`, and the identity of
  -- the Lie algebra returns its argument (`TauCeti.ofSubsingleton_id_apply`).
  simpa [-lie_skew] using congrArg Neg.neg (ofSubsingleton_id_apply I G ![⁅ξ, η⁆])

variable {β : E →L[ℝ] E →L[ℝ] E}

/-- **The Maurer–Cartan equation** `dθ + ½ [θ ∧ θ] = 0`: for the bracket `β` of the Lie algebra,
the exterior derivative of the left Maurer–Cartan form is `dθ (v, w) = -[θ v, θ w]`. -/
theorem mextDeriv_leftMaurerCartanForm_apply (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (g : G) (v w : TangentSpace I g) :
    mextDeriv (leftMaurerCartanForm I G).val g ![v, w] =
      -β ((leftMaurerCartanForm I G).val g ![v]) ((leftMaurerCartanForm I G).val g ![w]) := by
  obtain ⟨ξ, rfl⟩ := exists_mulInvariantVectorField_eq (I := I) (G := G) (g := g) v
  obtain ⟨η, rfl⟩ := exists_mulInvariantVectorField_eq (I := I) (G := G) (g := g) w
  rw [mextDeriv_leftMaurerCartanForm_apply_mulInvariantVectorField,
    leftMaurerCartanForm_apply_mulInvariantVectorField,
    leftMaurerCartanForm_apply_mulInvariantVectorField, hβ]

/-- **The Maurer–Cartan equation for the right Maurer–Cartan form**: for the bracket `β` of the Lie
algebra, `dθ_R (v, w) = [θ_R v, θ_R w]`. The sign is opposite to that of the left form, since `-θ_R`
is the pullback of `θ` along the inversion. -/
theorem mextDeriv_rightMaurerCartanForm_apply (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (g : G) (v w : TangentSpace I g) :
    mextDeriv (rightMaurerCartanForm I G).val g ![v, w] =
      β ((rightMaurerCartanForm I G).val g ![v]) ((rightMaurerCartanForm I G).val g ![w]) := by
  have hinv (v : TangentSpace I g) : (leftMaurerCartanForm I G).val g⁻¹
      ![mfderiv I I (fun x : G ↦ x⁻¹) g v] =
        Neg.neg (α := E) ((rightMaurerCartanForm I G).val g ![v]) := by
    have h := congrArg (fun φ : SmoothForm I G E 1 ↦ φ.val g ![v]) (neg_rightMaurerCartanForm I G)
    exact (SmoothForm.mpullback_apply_one _ _ _ g v).symm.trans h.symm
  have h := congrArg (fun φ : SmoothForm I G E 2 ↦ φ.val g ![v, w])
    (congrArg (mextDerivₗ I 1) (rightMaurerCartanForm_def I G))
  rw [map_neg, SmoothForm.mextDerivₗ_mpullback] at h
  rw [← mextDerivₗ_apply]
  refine h.trans ((congrArg (Neg.neg (α := E))
    ((congrArg (fun φ : RoughForm I G E 2 ↦ φ g ![v, w]) (SmoothForm.coe_mpullback _ _ _)).trans
      (mpullback_apply_pair _ _ g v w))).trans ?_)
  rw [mextDerivₗ_apply, mextDeriv_leftMaurerCartanForm_apply hβ, hinv, hinv]
  simp

/-- **The Maurer–Cartan form is flat.** For the bracket `β` of the Lie algebra, the curvature
`F_θ = dθ + ½ [θ ∧ θ]` of the left Maurer–Cartan form vanishes. -/
theorem gaugeCurvature_leftMaurerCartanForm (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) :
    gaugeCurvature β (leftMaurerCartanForm I G) = 0 := by
  refine SmoothBundleForm.ext_eval₂ fun g v w ↦ ?_
  have hskew (a b : GroupLieAlgebra I G) : β a b = -β b a := by
    rw [hβ a b, hβ b a]
    exact (lie_skew a b).symm
  rw [SmoothBundleForm.eval₂_zero, SmoothBundleForm.eval₂_apply, gaugeCurvature_val β hskew,
    mextDeriv_leftMaurerCartanForm_apply hβ, neg_add_cancel]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 2 M]

/-- **Pure gauge potentials are flat.** For a smooth map `u : M → G`, the pullback `u^* θ` of the
left Maurer–Cartan form, which is `u⁻¹ du` for a matrix group, has vanishing curvature
`d(u^* θ) + ½ [u^* θ ∧ u^* θ] = 0`. -/
theorem gaugeCurvature_mpullback_leftMaurerCartanForm
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) {u : M → G} (hu : ContMDiff IM I ∞ u) :
    gaugeCurvature β (SmoothForm.mpullback u hu (leftMaurerCartanForm I G)) = 0 := by
  rw [← mpullback_gaugeCurvature, gaugeCurvature_leftMaurerCartanForm hβ, map_zero]

/-- **The form `-θ_R` is flat**, for the right Maurer–Cartan form `θ_R`: it is the pullback of the
left Maurer–Cartan form along the inversion. -/
theorem gaugeCurvature_neg_rightMaurerCartanForm
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) :
    gaugeCurvature β (-rightMaurerCartanForm I G) = 0 := by
  rw [neg_rightMaurerCartanForm, gaugeCurvature_mpullback_leftMaurerCartanForm hβ]

end TauCeti
