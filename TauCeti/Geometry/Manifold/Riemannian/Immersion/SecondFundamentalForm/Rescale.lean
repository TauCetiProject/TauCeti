/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Homothety
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Norm
import TauCeti.Geometry.Manifold.Riemannian.Conformal

/-!
# The squared norm of the second fundamental form under rescaling

Let `f : M → N` be a map into a Riemannian manifold, `g` a metric on `M` and `u > 0` a smooth
function. The second fundamental form of `f` as a bilinear map does not involve the metric of `M`
(`TauCeti.immersionSecondFundamentalFormAt_comp_ofWithMetric`), but its Hilbert–Schmidt norm does: an orthonormal basis of `T_x M` for `u g` is `(√(u x))⁻¹` times
one for `g`, so `|B|²_{u g} = u⁻² |B|²_g`
(`TauCeti.immersionSecondFundamentalFormNormSq_rescale`).

For `f` with values in a Euclidean space and `c ≠ 0`, `|B^{c • f}|² = c² |B^f|²` for the same metric
on `M` (`TauCeti.immersionSecondFundamentalFormNormSq_const_smul`). The metric that `c • f` induces
from a metric `g` induced by `f` is `c² g`, and for these two metrics `|B^{c • f}|² = c⁻² |B^f|²`
(`TauCeti.immersionSecondFundamentalFormNormSq_const_smul_rescale`).

The metrics are compared on the copies `TauCeti.WithMetric` of `M`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 8.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Module
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold WithMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

section Rescale

variable {V G N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J 2 N]
  {cov : CovariantDerivative J V (TangentSpace J : N → Type _)}
  {k : ℕ∞ω} {g : ContMDiffRiemannianMetric I k E (fun y : M ↦ TangentSpace I y)}
  {u : M → ℝ} {hu : ContMDiff I 𝓘(ℝ) k u} {hu_pos : ∀ y, 0 < u y}

/-- The second fundamental form of `f` on the copy of `M` carrying a metric `g` is that of `f`, for
the same tangent vectors. -/
theorem immersionSecondFundamentalFormAt_comp_ofWithMetric (f : M → N) (x : M)
    (v w : TangentSpace I (toWithMetric g x)) :
    immersionSecondFundamentalFormAt cov (f ∘ ofWithMetric) (toWithMetric g x) v w =
      immersionSecondFundamentalFormAt cov f x (mfderiv I I ofWithMetric (toWithMetric g x) v)
        (mfderiv I I ofWithMetric (toWithMetric g x) w) := by
  by_cases hf : ContMDiffAt I J 2 f x
  · exact immersionSecondFundamentalFormAt_comp (ψ := ofWithMetric) hf
      contMDiff_ofWithMetric.contMDiffAt
      (.of_forall fun y ↦ by
        rw [mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩) v w
  · -- The composite is not `C²` either, since `f = (f ∘ ofWithMetric) ∘ toWithMetric`.
    have hf' : ¬ ContMDiffAt I J 2 (f ∘ ofWithMetric) (toWithMetric g x) := fun h ↦
      hf (h.comp x contMDiff_toWithMetric.contMDiffAt)
    rw [immersionSecondFundamentalFormAt_of_not_contMDiffAt hf',
      immersionSecondFundamentalFormAt_of_not_contMDiffAt hf]
    -- Both sides are the zero vector of the tangent space of `N` at `f x`.
    rfl

/-- **The squared norm of the second fundamental form under a conformal change of the source
metric**: `|B|²_{u g} = u⁻² |B|²_g`, on the copies of `M` carrying `u g` and `g`. -/
theorem immersionSecondFundamentalFormNormSq_rescale (f : M → N) (x : M) :
    immersionSecondFundamentalFormNormSq (I := I) cov (f ∘ ofWithMetric)
        (toWithMetric (g.rescale u hu hu_pos) x) =
      ((u x) ^ 2)⁻¹ * immersionSecondFundamentalFormNormSq (I := I) cov (f ∘ ofWithMetric)
        (toWithMetric g x) := by
  have ha : 0 < u x := hu_pos x
  set b := stdOrthonormalBasis ℝ (TangentSpace I (toWithMetric g x))
  set s := (√(u x))⁻¹
  have hs : s * s = (u x)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt ha.le]
  -- The vectors `(√(u x))⁻¹ bᵢ` form an orthonormal basis for `u g`.
  let e (i) : TangentSpace I (toWithMetric (g.rescale u hu hu_pos) x) :=
    mfderiv I I (toWithMetric (g.rescale u hu hu_pos)) x
      (s • mfderiv I I ofWithMetric (toWithMetric g x) (b i))
  have he (i) : mfderiv I I ofWithMetric (toWithMetric (g.rescale u hu hu_pos) x) (e i) =
      s • mfderiv I I ofWithMetric (toWithMetric g x) (b i) :=
    mfderiv_ofWithMetric_mfderiv_toWithMetric x _
  have hon : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_rescale, he, he, ← orthonormal_iff_ite.1 b.orthonormal i j, inner_def]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc s, hs, mul_inv_cancel_left₀ ha.ne']
  have hcard : Fintype.card (Fin (finrank ℝ (TangentSpace I (toWithMetric g x)))) =
      finrank ℝ (TangentSpace I (toWithMetric (g.rescale u hu hu_pos) x)) := Fintype.card_fin _
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range e) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  rw [immersionSecondFundamentalFormNormSq_eq_sum (OrthonormalBasis.mk hon hsp),
    immersionSecondFundamentalFormNormSq_eq_sum b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [OrthonormalBasis.coe_mk, immersionSecondFundamentalFormAt_comp_ofWithMetric,
    immersionSecondFundamentalFormAt_comp_ofWithMetric, he, he, map_smul, map_smul, smul_apply,
    smul_smul, hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]

end Rescale

section Homothety

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The squared norm of the second fundamental form under a homothety of the target**: for
`c ≠ 0`, `|B^{c • f}|² = c² |B^f|²` for the same metric on `M`. -/
theorem immersionSecondFundamentalFormNormSq_const_smul
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)] {f : M → F} {x : M} {c : ℝ} (hc : c ≠ 0) :
    immersionSecondFundamentalFormNormSq (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
        (fun y ↦ c • f y) x =
      c ^ 2 * immersionSecondFundamentalFormNormSq (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
        f x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [immersionSecondFundamentalFormNormSq_eq_sum b, immersionSecondFundamentalFormNormSq_eq_sum b,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [immersionSecondFundamentalFormAt_const_smul hc]
  -- The two sides are vectors of the tangent spaces of `F` at `c • f x` and `f x`, which are both
  -- `F` by definition, so the norm of the multiple is computed in `F`.
  have h (v : F) : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hn {y : F} (v : TangentSpace 𝓘(ℝ, F) y) : ‖v‖ = ‖NormedSpace.fromTangentSpace y v‖ :=
    norm_tangentSpace_vectorSpace
  exact (congrArg (· ^ 2) (hn _)).trans ((h _).trans (congrArg (c ^ 2 * · ^ 2) (hn _).symm))

/-- **The squared norm of the second fundamental form under a homothety.** For `c ≠ 0`, on the copy
of `M` carrying `c² g`, the metric induced by `c • f` when `f` induces `g`, the map `c • f` has
`|B|² = c⁻² |B^f|²`. -/
theorem immersionSecondFundamentalFormNormSq_const_smul_rescale {k : ℕ∞ω}
    {g : ContMDiffRiemannianMetric I k E (fun y : M ↦ TangentSpace I y)} {c : ℝ} (hc : c ≠ 0)
    (f : M → F) (x : M) :
    immersionSecondFundamentalFormNormSq (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
        ((fun y ↦ c • f y) ∘ ofWithMetric)
        (toWithMetric (g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ by positivity) x) =
      (c ^ 2)⁻¹ * immersionSecondFundamentalFormNormSq (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
        (f ∘ ofWithMetric) (toWithMetric g x) := by
  have h := immersionSecondFundamentalFormNormSq_const_smul (I := I)
    (f := f ∘ (ofWithMetric : WithMetric g → M)) (x := toWithMetric g x) hc
  rw [immersionSecondFundamentalFormNormSq_rescale]
  refine (congrArg _ h).trans ?_
  rw [← mul_assoc]
  congr 1
  field_simp

end Homothety

end TauCeti
