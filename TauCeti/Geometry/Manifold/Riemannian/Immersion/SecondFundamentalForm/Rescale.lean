/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Homothety
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Norm
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Rescale

/-!
# The squared norm of the second fundamental form under rescaling

Let `f : M → N` be a map into a Riemannian manifold, `g` a metric on `M` and `u > 0` a smooth
function. The second fundamental form of `f` as a bilinear map does not involve the metric of `M`
(`TauCeti.immersionSecondFundamentalFormAt_comp_ofWithMetric`), but its Hilbert–Schmidt norm does:
an orthonormal basis of `T_x M` for `u g` is `(√(u x))⁻¹` times one for `g`, so
`|B|²_{u g} = u⁻² |B|²_g`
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

/-- **The squared norm of the second fundamental form under a conformal change of the source
metric**: `|B|²_{u g} = u⁻² |B|²_g`, on the copies of `M` carrying `u g` and `g`. -/
theorem immersionSecondFundamentalFormNormSq_rescale (f : M → N) (x : M) :
    immersionSecondFundamentalFormNormSq (I := I) cov (f ∘ ofWithMetric)
        (toWithMetric (g.rescale u hu hu_pos) x) =
      ((u x) ^ 2)⁻¹ * immersionSecondFundamentalFormNormSq (I := I) cov (f ∘ ofWithMetric)
        (toWithMetric g x) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I (toWithMetric g x))
  obtain ⟨b', hb'⟩ := exists_orthonormalBasis_rescale (hf := hu) (hf_pos := hu_pos) b
  have hs : (√(u x))⁻¹ * (√(u x))⁻¹ = (u x)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hu_pos x).le]
  rw [immersionSecondFundamentalFormNormSq_eq_sum b', immersionSecondFundamentalFormNormSq_eq_sum b,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [immersionSecondFundamentalFormAt_comp_ofWithMetric,
    immersionSecondFundamentalFormAt_comp_ofWithMetric, hb', hb', map_smul, map_smul, smul_apply,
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
  rw [immersionSecondFundamentalFormNormSq_def, immersionSecondFundamentalFormNormSq_def,
    ← sq_abs c, ← Real.norm_eq_abs]
  -- The two forms take values in the tangent spaces of `F` at `c • f x` and `f x`, which are both
  -- `F` by definition, so the multiple is taken at `f x`.
  refine Eq.trans (congrArg _ ?_) (ContinuousLinearMap.bilinearHilbertSchmidtEnergy_smul c
    (immersionSecondFundamentalFormAt (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x))
  ext v w
  exact immersionSecondFundamentalFormAt_const_smul hc v w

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
