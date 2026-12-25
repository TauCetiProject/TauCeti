/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Trajectory
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength

/-!
# Length of negative-dual trajectories away from zeros

A lower bound `c > 0` for the norm of a one-form's metric dual bounds trajectory length by the
potential drop divided by `c`. The bound also applies to just the times spent away from zeros,
even when the trajectory returns to a critical neighborhood between those times. A compact
region disjoint from the zero locus supplies a uniform positive lower bound. On a Riemannian
covering the same constant applies to trajectories on every sheet over this region.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  §1.3, p. 212.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {α : RoughForm I M ℝ 1} {f : M → ℝ} {U : Set M} {γ : ℝ → M}
  {s T : Set ℝ} {a b c : ℝ}

/-- Let `f` be a primitive of `α` on `U` and let `γ` be a negative-dual trajectory on `s`,
where `s` contains `[a, b]` and `γ` maps `[a, b]` into `U`. Let `T` be a set of times in `(a, b)`
on which the dual norm is, at almost every time, at least `c > 0`. Then the length of `γ` over `T`
is bounded by the total potential drop over `[a, b]` divided by `c`. -/
theorem IsPrimitiveOn.setLIntegral_enorm_curveVelocity_le_of_le_norm_metricDual
    (hf : IsPrimitiveOn α f U)
    (hγ : IsMIntegralCurveOn γ (-α.metricDual) s) (hU : MapsTo γ (Icc a b) U)
    (hseg : Icc a b ⊆ s) (hTab : T ⊆ Ioo a b) (hc : 0 < c)
    (hbound : ∀ᵐ t, t ∈ T → c ≤ ‖α.metricDual (γ t)‖) :
    (∫⁻ t in T, ‖Manifold.curveVelocity I γ t‖ₑ) ≤
      ENNReal.ofReal ((f (γ a) - f (γ b)) / c) := by
  rcases lt_or_ge b a with hab | hab
  · simp [subset_empty_iff.1 (hTab.trans_eq (Ioo_eq_empty hab.not_gt))]
  have hsub : uIcc a b ⊆ Icc a b := (uIcc_of_le hab).subset
  have hi := hf.intervalIntegrable_norm_metricDual_sq (hγ.mono hseg) hU hsub
  have hint : IntegrableOn (fun t ↦ ‖α.metricDual (γ t)‖ ^ 2 / c) (Ioo a b) :=
    (hi.div_const c).1.mono_set Ioo_subset_Ioc_self
  have heq : (∫ t in Ioo a b, ‖α.metricDual (γ t)‖ ^ 2 / c) =
      (f (γ a) - f (γ b)) / c := by
    rw [integral_div]
    have he := hf.integral_norm_metricDual_sq_eq_sub (hγ.mono hseg) hU hsub
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at he
    rw [he]
  calc
    (∫⁻ t in T, ‖Manifold.curveVelocity I γ t‖ₑ) ≤
        ∫⁻ t in T, ENNReal.ofReal (‖α.metricDual (γ t)‖ ^ 2 / c) := by
      refine setLIntegral_mono_ae (hint.mono_set hTab).aemeasurable.ennreal_ofReal
        (hbound.mono fun t hb ht ↦ ?_)
      have ht' := hTab ht
      have hs : s ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht'.1 ht'.2)
        (Ioo_subset_Icc_self.trans hseg)
      have hv : Manifold.curveVelocity I γ t = -α.metricDual (γ t) := by
        rw [← Manifold.curveVelocityWithin_univ]
        exact Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (hγ.isMIntegralCurveAt hs).hasMFDerivAt.hasMFDerivWithinAt uniqueDiffWithinAt_univ
      rw [hv, eNorm_neg, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hc]
      simpa only [pow_two] using
        mul_le_mul_of_nonneg_left (hb ht) (norm_nonneg (α.metricDual (γ t)))
    _ ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (‖α.metricDual (γ t)‖ ^ 2 / c) :=
      lintegral_mono_set hTab
    _ = ENNReal.ofReal ((f (γ a) - f (γ b)) / c) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun t ↦ div_nonneg (sq_nonneg _) hc.le), heq]

/-- Let `f` be a primitive of `α` on `U` and let `γ` be a negative-dual trajectory on `s`,
where `s` contains `[a, b]` and `γ` maps `[a, b]` into `U`. If the dual norm is at least `c > 0`
at almost every time in `(a, b)`, the Riemannian path length of `γ` from `a` to `b` is bounded by
the potential drop divided by `c`. -/
theorem IsPrimitiveOn.pathELength_le_of_le_norm_metricDual
    (hf : IsPrimitiveOn α f U)
    (hγ : IsMIntegralCurveOn γ (-α.metricDual) s) (hU : MapsTo γ (Icc a b) U)
    (hseg : Icc a b ⊆ s) (hc : 0 < c)
    (hbound : ∀ᵐ t, t ∈ Ioo a b → c ≤ ‖α.metricDual (γ t)‖) :
    Manifold.pathELength I γ a b ≤ ENNReal.ofReal ((f (γ a) - f (γ b)) / c) := by
  rw [Manifold.pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo]
  exact hf.setLIntegral_enorm_curveVelocity_le_of_le_norm_metricDual hγ hU hseg
    Subset.rfl hc hbound

end TauCeti

namespace TauCeti.IsLocalRiemannianIsometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y)]
  {p : M → N} {α : RoughForm J N ℝ 1} {K : Set N}

/-- Let `p` be a local Riemannian isometry, `α` a continuous one-form on the base, whose metric
is continuous, and `K` a compact region of the base on which `α` does not vanish. There is one
constant `c > 0` such that, whenever `f` is a primitive of the pulled-back form on `U` and `γ` is a
negative-dual trajectory of it on `[a, b]` with values in `U`, the length of `γ` spent over `K` is
at most the potential drop divided by `c`. The constant is determined on the base, and the
potential drop is measured on the lift. -/
theorem exists_pos_setLIntegral_enorm_curveVelocity_le_of_isCompact
    (hp : IsLocalRiemannianIsometry I J p) (hα : IsSmoothForm J 0 α)
    (hK : IsCompact K) (hK₀ : ∀ y ∈ K, α y ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f : M → ℝ} {U : Set M},
      IsPrimitiveOn (mpullback I J p α) f U →
      ∀ {γ : ℝ → M} {a b : ℝ},
        IsMIntegralCurveOn γ (-(mpullback I J p α).metricDual) (Icc a b) →
        MapsTo γ (Icc a b) U →
        (∫⁻ t in Ioo a b ∩ (p ∘ γ) ⁻¹' K, ‖Manifold.curveVelocity I γ t‖ₑ) ≤
          ENNReal.ofReal ((f (γ a) - f (γ b)) / c) := by
  obtain ⟨c, hc, hmin⟩ := hα.exists_pos_le_norm_metricDual hK hK₀
  refine ⟨c, hc, fun {f U} hf {γ a b} hγ hU ↦ ?_⟩
  refine hf.setLIntegral_enorm_curveVelocity_le_of_le_norm_metricDual hγ hU
    Subset.rfl inter_subset_left hc (ae_of_all _ fun t ht ↦ ?_)
  have hd := hp.norm_mfderiv (γ t) ((mpullback I J p α).metricDual (γ t))
  rw [hp.mfderiv_metricDual_mpullback] at hd
  rw [← hd]
  exact hmin _ ht.2

end TauCeti.IsLocalRiemannianIsometry
