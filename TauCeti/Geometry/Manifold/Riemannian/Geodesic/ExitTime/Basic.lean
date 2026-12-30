/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Orientation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic

/-!
# The exit time of a geodesic

For a tangent vector `z = (x, v)` of a Riemannian manifold `M`, possibly with boundary, the exit
time `τ(x, v) ∈ [0, ∞]` is the supremum of the `T > 0` such that some geodesic of `M` on the closed
interval `[0, T]` starts at `x` with velocity `v`, and `0` when there is none
(`TauCeti.Manifold.exitTime`). The velocity at `0` is the one-sided derivative within `[0, T]`.
On a manifold with boundary, a geodesic which reaches the boundary need not continue, so `τ` is
finite in general; it is the time at which the geodesic issuing from `(x, v)` leaves `M`. The exit
time is the basic invariant of the geodesics of a compact manifold with strictly convex boundary:
the scattering relation and the lens data of such a manifold are read off at the exit time.

The definition uses the geodesics of `M` itself, with the Levi-Civita connection at boundary
points, and no ambient manifold, so the exit time is intrinsic: a Riemannian isometry preserves
it.

## Main results

* `TauCeti.Manifold.ofReal_le_exitTime`, `TauCeti.Manifold.exitTime_le_iff` and
  `TauCeti.Manifold.exists_isGeodesicCurveOnFrom_Icc_of_ofReal_lt_exitTime`: a geodesic on `[0, T]`
  bounds the exit time from below, the exit time is the least such bound, and conversely a
  geodesic exists on `[0, T]` for every `0 < T < τ`.
* `TauCeti.Manifold.exitTime_pos_iff` and `TauCeti.Manifold.exitTime_eq_top_iff`: the exit time is
  positive when some geodesic is defined on a nondegenerate interval `[0, T]`, and infinite when
  one is defined on `[0, T]` for every `T > 0`.
* `TauCeti.Manifold.exitTime_mk_zero`: the zero vector has infinite exit time, by the constant
  geodesic.
* `TauCeti.Manifold.exitTime_mk_smul`: homogeneity, `τ(x, a v) = τ(x, v) / a` for `a > 0`.
* `TauCeti.RiemannianIsometry.exitTime_tangentMap`: a Riemannian isometry preserves the exit time.
* `TauCeti.Manifold.exitTime_eq_zero_of_isOutwardPointing`: on a manifold modelled on the
  half-space, an outward vector at a boundary point has exit time `0`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Definition 3.1.1 and Section 3.1.
-/

public section

open Bundle Set
open scoped ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **exit time** `τ(x, v) ∈ [0, ∞]` of a tangent vector `z = (x, v)`: the supremum of the
`T > 0` such that some geodesic of `M` on `[0, T]` starts at `x` with velocity `v`, the velocity
at `0` being taken within `[0, T]`, and `0` when there is none. A geodesic is only required on
the closed interval, so on a manifold with boundary it may end on the boundary.

Only `T > 0` contribute: for `T < 0` the interval `[0, T]` does not contain `0`, for `T = 0` it
is a point, which has no unique derivatives, and `ENNReal.ofReal T = 0` there anyway. -/
def exitTime (z : TangentBundle I M) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : ∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd), ENNReal.ofReal T

/-- The exit time is the supremum of the `T` for which a geodesic on `[0, T]` with initial data
`z` exists. This restates the definition, whose body is not exposed across the module boundary. -/
theorem exitTime_def (z : TangentBundle I M) :
    exitTime I z = ⨆ (T : ℝ) (_ : ∃ γ : ℝ → M,
      IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd), ENNReal.ofReal T :=
  (rfl)

variable {z : TangentBundle I M} {γ : ℝ → M} {T : ℝ}

/-- A geodesic on `[0, T]` with initial data `z` bounds the exit time of `z` from below. -/
theorem ofReal_le_exitTime (h : IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd) :
    ENNReal.ofReal T ≤ exitTime I z := by
  rw [exitTime_def]
  exact le_iSup₂_of_le T ⟨γ, h⟩ le_rfl

/-- The exit time is at most `c` exactly when every geodesic with initial data `z` on a
nondegenerate interval `[0, T]` has `T ≤ c`. -/
theorem exitTime_le_iff {c : ℝ≥0∞} :
    exitTime I z ≤ c ↔
      ∀ T > 0, ∀ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd →
        ENNReal.ofReal T ≤ c := by
  refine ⟨fun h T _ γ hγ ↦ (ofReal_le_exitTime hγ).trans h, fun h ↦ ?_⟩
  rw [exitTime_def]
  refine iSup₂_le fun T ⟨γ, hγ⟩ ↦ ?_
  rcases le_or_gt T 0 with hT | hT
  · simp [ENNReal.ofReal_of_nonpos hT]
  · exact h T hT γ hγ

/-- Below the exit time, the geodesic is defined: for `0 < T` with `T < τ(z)` there is a
geodesic on `[0, T]` with initial data `z`. -/
theorem exists_isGeodesicCurveOnFrom_Icc_of_ofReal_lt_exitTime (hT : 0 < T)
    (h : ENNReal.ofReal T < exitTime I z) :
    ∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd := by
  obtain ⟨T', h'⟩ := lt_iSup_iff.1 h
  obtain ⟨⟨γ, hγ⟩, hlt⟩ := lt_iSup_iff.1 h'
  have hTT' : T < T' := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1
  exact ⟨γ, hγ.mono (uniqueDiffOn_Icc hT) (Icc_subset_Icc_right hTT'.le) ⟨le_rfl, hT.le⟩⟩

/-- The exit time is positive exactly when some geodesic with initial data `z` is defined on a
nondegenerate interval `[0, T]`. -/
theorem exitTime_pos_iff :
    0 < exitTime I z ↔
      ∃ T > 0, ∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd := by
  refine ⟨fun h ↦ ?_, fun ⟨T, hT, γ, hγ⟩ ↦ (ENNReal.ofReal_pos.2 hT).trans_le
    (ofReal_le_exitTime hγ)⟩
  obtain ⟨T, h'⟩ := lt_iSup_iff.1 h
  obtain ⟨hγ, hlt⟩ := lt_iSup_iff.1 h'
  exact ⟨T, ENNReal.ofReal_pos.1 hlt, hγ⟩

/-- The exit time vanishes exactly when no geodesic with initial data `z` is defined on a
nondegenerate interval `[0, T]`. -/
theorem exitTime_eq_zero_iff :
    exitTime I z = 0 ↔
      ∀ T > 0, ∀ γ : ℝ → M, ¬ IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd := by
  rw [← nonpos_iff_eq_zero, ← not_lt, exitTime_pos_iff]
  simp only [gt_iff_lt, not_exists, not_and]

/-- The exit time is infinite exactly when a geodesic with initial data `z` is defined on `[0, T]`
for every `T > 0`. -/
theorem exitTime_eq_top_iff :
    exitTime I z = ⊤ ↔
      ∀ T > 0, ∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd := by
  refine ⟨fun h T hT ↦ exists_isGeodesicCurveOnFrom_Icc_of_ofReal_lt_exitTime hT
    (h ▸ ENNReal.ofReal_lt_top), fun h ↦ ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := h (r + 1) (by positivity)
  calc (r : ℝ≥0∞) ≤ ENNReal.ofReal (r + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ exitTime I z := ofReal_le_exitTime hγ

/-- The zero vector has infinite exit time: the constant curve is a geodesic with zero initial
velocity on every interval. -/
@[simp]
theorem exitTime_mk_zero (x : M) : exitTime I (TotalSpace.mk' E x (0 : TangentSpace I x)) = ⊤ := by
  refine exitTime_eq_top_iff.2 fun T hT ↦
    ⟨fun _ ↦ x, isGeodesicCurveOn_const (uniqueDiffOn_Icc hT) x, ⟨le_rfl, hT.le⟩, by simp⟩

/-- Rescaling the velocity of a geodesic on `[0, T]` by `a > 0` gives a geodesic on `[0, T / a]`
with the same initial point. -/
private theorem exists_isGeodesicCurveOnFrom_Icc_div_smul {p : M} {v : TangentSpace I p} {a : ℝ}
    (ha : 0 < a) (hT : 0 < T) (h : IsGeodesicCurveOnFrom I γ (Icc 0 T) p v) :
    IsGeodesicCurveOnFrom I (γ ∘ fun t ↦ a * t) (Icc 0 (T / a)) p (a • v) := by
  refine h.comp_mul_left a (uniqueDiffOn_Icc (div_pos hT ha)) (fun t ht ↦ ?_)
    ⟨le_rfl, by positivity⟩
  have : a * t ≤ T := by rw [← le_div_iff₀' ha]; exact ht.2
  exact ⟨mul_nonneg ha.le ht.1, this⟩

/-- **Homogeneity of the exit time.** Multiplying the velocity by `a > 0` divides the exit time
by `a`: `τ(x, a v) = τ(x, v) / a`. -/
theorem exitTime_mk_smul {a : ℝ} (ha : 0 < a) :
    exitTime I (TotalSpace.mk' E z.proj (a • z.snd)) = exitTime I z / ENNReal.ofReal a := by
  refine le_antisymm (exitTime_le_iff.2 fun T hT γ hγ ↦ ?_)
    (ENNReal.div_le_of_le_mul (exitTime_le_iff.2 fun T hT γ hγ ↦ ?_))
  · -- A geodesic for `a v` on `[0, T]` gives one for `v` on `[0, T a]`.
    have h := exists_isGeodesicCurveOnFrom_Icc_div_smul (inv_pos.2 ha) hT hγ
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, div_inv_eq_mul] at h
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ha).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hT.le]
    exact ofReal_le_exitTime h
  · -- A geodesic for `v` on `[0, T]` gives one for `a v` on `[0, T / a]`.
    rw [← div_mul_cancel₀ T ha.ne', ENNReal.ofReal_mul (div_pos hT ha).le]
    exact mul_le_mul_left
      (ofReal_le_exitTime (exists_isGeodesicCurveOnFrom_Icc_div_smul ha hT hγ)) _

end TauCeti.Manifold

namespace TauCeti.RiemannianIsometry

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **The exit time is intrinsic.** A Riemannian isometry `Φ` preserves exit times:
`τ(Φ x, dΦ v) = τ(x, v)`. -/
@[simp]
theorem exitTime_tangentMap (Φ : RiemannianIsometry I J M N) (z : TangentBundle I M) :
    exitTime J (tangentMap I J Φ z) = exitTime I z := by
  have key (T : ℝ) : (∃ γ' : ℝ → N, IsGeodesicCurveOnFrom J γ' (Icc 0 T) (Φ z.proj)
      (mfderiv I J Φ z.proj z.snd)) ↔
      ∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc 0 T) z.proj z.snd := by
    refine ⟨fun ⟨γ', h⟩ ↦ ⟨Φ.symm ∘ γ', Φ.isGeodesicCurveOnFrom_comp_iff.1 ?_⟩,
      fun ⟨γ, h⟩ ↦ ⟨Φ ∘ γ, Φ.isGeodesicCurveOnFrom_comp_iff.2 h⟩⟩
    have hγ' : Φ ∘ Φ.symm ∘ γ' = γ' := funext fun t ↦ Φ.apply_symm_apply (γ' t)
    rwa [hγ']
  simp only [exitTime_def, tangentMap_proj]
  exact iSup_congr fun T ↦ iSup_congr_Prop (key T) fun _ ↦ rfl

end TauCeti.RiemannianIsometry

namespace TauCeti.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- **No geodesic leaves in an outward direction.** On a manifold modelled on the half-space, an
outward tangent vector at a boundary point has exit time `0`: a curve on `[0, T]` starting at a
boundary point has an inward or tangent one-sided velocity at `0`. -/
theorem exitTime_eq_zero_of_isOutwardPointing {z : TangentBundle (𝓡∂ (n + 1)) M}
    (hz : IsOutwardPointing z.proj z.snd) : exitTime (𝓡∂ (n + 1)) z = 0 := by
  obtain ⟨p, v⟩ := z
  refine exitTime_eq_zero_iff.2 fun T hT γ hγ ↦ ?_
  have hp : γ 0 = p := hγ.base_eq
  subst hp
  have hv : curveVelocityWithin (𝓡∂ (n + 1)) γ (Icc 0 T) 0 = v := eq_of_heq hγ.velocity_heq
  -- The velocity within `[0, T]` is the velocity within `[0, ∞)`, which is not outward.
  have hd : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ (n + 1)) γ (Ici 0) 0 :=
    (hγ.isGeodesicCurveOn.mdifferentiableOn 0 hγ.zero_mem).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hT)
  rw [curveVelocityWithin_subset Icc_subset_Ici_self
    (uniqueDiffOn_Icc hT 0 hγ.zero_mem) hd] at hv
  exact not_isOutwardPointing_curveVelocityWithin_Ici γ 0 (hv ▸ hz)

end TauCeti.Manifold
