/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Uniqueness of the splitting for a hyperbolic diffeomorphism

The forward derivative orbit of a stable vector converges to zero. Conversely, boundedness
of that orbit forces the unstable component to vanish. Applying the same argument to the
inverse diffeomorphism characterizes the unstable spaces. The characterizations determine
the two tangent subspaces independently of the decay constants.
-/

public section

open Bundle Filter Function Set
open scoped Manifold Topology

namespace TauCeti.HyperbolicSplitting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

private theorem mapsTo_pow (hf : MapsTo f Λ Λ) (n : ℕ) : MapsTo (f ^ n) Λ Λ := by
  rw [Diffeomorph.coe_pow]
  exact hf.iterate n

private theorem map_family_pow (hf : MapsTo f Λ Λ)
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hV : ∀ x : Λ, (V x).map (mfderiv I I f x).toLinearMap = V ⟨f x, hf x.property⟩)
    (x : Λ) (n : ℕ) :
    (V x).map (mfderiv I I (f ^ n) x).toLinearMap = V ⟨(f ^ n) x, mapsTo_pow hf n x.property⟩ := by
  induction n with
  | zero =>
    conv_lhs => rw [pow_zero, Diffeomorph.coe_one, mfderiv_id]
    change (V x).map (LinearMap.id : TangentSpace I (x : M) →ₗ[ℝ] TangentSpace I (x : M)) = V x
    exact Submodule.map_id (p := V x)
  | succ n ih =>
    let y : Λ := ⟨(f ^ n) x, mapsTo_pow hf n x.property⟩
    have he : (⟨(f ^ (n + 1)) x, mapsTo_pow hf (n + 1) x.property⟩ : Λ) =
        ⟨f y, hf y.property⟩ := Subtype.ext (by simp [pow_succ', y])
    rw [he]
    conv_lhs => rw [pow_succ', Diffeomorph.coe_mul, f.mfderiv_diffeomorph_comp (by simp),
      ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, ih]
    exact hV y

private theorem coe_symm_pow (f : M ≃ₘ^1⟮I, I⟯ M) (n : ℕ) :
    ⇑(f ^ n).symm = (⇑f.symm)^[n] := by
  change ⇑((f ^ n)⁻¹) = _
  rw [← inv_pow, Diffeomorph.inv_def, Diffeomorph.coe_pow]

private theorem map_symm_family (hf : MapsTo f Λ Λ) (hf' : MapsTo f.symm Λ Λ)
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hV : ∀ x : Λ, (V x).map (mfderiv I I f x).toLinearMap = V ⟨f x, hf x.property⟩)
    (x : Λ) :
    (V x).map (mfderiv I I f.symm x).toLinearMap = V ⟨f.symm x, hf' x.property⟩ := by
  let y : Λ := ⟨f.symm x, hf' x.property⟩
  have hxy : (⟨f y, hf y.property⟩ : Λ) = x := Subtype.ext (f.apply_symm_apply _)
  let W (z : Λ) : Submodule ℝ (TangentSpace I (x : M)) := V z
  have hmap : (V y).map (mfderiv I I f y).toLinearMap = V x :=
    (hV y).trans (congrArg W hxy)
  let forward : TangentSpace I (y : M) →ₗ[ℝ] TangentSpace I (x : M) :=
    (mfderiv I I f y).toLinearMap
  let backward : TangentSpace I (x : M) →ₗ[ℝ] TangentSpace I (y : M) :=
    (mfderiv I I f.symm x).toLinearMap
  have hid : backward.comp forward = LinearMap.id := by
    ext v
    have he := f.mfderiv_symm_apply_mfderiv_apply (by simp) (y : M) v
    change mfderiv I I f.symm (f (f.symm x)) (mfderiv I I f y v) = v at he
    rw [f.apply_symm_apply] at he
    exact he
  change (V x).map backward = V y
  calc
    _ = ((V y).map forward).map backward :=
      congrArg (fun U : Submodule ℝ (TangentSpace I (x : M)) ↦ U.map backward) hmap.symm
    _ = (V y).map (backward.comp forward) := (Submodule.map_comp _ _ _).symm
    _ = _ := by rw [hid, Submodule.map_id]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  (S : HyperbolicSplitting I f Λ)

/-- Every stable vector decays under forward iteration of the derivative. -/
theorem tendsto_norm_mfderiv_iterate_of_mem_stable (x : Λ) {v : TangentSpace I (x : M)}
    (hv : v ∈ S.stable x) :
    Tendsto (fun n : ℕ ↦ ‖mfderiv I I (⇑f)^[n] x v‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ S.C * S.rate ^ n * ‖v‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one S.rate_pos.le S.rate_lt_one).const_mul
        S.C).mul_const ‖v‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ S.norm_stable_le x n v hv) hlim

/-- A vector is stable exactly when its forward derivative orbit has bounded norm. -/
theorem mem_stable_iff_exists_bound_norm_mfderiv_iterate (x : Λ) (v : TangentSpace I (x : M)) :
    v ∈ S.stable x ↔ ∃ B : ℝ, ∀ n : ℕ, ‖mfderiv I I (⇑f)^[n] x v‖ ≤ B := by
  constructor
  · intro hv
    refine ⟨S.C * ‖v‖, fun n ↦ (S.norm_stable_le x n v hv).trans ?_⟩
    have hpow := pow_le_one₀ S.rate_pos.le S.rate_lt_one.le (n := n)
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow S.C_pos.le) (norm_nonneg _)
  · rintro ⟨B, hB⟩
    have htop : v ∈ S.stable x ⊔ S.unstable x := (S.isCompl x).sup_eq_top ▸ Submodule.mem_top
    obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp htop
    suffices hu0 : u = 0 by simpa only [hu0, add_zero] using hs
    have huBound (n : ℕ) : ‖mfderiv I I (f ^ n) x u‖ ≤ B + S.C * ‖s‖ := by
      calc
        _ = ‖mfderiv I I (f ^ n) x (s + u) - mfderiv I I (f ^ n) x s‖ := by simp
        _ ≤ ‖mfderiv I I (f ^ n) x (s + u)‖ + ‖mfderiv I I (f ^ n) x s‖ := norm_sub_le _ _
        _ ≤ B + S.C * ‖s‖ := by
          rw [Diffeomorph.coe_pow]
          refine add_le_add (hB n) ((S.norm_stable_le x n s hs).trans ?_)
          have hpow := pow_le_one₀ S.rate_pos.le S.rate_lt_one.le (n := n)
          exact mul_le_mul_of_nonneg_right
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow S.C_pos.le)
            (norm_nonneg _)
    have hgrow (n : ℕ) : ‖u‖ ≤ S.C * S.rate ^ n * (B + S.C * ‖s‖) := by
      let y : Λ := ⟨(f ^ n) x, mapsTo_pow S.mapsTo n x.property⟩
      have hm : mfderiv I I (f ^ n) x u ∈ S.unstable y := by
        rw [← map_family_pow S.mapsTo S.unstable S.map_unstable x n]
        exact Submodule.mem_map_of_mem hu
      have h := S.norm_unstable_le y n (mfderiv I I (f ^ n) x u) hm
      rw [← coe_symm_pow f n] at h
      have hinv := (f ^ n).mfderiv_symm_apply_mfderiv_apply (by simp) (x : M) u
      have hnorm :
          ‖mfderiv I I (f ^ n).symm y (mfderiv I I (f ^ n) x u)‖ = ‖u‖ := by
        have hlen := congrArg (fun w : TangentSpace I ((f ^ n).symm ((f ^ n) x)) ↦ ‖w‖) hinv
        have hbase := congrArg (fun q : M ↦ @norm (TangentSpace I q) inferInstance u)
          ((f ^ n).symm_apply_apply x)
        exact hlen.trans hbase
      exact hnorm.symm.le.trans (h.trans (mul_le_mul_of_nonneg_left (huBound n)
        (mul_nonneg S.C_pos.le (pow_nonneg S.rate_pos.le n))))
    have hlim : Tendsto (fun n : ℕ ↦ S.C * S.rate ^ n * (B + S.C * ‖s‖)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one S.rate_pos.le S.rate_lt_one).const_mul
          S.C).mul_const (B + S.C * ‖s‖)
    exact norm_le_zero_iff.mp (ge_of_tendsto' hlim hgrow)

/-- A vector is stable exactly when the norm of its forward derivative orbit tends to zero. -/
theorem mem_stable_iff_tendsto_norm_mfderiv_iterate (x : Λ) (v : TangentSpace I (x : M)) :
    v ∈ S.stable x ↔ Tendsto (fun n : ℕ ↦ ‖mfderiv I I (⇑f)^[n] x v‖) atTop (𝓝 0) := by
  refine ⟨S.tendsto_norm_mfderiv_iterate_of_mem_stable x, fun h ↦ ?_⟩
  have hb := (Metric.isBounded_range_of_tendsto _ h).bddAbove
  obtain ⟨B, hB⟩ := hb
  exact (S.mem_stable_iff_exists_bound_norm_mfderiv_iterate x v).mpr
    ⟨B, fun n ↦ hB (mem_range_self n)⟩

/-- Stable subspaces of two splittings agree at a point common to their domains. -/
theorem stable_eq_at {Λ' : Set M} (T : HyperbolicSplitting I f Λ')
    {x : M} (hx : x ∈ Λ) (hx' : x ∈ Λ') :
    S.stable ⟨x, hx⟩ = T.stable ⟨x, hx'⟩ := by
  ext v
  exact (S.mem_stable_iff_exists_bound_norm_mfderiv_iterate ⟨x, hx⟩ v).trans
    (T.mem_stable_iff_exists_bound_norm_mfderiv_iterate ⟨x, hx'⟩ v).symm

/-- Two splittings of a diffeomorphism over the same set have identical stable subspaces. -/
theorem stable_eq (T : HyperbolicSplitting I f Λ) : S.stable = T.stable := by
  funext x
  exact S.stable_eq_at T x.property x.property

/-- A splitting for the inverse diffeomorphism, with its stable and unstable directions swapped. -/
noncomputable def symm (hf : MapsTo f.symm Λ Λ) : HyperbolicSplitting I f.symm Λ where
  C := S.C
  rate := S.rate
  stable := S.unstable
  unstable := S.stable
  mapsTo := hf
  C_pos := S.C_pos
  rate_pos := S.rate_pos
  rate_lt_one := S.rate_lt_one
  isCompl x := (S.isCompl x).symm
  map_stable := map_symm_family S.mapsTo hf S.unstable S.map_unstable
  map_unstable := map_symm_family S.mapsTo hf S.stable S.map_stable
  norm_stable_le := S.norm_unstable_le
  norm_unstable_le := S.norm_stable_le

/-- A vector is unstable exactly when its backward derivative orbit has bounded norm. -/
theorem mem_unstable_iff_exists_bound_norm_mfderiv_iterate
    (hf : MapsTo f.symm Λ Λ) (x : Λ) (v : TangentSpace I (x : M)) :
    v ∈ S.unstable x ↔ ∃ B : ℝ, ∀ n : ℕ, ‖mfderiv I I (⇑f.symm)^[n] x v‖ ≤ B :=
  (S.symm hf).mem_stable_iff_exists_bound_norm_mfderiv_iterate x v

/-- A vector is unstable exactly when the norm of its backward derivative orbit tends to zero. -/
theorem mem_unstable_iff_tendsto_norm_mfderiv_iterate
    (hf : MapsTo f.symm Λ Λ) (x : Λ) (v : TangentSpace I (x : M)) :
    v ∈ S.unstable x ↔ Tendsto (fun n : ℕ ↦ ‖mfderiv I I (⇑f.symm)^[n] x v‖) atTop (𝓝 0) :=
  (S.symm hf).mem_stable_iff_tendsto_norm_mfderiv_iterate x v

/-- Unstable subspaces of two splittings agree at a point common to their backward-invariant
domains. -/
theorem unstable_eq_at {Λ' : Set M} (T : HyperbolicSplitting I f Λ')
    (hf : MapsTo f.symm Λ Λ) (hf' : MapsTo f.symm Λ' Λ') {x : M}
    (hx : x ∈ Λ) (hx' : x ∈ Λ') :
    S.unstable ⟨x, hx⟩ = T.unstable ⟨x, hx'⟩ :=
  (S.symm hf).stable_eq_at (T.symm hf') hx hx'

/-- Two splittings over an invariant set have identical unstable subspaces. -/
theorem unstable_eq (T : HyperbolicSplitting I f Λ) (hf : MapsTo f.symm Λ Λ) :
    S.unstable = T.unstable :=
  (S.symm hf).stable_eq (T.symm hf)

end TauCeti.HyperbolicSplitting
