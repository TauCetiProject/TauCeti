/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
public import TauCeti.Geometry.Diffeomorphism.Group
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Uniqueness of the splitting for a hyperbolic diffeomorphism

The forward derivative orbit of a stable vector converges to zero. Conversely, boundedness
of that orbit forces the unstable component to vanish. Applying the same argument to the
inverse diffeomorphism characterizes the unstable spaces. The characterizations determine
the two tangent subspaces independently of the decay constants. A tangent vector whose forward
and backward derivative orbits are both bounded is therefore zero
(`TauCeti.HyperbolicSplitting.eq_zero_of_forall_norm_mfderiv_iterate_le`,
`TauCeti.IsHyperbolicSet.eq_zero_of_forall_norm_mfderiv_iterate_le`).

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press (1995), §6.4.
-/

public section

open Bundle Filter Function Set
open scoped Manifold Topology

namespace TauCeti

namespace HyperbolicSplitting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

private theorem map_family_pow (hf : MapsTo f Λ Λ)
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hV : ∀ x : Λ, (V x).map (mfderiv I I f x).toLinearMap = V ⟨f x, hf x.property⟩)
    (x : Λ) (n : ℕ) :
    (V x).map (mfderiv I I (f ^ n) x).toLinearMap =
      V ⟨(f ^ n) x, Diffeomorph.mapsTo_pow hf n x.property⟩ := by
  induction n with
  | zero =>
    conv_lhs => rw [pow_zero, Diffeomorph.coe_one, mfderiv_id, ContinuousLinearMap.coe_id,
      Submodule.map_id]
    -- The base point `(f ^ 0) x` is `x` by definition, since `f ^ 0 = 1` acts as the identity.
    rfl
  | succ n ih =>
    let y : Λ := ⟨(f ^ n) x, Diffeomorph.mapsTo_pow hf n x.property⟩
    have he : (⟨(f ^ (n + 1)) x, Diffeomorph.mapsTo_pow hf (n + 1) x.property⟩ : Λ) =
        ⟨f y, hf y.property⟩ := Subtype.ext (by simp [pow_succ', y])
    rw [he]
    conv_lhs => rw [pow_succ', Diffeomorph.coe_mul, f.mfderiv_diffeomorph_comp (by simp),
      ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, ih]
    exact hV y

private theorem map_symm_family (hf : MapsTo f Λ Λ) (hf' : MapsTo f.symm Λ Λ)
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hV : ∀ x : Λ, (V x).map (mfderiv I I f x).toLinearMap = V ⟨f x, hf x.property⟩)
    (x : Λ) :
    (V x).map (mfderiv I I f.symm x).toLinearMap = V ⟨f.symm x, hf' x.property⟩ := by
  let y : Λ := ⟨f.symm x, hf' x.property⟩
  have hxy : (⟨f y, hf y.property⟩ : Λ) = x := Subtype.ext (f.apply_symm_apply _)
  -- `hxy` equates base points, but `V z` lives in the fibre over `z`, so `congrArg V hxy` would
  -- need a dependent motive. Every fibre `TangentSpace I z` is definitionally `E`, so `W` views
  -- each `V z` in the fibre over `x`, giving a non-dependent motive for `congrArg`.
  let W (z : Λ) : Submodule ℝ (TangentSpace I (x : M)) := V z
  have hmap : (V y).map (mfderiv I I f y).toLinearMap = V x :=
    (hV y).trans (congrArg W hxy)
  let forward : TangentSpace I (y : M) →ₗ[ℝ] TangentSpace I (x : M) :=
    (mfderiv I I f y).toLinearMap
  let backward : TangentSpace I (x : M) →ₗ[ℝ] TangentSpace I (y : M) :=
    (mfderiv I I f.symm x).toLinearMap
  have hid : backward.comp forward = LinearMap.id := by
    ext v
    -- `D(f⁻¹)` at `f y` undoes `Df_y`, and `f y = f (f⁻¹ x)` is `x`.
    have he := f.mfderiv_symm_apply_mfderiv_apply (by simp) (y : M) v
    rw [show f (y : M) = x from f.apply_symm_apply _] at he
    exact he
  calc
    _ = ((V y).map forward).map backward :=
      congrArg (fun U : Submodule ℝ (TangentSpace I (x : M)) ↦ U.map backward) hmap.symm
    _ = (V y).map (backward.comp forward) := (Submodule.map_comp _ _ _).symm
    _ = _ := by rw [hid, Submodule.map_id]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  (S : HyperbolicSplitting I f Λ)

/-- The derivative of `fⁿ` maps the stable subspace at `x` onto the stable subspace at `fⁿ x`. -/
theorem map_stable_pow (x : Λ) (n : ℕ) :
    (S.stable x).map (mfderiv I I (f ^ n) x).toLinearMap =
      S.stable ⟨(f ^ n) x, Diffeomorph.mapsTo_pow S.mapsTo n x.property⟩ :=
  map_family_pow S.mapsTo S.stable S.map_stable x n

/-- The derivative of `fⁿ` maps the unstable subspace at `x` onto the unstable subspace at
`fⁿ x`. -/
theorem map_unstable_pow (x : Λ) (n : ℕ) :
    (S.unstable x).map (mfderiv I I (f ^ n) x).toLinearMap =
      S.unstable ⟨(f ^ n) x, Diffeomorph.mapsTo_pow S.mapsTo n x.property⟩ :=
  map_family_pow S.mapsTo S.unstable S.map_unstable x n

/-- When `f⁻¹` maps `Λ` into itself, the derivative of `f⁻¹` maps the stable subspace at `x`
onto the stable subspace at `f⁻¹ x`. -/
theorem map_stable_symm (hf : MapsTo f.symm Λ Λ) (x : Λ) :
    (S.stable x).map (mfderiv I I f.symm x).toLinearMap = S.stable ⟨f.symm x, hf x.property⟩ :=
  map_symm_family S.mapsTo hf S.stable S.map_stable x

/-- When `f⁻¹` maps `Λ` into itself, the derivative of `f⁻¹` maps the unstable subspace at `x`
onto the unstable subspace at `f⁻¹ x`. -/
theorem map_unstable_symm (hf : MapsTo f.symm Λ Λ) (x : Λ) :
    (S.unstable x).map (mfderiv I I f.symm x).toLinearMap =
      S.unstable ⟨f.symm x, hf x.property⟩ :=
  map_symm_family S.mapsTo hf S.unstable S.map_unstable x

/-- Every stable vector decays under forward iteration of the derivative. -/
theorem tendsto_norm_mfderiv_iterate_of_mem_stable (x : Λ) {v : TangentSpace I (x : M)}
    (hv : v ∈ S.stable x) :
    Tendsto (fun n : ℕ ↦ ‖mfderiv I I (⇑f)^[n] x v‖) atTop (𝓝 0) := by
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ S.norm_stable_le x n v hv)
    (S.tendsto_C_mul_rate_pow_mul ‖v‖)

/-- A vector is stable exactly when its forward derivative orbit has bounded norm. -/
theorem mem_stable_iff_exists_bound_norm_mfderiv_iterate (x : Λ) (v : TangentSpace I (x : M)) :
    v ∈ S.stable x ↔ ∃ B : ℝ, ∀ n : ℕ, ‖mfderiv I I (⇑f)^[n] x v‖ ≤ B := by
  constructor
  · intro hv
    exact ⟨S.C * ‖v‖, fun n ↦
      (S.norm_stable_le x n v hv).trans (S.C_mul_rate_pow_mul_le n (norm_nonneg _))⟩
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
          exact add_le_add (hB n)
            ((S.norm_stable_le x n s hs).trans (S.C_mul_rate_pow_mul_le n (norm_nonneg _)))
    have hgrow (n : ℕ) : ‖u‖ ≤ S.C * S.rate ^ n * (B + S.C * ‖s‖) := by
      let y : Λ := ⟨(f ^ n) x, Diffeomorph.mapsTo_pow S.mapsTo n x.property⟩
      have hm : mfderiv I I (f ^ n) x u ∈ S.unstable y := by
        rw [← S.map_unstable_pow x n]
        exact Submodule.mem_map_of_mem hu
      have h := S.norm_unstable_le y n (mfderiv I I (f ^ n) x u) hm
      rw [← Diffeomorph.coe_symm_pow f n] at h
      have hnorm :
          ‖mfderiv I I (f ^ n).symm y (mfderiv I I (f ^ n) x u)‖ = ‖u‖ := by
        -- `D(f⁻ⁿ)` undoes `D(fⁿ)`; the result lies in the fibre over `f⁻ⁿ (fⁿ x)`, which is `x`.
        rw [(f ^ n).mfderiv_symm_apply_mfderiv_apply (by simp) (x : M) u,
          (f ^ n).symm_apply_apply]
      exact hnorm.symm.le.trans (h.trans (mul_le_mul_of_nonneg_left (huBound n)
        (mul_nonneg S.C_pos.le (pow_nonneg S.rate_pos.le n))))
    exact norm_le_zero_iff.mp (ge_of_tendsto' (S.tendsto_C_mul_rate_pow_mul _) hgrow)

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
@[expose, simps C rate stable unstable]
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
  map_stable := S.map_unstable_symm hf
  map_unstable := S.map_stable_symm hf
  norm_stable_le := S.norm_unstable_le
  norm_unstable_le := S.norm_stable_le

/-- A vector is unstable exactly when its backward derivative orbit has bounded norm. -/
theorem mem_unstable_iff_exists_bound_norm_mfderiv_iterate
    (hf : MapsTo f.symm Λ Λ) (x : Λ) (v : TangentSpace I (x : M)) :
    v ∈ S.unstable x ↔ ∃ B : ℝ, ∀ n : ℕ, ‖mfderiv I I (⇑f.symm)^[n] x v‖ ≤ B :=
  (S.symm hf).mem_stable_iff_exists_bound_norm_mfderiv_iterate x v

include S in
/-- **A vector with bounded two-sided derivative orbit vanishes.** Over a set mapped into itself
by `f⁻¹`, a tangent vector whose forward and backward derivative orbits are bounded lies in both
`E^s` and `E^u`, so it is zero. -/
theorem eq_zero_of_forall_norm_mfderiv_iterate_le (hf : MapsTo f.symm Λ Λ) (x : Λ)
    {v : TangentSpace I (x : M)} {B : ℝ} (hfwd : ∀ n : ℕ, ‖mfderiv I I (⇑f)^[n] x v‖ ≤ B)
    (hbwd : ∀ n : ℕ, ‖mfderiv I I (⇑f.symm)^[n] x v‖ ≤ B) : v = 0 :=
  (Submodule.disjoint_def.1 (S.isCompl x).disjoint) v
    ((S.mem_stable_iff_exists_bound_norm_mfderiv_iterate x v).2 ⟨B, hfwd⟩)
    ((S.mem_unstable_iff_exists_bound_norm_mfderiv_iterate hf x v).2 ⟨B, hbwd⟩)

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

end HyperbolicSplitting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (TangentSpace I : M → Type _)]
  {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

/-- Over a hyperbolic set, a tangent vector whose forward and backward derivative orbits are
bounded is zero. In particular a set containing a point with such a nonzero vector is not
hyperbolic. -/
theorem IsHyperbolicSet.eq_zero_of_forall_norm_mfderiv_iterate_le
    (h : IsHyperbolicSet I f Λ) {x : M} (hx : x ∈ Λ) {v : TangentSpace I x} {B : ℝ}
    (hfwd : ∀ n : ℕ, ‖mfderiv I I (⇑f)^[n] x v‖ ≤ B)
    (hbwd : ∀ n : ℕ, ‖mfderiv I I (⇑f.symm)^[n] x v‖ ≤ B) : v = 0 :=
  h.nonempty_hyperbolicSplitting.some.eq_zero_of_forall_norm_mfderiv_iterate_le h.mapsTo_symm
    ⟨x, hx⟩ hfwd hbwd

end TauCeti
