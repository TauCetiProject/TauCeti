/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Normed.Field.WithAbs
public import TauCeti.Analysis.Normed.Ring.WithAbs

import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Absolute-value completions

The ground field is dense in its completion, where the norm extends the absolute value.
Nonarchimedean absolute values give ultrametric completions, and nontrivial absolute values give
nontrivially normed completions. Equivalent absolute values have isomorphic completions, so the
local degree depends only on the equivalence class of the extending absolute value.

If `w` is an absolute value on `L` lying over an absolute value `v` on `K`, the completion map
`AbsoluteValue.Completion.map v w : v.Completion →+* w.Completion` is an isometry, so it preserves
the norm (`AbsoluteValue.Completion.norm_map`) and gives a normed algebra structure.

In addition, a field isomorphism `σ : K ≃+* L` carrying a real absolute value `v` on `K` to a
real absolute value `w` on `L` (`w (σ x) = v x`) is an isometry `WithAbs v → WithAbs w`, so it
extends by continuity to an isometric ring isomorphism of completions
`AbsoluteValue.Completion.congr σ hσ : v.Completion ≃+* w.Completion`. This is the real-valued
counterpart of `Valuation.Completion.congr`, and supplies both the action of field automorphisms on
archimedean completions and the transport of archimedean completions along field isomorphisms across
universes.

## Main definitions

* `AbsoluteValue.Completion.nontriviallyNormedField`: the nontrivially normed field structure
  on the completion at a nontrivial absolute value.
* `AbsoluteValue.Completion.normedAlgebraOfLiesOver`: the normed algebra structure on completions
  induced by an extension of absolute values.
* `AbsoluteValue.IsEquiv.completionEquiv`: the ring isomorphism between completions at equivalent
  absolute values, extending the identity on the field.
* `AbsoluteValue.Completion.congr`: the ring isomorphism `v.Completion ≃+* w.Completion` extending
  `σ : K ≃+* L` when `∀ x, w (σ x) = v x`.
* `AbsoluteValue.Completion.isometryEquivCongr`: the same map bundled as an isometric equivalence
  `v.Completion ≃ᵢ w.Completion`.

## Main results

* `AbsoluteValue.Completion.denseRange_algebraMap`, `AbsoluteValue.Completion.norm_algebraMap`:
  the ground field is dense in its completion, and its norm there is its absolute value.
* `AbsoluteValue.Completion.isUltrametricDist`: a nonarchimedean absolute value gives an
  ultrametric completion.
* `AbsoluteValue.IsEquiv.continuous_completionEquiv`, `AbsoluteValue.IsEquiv.completionEquiv_coe`:
  the comparison of completions at equivalent absolute values is continuous and extends the
  identity on the field.
* `AbsoluteValue.IsEquiv.degree_eq`: equivalent extending absolute values have equal local degrees.
* `AbsoluteValue.Completion.norm_map`: `AbsoluteValue.Completion.map` preserves the norm.
* `AbsoluteValue.Completion.congr_coe`, `AbsoluteValue.Completion.congr_algebraMap`:
  `AbsoluteValue.Completion.congr` extends `σ` on `WithAbs v` and on `K`.
* `AbsoluteValue.Completion.isometry_congr`, `AbsoluteValue.Completion.norm_congr`,
  `AbsoluteValue.Completion.continuous_congr`,
  `AbsoluteValue.Completion.continuous_congr_symm`: `congr` is an isometry, preserves the norm, and
  is continuous in both directions.
* `AbsoluteValue.Completion.eq_congr_of_continuous`: `congr` is the unique continuous map
  `v.Completion → w.Completion` extending `σ`.
* `AbsoluteValue.Completion.congr_refl`, `AbsoluteValue.Completion.congr_trans`,
  `AbsoluteValue.Completion.congr_trans_apply`, `AbsoluteValue.Completion.congr_symm`,
  `AbsoluteValue.Completion.isometryEquivCongr_refl`,
  `AbsoluteValue.Completion.isometryEquivCongr_trans`,
  `AbsoluteValue.Completion.isometryEquivCongr_symm`: functoriality.
-/

public section

namespace AbsoluteValue.Completion

section Basic

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

/-- The algebra map into an absolute-value completion is the coercion through `WithAbs`. -/
theorem algebraMap_apply_eq_coe (x : K) :
    algebraMap K v.Completion x = (WithAbs.toAbs v x : v.Completion) := by
  rw [algebraMap_def, WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply]

/-- The norm of a scalar in the completion is its original absolute value. -/
@[simp]
theorem norm_algebraMap (x : K) : ‖algebraMap K v.Completion x‖ = v x := by
  rw [algebraMap_apply_eq_coe, norm_coe, WithAbs.ofAbs_toAbs]

/-- The image of the ground field is dense in its absolute-value completion. -/
theorem denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  have h : (algebraMap K v.Completion : K → v.Completion) =
      ((↑) : WithAbs v → v.Completion) ∘ (WithAbs.equiv v).symm := by
    funext x
    rw [algebraMap_apply_eq_coe, Function.comp_apply, WithAbs.equiv_symm_apply]
  rw [h]
  exact (denseRange_coe v).comp (WithAbs.equiv v).symm.surjective.denseRange (continuous_coe v)

/-- The completion of a nonarchimedean absolute value is ultrametric. -/
theorem isUltrametricDist (hv : IsNonarchimedean v) : IsUltrametricDist v.Completion :=
  letI := hv.isUltrametricDist_withAbs
  ⟨fun x y z ↦ by
    simpa only [(isometry_toCompletion v).dist_eq] using
      IsUltrametricDist.dist_triangle_max x.toCompletion y.toCompletion z.toCompletion⟩

/-- The completion at a nontrivial absolute value has an element of norm greater than one. -/
theorem exists_one_lt_norm (hv : v.IsNontrivial) : ∃ x : v.Completion, 1 < ‖x‖ := by
  obtain ⟨a, ha⟩ := hv.exists_abv_gt_one
  exact ⟨algebraMap K v.Completion a, by simpa only [norm_algebraMap] using ha⟩

/-- The completion at a nontrivial absolute value, as a nontrivially normed field.
The underlying normed field is the existing completion instance. -/
@[expose, instance_reducible]
noncomputable def nontriviallyNormedField (hv : v.IsNontrivial) :
    NontriviallyNormedField v.Completion where
  non_trivial := exists_one_lt_norm v hv

end Basic

section LiesOver

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} [w.LiesOver v]

/-- The completion map along an extension of absolute values preserves the norm. -/
@[simp]
theorem norm_map (x : v.Completion) : ‖map v w x‖ = ‖x‖ :=
  (isometry_map v w).norm_map_of_map_zero (map_zero _) x

attribute [local instance] algebraOfLiesOver

variable (w) in
/-- The isometric embedding of completions induces a normed algebra structure with
underlying algebra `algebraOfLiesOver`. -/
@[expose, instance_reducible]
noncomputable def normedAlgebraOfLiesOver : NormedAlgebra v.Completion w.Completion where
  norm_smul_le a b := by
    rw [Algebra.smul_def, norm_mul, algebraMap_apply_of_liesOver, norm_map]

end LiesOver

section IsEquiv

variable {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}

/-- Equivalent absolute values give ring-isomorphic completions via the identity on the field. -/
noncomputable def _root_.AbsoluteValue.IsEquiv.completionEquiv (h : v.IsEquiv w) :
    v.Completion ≃+* w.Completion :=
  let e := UniformSpace.Completion.mapRingEquiv (WithAbs.congr v w (.refl K))
    ((isEquiv_iff_isHomeomorph v w).mp h).continuous
    (WithAbs.congr_symm v w (.refl K) ▸ ((isEquiv_iff_isHomeomorph w v).mp h.symm).continuous)
  (equiv v).trans (e.trans (equiv w).symm)

/-- The comparison of completions at equivalent absolute values is continuous. -/
theorem _root_.AbsoluteValue.IsEquiv.continuous_completionEquiv (h : v.IsEquiv w) :
    Continuous h.completionEquiv := by
  have hc : Continuous (UniformSpace.Completion.map (WithAbs.congr v w (.refl K)) ∘
      toCompletion (v := v)) :=
    UniformSpace.Completion.continuous_map.comp (continuous_toCompletion v)
  apply ((continuous_ofCompletion w).comp hc).congr
  intro x
  simp only [IsEquiv.completionEquiv, RingEquiv.trans_apply, equiv_apply, equiv_symm_apply,
    UniformSpace.Completion.mapRingEquiv_apply, Function.comp_apply]

/-- The comparison of completions at equivalent absolute values extends the identity. -/
@[simp]
theorem _root_.AbsoluteValue.IsEquiv.completionEquiv_coe (h : v.IsEquiv w) (x : WithAbs v) :
    h.completionEquiv (x : v.Completion) =
      (WithAbs.toAbs w x.ofAbs : w.Completion) := by
  have hu : UniformContinuous (WithAbs.congr v w (.refl K)) := by
    simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using
      uniformContinuous_addMonoidHom_of_continuous
        (f := (WithAbs.congr v w (.refl K)).toRingHom)
        ((isEquiv_iff_isHomeomorph v w).mp h).continuous
  rw [IsEquiv.completionEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply, equiv_apply,
    equiv_symm_apply, toCompletion_coe, UniformSpace.Completion.mapRingEquiv_apply,
    UniformSpace.Completion.map_coe hu, ofCompletion_coe, WithAbs.congr_apply, RingEquiv.refl_apply]

end IsEquiv

section Degree

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {w w' : AbsoluteValue L ℝ}

/-- The local degree depends only on the equivalence class of the extending absolute value. -/
theorem _root_.AbsoluteValue.IsEquiv.degree_eq (h : w.IsEquiv w') : w.degree K = w'.degree K := by
  let v := w.under K
  let v' := w'.under K
  have hv : v.IsEquiv v' := fun x y ↦ by
    simpa only [v, v', under_apply] using h (algebraMap K L x) (algebraMap K L y)
  let := algebraOfLiesOver v w
  let := algebraOfLiesOver v' w'
  rw [AbsoluteValue.degree_eq v w, AbsoluteValue.degree_eq v' w']
  apply Algebra.finrank_eq_of_equiv_equiv hv.completionEquiv h.completionEquiv
  simp only [algebraMap_eq_of_liesOver v w, algebraMap_eq_of_liesOver v' w']
  refine DFunLike.ext' (Completion.ext ((continuous_map v' w').comp hv.continuous_completionEquiv)
    (h.continuous_completionEquiv.comp (continuous_map v w)) fun x ↦ ?_)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    IsEquiv.completionEquiv_coe, map_coe, WithAbs.map_apply]

end Degree

section Congr

variable {K L M : Type*} [Field K] [Field L] [Field M]
  {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} {u : AbsoluteValue M ℝ}

/-- The ring isomorphism of completions `v.Completion ≃+* w.Completion` extending a field
isomorphism `σ : K ≃+* L` that carries `v` to `w`. -/
noncomputable def congr (σ : K ≃+* L) (hσ : ∀ x, w (σ x) = v x) :
    v.Completion ≃+* w.Completion :=
  (equiv v).trans <|
    (UniformSpace.Completion.mapRingEquiv (WithAbs.congr v w σ)
      (WithAbs.isometry_congr σ hσ).continuous
      (WithAbs.congr_symm v w σ ▸ (WithAbs.isometry_congr σ.symm
        fun y ↦ by rw [← hσ, σ.apply_symm_apply]).continuous)).trans
      (equiv w).symm

variable {σ : K ≃+* L} (hσ : ∀ x, w (σ x) = v x)

/-- On the underlying uniform-space completions, `AbsoluteValue.Completion.congr` is
`UniformSpace.Completion.map (WithAbs.congr v w σ)`. -/
@[simp]
theorem toCompletion_congr (x : v.Completion) :
    (congr σ hσ x).toCompletion =
      UniformSpace.Completion.map (WithAbs.congr v w σ) x.toCompletion := by
  rw [congr, RingEquiv.trans_apply, RingEquiv.trans_apply, equiv_apply, equiv_symm_apply,
    toCompletion_ofCompletion, UniformSpace.Completion.mapRingEquiv_apply]

/-- `AbsoluteValue.Completion.congr` extends `WithAbs.congr v w σ` on `WithAbs v`. -/
@[simp]
theorem congr_coe (x : WithAbs v) :
    congr σ hσ (x : v.Completion) = (WithAbs.congr v w σ x : w.Completion) := by
  apply toCompletion_injective w
  rw [toCompletion_congr, toCompletion_coe, toCompletion_coe,
    UniformSpace.Completion.map_coe (WithAbs.isometry_congr σ hσ).uniformContinuous]

/-- `AbsoluteValue.Completion.congr` intertwines the canonical algebra maps from `K` and `L`. -/
@[simp]
theorem congr_algebraMap (x : K) :
    congr σ hσ (algebraMap K v.Completion x) = algebraMap L w.Completion (σ x) := by
  rw [algebraMap_apply_eq_coe, algebraMap_apply_eq_coe, congr_coe,
    WithAbs.congr_apply, WithAbs.ofAbs_toAbs]

/-- `AbsoluteValue.Completion.congr` is an isometry. -/
theorem isometry_congr : Isometry (congr σ hσ) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    rw [← norm_toCompletion, toCompletion_congr, ← norm_toCompletion]
    exact (UniformSpace.Completion.isometry_mapRingHom (f := (WithAbs.congr v w σ).toRingHom)
      (WithAbs.isometry_congr σ hσ)).norm_map_of_map_zero (map_zero _) x.toCompletion

/-- `AbsoluteValue.Completion.congr` bundled as an isometric equivalence
`v.Completion ≃ᵢ w.Completion`. -/
noncomputable def isometryEquivCongr (σ : K ≃+* L) (hσ : ∀ x, w (σ x) = v x) :
    v.Completion ≃ᵢ w.Completion where
  toEquiv := (congr σ hσ).toEquiv
  isometry_toFun := isometry_congr hσ

/-- The underlying map of `isometryEquivCongr σ hσ` is `congr σ hσ`. -/
@[simp]
theorem coe_isometryEquivCongr : ⇑(isometryEquivCongr σ hσ) = congr σ hσ :=
  (rfl)

/-- The bijection underlying `isometryEquivCongr σ hσ` is `(congr σ hσ).toEquiv`. -/
@[simp]
theorem toEquiv_isometryEquivCongr :
    (isometryEquivCongr σ hσ).toEquiv = (congr σ hσ).toEquiv :=
  (rfl)

/-- `AbsoluteValue.Completion.congr` preserves the norm. -/
@[simp]
theorem norm_congr (x : v.Completion) : ‖congr σ hσ x‖ = ‖x‖ :=
  (isometry_congr hσ).norm_map_of_map_zero (map_zero _) x

/-- `AbsoluteValue.Completion.congr` is continuous. -/
@[continuity, fun_prop]
theorem continuous_congr : Continuous (congr σ hσ) :=
  (isometry_congr hσ).continuous

/-- The inverse of `AbsoluteValue.Completion.congr` is continuous. -/
@[continuity, fun_prop]
theorem continuous_congr_symm : Continuous (congr σ hσ).symm :=
  (isometryEquivCongr σ hσ).symm.continuous

/-- `AbsoluteValue.Completion.congr` is the only continuous map `v.Completion → w.Completion`
extending `σ`. -/
theorem eq_congr_of_continuous {f : v.Completion → w.Completion} (hf : Continuous f)
    (hfK : ∀ x : K, f (algebraMap K v.Completion x) = algebraMap L w.Completion (σ x)) :
    f = congr σ hσ :=
  ext hf (continuous_congr hσ) fun x ↦ by
    have hx : (x : v.Completion) = algebraMap K v.Completion x.ofAbs := by
      rw [algebraMap_apply_eq_coe, WithAbs.toAbs_ofAbs]
    rw [hx, hfK, congr_algebraMap]

/-- `AbsoluteValue.Completion.congr` of the identity is the identity. -/
@[simp]
theorem congr_refl (h : ∀ x, v (RingEquiv.refl K x) = v x := fun _ ↦ rfl) :
    congr (RingEquiv.refl K) h = RingEquiv.refl v.Completion :=
  DFunLike.coe_injective (eq_congr_of_continuous h continuous_id fun _ ↦ rfl).symm

/-- `AbsoluteValue.Completion.congr` is compatible with composition of field isomorphisms. -/
@[simp]
theorem congr_trans {τ : L ≃+* M} (hτ : ∀ y, u (τ y) = w y) :
    (congr σ hσ).trans (congr τ hτ) =
      congr (σ.trans τ) (fun x ↦ by rw [RingEquiv.trans_apply, hτ, hσ]) :=
  DFunLike.coe_injective <| eq_congr_of_continuous _
    ((continuous_congr hτ).comp (continuous_congr hσ)) fun x ↦ by
      rw [RingEquiv.coe_trans, Function.comp_apply, congr_algebraMap, congr_algebraMap,
        RingEquiv.trans_apply]

/-- Pointwise composition of `AbsoluteValue.Completion.congr`. -/
@[simp]
theorem congr_trans_apply {τ : L ≃+* M} (hτ : ∀ y, u (τ y) = w y) (x : v.Completion) :
    congr τ hτ (congr σ hσ x) =
      congr (σ.trans τ) (fun a ↦ by rw [RingEquiv.trans_apply, hτ, hσ]) x :=
  DFunLike.congr_fun (congr_trans hσ hτ) x

/-- The inverse of `AbsoluteValue.Completion.congr` is `AbsoluteValue.Completion.congr` of the
inverse isomorphism. -/
@[simp]
theorem congr_symm :
    (congr σ hσ).symm = congr σ.symm (fun y ↦ by rw [← hσ, σ.apply_symm_apply]) :=
  DFunLike.coe_injective <| eq_congr_of_continuous _
    (continuous_congr_symm hσ) fun y ↦ by
      rw [RingEquiv.symm_apply_eq, congr_algebraMap, σ.apply_symm_apply]

/-- `AbsoluteValue.Completion.isometryEquivCongr` of the identity is the identity. -/
@[simp]
theorem isometryEquivCongr_refl (h : ∀ x, v (RingEquiv.refl K x) = v x := fun _ ↦ rfl) :
    isometryEquivCongr (RingEquiv.refl K) h = IsometryEquiv.refl v.Completion :=
  IsometryEquiv.ext fun x ↦ by
    rw [coe_isometryEquivCongr, congr_refl]
    rfl

/-- `AbsoluteValue.Completion.isometryEquivCongr` is compatible with composition of field
isomorphisms. -/
@[simp]
theorem isometryEquivCongr_trans {τ : L ≃+* M} (hτ : ∀ y, u (τ y) = w y) :
    (isometryEquivCongr σ hσ).trans (isometryEquivCongr τ hτ) =
      isometryEquivCongr (σ.trans τ) (fun x ↦ by rw [RingEquiv.trans_apply, hτ, hσ]) :=
  IsometryEquiv.ext fun x ↦ by
    rw [IsometryEquiv.trans_apply, coe_isometryEquivCongr, coe_isometryEquivCongr,
      coe_isometryEquivCongr, congr_trans_apply]

/-- The inverse of `isometryEquivCongr σ hσ` is `isometryEquivCongr` of `σ.symm`. -/
@[simp]
theorem isometryEquivCongr_symm :
    (isometryEquivCongr σ hσ).symm =
      isometryEquivCongr σ.symm (fun y ↦ by rw [← hσ, σ.apply_symm_apply]) :=
  IsometryEquiv.ext fun x ↦ by
    rw [IsometryEquiv.symm_apply_eq, coe_isometryEquivCongr, coe_isometryEquivCongr,
      ← RingEquiv.symm_apply_eq, congr_symm]

end Congr

end AbsoluteValue.Completion
