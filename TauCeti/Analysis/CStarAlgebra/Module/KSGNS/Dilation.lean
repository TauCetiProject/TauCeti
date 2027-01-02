/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.KSGNS.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Multiplier
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Range
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.LeftUnit

/-!
# The Kasparov–Stinespring dilation of a strict completely positive map

Let `φ : A →CP AdjointableMap C E E` be a completely positive map into the adjointable operators of
a complete Hilbert C⋆-module `E`, with KSGNS module `φ.KSGNS` and representation `π = φ.ksgnsHom`.
The map `φ` is *strict* when `φ e x` converges for every `x : E` along the approximate unit of `A`
(`CompletelyPositiveMap.IsStrict`). Since the `φ e` are bounded and eventually self-adjoint, this is
convergence in the strict topology of `L(E)`
(`isStrict_iff_exists_tendsto_multiplierStrictStarAlgEquiv`). For a strict map the limits
`V x = lim e ⊗ x` exist and define an adjointable operator `V : E → φ.KSGNS` with

`V⋆ π(a) V = φ a`,

whose adjoint is the evaluation `a ⊗ x ↦ φ a x`, and the vectors `π(a) V x` span a dense submodule.
Conversely every dilation of `φ` through a nondegenerate representation forces `φ` to be strict. In
the Hilbert-space case `C = ℂ` every completely positive map is strict, which is why
`TauCeti.Analysis.CStarAlgebra.Stinespring.Basic` has no such hypothesis.

## Main declarations

* `CompletelyPositiveMap.ksgnsEval`: the bounded map `a ⊗ x ↦ φ a x`, for every `φ`.
* `CompletelyPositiveMap.IsStrict`: strictness of `φ`. It holds for every `φ` on a unital C⋆-algebra
  (`CompletelyPositiveMap.isStrict`), and follows from a dilation through a nondegenerate
  representation (`CompletelyPositiveMap.IsStrict.of_isNondegenerateAction`).
* `CompletelyPositiveMap.IsStrict.ksgnsOp`: the operator `V`, with the dilation identity `ksgns_eq`,
  minimality `dense_span_range_ksgnsHom_ksgnsOp` and the norm identity `norm_ksgnsOp_sq`.
* `CompletelyPositiveMap.IsStrict.tendsto_apply`: `V⋆ V` is the pointwise limit of `φ e` along every
  left approximate unit.
* `CompletelyPositiveMap.IsStrict.adjoint_ksgnsOp_comp_ksgnsOp_eq_id_iff`: `V` is an isometry
  exactly when `φ e` converges pointwise to the identity. Then the range of `V` is complemented and
  `φ` is the compression of `π` to it (`ksgnsOp_apply_eq_starProjection`).
* `CompletelyPositiveMap.IsStrict.adjoint_ksgnsOp_comp_ksgnsOp`: `V⋆ V = φ 1` for a unital domain.

## References

* G. G. Kasparov, *Hilbert C⋆-modules: theorems of Stinespring and Voiculescu*, J. Operator
  Theory 4 (1980), 133–150.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Theorem 13.7.2.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Theorem 5.6.
* The Cauchy argument along the approximate unit follows
  `TauCeti.Analysis.CStarAlgebra.Stinespring.Basic`.
-/

public section

open Filter TauCeti TauCeti.InteriorTensor TensorProduct Topology
open scoped CStarAlgebra

namespace CompletelyPositiveMap

variable {A C E : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C E] [CStarModule C E] [CompleteSpace E]
  (φ : A →CP AdjointableMap C E E)

/-! ### The evaluation map `a ⊗ x ↦ φ a x` -/

private theorem continuous_apply_apply (x : E) : Continuous fun a ↦ φ a x := by
  simpa using φ.toContinuousLinearMap.continuous.eval_const x

/-- The inner products of `e ⊗ y` with `t` converge to that of `y` with the evaluation of `t`. -/
private theorem tendsto_inner_toKSGNS (y : E) (t : A ⊗[ℂ] E) :
    Tendsto (fun e ↦ inner C (φ.toKSGNS e y) (φ.toKSGNSLinearMap t))
      (CStarAlgebra.approximateUnit A) (𝓝 (inner C y (actionLift φ t))) := by
  have hl := CStarAlgebra.increasingApproximateUnit A
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simpa using h₁.add h₂
  | tmul a x =>
    have hc : Continuous fun b ↦ inner C y (φ b x) :=
      (CStarModule.continuous_inner_right y).comp (φ.continuous_apply_apply x)
    rw [actionLift_tmul]
    refine ((hc.tendsto a).comp (hl.tendsto_mul_right a)).congr' ?_
    filter_upwards [hl.eventually_star_eq] with e he
    simp [he]

private theorem norm_actionLift_le (t : A ⊗[ℂ] E) :
    ‖actionLift φ t‖ ≤ √‖φ.toContinuousLinearMap‖ * ‖φ.toKSGNSLinearMap t‖ := by
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  set w := actionLift φ t
  obtain h | h := (norm_nonneg w).eq_or_lt'
  · rw [h]; positivity
  refine le_of_mul_le_mul_left ?_ h
  rw [← sq, CStarModule.norm_sq_eq C]
  refine le_of_tendsto (φ.tendsto_inner_toKSGNS w t).norm ?_
  filter_upwards [hl.eventually_norm] with e he
  calc ‖inner C (φ.toKSGNS e w) (φ.toKSGNSLinearMap t)‖
      ≤ ‖φ.toKSGNS e w‖ * ‖φ.toKSGNSLinearMap t‖ := CStarModule.norm_inner_le φ.KSGNS
    _ ≤ √‖φ.toContinuousLinearMap‖ * 1 * ‖w‖ * ‖φ.toKSGNSLinearMap t‖ := by
        gcongr
        refine (φ.toKSGNS e).le_of_opNorm_le ((φ.norm_toKSGNS_le e).trans ?_) w
        gcongr
    _ = ‖w‖ * (√‖φ.toContinuousLinearMap‖ * ‖φ.toKSGNSLinearMap t‖) := by ring

/-- The bounded map `a ⊗ x ↦ φ a x` from the KSGNS module to `E`. -/
noncomputable def ksgnsEval : φ.KSGNS →L[ℂ] E :=
  (actionLift φ).extendOfNorm φ.toKSGNSLinearMap

private theorem ksgnsEval_toKSGNSLinearMap (t : A ⊗[ℂ] E) :
    φ.ksgnsEval (φ.toKSGNSLinearMap t) = actionLift φ t :=
  LinearMap.extendOfNorm_eq φ.denseRange_toKSGNSLinearMap ⟨_, φ.norm_actionLift_le⟩ t

@[simp] theorem ksgnsEval_toKSGNS (a : A) (x : E) : φ.ksgnsEval (φ.toKSGNS a x) = φ a x := by
  rw [← toKSGNSLinearMap_tmul, ksgnsEval_toKSGNSLinearMap, actionLift_tmul]

/-- The evaluation map `a ⊗ x ↦ φ a x` has norm at most `‖φ‖ ^ (1 / 2)`. -/
theorem norm_ksgnsEval_le : ‖φ.ksgnsEval‖ ≤ √‖φ.toContinuousLinearMap‖ :=
  LinearMap.opNorm_extendOfNorm_le φ.denseRange_toKSGNSLinearMap (Real.sqrt_nonneg _)
    φ.norm_actionLift_le

/-! ### Strict completely positive maps -/

/-- A completely positive map `φ : A →CP L(E)` is *strict* when `φ e x` converges for every `x : E`
along the canonical approximate unit of `A`. This is convergence of `φ e` in the strict topology
(`isStrict_iff_exists_tendsto_multiplierStrictStarAlgEquiv`), and `IsStrict.tendsto_apply` shows
that `φ e x` then converges along every left approximate unit. -/
def IsStrict : Prop :=
  ∀ x : E, ∃ y, Tendsto (fun e ↦ φ e x) (CStarAlgebra.approximateUnit A) (𝓝 y)

variable {φ}

private theorem norm_toKSGNS_sub_sq_le (x : E) {e₀ e : A} (he₀ : 0 ≤ e₀) (hle : e₀ ≤ e)
    (he : ‖e‖ ≤ 1) : ‖φ.toKSGNS e x - φ.toKSGNS e₀ x‖ ^ 2 ≤ ‖x‖ * ‖φ e x - φ e₀ x‖ := by
  have hd₀ : 0 ≤ e - e₀ := sub_nonneg.mpr hle
  have hd_sq : star (e - e₀) * (e - e₀) ≤ e - e₀ := by
    rw [(IsSelfAdjoint.of_nonneg hd₀).star_eq]
    exact CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hd₀
      ((CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_self e he₀) hd₀).trans he)
  rw [← sub_apply, ← map_sub, CStarModule.norm_sq_eq C, inner_toKSGNS]
  calc ‖inner C x (φ (star (e - e₀) * (e - e₀)) x)‖ ≤ ‖inner C x (φ (e - e₀) x)‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg
          (AdjointableMap.le_iff_forall_inner_le.mp (OrderHomClass.mono φ hd_sq) x)
          (AdjointableMap.nonneg_iff_forall_inner_nonneg.mp
            (map_nonneg φ (star_mul_self_nonneg _)) x)
    _ ≤ ‖x‖ * ‖φ (e - e₀) x‖ := CStarModule.norm_inner_le E
    _ = ‖x‖ * ‖φ e x - φ e₀ x‖ := by rw [map_sub, sub_apply]

/-- For a strict map `φ` the vectors `e ⊗ x` converge along the approximate unit. -/
theorem IsStrict.exists_tendsto_toKSGNS (hφ : φ.IsStrict) (x : E) :
    ∃ z, Tendsto (fun e ↦ φ.toKSGNS e x) (CStarAlgebra.approximateUnit A) (𝓝 z) := by
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨y, hy⟩ := hφ x
  obtain ⟨e₀, he₀, hball⟩ := (CStarAlgebra.hasBasis_approximateUnit A).tendsto_left_iff.mp hy
    (Metric.ball y (ε ^ 2 / (8 * (‖x‖ + 1)))) (Metric.ball_mem_nhds _ (by positivity))
  have he₀_mem : e₀ ∈ {e : A | e₀ ≤ e} ∩ Metric.closedBall 0 1 := ⟨le_rfl, by simpa using he₀.2.le⟩
  have hdist : ∀ e ∈ {e : A | e₀ ≤ e} ∩ Metric.closedBall 0 1,
      dist (φ.toKSGNS e x) (φ.toKSGNS e₀ x) < ε / 2 := by
    intro e he
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [dist_eq_norm]
    calc ‖φ.toKSGNS e x - φ.toKSGNS e₀ x‖ ^ 2 ≤ ‖x‖ * dist (φ e x) (φ e₀ x) := by
          rw [dist_eq_norm]
          exact norm_toKSGNS_sub_sq_le x he₀.1 he.1 (by simpa using he.2)
      _ ≤ ‖x‖ * (ε ^ 2 / (8 * (‖x‖ + 1)) + ε ^ 2 / (8 * (‖x‖ + 1))) := by
          gcongr
          exact (dist_triangle_right _ _ y).trans
            (add_le_add (hball he).le (hball he₀_mem).le)
      _ = ‖x‖ / (‖x‖ + 1) * (ε / 2) ^ 2 := by field
      _ < (ε / 2) ^ 2 := mul_lt_of_lt_one_left (by positivity)
          ((div_lt_one (by positivity)).mpr (lt_add_one _))
  refine ⟨(fun e ↦ φ.toKSGNS e x) '' ({e : A | e₀ ≤ e} ∩ Metric.closedBall 0 1),
    image_mem_map ((CStarAlgebra.hasBasis_approximateUnit A).mem_of_mem he₀), ?_⟩
  rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
  linarith [dist_triangle_right (φ.toKSGNS e₁ x) (φ.toKSGNS e₂ x) (φ.toKSGNS e₀ x),
    hdist e₁ he₁, hdist e₂ he₂]

/-- The Kasparov–Stinespring operator `V : E → φ.KSGNS` of a strict completely positive map:
`V x` is the limit of `e ⊗ x` along the approximate unit of `A` (`IsStrict.tendsto_toKSGNS`), and
the adjoint of `V` is the evaluation `a ⊗ x ↦ φ a x` (`IsStrict.adjoint_ksgnsOp_apply`). -/
noncomputable def IsStrict.ksgnsOp (hφ : φ.IsStrict) : AdjointableMap C E φ.KSGNS :=
  have := (CStarAlgebra.increasingApproximateUnit A).neBot
  .ofAdjointPair (fun x ↦ (hφ.exists_tendsto_toKSGNS x).choose) φ.ksgnsEval fun x z ↦ by
    induction z using KSGNS.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h t =>
      rw [ksgnsEval_toKSGNSLinearMap]
      exact tendsto_nhds_unique ((CStarModule.continuous_inner.tendsto _).comp
        ((hφ.exists_tendsto_toKSGNS x).choose_spec.prodMk_nhds tendsto_const_nhds))
        (φ.tendsto_inner_toKSGNS x t)

namespace IsStrict

variable (hφ : φ.IsStrict)
include hφ

/-- The operator `V` is the pointwise limit of `x ↦ e ⊗ x`. -/
theorem tendsto_toKSGNS (x : E) :
    Tendsto (fun e ↦ φ.toKSGNS e x) (CStarAlgebra.approximateUnit A) (𝓝 (hφ.ksgnsOp x)) := by
  simpa [ksgnsOp] using (hφ.exists_tendsto_toKSGNS x).choose_spec

/-- The adjoint of `V` is the evaluation `a ⊗ x ↦ φ a x`. -/
@[simp] theorem adjoint_ksgnsOp_apply (z : φ.KSGNS) : hφ.ksgnsOp.adjoint z = φ.ksgnsEval z := by
  simp [ksgnsOp]

/-- `π(a) V x = a ⊗ x`. -/
@[simp] theorem ksgnsHom_ksgnsOp (a : A) (x : E) :
    φ.ksgnsHom a (hφ.ksgnsOp x) = φ.toKSGNS a x := by
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have h₁ := ((φ.ksgnsHom a).continuous.tendsto _).comp (hφ.tendsto_toKSGNS x)
  have h₂ : Tendsto (fun e ↦ φ.toKSGNS (a * e) x) (CStarAlgebra.approximateUnit A)
      (𝓝 (φ.toKSGNS a x)) :=
    ((φ.toKSGNS.flip x).continuous.tendsto a).comp (hl.tendsto_mul_left a)
  exact tendsto_nhds_unique h₁ (by simpa [Function.comp_def] using h₂)

/-- **The Kasparov–Stinespring dilation theorem:** a strict completely positive map is
`φ a = V⋆ π(a) V`. -/
theorem ksgns_eq (a : A) :
    hφ.ksgnsOp.adjoint.comp ((φ.ksgnsHom a).comp hφ.ksgnsOp) = φ a :=
  AdjointableMap.ext fun x ↦ by simp

/-- The Kasparov–Stinespring dilation is minimal: the vectors `π(a) V x` span a dense subspace. -/
theorem dense_span_range_ksgnsHom_ksgnsOp :
    Dense (Submodule.span ℂ (Set.range fun p : A × E ↦ φ.ksgnsHom p.1 (hφ.ksgnsOp p.2)) :
      Set φ.KSGNS) := by
  simpa using φ.dense_span_range_toKSGNS

/-- The operators `φ e` converge pointwise to `V⋆ V` along every left approximate unit of `A`, so
strictness does not depend on the approximate unit used to define it. -/
theorem tendsto_apply {l : Filter A} [l.NeBot] (hl : ∀ a, Tendsto (· * a) l (𝓝 a)) (x : E) :
    Tendsto (fun e ↦ φ e x) l (𝓝 (hφ.ksgnsOp.adjoint.comp hφ.ksgnsOp x)) := by
  have h := (NonUnitalStarAlgHom.isNondegenerateAction_iff_tendsto hl).mp
    φ.isNondegenerateAction_ksgnsHom (hφ.ksgnsOp x)
  simpa [Function.comp_def] using (φ.ksgnsEval.continuous.tendsto _).comp h

/-- The operators `φ e` converge to `V⋆ V` in the strict topology of `L(E) ≅ M(K(E))`. -/
theorem tendsto_multiplierStrictStarAlgEquiv :
    Tendsto (fun e ↦ AdjointableMap.multiplierStrictStarAlgEquiv C E (φ e))
      (CStarAlgebra.approximateUnit A) (𝓝 (AdjointableMap.multiplierStrictStarAlgEquiv C E
        (hφ.ksgnsOp.adjoint.comp hφ.ksgnsOp))) := by
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have hlim := hφ.tendsto_apply hl.tendsto_mul_right
  refine (AdjointableMap.tendsto_multiplierStrictStarAlgEquiv_iff_of_eventually_norm_le
    (C := ‖φ.toContinuousLinearMap‖) ?_).mpr ⟨hlim, fun x ↦ ?_⟩
  · filter_upwards [hl.eventually_norm] with e he
    simpa using φ.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl he
  · rw [AdjointableMap.adjoint_comp, AdjointableMap.adjoint_adjoint]
    refine (hlim x).congr' ?_
    filter_upwards [hl.eventually_star_eq] with e he
    rw [← AdjointableMap.star_eq_adjoint, ← map_star, he]

/-- The squared norm of `V` is the norm of `φ`. -/
@[simp] theorem norm_ksgnsOp_sq : ‖hφ.ksgnsOp‖ ^ 2 = ‖φ.toContinuousLinearMap‖ := by
  refine le_antisymm ?_ (φ.toContinuousLinearMap.opNorm_le_bound (sq_nonneg _) fun a ↦ ?_)
  · have h : ‖hφ.ksgnsOp‖ ≤ √‖φ.toContinuousLinearMap‖ := by
      rw [← AdjointableMap.norm_adjoint]
      exact AdjointableMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ by
        simpa using φ.ksgnsEval.le_of_opNorm_le φ.norm_ksgnsEval_le z
    exact (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mp h
  · rw [toContinuousLinearMap_apply, ← hφ.ksgns_eq a]
    calc ‖hφ.ksgnsOp.adjoint.comp ((φ.ksgnsHom a).comp hφ.ksgnsOp)‖
        ≤ ‖hφ.ksgnsOp.adjoint‖ * (‖φ.ksgnsHom a‖ * ‖hφ.ksgnsOp‖) :=
          (AdjointableMap.opNorm_comp_le _ _).trans
            (by gcongr; exact AdjointableMap.opNorm_comp_le _ _)
      _ ≤ ‖hφ.ksgnsOp‖ * (‖a‖ * ‖hφ.ksgnsOp‖) := by
          rw [AdjointableMap.norm_adjoint]
          gcongr
          exact NonUnitalStarAlgHom.norm_apply_le φ.ksgnsHom a
      _ = ‖hφ.ksgnsOp‖ ^ 2 * ‖a‖ := by ring

/-- The operator `V` is an isometry exactly when `φ e` converges pointwise to the identity along the
approximate unit, that is, when `φ` is nondegenerate. -/
theorem adjoint_ksgnsOp_comp_ksgnsOp_eq_id_iff :
    hφ.ksgnsOp.adjoint.comp hφ.ksgnsOp = .id C E ↔
      ∀ x, Tendsto (fun e ↦ φ e x) (CStarAlgebra.approximateUnit A) (𝓝 x) := by
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have hlim := hφ.tendsto_apply hl.tendsto_mul_right
  exact ⟨fun h x ↦ by simpa [h] using hlim x, fun h ↦ AdjointableMap.ext fun x ↦
    tendsto_nhds_unique (hlim x) (by simpa using h x)⟩

/-- When `V` is an isometry, its range is orthogonally complemented and `φ` is the compression of
the representation `π` to it: identifying `E` with the range of `V`, the operator `φ a` is `π(a)`
followed by the orthogonal projection onto the range. -/
theorem ksgnsOp_apply_eq_starProjection (hV : hφ.ksgnsOp.adjoint.comp hφ.ksgnsOp = .id C E)
    (a : A) (x : E) :
    hφ.ksgnsOp (φ a x) =
      (AdjointableMap.isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id
        hV).starProjection (φ.ksgnsHom a (hφ.ksgnsOp x)) := by
  simp [AdjointableMap.starProjection_rangeSubmodule_of_adjoint_comp_self_eq_id hV]

end IsStrict

/-- A completely positive map `φ` is strict exactly when `φ e` converges in the strict topology of
`L(E) ≅ M(K(E))` along the approximate unit. -/
theorem isStrict_iff_exists_tendsto_multiplierStrictStarAlgEquiv :
    φ.IsStrict ↔ ∃ T : AdjointableMap C E E,
      Tendsto (fun e ↦ AdjointableMap.multiplierStrictStarAlgEquiv C E (φ e))
        (CStarAlgebra.approximateUnit A)
        (𝓝 (AdjointableMap.multiplierStrictStarAlgEquiv C E T)) :=
  ⟨fun hφ ↦ ⟨_, hφ.tendsto_multiplierStrictStarAlgEquiv⟩, fun ⟨T, hT⟩ x ↦
    ⟨T x, AdjointableMap.tendsto_apply_of_tendsto_multiplierStrictStarAlgEquiv hT x⟩⟩

/-- **Strictness is necessary.** If `φ a = W⋆ ρ(a) W` for a nondegenerate representation `ρ` by
adjointable operators and an adjointable `W`, then `φ` is strict. -/
theorem IsStrict.of_isNondegenerateAction {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [SMul C G] [CStarModule C G] {ρ : A →⋆ₙₐ[ℂ] AdjointableMap C G G}
    (hρ : ρ.IsNondegenerateAction) (W : AdjointableMap C E G)
    (hW : ∀ a, W.adjoint.comp ((ρ a).comp W) = φ a) : φ.IsStrict := fun x ↦ by
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have h := (NonUnitalStarAlgHom.isNondegenerateAction_iff_tendsto
    hl.tendsto_mul_right).mp hρ (W x)
  exact ⟨_, by simpa [← hW, Function.comp_def] using (W.adjoint.continuous.tendsto _).comp h⟩

section Unital

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  {ψ : D →CP AdjointableMap C E E}

variable (ψ) in
/-- Every completely positive map on a unital C⋆-algebra is strict. -/
theorem isStrict : ψ.IsStrict := fun x ↦
  have hl := CStarAlgebra.increasingApproximateUnit D
  have := hl.neBot
  ⟨ψ 1 x, ((ψ.continuous_apply_apply x).tendsto 1).mono_left
    (IsApproximateUnit.iff_le_nhds_one.mp hl.toIsApproximateUnit)⟩

variable (hψ : ψ.IsStrict)

@[simp] theorem ksgnsHom_one : ψ.ksgnsHom 1 = 1 := KSGNS.adjointableMap_ext fun a x ↦ by simp

/-- For a unital domain, `V x = 1 ⊗ x`. -/
theorem IsStrict.ksgnsOp_apply (x : E) : hψ.ksgnsOp x = ψ.toKSGNS 1 x := by
  simpa using hψ.ksgnsHom_ksgnsOp 1 x

/-- For a unital domain, `V⋆ V = φ 1`. So `V` is an isometry exactly when `φ` is unital. -/
@[simp] theorem IsStrict.adjoint_ksgnsOp_comp_ksgnsOp :
    hψ.ksgnsOp.adjoint.comp hψ.ksgnsOp = ψ 1 :=
  AdjointableMap.ext fun x ↦ by simp [hψ.ksgnsOp_apply]

end Unital

end CompletelyPositiveMap
