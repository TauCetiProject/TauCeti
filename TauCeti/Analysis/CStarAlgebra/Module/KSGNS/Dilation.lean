/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.KSGNS.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Multiplier
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Range
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Contraction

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
the Hilbert-space case `C = ℂ` every completely positive map is strict, and Stinespring's theorem in
`TauCeti.Analysis.CStarAlgebra.Stinespring.Basic` is deduced from the results here.

## Main declarations

* `CompletelyPositiveMap.ksgnsEval`: the bounded map `a ⊗ x ↦ φ a x`, for every `φ`, of norm
  `‖φ‖ ^ (1 / 2)` (`CompletelyPositiveMap.norm_ksgnsEval`).
* `CompletelyPositiveMap.IsStrict`: strictness of `φ`. It can be tested on any increasing
  approximate unit (`CompletelyPositiveMap.isStrict_iff_exists_tendsto_apply`), and on the
  quadratic forms `⟨x, φ e x⟩` (`CompletelyPositiveMap.isStrict_iff_exists_tendsto_inner`). It holds
  for every
  `φ` on a unital C⋆-algebra (`CompletelyPositiveMap.isStrict`), and follows from a dilation through
  a nondegenerate representation (`CompletelyPositiveMap.IsStrict.of_isNondegenerateAction`) or from
  a minimal dilation (`CompletelyPositiveMap.IsStrict.of_dense_span`).
* `CompletelyPositiveMap.IsStrict.ksgnsOp`: the operator `V`, with the dilation identity `ksgns_eq`,
  minimality `dense_span_range_ksgnsHom_ksgnsOp` and the norm identity `norm_ksgnsOp_sq`.
* `CompletelyPositiveMap.IsStrict.tendsto_toKSGNS`, `CompletelyPositiveMap.IsStrict.tendsto_apply`:
  along every left approximate unit, `V x` is the limit of `e ⊗ x` and `V⋆ V` is the pointwise limit
  of `φ e`.
* `CompletelyPositiveMap.IsStrict.adjoint_ksgnsOp_comp_ksgnsOp_eq_id_iff`: `V` is an isometry
  exactly when `φ e` converges pointwise to the identity along a left approximate unit. Then the
  range of `V` is complemented and `φ` is the compression of `π` to it
  (`ksgnsOp_apply_eq_starProjection`).
* `CompletelyPositiveMap.IsStrict.adjoint_ksgnsOp_comp_ksgnsOp`: `V⋆ V = φ 1` for a unital domain.

## References

* G. G. Kasparov, *Hilbert C⋆-modules: theorems of Stinespring and Voiculescu*, J. Operator
  Theory 4 (1980), 133–150.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Theorem 13.7.2.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Theorem 5.6.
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

/-- The evaluation map on the image of the algebraic tensor product. -/
@[simp] theorem ksgnsEval_toKSGNSLinearMap (t : A ⊗[ℂ] E) :
    φ.ksgnsEval (φ.toKSGNSLinearMap t) = actionLift φ t :=
  LinearMap.extendOfNorm_eq φ.denseRange_toKSGNSLinearMap ⟨_, φ.norm_actionLift_le⟩ t

@[simp] theorem ksgnsEval_toKSGNS (a : A) (x : E) : φ.ksgnsEval (φ.toKSGNS a x) = φ a x := by
  rw [← toKSGNSLinearMap_tmul, ksgnsEval_toKSGNSLinearMap, actionLift_tmul]

/-- The evaluation map is linear over the coefficient algebra. -/
@[simp] theorem ksgnsEval_smul (c : C) (z : φ.KSGNS) :
    φ.ksgnsEval (c • z) = c • φ.ksgnsEval z := by
  have h : φ.ksgnsEval.comp (CStarModule.smulCLM c) =
      (CStarModule.smulCLM c).comp φ.ksgnsEval :=
    KSGNS.ext fun a x ↦ by simp [AdjointableMap.map_smul_coeff]
  simpa using DFunLike.congr_fun h z

/-- The evaluation map `a ⊗ x ↦ φ a x` has norm `‖φ‖ ^ (1 / 2)`. -/
@[simp] theorem norm_ksgnsEval : ‖φ.ksgnsEval‖ = √‖φ.toContinuousLinearMap‖ := by
  refine le_antisymm (LinearMap.opNorm_extendOfNorm_le φ.denseRange_toKSGNSLinearMap
    (Real.sqrt_nonneg _) φ.norm_actionLift_le) ?_
  obtain h | h := (Real.sqrt_nonneg ‖φ.toContinuousLinearMap‖).eq_or_lt'
  · exact h ▸ norm_nonneg _
  refine le_of_mul_le_mul_right ?_ h
  rw [Real.mul_self_sqrt (norm_nonneg _)]
  refine φ.toContinuousLinearMap.opNorm_le_bound (by positivity) fun a ↦
    AdjointableMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [toContinuousLinearMap_apply, ← ksgnsEval_toKSGNS]
  calc ‖φ.ksgnsEval (φ.toKSGNS a x)‖
      ≤ ‖φ.ksgnsEval‖ * (√‖φ.toContinuousLinearMap‖ * ‖a‖ * ‖x‖) :=
        φ.ksgnsEval.le_opNorm_of_le ((φ.toKSGNS a).le_of_opNorm_le (φ.norm_toKSGNS_le a) x)
    _ = ‖φ.ksgnsEval‖ * √‖φ.toContinuousLinearMap‖ * ‖a‖ * ‖x‖ := by ring

/-! ### Strict completely positive maps -/

/-- A completely positive map `φ : A →CP L(E)` is *strict* when `φ e x` converges for every `x : E`
along the canonical approximate unit of `A`. This is convergence of `φ e` in the strict topology
(`isStrict_iff_exists_tendsto_multiplierStrictStarAlgEquiv`), and `IsStrict.tendsto_apply` shows
that `φ e x` then converges along every left approximate unit. It is enough to check convergence
along one increasing approximate unit (`isStrict_iff_exists_tendsto_apply`). -/
def IsStrict : Prop :=
  ∀ x : E, ∃ y, Tendsto (fun e ↦ φ e x) (CStarAlgebra.approximateUnit A) (𝓝 y)

variable {φ}

private theorem norm_toKSGNS_sub_sq_le (x : E) {e₀ e : A} (he₀ : 0 ≤ e₀) (hle : e₀ ≤ e)
    (he : ‖e‖ ≤ 1) : ‖φ.toKSGNS e x - φ.toKSGNS e₀ x‖ ^ 2 ≤
      ‖inner C x (φ e x) - inner C x (φ e₀ x)‖ := by
  have hleft : φ.toKSGNS e x - φ.toKSGNS e₀ x = φ.toKSGNS (e - e₀) x := by simp
  have hright : inner C x (φ e x) - inner C x (φ e₀ x) = inner C x (φ (e - e₀) x) := by simp
  rw [hleft, hright, CStarModule.norm_sq_eq C, inner_toKSGNS]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (AdjointableMap.le_iff_forall_inner_le.mp
      (OrderHomClass.mono φ (CStarAlgebra.star_sub_mul_sub_le_sub he₀ hle he)) x)
    (AdjointableMap.nonneg_iff_forall_inner_nonneg.mp (map_nonneg φ (star_mul_self_nonneg _)) x)

/-- If `⟨x, φ e x⟩` converges along some increasing approximate unit, then the vectors `e ⊗ x`
converge along the canonical one. -/
private theorem exists_tendsto_toKSGNS_of_inner {l : Filter A} (hl : l.IsIncreasingApproximateUnit)
    {x : E} {c : C} (h : Tendsto (fun e ↦ inner C x (φ e x)) l (𝓝 c)) :
    ∃ z, Tendsto (fun e ↦ φ.toKSGNS e x) (CStarAlgebra.approximateUnit A) (𝓝 z) := by
  have hl' := CStarAlgebra.increasingApproximateUnit A
  have := hl'.neBot
  have hc : Continuous fun e ↦ inner C x (φ e x) :=
    (CStarModule.continuous_inner_right x).comp (φ.continuous_apply_apply x)
  have hmono : Monotone fun e ↦ inner C x (φ e x) := fun _ _ hab ↦
    AdjointableMap.le_iff_forall_inner_le.mp (OrderHomClass.mono φ hab) x
  refine cauchy_map_iff_exists_tendsto.mp (CStarAlgebra.cauchy_map_approximateUnit (K := 1)
    (hl.tendsto_of_monotone hc hmono hl' h).cauchy_map fun e₀ e he₀ hle he ↦ ?_)
  simpa only [dist_eq_norm, one_mul] using norm_toKSGNS_sub_sq_le x he₀ hle he

private theorem IsStrict.exists_tendsto_toKSGNS (hφ : φ.IsStrict) (x : E) :
    ∃ z, Tendsto (fun e ↦ φ.toKSGNS e x) (CStarAlgebra.approximateUnit A) (𝓝 z) :=
  have ⟨y, hy⟩ := hφ x
  exists_tendsto_toKSGNS_of_inner (CStarAlgebra.increasingApproximateUnit A)
    (((CStarModule.continuous_inner_right x).tendsto y).comp hy)

/-- The Kasparov–Stinespring operator `V : E → φ.KSGNS` of a strict completely positive map:
`V x` is the limit of `e ⊗ x` along every left approximate unit of `A` (`IsStrict.tendsto_toKSGNS`),
and the adjoint of `V` is the evaluation `a ⊗ x ↦ φ a x` (`IsStrict.adjoint_ksgnsOp_apply`). -/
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

/-- The case of `tendsto_toKSGNS` for the canonical approximate unit, which defines `V`. -/
private theorem tendsto_toKSGNS_approximateUnit (x : E) :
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
  have h₁ := ((φ.ksgnsHom a).continuous.tendsto _).comp (hφ.tendsto_toKSGNS_approximateUnit x)
  have h₂ : Tendsto (fun e ↦ φ.toKSGNS (a * e) x) (CStarAlgebra.approximateUnit A)
      (𝓝 (φ.toKSGNS a x)) :=
    ((φ.toKSGNS.flip x).continuous.tendsto a).comp (hl.tendsto_mul_left a)
  exact tendsto_nhds_unique h₁ (by simpa [Function.comp_def] using h₂)

/-- The operator `V` is the pointwise limit of `x ↦ e ⊗ x` along every left approximate unit of `A`,
so the limit does not depend on the approximate unit. -/
theorem tendsto_toKSGNS {l : Filter A} (hl : ∀ a, Tendsto (· * a) l (𝓝 a)) (x : E) :
    Tendsto (fun e ↦ φ.toKSGNS e x) l (𝓝 (hφ.ksgnsOp x)) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  simpa using (NonUnitalStarAlgHom.isNondegenerateAction_iff_tendsto hl).mp
    φ.isNondegenerateAction_ksgnsHom (hφ.ksgnsOp x)

/-- **The Kasparov–Stinespring dilation theorem:** a strict completely positive map is
`φ a = V⋆ π(a) V`. -/
@[simp] theorem ksgns_eq (a : A) :
    hφ.ksgnsOp.adjoint.comp ((φ.ksgnsHom a).comp hφ.ksgnsOp) = φ a :=
  AdjointableMap.ext fun x ↦ by simp

/-- The Kasparov–Stinespring dilation is minimal: the vectors `π(a) V x` span a dense subspace. -/
theorem dense_span_range_ksgnsHom_ksgnsOp :
    Dense (Submodule.span ℂ (Set.range fun p : A × E ↦ φ.ksgnsHom p.1 (hφ.ksgnsOp p.2)) :
      Set φ.KSGNS) := by
  simpa using φ.dense_span_range_toKSGNS

/-- For a strict map `φ` the operators `φ e` converge pointwise to `V⋆ V` along every left
approximate unit of `A`, so the limit does not depend on the approximate unit. -/
theorem tendsto_apply {l : Filter A} (hl : ∀ a, Tendsto (· * a) l (𝓝 a)) (x : E) :
    Tendsto (fun e ↦ φ e x) l (𝓝 (hφ.ksgnsOp.adjoint.comp hφ.ksgnsOp x)) := by
  simpa [Function.comp_def] using
    (φ.ksgnsEval.continuous.tendsto _).comp (hφ.tendsto_toKSGNS hl x)

/-- The operators `φ e` converge to `V⋆ V` in the strict topology of `L(E) ≅ M(K(E))` along every
two-sided approximate unit of `A`, norm-bounded or not. -/
theorem tendsto_multiplierStrictStarAlgEquiv {l : Filter A} (hl : l.IsApproximateUnit) :
    Tendsto (fun e ↦ AdjointableMap.multiplierStrictStarAlgEquiv C E (φ e)) l
      (𝓝 (AdjointableMap.multiplierStrictStarAlgEquiv C E
        (hφ.ksgnsOp.adjoint.comp hφ.ksgnsOp))) := by
  -- `φ e k = V⋆ π(e) V k`, and `π(e) V k → V k` in norm because `V k` is module-compact.
  have h {l : Filter A} (hl : ∀ a, Tendsto (· * a) l (𝓝 a)) {k : AdjointableMap C E E}
      (hk : k ∈ AdjointableMap.compactOperator C E E) :
      Tendsto (fun e ↦ (φ e).comp k) l
        (𝓝 ((hφ.ksgnsOp.adjoint.comp hφ.ksgnsOp).comp k)) := by
    have hlim := ((AdjointableMap.compL hφ.ksgnsOp.adjoint).continuous.tendsto _).comp
      (φ.isNondegenerateAction_ksgnsHom.tendsto_comp_of_mem_compactOperator hl
        (AdjointableMap.comp_mem_compactOperator_left hφ.ksgnsOp hk))
    simp only [← hφ.ksgns_eq]
    simpa only [Function.comp_def, AdjointableMap.compL_apply, AdjointableMap.comp_assoc] using hlim
  refine AdjointableMap.tendsto_multiplierStrictStarAlgEquiv_iff_forall_mem_compactOperator.mpr
    fun k hk ↦ ⟨h hl.tendsto_mul_right hk, ?_⟩
  -- The adjoint of `k φ e` is `φ (star e) k⋆`, and `star e` is a left approximate unit.
  have hstar (a : A) : Tendsto (· * a) (l.map star) (𝓝 a) := by
    simpa [Function.comp_def, tendsto_map'_iff] using (hl.tendsto_mul_left (star a)).star
  simpa [Function.comp_def, AdjointableMap.adjoint_comp, map_star,
    AdjointableMap.star_eq_adjoint] using
    (AdjointableMap.continuous_adjoint.tendsto _).comp
      ((h hstar (AdjointableMap.adjoint_mem_compactOperator hk)).comp tendsto_map)

/-- The squared norm of `V` is the norm of `φ`. -/
@[simp] theorem norm_ksgnsOp_sq : ‖hφ.ksgnsOp‖ ^ 2 = ‖φ.toContinuousLinearMap‖ := by
  have h : hφ.ksgnsOp.adjoint.toContinuousLinearMap = φ.ksgnsEval :=
    ContinuousLinearMap.ext hφ.adjoint_ksgnsOp_apply
  rw [← AdjointableMap.norm_adjoint, ← AdjointableMap.norm_toContinuousLinearMap, h,
    norm_ksgnsEval, Real.sq_sqrt (norm_nonneg _)]

/-- The operator `V` is an isometry exactly when `φ e` converges pointwise to the identity. This can
be tested on any left approximate unit `l` of `A`. -/
theorem adjoint_ksgnsOp_comp_ksgnsOp_eq_id_iff {l : Filter A} [l.NeBot]
    (hl : ∀ a, Tendsto (· * a) l (𝓝 a)) :
    hφ.ksgnsOp.adjoint.comp hφ.ksgnsOp = .id C E ↔ ∀ x, Tendsto (fun e ↦ φ e x) l (𝓝 x) := by
  have hlim := hφ.tendsto_apply hl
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

/-- Strictness can be tested on quadratic forms: the map `φ` is strict exactly when `⟨x, φ e x⟩`
converges for every `x` along `l`, for any increasing approximate unit `l` of `A`. -/
theorem isStrict_iff_exists_tendsto_inner {l : Filter A} (hl : l.IsIncreasingApproximateUnit) :
    φ.IsStrict ↔ ∀ x : E, ∃ c, Tendsto (fun e ↦ inner C x (φ e x)) l (𝓝 c) := by
  refine ⟨fun hφ x ↦ ⟨_, ((CStarModule.continuous_inner_right x).tendsto _).comp
    (hφ.tendsto_apply hl.tendsto_mul_right x)⟩, fun h x ↦ ?_⟩
  obtain ⟨c, hc⟩ := h x
  obtain ⟨z, hz⟩ := exists_tendsto_toKSGNS_of_inner hl hc
  exact ⟨_, by simpa [Function.comp_def] using (φ.ksgnsEval.continuous.tendsto z).comp hz⟩

/-- Strictness can be tested on any increasing approximate unit `l` of `A`: the map `φ` is strict
exactly when `φ e x` converges along `l` for every `x`. -/
theorem isStrict_iff_exists_tendsto_apply {l : Filter A} (hl : l.IsIncreasingApproximateUnit) :
    φ.IsStrict ↔ ∀ x : E, ∃ y, Tendsto (fun e ↦ φ e x) l (𝓝 y) :=
  ⟨fun hφ x ↦ ⟨_, hφ.tendsto_apply hl.tendsto_mul_right x⟩, fun h ↦
    (isStrict_iff_exists_tendsto_inner hl).mpr fun x ↦ (h x).imp' (inner C x) fun y hy ↦
      ((CStarModule.continuous_inner_right x).tendsto y).comp hy⟩

/-- A completely positive map `φ` is strict exactly when `φ e` converges in the strict topology of
`L(E) ≅ M(K(E))` along `l`, for any increasing approximate unit `l` of `A`. -/
theorem isStrict_iff_exists_tendsto_multiplierStrictStarAlgEquiv {l : Filter A}
    (hl : l.IsIncreasingApproximateUnit) :
    φ.IsStrict ↔ ∃ T : AdjointableMap C E E,
      Tendsto (fun e ↦ AdjointableMap.multiplierStrictStarAlgEquiv C E (φ e)) l
        (𝓝 (AdjointableMap.multiplierStrictStarAlgEquiv C E T)) :=
  ⟨fun hφ ↦ ⟨_, hφ.tendsto_multiplierStrictStarAlgEquiv hl.toIsApproximateUnit⟩, fun ⟨T, hT⟩ ↦
    (isStrict_iff_exists_tendsto_apply hl).mpr fun x ↦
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

/-- A dilation `W⋆ ρ(a) W = φ a` that is minimal, in the sense that the vectors `ρ a (W x)` span a
dense subspace, forces `φ` to be strict. -/
theorem IsStrict.of_dense_span {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul C G]
    [CStarModule C G] {ρ : A →⋆ₙₐ[ℂ] AdjointableMap C G G} {W : AdjointableMap C E G}
    (hW : ∀ a, W.adjoint.comp ((ρ a).comp W) = φ a)
    (hd : Dense (Submodule.span ℂ (Set.range fun p : A × E ↦ ρ p.1 (W p.2)) : Set G)) :
    φ.IsStrict :=
  .of_isNondegenerateAction (.of_dense_span_range hd) W hW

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

/-- For a unital domain, `V x = 1 ⊗ x`. -/
theorem IsStrict.ksgnsOp_apply (x : E) : hψ.ksgnsOp x = ψ.toKSGNS 1 x := by
  simpa using hψ.ksgnsHom_ksgnsOp 1 x

/-- For a unital domain, `V⋆ (V x) = φ 1 x`. -/
@[simp] theorem IsStrict.ksgnsEval_ksgnsOp (x : E) : ψ.ksgnsEval (hψ.ksgnsOp x) = ψ 1 x := by
  rw [hψ.ksgnsOp_apply, ksgnsEval_toKSGNS]

/-- For a unital domain, `V⋆ V = φ 1`. So `V` is an isometry exactly when `φ` is unital. -/
@[simp] theorem IsStrict.adjoint_ksgnsOp_comp_ksgnsOp :
    hψ.ksgnsOp.adjoint.comp hψ.ksgnsOp = ψ 1 :=
  AdjointableMap.ext fun x ↦ by simp

end Unital

end CompletelyPositiveMap
