/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Bounded composition in the strong operator topology

Composition preserves pointwise convergence when the outer operators are uniformly bounded
in operator norm. Only that family needs a bound, and neither space needs completeness.
For sequences on a Banach space the bound follows automatically from Banach–Steinhaus.
The operator norm is lower semicontinuous under strong convergence, `‖T₀‖ ≤ liminf ‖T_i‖`
(`ContinuousLinearMap.enorm_le_liminf_enorm_of_tendsto`).

On a complete real or complex Hilbert space, orthogonal projections form a strongly closed
set. Their uniform norm bound lets idempotence pass to the strong limit; self-adjointness
passes through inner products. Positivity also passes to strong limits, on any real or complex
inner product space (`ContinuousLinearMap.IsPositive.of_tendsto_pointwise`). The closedness
statement uses Mathlib's `PointwiseConvergenceCLM` copy, leaving the norm topology on continuous
linear maps unchanged.

For normal operators with a normal strong limit, the adjoints also converge strongly
(`ContinuousLinearMap.tendsto_adjoint_apply_of_isStarNormal`).

For a finite-dimensional domain, the pointwise convergence criterion
`ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional` gives the equivalence
`ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional` between the norm and strong
operator topologies. For a finite-dimensional intermediate space, joint continuity of
composition is given by `PointwiseConvergenceCLM.continuous_comp_of_finiteDimensional`,
and multiplication is its endomorphism special case
(`PointwiseConvergenceCLM.continuous_mul_of_finiteDimensional`).

## References

* Kadison–Ringrose, *Fundamentals of the Theory of Operator Algebras I*, §2.4.
-/

public section

open Filter Topology
open scoped InnerProduct InnerProductSpace

section FiniteDimensional

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- On a finite-dimensional domain, the operator-norm and strong operator topologies
give continuously linearly equivalent copies of the space of continuous linear maps. -/
def ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional [FiniteDimensional 𝕜 E] :
    (E →L[𝕜] F) ≃L[𝕜] (E →Lₚₜ[𝕜] F) where
  __ := LinearEquiv.refl 𝕜 (E →L[𝕜] F)
  -- Both identifications are the identity on the underlying continuous linear maps.
  continuous_toFun :=
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E F).continuous
  continuous_invFun := continuous_iff_continuousAt.mpr fun T ↦
    have hx (x : E) : Tendsto (fun S : E →Lₚₜ[𝕜] F ↦ S x) (𝓝 T) (𝓝 (T x)) :=
      (PointwiseConvergenceCLM.evalCLM (RingHom.id 𝕜) F x :
        (E →Lₚₜ[𝕜] F) →L[𝕜] F).continuous.tendsto T
    ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.mp hx

/-- The finite-dimensional equivalence sends a norm-topologized map to its pointwise copy. -/
@[simp]
theorem ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional_apply
    [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    toPointwiseConvergenceCLMOfFiniteDimensional T =
      toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E F T := by
  rfl

/-- The inverse finite-dimensional equivalence recovers the operator-norm copy. -/
@[simp]
theorem ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional_symm_apply
    [FiniteDimensional 𝕜 E] (T : E →Lₚₜ[𝕜] F) :
    toPointwiseConvergenceCLMOfFiniteDimensional.symm T = (T : E →L[𝕜] F) := by
  rfl

/-- Composition is jointly continuous for the strong operator topologies when the
intermediate space is finite-dimensional. -/
theorem PointwiseConvergenceCLM.continuous_comp_of_finiteDimensional [FiniteDimensional 𝕜 F] :
    Continuous (fun p : (F →Lₚₜ[𝕜] G) × (E →Lₚₜ[𝕜] F) ↦
      ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E G
        ((p.1 : F →L[𝕜] G).comp (p.2 : E →L[𝕜] F))) := by
  apply PointwiseConvergenceCLM.continuous_of_continuous_eval
  intro x
  let e : (F →L[𝕜] G) ≃L[𝕜] (F →Lₚₜ[𝕜] G) :=
    ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional
  have hS : Continuous fun p : (F →Lₚₜ[𝕜] G) × (E →Lₚₜ[𝕜] F) ↦ e.symm p.1 :=
    e.symm.continuous.comp continuous_fst
  have hT : Continuous fun p : (F →Lₚₜ[𝕜] G) × (E →Lₚₜ[𝕜] F) ↦ p.2 x :=
    (PointwiseConvergenceCLM.evalCLM (RingHom.id 𝕜) F x).continuous.comp continuous_snd
  refine (hS.clm_apply hT).congr fun p ↦ ?_
  rw [ContinuousLinearMap.toPointwiseConvergenceCLM_apply_apply]
  exact (ContinuousLinearMap.comp_apply (e.symm p.1) (p.2 : E →L[𝕜] F) x).symm

/-- Operator multiplication `(S, T) ↦ S * T` is jointly continuous for the strong operator
topology when the underlying space is finite-dimensional. -/
theorem PointwiseConvergenceCLM.continuous_mul_of_finiteDimensional [FiniteDimensional 𝕜 E] :
    Continuous (fun p : (E →Lₚₜ[𝕜] E) × (E →Lₚₜ[𝕜] E) ↦
      ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional
        (ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional.symm p.1 *
          ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional.symm p.2)) := by
  simp only [ContinuousLinearMap.mul_def]
  simpa only [ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional_apply,
    ContinuousLinearMap.toPointwiseConvergenceCLMOfFiniteDimensional_symm_apply] using
    (continuous_comp_of_finiteDimensional (𝕜 := 𝕜) (E := E) (F := E) (G := E))

end FiniteDimensional

namespace ContinuousLinearMap

variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A strongly convergent sequence of operators on a Banach space is uniformly norm bounded. -/
theorem exists_norm_le_of_tendsto_pointwise [CompleteSpace E]
    {T : ℕ → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (T₀ x))) :
    ∃ C : ℝ, ∀ n, ‖T n‖ ≤ C := by
  apply banach_steinhaus
  intro x
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hT x)).exists_norm_le
  exact ⟨C, fun n => hC _ (Set.mem_range_self n)⟩

/-- Strong convergence is preserved by composition when the outer operators are eventually
uniformly norm bounded. The inner operators need no norm bound. -/
theorem tendsto_comp_apply_of_eventually_norm_le {l : Filter ι}
    {S : ι → F →L[𝕜] G} {T : ι → E →L[𝕜] F}
    {S₀ : F →L[𝕜] G} {T₀ : E →L[𝕜] F} {C : ℝ}
    (hS : ∀ y, Tendsto (fun i => S i y) l (𝓝 (S₀ y)))
    (hT : ∀ x, Tendsto (fun i => T i x) l (𝓝 (T₀ x)))
    (hC : ∀ᶠ i in l, ‖S i‖ ≤ C) (x : E) :
    Tendsto (fun i => (S i).comp (T i) x) l (𝓝 (S₀.comp T₀ x)) :=
  tendsto_apply_of_eventually_norm_le (T := S) (g := fun i => T i x)
    hC (hS (T₀ x)) (hT x)

/-- Composition of strongly continuous operator families is strongly continuous on any set
where the outer family has a common operator-norm bound. Taking the parameter space to be a
product of strong operator spaces gives joint continuity on norm-bounded sets. -/
theorem continuousOn_pointwise_comp_of_norm_le {X : Type*} [TopologicalSpace X]
    {S : X → F →L[𝕜] G} {T : X → E →L[𝕜] F} {s : Set X} {C : ℝ}
    (hS : ContinuousOn (fun x => toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) F G (S x)) s)
    (hT : ContinuousOn (fun x => toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E F (T x)) s)
    (hC : ∀ x ∈ s, ‖S x‖ ≤ C) :
    ContinuousOn (fun x =>
      toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E G ((S x).comp (T x))) s := by
  intro x hx
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  -- Evaluation of `toPointwiseConvergenceCLM … f` is definitionally evaluation of `f`,
  -- in both the hypotheses and the composition goal.
  exact tendsto_comp_apply_of_eventually_norm_le
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp (hS x hx))
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp (hT x hx))
    (eventually_mem_nhdsWithin.mono fun y hy => hC y hy)

/-- On a Banach intermediate space, composition preserves strong convergence of sequences
without an explicit uniform bound. This does not assert joint continuity on the whole space. -/
theorem tendsto_comp_apply_of_tendsto_pointwise [CompleteSpace F]
    {S : ℕ → F →L[𝕜] G} {T : ℕ → E →L[𝕜] F}
    {S₀ : F →L[𝕜] G} {T₀ : E →L[𝕜] F}
    (hS : ∀ y, Tendsto (fun n => S n y) atTop (𝓝 (S₀ y)))
    (hT : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (T₀ x))) (x : E) :
    Tendsto (fun n => (S n).comp (T n) x) atTop (𝓝 (S₀.comp T₀ x)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto_pointwise hS
  exact tendsto_comp_apply_of_eventually_norm_le hS hT (Eventually.of_forall hC) x

/-- **The operator norm under strong convergence.** If `T_i` converges strongly to `T₀`, then
`‖T₀‖ ≤ liminf_i ‖T_i‖`. -/
theorem enorm_le_liminf_enorm_of_tendsto {l : Filter ι} {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT : ∀ x, Tendsto (fun i => T i x) l (𝓝 (T₀ x))) :
    ‖T₀‖ₑ ≤ liminf (fun i => ‖T i‖ₑ) l := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault) ?_
  lift c to NNReal using hc.ne_top
  have hc' : (c : ℝ) < ‖T₀‖ := by
    rw [eNorm_eq_nnNorm] at hc
    exact_mod_cast hc
  -- Some vector witnesses `c < ‖T₀‖`, and then also `c < ‖T_i‖` for eventually all `i`.
  obtain ⟨x, hx⟩ : ∃ x, (c : ℝ) * ‖x‖ < ‖T₀ x‖ := by
    by_contra! h
    exact hc'.not_ge (T₀.opNorm_le_bound c.coe_nonneg h)
  filter_upwards [(hT x).norm.eventually_const_lt hx] with i hi
  have : (c : ℝ) < ‖T i‖ :=
    lt_of_mul_lt_mul_right (hi.trans_le ((T i).le_opNorm x)) (norm_nonneg x)
  rw [eNorm_eq_nnNorm]
  exact_mod_cast this.le

end ContinuousLinearMap

/-! ### Strong convergence of normal operators -/

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- If normal operators `T a` converge strongly to a normal operator `T₀`, then their adjoints
converge strongly to `T₀†`. -/
theorem tendsto_adjoint_apply_of_isStarNormal {α : Type*} {l : Filter α}
    {T : α → E →L[𝕜] E} {T₀ : E →L[𝕜] E} (hT : ∀ᶠ a in l, IsStarNormal (T a))
    (hT₀ : IsStarNormal T₀) (h : ∀ x, Tendsto (fun a ↦ T a x) l (𝓝 (T₀ x))) (y : E) :
    Tendsto (fun a ↦ ((T a)†) y) l (𝓝 ((T₀†) y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- Expand `‖(T a)† y - T₀† y‖²` and use `‖(T a)† y‖ = ‖T a y‖` for the normal `T a`.
  have hsq : ∀ᶠ a in l, ‖T a y‖ ^ 2 - 2 * RCLike.re ⟪y, T a ((T₀†) y)⟫_𝕜 + ‖(T₀†) y‖ ^ 2 =
      ‖((T a)†) y - (T₀†) y‖ ^ 2 := by
    filter_upwards [hT] with a ha
    rw [@norm_sub_sq 𝕜, ← isStarNormal_iff_norm_eq_adjoint.mp ha y, adjoint_inner_left]
  -- The expanded expression tends to the same expression for `T₀`, which vanishes.
  have h0 : ‖T₀ y‖ ^ 2 - 2 * RCLike.re ⟪y, T₀ ((T₀†) y)⟫_𝕜 + ‖(T₀†) y‖ ^ 2 = 0 := by
    rw [← adjoint_inner_left, isStarNormal_iff_norm_eq_adjoint.mp hT₀ y, ← @norm_sub_sq 𝕜,
      sub_self, norm_zero, zero_pow two_ne_zero]
  have hlim := (((h y).norm.pow 2).sub ((((RCLike.continuous_re (K := 𝕜)).tendsto _).comp
    ((tendsto_const_nhds (x := y)).inner (h ((T₀†) y)))).const_mul 2)).add
      (tendsto_const_nhds (x := ‖(T₀†) y‖ ^ 2))
  rw [h0] at hlim
  simpa [Real.sqrt_sq (norm_nonneg _)] using (hlim.congr' hsq).sqrt

end ContinuousLinearMap

/-! ### Strong limits of positive operators -/

namespace ContinuousLinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A strong limit of positive operators is positive. -/
theorem IsPositive.of_tendsto_pointwise {l : Filter ι} [l.NeBot]
    {T : ι → E →L[𝕜] E} {T₀ : E →L[𝕜] E} (hT : ∀ᶠ i in l, (T i).IsPositive)
    (hlim : ∀ x, Tendsto (fun i => T i x) l (𝓝 (T₀ x))) : T₀.IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · exact tendsto_nhds_unique
      (((hlim x).inner tendsto_const_nhds).congr' (hT.mono fun i hi => hi.isSymmetric x y))
      (tendsto_const_nhds.inner (hlim y))
  · rw [reApplyInnerSelf_apply]
    exact ge_of_tendsto ((RCLike.continuous_re.tendsto _).comp
      ((hlim x).inner tendsto_const_nhds)) (hT.mono fun i hi => hi.re_inner_nonneg_left x)

end ContinuousLinearMap

namespace IsStarProjection

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A strong limit of orthogonal projections is an orthogonal projection, for arbitrary nets
and with no separability or dimension restriction. -/
theorem of_tendsto_pointwise {l : Filter ι} [l.NeBot]
    {P : ι → H →L[𝕜] H} {P₀ : H →L[𝕜] H}
    (hP : ∀ᶠ i in l, IsStarProjection (P i))
    (hlim : ∀ x, Tendsto (fun i => P i x) l (𝓝 (P₀ x))) : IsStarProjection P₀ := by
  have hsq := ContinuousLinearMap.tendsto_comp_apply_of_eventually_norm_le hlim hlim
    (hP.mono fun i hi => hi.norm_le _)
  have hidem : IsIdempotentElem P₀ := by
    apply ContinuousLinearMap.ext
    intro x
    exact tendsto_nhds_unique (hsq x)
      ((hlim x).congr' (hP.mono fun i hi => congrArg (fun T : H →L[𝕜] H => T x)
        hi.isIdempotentElem.eq.symm))
  refine ⟨hidem, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_⟩
  exact tendsto_nhds_unique
    (((hlim x).inner tendsto_const_nhds).congr' (hP.mono fun i hi =>
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hi.isSelfAdjoint x y)))
    (tendsto_const_nhds.inner (hlim y))

end IsStarProjection

namespace PointwiseConvergenceCLM

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Orthogonal projections are closed in the strong operator topology. -/
theorem isClosed_image_toPointwiseConvergenceCLM_setOf_isStarProjection :
    IsClosed (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H ''
      {P : H →L[𝕜] H | IsStarProjection P}) := by
  refine isClosed_iff_forall_filter.mpr fun P l hl hmem hlim => ?_
  have : l.NeBot := hl -- Supplies the instance for `IsStarProjection.of_tendsto_pointwise`.
  -- `ofFun.symm` and `toPointwiseConvergenceCLM` preserve the underlying operator
  -- definitionally, so their evaluations agree and rewrapping the limit gives `P`.
  refine ⟨(UniformConvergenceCLM.ofFun (RingHom.id 𝕜) H _).symm P,
    IsStarProjection.of_tendsto_pointwise ?_ (tendsto_iff_forall_tendsto.mp hlim), rfl⟩
  apply Filter.Eventually.mono (le_principal_iff.mp hmem)
  rintro i ⟨Q, hQ, hQi⟩
  subst i
  exact hQ

end PointwiseConvergenceCLM
