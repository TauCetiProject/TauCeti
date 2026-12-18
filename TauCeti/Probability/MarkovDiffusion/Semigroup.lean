/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Semigroups.Generation.Form
public import TauCeti.Probability.MarkovDiffusion.DirichletForm
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.Symmetric
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# The generator and the semigroup of a diffusion triple

Let `(E, μ, Γ)` be a diffusion triple with test algebra `A₀`, generator `L` on `A₀` and closed
Dirichlet form `ℰ` on `L²(μ)` with domain `𝒟(ℰ)` (`TauCeti.DiffusionTriple.closedDirichletForm`).
The closed form represents a nonnegative self-adjoint operator `𝐄` on `L²(μ)`, with
`ℰ(u, v) = ⟪𝐄 u, v⟫` (`TauCeti.SemiboundedForm.operator`; it is the Friedrichs extension of `-L`
on `A₀`). The **generator** of the triple is the nonpositive self-adjoint operator
`L = -𝐄` on `L²(μ)` (`TauCeti.DiffusionTriple.generator`). It extends `L` on the classes of test
functions, and its graph is described by testing against `A₀` only: `u ∈ 𝒟(L)` with `L u = w`
exactly when `u ∈ 𝒟(ℰ)` and `ℰ(u, f) = -⟪w, f⟫` for every `f ∈ A₀`.

Being dissipative (`⟪L u, u⟫ = -ℰ(u, u) ≤ 0`) with `1 - L` surjective, `L` is m-dissipative, so by
the Lumer–Phillips theorem it generates a strongly continuous contraction semigroup
`P_t = e^{tL}` on `L²(μ)` (`TauCeti.DiffusionTriple.semigroup`), the semigroup of the triple. It is
also the exponential shift `e^{t} S_t` of the semigroup `S_t` of the coercive form `ℰ + ⟪·, ·⟫` on
`𝒟(ℰ)`, the inner product of the form space. Since `L` is symmetric, every `P_t` is self-adjoint.

## Main definitions

* `TauCeti.DiffusionTriple.generator`: the generator `L`, a self-adjoint operator on `L²(μ)`.
* `TauCeti.DiffusionTriple.semigroup`: the contraction semigroup `P_t = e^{tL}` on `L²(μ)`.

## Main statements

* `TauCeti.DiffusionTriple.closedDirichletForm_form_eq_neg_inner_generator`:
  `ℰ(u, v) = -⟪L u, v⟫` for `u ∈ 𝒟(L)` and `v ∈ 𝒟(ℰ)`.
* `TauCeti.DiffusionTriple.isSelfAdjoint_generator`,
  `TauCeti.DiffusionTriple.inner_generator_self_nonpos`: `L` is self-adjoint and nonpositive.
* `TauCeti.DiffusionTriple.mem_graph_generator_iff`,
  `TauCeti.DiffusionTriple.mem_domain_generator_iff`: the graph and the domain of `L`, tested
  against `A₀`.
* `TauCeti.DiffusionTriple.testGenerator_le_generator`, `TauCeti.DiffusionTriple.generator_toL2`:
  `L` extends the generator on test functions.
* `TauCeti.DiffusionTriple.semigroup_generator`: the generator of `P_t` is `L`, and
  `TauCeti.DiffusionTriple.eq_semigroup_iff_generator_eq`: `P_t` is the only strongly continuous
  semigroup with generator `L`.
* `TauCeti.DiffusionTriple.semigroup_eq_expShift_formSemigroup`: `P_t` is the exponential shift
  `e^{t} S_t` of the semigroup `S_t = e^{-t(1 - L)}` of the coercive form `ℰ + ⟪·, ·⟫` on `𝒟(ℰ)`
  (`IsCoercive.formSemigroup`).
* `TauCeti.DiffusionTriple.isSelfAdjoint_semigroup`: every `P_t` is self-adjoint.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: §1.4, §3.1.4.
* M. Fukushima, Y. Oshima and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., de Gruyter, 2011: §1.3 (the generator and the semigroup of a closed form).
-/

public section

noncomputable section

open MeasureTheory LinearPMap TauCeti.Semigroups
open scoped InnerProductSpace NNReal

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E}

/-! ### The generator -/

variable (T) in
/-- The **generator** of a diffusion triple: the nonpositive self-adjoint operator `L = -𝐄` on
`L²(μ)`, where `𝐄` is the operator represented by the closed Dirichlet form, so that
`ℰ(u, v) = -⟪L u, v⟫` (`TauCeti.DiffusionTriple.closedDirichletForm_form_eq_neg_inner_generator`).
It extends the generator `L` on test functions
(`TauCeti.DiffusionTriple.testGenerator_le_generator`). -/
def generator : Lp ℝ 2 T.μ →ₗ.[ℝ] Lp ℝ 2 T.μ :=
  -T.closedDirichletForm.operator dense_domain_closedDirichletForm

variable (T) in
/-- The generator is minus the operator represented by the closed Dirichlet form. -/
theorem generator_def :
    T.generator = -T.closedDirichletForm.operator dense_domain_closedDirichletForm :=
  (rfl)

/-- The domain `𝒟(L)` of the generator lies in the domain `𝒟(ℰ)` of the closed Dirichlet form. -/
theorem domain_generator_le : T.generator.domain ≤ T.closedDirichletForm.domain :=
  T.closedDirichletForm.domain_operator_le _

/-- **Integration by parts on the generator domain**: `ℰ(u, v) = -⟪L u, v⟫` for `u ∈ 𝒟(L)` and
`v ∈ 𝒟(ℰ)`. -/
theorem closedDirichletForm_form_eq_neg_inner_generator (u : T.generator.domain)
    (v : T.closedDirichletForm.domain) :
    T.closedDirichletForm.form ⟨u, domain_generator_le u.property⟩ v =
      -⟪T.generator u, (v : Lp ℝ 2 T.μ)⟫_ℝ := by
  have h : T.generator u = -T.closedDirichletForm.operator dense_domain_closedDirichletForm u :=
    LinearPMap.neg_apply _ u
  rw [h, inner_neg_left, neg_neg]
  exact T.closedDirichletForm.form_eq_inner_operator _ u v

/-- The generator is nonpositive: `⟪L u, u⟫ = -ℰ(u, u) ≤ 0`. -/
theorem inner_generator_self_nonpos (u : T.generator.domain) :
    ⟪T.generator u, (u : Lp ℝ 2 T.μ)⟫_ℝ ≤ 0 := by
  have h := T.closedDirichletForm_form_self_nonneg ⟨u, domain_generator_le u.property⟩
  rw [closedDirichletForm_form_eq_neg_inner_generator] at h
  exact neg_nonneg.1 h

/-- The generator is symmetric: `⟪L u, v⟫ = ⟪u, L v⟫` on its domain. -/
theorem isFormalAdjoint_generator : T.generator.IsFormalAdjoint T.generator := by
  intro u v
  have h := T.closedDirichletForm.form_apply_eq_star ⟨u, domain_generator_le u.property⟩
    ⟨v, domain_generator_le v.property⟩
  rw [closedDirichletForm_form_eq_neg_inner_generator,
    closedDirichletForm_form_eq_neg_inner_generator, star_trivial] at h
  linarith [real_inner_comm (u : Lp ℝ 2 T.μ) (T.generator v)]

/-- `1` lies in the resolvent set of the generator: `1 - L = 1 + 𝐄` is invertible. -/
private theorem one_mem_continuousResolventSet_generator :
    (1 : ℝ) ∈ T.generator.continuousResolventSet := by
  rw [generator_def, ← neg_neg (1 : ℝ), mem_continuousResolventSet_neg_iff]
  simpa using T.closedDirichletForm.neg_ofReal_mem_continuousResolventSet_operator
    (T.isAdmissibleShift_closedDirichletForm one_pos) dense_domain_closedDirichletForm
    isClosed_closedDirichletForm

variable (T) in
/-- The generator is self-adjoint. -/
theorem isSelfAdjoint_generator : IsSelfAdjoint T.generator :=
  T.isFormalAdjoint_generator.isSelfAdjoint_of_surjective_smul_sub (c := 1) (by simp)
    (smul_sub_bijective one_mem_continuousResolventSet_generator).surjective

variable (T) in
/-- The generator is m-dissipative: `⟪L u, u⟫ ≤ 0` and `1 - L` is surjective. -/
theorem isMDissipative_generator : IsMDissipative T.generator :=
  ((isDissipative_iff_real_inner_nonpos _).2 inner_generator_self_nonpos).isMDissipative one_pos
    (smul_sub_bijective one_mem_continuousResolventSet_generator).surjective

/-- **The graph of the generator, tested against `A₀`.** `u ∈ 𝒟(L)` with `L u = w` exactly when
`u ∈ 𝒟(ℰ)` and `ℰ(u, f) = -⟪w, f⟫` for every test function `f`. -/
theorem mem_graph_generator_iff {u w : Lp ℝ 2 T.μ} :
    (u, w) ∈ T.generator.graph ↔ ∃ hu : u ∈ T.closedDirichletForm.domain, ∀ f : T.A₀,
      T.closedDirichletForm.form ⟨u, hu⟩ ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩ =
        -⟪w, T.toL2 f⟫_ℝ := by
  constructor
  · rw [mem_graph_iff]
    rintro ⟨y, rfl, rfl⟩
    exact ⟨domain_generator_le y.property, fun f ↦
      closedDirichletForm_form_eq_neg_inner_generator y _⟩
  · rintro ⟨hu, h⟩
    have hα := T.isAdmissibleShift_closedDirichletForm (α := 1) one_pos
    -- Both sides of `ℰ(u, v) = ⟪-w, v⟫` are continuous in `v` for the form norm, and they agree on
    -- the classes of test functions, which are dense for the form norm.
    have heq : (fun x ↦ T.closedDirichletForm.formCLM hα
          (T.closedDirichletForm.toFormSpace hα ⟨u, hu⟩) x) =
        fun x ↦ ⟪-w, T.closedDirichletForm.inclusion hα x⟫_ℝ :=
      (denseRange_toFormSpace_toL2 hα).equalizer (ContinuousLinearMap.continuous _)
        (continuous_const.inner (T.closedDirichletForm.inclusion hα).continuous) <|
        funext fun f ↦ by
          simp only [Function.comp_apply, SemiboundedForm.formCLM_toFormSpace,
            SemiboundedForm.inclusion_toFormSpace, inner_neg_left, h f]
    have hneg : (u, -w) ∈ (T.closedDirichletForm.operator dense_domain_closedDirichletForm).graph :=
      (T.closedDirichletForm.mem_graph_operator_iff _).2 ⟨⟨u, hu⟩, rfl, fun v ↦ by
        simpa only [SemiboundedForm.formCLM_toFormSpace, SemiboundedForm.inclusion_toFormSpace]
          using congrFun heq (T.closedDirichletForm.toFormSpace hα v)⟩
    rw [generator_def, neg_graph]
    exact Submodule.mem_map.2 ⟨(u, -w), hneg, by simp⟩

/-- **The domain of the generator, tested against `A₀`.** `u ∈ 𝒟(L)` exactly when `u ∈ 𝒟(ℰ)` and
`f ↦ ℰ(u, f)` is represented on test functions by `-⟪w, f⟫` for some `w ∈ L²(μ)`. -/
theorem mem_domain_generator_iff {u : Lp ℝ 2 T.μ} :
    u ∈ T.generator.domain ↔ ∃ hu : u ∈ T.closedDirichletForm.domain, ∃ w : Lp ℝ 2 T.μ,
      ∀ f : T.A₀, T.closedDirichletForm.form ⟨u, hu⟩
        ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩ = -⟪w, T.toL2 f⟫_ℝ := by
  simp_rw [LinearPMap.mem_domain_iff, mem_graph_generator_iff]
  exact exists_comm

/-- **The generator extends the generator on test functions.** -/
theorem testGenerator_le_generator : T.testGenerator ≤ T.generator := by
  refine le_of_le_graph fun ⟨a, b⟩ hp ↦ ?_
  obtain ⟨x, rfl, rfl⟩ := (mem_graph_iff _).1 hp
  obtain ⟨f, rfl⟩ := exists_eq_toL2 x
  refine mem_graph_generator_iff.2 ⟨toL2_mem_domain_closedDirichletForm f, fun g ↦ ?_⟩
  rw [closedDirichletForm_form_toL2, ← inner_neg_testGenerator_toL2, LinearPMap.neg_apply,
    inner_neg_left]

/-- The class of a test function lies in the domain of the generator. -/
theorem toL2_mem_domain_generator (f : T.A₀) : T.toL2 f ∈ T.generator.domain :=
  testGenerator_le_generator.1 (toL2_mem_domain_testGenerator f)

/-- The generator on the class of a test function `f` is the class of `L f`. -/
@[simp]
theorem generator_toL2 (f : T.A₀) :
    T.generator ⟨T.toL2 f, toL2_mem_domain_generator f⟩ =
      (memLp_two_of_mem (T.L_mem f f.property)).toLp (T.L f) := by
  rw [← testGenerator_toL2]
  exact (testGenerator_le_generator.2 rfl).symm

/-- The domain of the generator is dense in `L²(μ)`. -/
theorem dense_domain_generator : Dense (T.generator.domain : Set (Lp ℝ 2 T.μ)) :=
  dense_domain_testGenerator.mono testGenerator_le_generator.1

/-! ### The semigroup -/

variable (T) in
/-- The **semigroup** `P_t = e^{tL}` of a diffusion triple: the strongly continuous contraction
semigroup on `L²(μ)` generated by `L` (`TauCeti.DiffusionTriple.semigroup_generator`), given by the
Lumer–Phillips theorem. -/
def semigroup : ContractionSemigroup (Lp ℝ 2 T.μ) :=
  (T.isMDissipative_generator).yosidaLimitSemigroup dense_domain_generator

variable (T) in
/-- The generator of the semigroup `P_t` is `L`. -/
@[simp]
theorem semigroup_generator : T.semigroup.toStronglyContinuousSemigroup.generator = T.generator :=
  (T.isMDissipative_generator).yosidaLimitSemigroup_generator dense_domain_generator

/-- `P_t` is the only strongly continuous semigroup on `L²(μ)` whose generator is `L`. -/
theorem eq_semigroup_iff_generator_eq {S : StronglyContinuousSemigroup (Lp ℝ 2 T.μ)} :
    S = T.semigroup.toStronglyContinuousSemigroup ↔ S.generator = T.generator := by
  rw [← semigroup_generator]
  exact StronglyContinuousSemigroup.generator_injective.eq_iff.symm

/-- For `x ∈ 𝒟(L)`, the inner product of the form space `𝒟(ℰ)`, with norm
`(ℰ(u, u) + ‖u‖₂²) ^ (1 / 2)`, is `⟪x, v⟫_{𝒟(ℰ)} = ⟪x - L x, v⟫`. -/
private theorem inner_toFormSpace_eq_inner_sub_generator (x : T.generator.domain)
    (v : T.closedDirichletForm.FormSpace 1 (T.isAdmissibleShift_closedDirichletForm one_pos)) :
    innerSL ℝ (T.closedDirichletForm.toFormSpace _ ⟨x, domain_generator_le x.property⟩) v =
      ⟪(x : Lp ℝ 2 T.μ) - T.generator x,
        T.closedDirichletForm.inclusion (T.isAdmissibleShift_closedDirichletForm one_pos) v⟫_ℝ := by
  obtain ⟨v, rfl⟩ := (T.closedDirichletForm.toFormSpace _).surjective v
  rw [innerSL_apply_apply, SemiboundedForm.inner_toFormSpace, SemiboundedForm.shiftedInner_def,
    closedDirichletForm_form_eq_neg_inner_generator, SemiboundedForm.inclusion_toFormSpace,
    inner_sub_left]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_mul]
  ring

/-- **`P_t` is the shifted semigroup of the form `ℰ + ⟪·, ·⟫`.** The inner product of the form
space `𝒟(ℰ)` is the coercive form `ℰ(u, v) + ⟪u, v⟫`, whose semigroup along the inclusion
`𝒟(ℰ) → L²(μ)` (`IsCoercive.formSemigroup`) is `e^{-t} P_t`; so `P_t` is its exponential shift by
`-1`. -/
theorem semigroup_eq_expShift_formSemigroup :
    T.semigroup.toStronglyContinuousSemigroup =
      ((TauCeti.isCoercive_innerSL (V := T.closedDirichletForm.FormSpace 1
          (T.isAdmissibleShift_closedDirichletForm one_pos))).formSemigroup
        (T.closedDirichletForm.denseRange_inclusion _
          dense_domain_closedDirichletForm)).toStronglyContinuousSemigroup.expShift (-1) := by
  set hB := TauCeti.isCoercive_innerSL (V := T.closedDirichletForm.FormSpace 1
    (T.isAdmissibleShift_closedDirichletForm one_pos))
  set hJ := T.closedDirichletForm.denseRange_inclusion
    (T.isAdmissibleShift_closedDirichletForm one_pos) dense_domain_closedDirichletForm
  set S := (hB.formSemigroup hJ).toStronglyContinuousSemigroup
  -- `L` is a restriction of the generator `𝒜 + 1` of the shifted semigroup, and `2 - L` is
  -- surjective while `2 - (𝒜 + 1)` is injective, so the two generators agree.
  have hle : T.generator ≤ (S.expShift (-1)).generator := by
    rw [StronglyContinuousSemigroup.generator_expShift, hB.formSemigroup_generator hJ]
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [LinearPMap.subScalar_domain]
      exact (hB.mem_formGenerator_domain_iff).2 ⟨_, _,
        SemiboundedForm.inclusion_toFormSpace _ _ _,
        inner_toFormSpace_eq_inner_sub_generator ⟨x, hx⟩⟩
    -- The form generator `𝒜` sends `y = x` to `L x - x`, so `(𝒜 + 1) y = L x`.
    have h := (hB.formGenerator_apply_eq_iff hJ
      ⟨y, by simpa only [LinearPMap.subScalar_domain] using y.property⟩ (T.generator x - y)).2
      ⟨_, (SemiboundedForm.inclusion_toFormSpace _ _
        ⟨(x : Lp ℝ 2 T.μ), domain_generator_le x.property⟩).trans hxy, fun v ↦ by
          rw [inner_toFormSpace_eq_inner_sub_generator x v, ← hxy, neg_sub]⟩
    rw [LinearPMap.subScalar_apply, h]
    module
  have hb : (S.expShift (-1)).HasGrowthBound 1 1 := by
    simpa using (hB.formSemigroup hJ).hasGrowthBound.expShift (lambda := -1)
  have h2 := (T.isMDissipative_generator).mem_continuousResolventSet two_pos
  exact (eq_semigroup_iff_generator_eq.2 (eq_of_le_of_smul_sub_surjective_of_injective hle
    (smul_sub_bijective h2).surjective
    ((S.expShift (-1)).smul_sub_generator_injective hb one_lt_two)).symm).symm

variable (T) in
/-- **The semigroup is symmetric**: every `P_t` is a self-adjoint operator on `L²(μ)`. -/
theorem isSelfAdjoint_semigroup (t : ℝ≥0) : IsSelfAdjoint (T.semigroup t) :=
  T.semigroup.isSelfAdjoint_iff_isFormalAdjoint_generator.2
    (by rw [semigroup_generator]; exact isFormalAdjoint_generator) t

end TauCeti.DiffusionTriple
