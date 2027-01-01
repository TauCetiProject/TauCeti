/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# The operator represented by a closed sesquilinear form

Let `V` be a complete inner-product space (the form domain), `H` a Hilbert space, `j : V →L[𝕜] H`
a continuous injective linear map with dense range, and `q : V →L⋆[𝕜] V →L[𝕜] 𝕜` a bounded
sesquilinear form (conjugate-linear in its first slot, linear in its second) admitting a real shift
`α : ℝ` for which the Fréchet--Riesz operator of `q_α(u, v) = q u v + α ⟪j u, j v⟫_𝕜`
(`ContinuousLinearMap.shiftedForm`) is invertible — in particular, any shifted-coercive form
satisfying

`c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` (`0 < c`, `ω ≤ α`),

by `ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm`.

By the **first representation theorem** of Kato and Teschl, `q` represents a closed densely defined
partial linear operator `A = j.closedFormOperator hj hdense q` on `H` whose graph consists
of all pairs `(x, h) ∈ H × H` for which some `u : V` satisfies `j u = x` and
`∀ v : V, q u v = ⟪h, j v⟫_𝕜`:

* the definition of `closedFormDomain` and `closedFormOperator`, its graph characterization, its
  formal self-adjointness when `q` is Hermitian, its maximality uniqueness against self-adjoint
  restrictions when `H` is complete (`ContinuousLinearMap.eq_closedFormOperator_of_isSelfAdjoint`),
  and its semibounded lower bound require neither completeness of `V` nor an inner product on `V`
  nor any coercivity witness, so the operator is canonically independent of `(ω, c)`;
* whenever the shifted form `q_α` has invertible Fréchet--Riesz operator, its `H`-forcing
  Lax--Milgram solution operator `S_α` (`InnerProductSpace.formSolutionOperator`) inverts `A + α I`
  on `H`, placing `-α` in the resolvent set of `A` with `A.resolvent (-α) = -S_α` and making `A`
  closed (even without completeness of `H`), densely defined (even without completeness of `H`),
  and of compact
  resolvent whenever `j` is a compact operator (all without assuming `q` is Hermitian); the
  inversion, resolvent and density statements hold more generally for any scalar shift `z : 𝕜`
  whose form
  `q + ⟪z • j ·, j ·⟫_𝕜` (`ContinuousLinearMap.scalarShiftedForm`) has invertible Fréchet--Riesz
  operator, placing `-z` in the resolvent set of `A`;
* under the same invertibility of a shifted form and when `V` is complete, the vectors
  `u : V` with `j u` in the domain of `A` are dense in `V`
  (`ContinuousLinearMap.dense_preimage_closedFormDomain`), and when `H` is complete as well the
  adjoint form `(u, v) ↦ star (q v u)` represents the adjoint of `A`
  (`ContinuousLinearMap.adjoint_closedFormOperator`);
* when `q` is Hermitian (`∀ u v, q u v = star (q v u)`), `q` is its own adjoint form, so `A` is
  self-adjoint, and
  `ContinuousLinearMap.existsUnique_selfAdjoint_of_closed_form` packages existence and uniqueness
  under shifted coercivity.

## Main declarations

* `ContinuousLinearMap.closedFormDomain` and `ContinuousLinearMap.closedFormOperator`: the domain
  and partial linear operator attached to `(j, q)`, characterized by
  `ContinuousLinearMap.mem_graph_closedFormOperator_iff`,
  `ContinuousLinearMap.eq_closedFormOperator_of_mem_graph_iff`,
  `ContinuousLinearMap.le_closedFormOperator_iff` (its restrictions),
  `ContinuousLinearMap.closedFormOperator_apply_eq`, and
  `ContinuousLinearMap.inner_closedFormOperator`.
* `ContinuousLinearMap.isFormalAdjoint_closedFormOperator_of_eq_star`: the operators of a form and
  of its adjoint form are formally adjoint.
* `ContinuousLinearMap.isFormalAdjoint_closedFormOperator`,
  `ContinuousLinearMap.eq_closedFormOperator_of_isSelfAdjoint`,
  `ContinuousLinearMap.neg_mul_norm_sq_le_re_of_coercive`,
  `ContinuousLinearMap.neg_mul_norm_sq_le_re_inner_closedFormOperator`,
  `ContinuousLinearMap.re_inner_closedFormOperator_nonneg`,
  `ContinuousLinearMap.ker_closedFormOperator_eq_bot`, and
  `ContinuousLinearMap.ker_closedFormOperator_eq_bot_of_coercive`: symmetry and maximal-symmetry
  uniqueness for Hermitian forms, semibounded lower bounds and nonnegativity, and injectivity for
  forms without nonzero isotropic vectors, such as coercive forms.
* `ContinuousLinearMap.scalarShiftedForm`: the shift `q + ⟪z • j ·, j ·⟫_𝕜` by a scalar `z : 𝕜`,
  with `ContinuousLinearMap.scalarShiftedForm_eq_star`,
  `ContinuousLinearMap.scalarShiftedForm_zero`,
  `ContinuousLinearMap.scalarShiftedForm_scalarShiftedForm`,
  `ContinuousLinearMap.re_scalarShiftedForm_self`,
  `ContinuousLinearMap.closedFormDomain_scalarShiftedForm`, and
  `ContinuousLinearMap.closedFormOperator_scalarShiftedForm` (the shifted form represents `A + z`).
* `ContinuousLinearMap.shiftedForm`: the shifted sesquilinear form `q + α ⟪j ·, j ·⟫_𝕜`, with
  `ContinuousLinearMap.shiftedForm_zero`, `ContinuousLinearMap.shiftedForm_shiftedForm`,
  `ContinuousLinearMap.shiftedForm_sub_shiftedForm`,
  `ContinuousLinearMap.mul_norm_sq_le_re_shiftedForm_self`,
  `ContinuousLinearMap.shiftedForm_eq_star`,
  `ContinuousLinearMap.closedFormDomain_shiftedForm`, and
  `ContinuousLinearMap.closedFormOperator_shiftedForm`; it is the real case of
  `ContinuousLinearMap.scalarShiftedForm` (`ContinuousLinearMap.scalarShiftedForm_ofReal`).
* `ContinuousLinearMap.closedFormOperator_smul_id_smul_innerSL`: along `j = a • id`, the scalar
  form `b ⟪·, ·⟫_𝕜` represents the everywhere defined operator `(conj b / ‖a‖ ^ 2) • id`.
* `ContinuousLinearMap.cauchySeq_iff_tendsto_re_sub_add_of_coercive`: under a shifted coercivity
  bound, Cauchy sequences of `V` through the form.
* `ContinuousLinearMap.mem_range_iff_exists_tendsto_of_coercive`,
  `ContinuousLinearMap.tendsto_apply_of_coercive`: for complete `V`, the range of `j` and the values
  of the form through sequences of a form core that are Cauchy for the form.
* `ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm`: shifted coercivity gives
  invertibility of the Fréchet--Riesz operator of `shiftedForm j q α` for all `α ≥ ω`.
* `ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re`: if
  moreover `γ * ‖j u‖ ^ 2 ≤ re (q u u)`, the same for `scalarShiftedForm j q z` for all `z` with
  `-γ < re z`.
* `ContinuousLinearMap.range_formSolutionOperator_scalarShiftedForm`,
  `ContinuousLinearMap.formSolutionOperator_scalarShiftedForm_mem_domain`,
  `ContinuousLinearMap.closedFormOperator_formSolutionOperator_scalarShiftedForm`,
  `ContinuousLinearMap.formSolutionOperator_scalarShiftedForm_apply_add_smul`,
  `ContinuousLinearMap.isResolventAt_closedFormOperator_neg`,
  `ContinuousLinearMap.neg_mem_continuousResolventSet_closedFormOperator`,
  `ContinuousLinearMap.resolvent_closedFormOperator_neg`, and
  `ContinuousLinearMap.norm_resolvent_closedFormOperator_neg_le`: range, domain/action/left-inverse
  normal forms, and resolvent of `closedFormOperator` at `-z` for any scalar shift `z : 𝕜` whose
  shifted form `scalarShiftedForm j q z` has invertible Fréchet--Riesz operator.
* `ContinuousLinearMap.range_formSolutionOperator_shiftedForm`,
  `ContinuousLinearMap.formSolutionOperator_shiftedForm_mem_domain`,
  `ContinuousLinearMap.closedFormOperator_formSolutionOperator_shiftedForm`,
  `ContinuousLinearMap.formSolutionOperator_shiftedForm_apply_add_smul`,
  `ContinuousLinearMap.isResolventAt_closedFormOperator_neg_ofReal`,
  `ContinuousLinearMap.neg_ofReal_mem_continuousResolventSet_closedFormOperator`,
  `ContinuousLinearMap.resolvent_closedFormOperator_neg_ofReal`,
  `ContinuousLinearMap.norm_resolvent_closedFormOperator_neg_ofReal_le`,
  `ContinuousLinearMap.isClosed_closedFormOperator`, and
  `ContinuousLinearMap.hasCompactResolvent_closedFormOperator`: range, domain/action/left-inverse
  normal forms (the real cases of the scalar-shift lemmas), resolvent, closedness, and compact
  resolvent of `closedFormOperator` for any invertible real shift without assuming `q` is
  Hermitian.
* `ContinuousLinearMap.dense_preimage_closedFormDomain` and
  `ContinuousLinearMap.dense_domain_closedFormOperator`: for complete `V` and an invertible scalar
  shift, the operator domain is a form core and is dense in `H`.
* `ContinuousLinearMap.adjoint_closedFormOperator`: for complete `V` and `H` and an invertible
  scalar shift, the adjoint of `closedFormOperator` is the operator of the adjoint form;
  `ContinuousLinearMap.adjoint_closedFormOperator_of_garding` is the case of a form with a shifted
  coercivity bound.
* `ContinuousLinearMap.isSelfAdjoint_closedFormOperator` and
  `ContinuousLinearMap.existsUnique_selfAdjoint_of_closed_form`: self-adjointness and unique
  operator representation for Hermitian closed forms.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3, Theorem 2.14.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.1,
  Theorems 2.1 and 2.5.
* J. K. Hunter, *Notes on Partial Differential Equations*, Chapter 4, §4.8 and §4.10
  (Theorem 4.25).
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### Domain, operator, symmetry, and lower bound -/

section Definition

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The operator domain of a sesquilinear form `q` on `V` along `j : V →L[𝕜] H`: the vectors
`x = j u` whose functional `v ↦ q u v` is represented in `H` as `v ↦ ⟪h, j v⟫_𝕜`. -/
def closedFormDomain (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) : Submodule 𝕜 H where
  carrier := {x : H | ∃ u : V, j u = x ∧ ∃ h : H, ∀ v : V, q u v = ⟪h, j v⟫_𝕜}
  zero_mem' := ⟨0, map_zero j, 0, fun v => by simp⟩
  add_mem' := by
    rintro _ _ ⟨u₁, rfl, h₁, hh₁⟩ ⟨u₂, rfl, h₂, hh₂⟩
    exact ⟨u₁ + u₂, map_add j u₁ u₂, h₁ + h₂, fun v => by
      simp [map_add, hh₁ v, hh₂ v, inner_add_left]⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl, h, hh⟩
    exact ⟨c • u, map_smul j c u, c • h, fun v => by simp [hh v, inner_smul_left]⟩

/-- Membership in `closedFormDomain j q`. -/
@[simp]
theorem mem_closedFormDomain_iff (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {x : H} :
    x ∈ closedFormDomain j q ↔ ∃ u : V, j u = x ∧ ∃ h : H, ∀ v : V, q u v = ⟪h, j v⟫_𝕜 :=
  Iff.rfl

/-- Every vector in `closedFormDomain j q` lies in the range of `j`. -/
theorem closedFormDomain_le_range (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) :
    closedFormDomain j q ≤ LinearMap.range (j : V →ₗ[𝕜] H) := by
  rintro x ⟨u, rfl, _⟩
  exact ⟨u, rfl⟩

/-- Chosen `H`-representative of `x : closedFormDomain j q`. -/
private def closedFormRep (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (x : closedFormDomain j q) : H :=
  x.property.choose_spec.2.choose

private theorem closedFormRep_eq (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (x : closedFormDomain j q) {u : V} {h : H}
    (hx : j u = x) (hu : ∀ v : V, q u v = ⟪h, j v⟫_𝕜) :
    closedFormRep j q x = h := by
  have hu_eq : x.property.choose = u := hj (x.property.choose_spec.1.trans hx.symm)
  refine hdense.eq_of_inner_left 𝕜 fun v => ?_
  rw [closedFormRep, ← x.property.choose_spec.2.choose_spec v, hu_eq, hu v]

/-- **The partial linear operator represented by a sesquilinear form.** Given an injective
continuous linear map `j : V →L[𝕜] H` with dense range and a bounded sesquilinear form
`q : V →L⋆[𝕜] V →L[𝕜] 𝕜`, `closedFormOperator j hj hdense q` has domain `closedFormDomain j q`
and sends `j u` to the unique `h : H` satisfying `∀ v, q u v = ⟪h, j v⟫_𝕜`. -/
def closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j) (hdense : DenseRange j)
    (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) : H →ₗ.[𝕜] H where
  domain := closedFormDomain j q
  toFun :=
    { toFun := closedFormRep j q
      map_add' := fun x y => by
        obtain ⟨u₁, hx₁, h₁, hh₁⟩ := x.property
        obtain ⟨u₂, hx₂, h₂, hh₂⟩ := y.property
        rw [closedFormRep_eq j hj hdense q x hx₁ hh₁, closedFormRep_eq j hj hdense q y hx₂ hh₂]
        refine closedFormRep_eq j hj hdense q (x + y) (u := u₁ + u₂) ?_ fun v => ?_
        · rw [map_add, hx₁, hx₂, Submodule.coe_add]
        · simp [map_add, hh₁ v, hh₂ v, inner_add_left]
      map_smul' := fun c x => by
        obtain ⟨u, hx, h, hh⟩ := x.property
        rw [RingHom.id_apply, closedFormRep_eq j hj hdense q x hx hh]
        refine closedFormRep_eq j hj hdense q (c • x) (u := c • u) ?_ fun v => ?_
        · rw [map_smul, hx, Submodule.coe_smul]
        · simp [hh v, inner_smul_left] }

/-- The domain of `closedFormOperator` is `closedFormDomain`. -/
@[simp]
theorem domain_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) :
    (closedFormOperator j hj hdense q).domain = closedFormDomain j q :=
  (rfl)

/-- Membership in the domain of `closedFormOperator`. -/
theorem mem_domain_closedFormOperator_iff (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {x : H} :
    x ∈ (closedFormOperator j hj hdense q).domain ↔
      ∃ u : V, j u = x ∧ ∃ h : H, ∀ v : V, q u v = ⟪h, j v⟫_𝕜 :=
  Iff.rfl

/-- If `q u · = ⟪h, j ·⟫_𝕜`, then `j u` lies in the domain of `closedFormOperator`. -/
theorem apply_mem_domain_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {u : V} {h : H}
    (hu : ∀ v : V, q u v = ⟪h, j v⟫_𝕜) :
    j u ∈ (closedFormOperator j hj hdense q).domain :=
  ⟨u, rfl, h, hu⟩

/-- Action of `closedFormOperator` on a represented vector. -/
theorem closedFormOperator_apply_eq (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    {x : (closedFormOperator j hj hdense q).domain} {u : V} {h : H} (hx : j u = x)
    (hu : ∀ v : V, q u v = ⟪h, j v⟫_𝕜) :
    closedFormOperator j hj hdense q x = h :=
  closedFormRep_eq j hj hdense q x hx hu

/-- **Form identity of `closedFormOperator`.** If `j u = x` for `x` in the domain, then
`⟪A x, j v⟫_𝕜 = q u v` for all `v : V`. -/
theorem inner_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    {x : (closedFormOperator j hj hdense q).domain} {u : V} (hx : j u = x) (v : V) :
    ⟪closedFormOperator j hj hdense q x, j v⟫_𝕜 = q u v := by
  obtain ⟨u', hx', h, hh⟩ := x.property
  have hu : u = u' := hj (hx.trans hx'.symm)
  rw [closedFormOperator_apply_eq j hj hdense q hx' hh, hu, hh v]

/-- **Graph characterization of `closedFormOperator`.** -/
theorem mem_graph_closedFormOperator_iff (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {p : H × H} :
    p ∈ (closedFormOperator j hj hdense q).graph ↔
      ∃ u : V, j u = p.1 ∧ ∀ v : V, q u v = ⟪p.2, j v⟫_𝕜 := by
  rcases p with ⟨x₀, y₀⟩
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨u, hx, _⟩ := x.property
    exact ⟨u, hx, fun v => (inner_closedFormOperator j hj hdense q hx v).symm⟩
  · rintro ⟨u, rfl, hu⟩
    have hmem := apply_mem_domain_closedFormOperator j hj hdense q hu
    exact ⟨⟨j u, hmem⟩, rfl, closedFormOperator_apply_eq j hj hdense q (x := ⟨j u, hmem⟩) rfl hu⟩

/-- Any partial linear operator whose graph is the form relation of `(j, q)` equals
`closedFormOperator j hj hdense q`. -/
theorem eq_closedFormOperator_of_mem_graph_iff (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {A : H →ₗ.[𝕜] H}
    (hA : ∀ x h : H, (x, h) ∈ A.graph ↔
      ∃ u : V, j u = x ∧ ∀ v : V, q u v = ⟪h, j v⟫_𝕜) :
    A = closedFormOperator j hj hdense q := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨x, h⟩
  rw [hA x h, mem_graph_closedFormOperator_iff]

/-- **Adjoint forms represent formally adjoint operators.** If `q' u v = star (q v u)` for all
`u v`, the operator represented by `q'` is a formal adjoint of the operator represented by `q`. -/
theorem isFormalAdjoint_closedFormOperator_of_eq_star (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q q' : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hq : ∀ u v, q' u v = star (q v u)) :
    (closedFormOperator j hj hdense q).IsFormalAdjoint (closedFormOperator j hj hdense q') := by
  intro x y
  obtain ⟨u, hx, _⟩ := x.property
  obtain ⟨w, hy, _⟩ := y.property
  rw [← hx, ← hy, ← inner_conj_symm (j u), inner_closedFormOperator j hj hdense q hx w,
    inner_closedFormOperator j hj hdense q' hy u, hq w u, RCLike.star_def, RCLike.conj_conj]

/-- **Symmetry of `closedFormOperator`.** If `q` is Hermitian, `closedFormOperator` is formally
self-adjoint. -/
theorem isFormalAdjoint_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hHermitian : ∀ u v, q u v = star (q v u)) :
    (closedFormOperator j hj hdense q).IsFormalAdjoint (closedFormOperator j hj hdense q) :=
  isFormalAdjoint_closedFormOperator_of_eq_star j hj hdense q q hHermitian

/-- `closedFormOperator j hj hdense q` is the largest partial linear operator represented by `q`:
its restrictions are exactly the `T` whose domain vectors `x` come from some `u : V` with `j u = x`
and `q u v = ⟪T x, j v⟫_𝕜` for all `v`. -/
theorem le_closedFormOperator_iff (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {T : H →ₗ.[𝕜] H} :
    T ≤ closedFormOperator j hj hdense q ↔
      ∀ x : T.domain, ∃ u : V, j u = (x : H) ∧ ∀ v : V, q u v = ⟪T x, j v⟫_𝕜 := by
  rw [← LinearPMap.le_graph_iff]
  refine ⟨fun h x => (mem_graph_closedFormOperator_iff j hj hdense q).1 (h (T.mem_graph x)), ?_⟩
  rintro hrep ⟨a, b⟩ hab
  obtain ⟨x, rfl, rfl⟩ := T.mem_graph_iff.1 hab
  exact (mem_graph_closedFormOperator_iff j hj hdense q).2 (hrep x)

/-- **Maximality uniqueness of `closedFormOperator`.** Any self-adjoint partial linear operator `T`
on a Hilbert space `H` whose domain vectors come from `V` via `j` and satisfy
`q u v = ⟪T x, j v⟫_𝕜` is already equal to `closedFormOperator j hj hdense q` (without assuming
the reverse graph inclusion, an inner product or completeness on `V`, or coercivity). -/
theorem eq_closedFormOperator_of_isSelfAdjoint [CompleteSpace H] (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hHermitian : ∀ u v, q u v = star (q v u)) {T : H →ₗ.[𝕜] H} (hT : IsSelfAdjoint T)
    (hrep : ∀ x : T.domain, ∃ u : V, j u = (x : H) ∧ ∀ v : V, q u v = ⟪T x, j v⟫_𝕜) :
    T = closedFormOperator j hj hdense q :=
  LinearPMap.eq_of_le_of_isFormalAdjoint hT
    (isFormalAdjoint_closedFormOperator j hj hdense q hHermitian)
    ((le_closedFormOperator_iff j hj hdense q).2 hrep)

/-- If `γ * ‖j u‖ ^ 2 ≤ re (q u u)` on `V`, then `closedFormOperator` is bounded below by `γ` on
its domain. -/
theorem mul_norm_sq_le_re_inner_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {γ : ℝ}
    (hγ : ∀ u : V, γ * ‖j u‖ ^ 2 ≤ RCLike.re (q u u))
    (x : (closedFormOperator j hj hdense q).domain) :
    γ * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪closedFormOperator j hj hdense q x, (x : H)⟫_𝕜 := by
  obtain ⟨u, hx, _⟩ := x.property
  have h := inner_closedFormOperator j hj hdense q hx u
  rw [← hx, congrArg RCLike.re h]
  exact hγ u

/-- A shifted coercivity bound `c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2` (`0 ≤ c`) gives the
lower bound `-ω * ‖j u‖ ^ 2 ≤ re (p u u)` of the form `p` along `j`. -/
theorem neg_mul_norm_sq_le_re_of_coercive (j : V →L[𝕜] H) (p : V →L⋆[𝕜] V →L[𝕜] 𝕜) {c ω : ℝ}
    (hc : 0 ≤ c) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (p u u) + ω * ‖j u‖ ^ 2) (u : V) :
    -ω * ‖j u‖ ^ 2 ≤ RCLike.re (p u u) := by
  linarith [hcoercive u, mul_nonneg hc (sq_nonneg ‖u‖)]

/-- A shifted coercivity bound `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` (`0 ≤ c`) gives the
lower bound `-ω * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫_𝕜` on the domain of `closedFormOperator`. -/
theorem neg_mul_norm_sq_le_re_inner_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {ω c : ℝ} (hc : 0 ≤ c)
    (hcoercive : ∀ u : V, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    (x : (closedFormOperator j hj hdense q).domain) :
    -ω * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪closedFormOperator j hj hdense q x, (x : H)⟫_𝕜 :=
  mul_norm_sq_le_re_inner_closedFormOperator j hj hdense q
    (neg_mul_norm_sq_le_re_of_coercive j q hc hcoercive) x

/-- If `re (q u u)` is nonnegative on `V`, then so is the quadratic form of `closedFormOperator`
on its domain. -/
theorem re_inner_closedFormOperator_nonneg (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hq : ∀ u : V, 0 ≤ RCLike.re (q u u))
    (x : (closedFormOperator j hj hdense q).domain) :
    0 ≤ RCLike.re ⟪closedFormOperator j hj hdense q x, (x : H)⟫_𝕜 := by
  simpa using mul_norm_sq_le_re_inner_closedFormOperator j hj hdense q (γ := 0)
    (fun u => by simpa using hq u) x

/-- **Injectivity of `closedFormOperator`.** If `q` has no nonzero isotropic vectors, as for a
coercive form, then the kernel of `closedFormOperator` is trivial. -/
theorem ker_closedFormOperator_eq_bot (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hdef : ∀ u, q u u = 0 → u = 0) :
    (closedFormOperator j hj hdense q).ker = ⊥ := by
  -- `A (j u) = 0` gives `q u u = ⟪A (j u), j u⟫_𝕜 = 0`.
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨y, rfl, hy⟩ := LinearPMap.mem_ker_iff.1 hx
  obtain ⟨u, hu, -⟩ := (mem_domain_closedFormOperator_iff j hj hdense q).1 y.property
  rw [← hu, hdef u (by rw [← inner_closedFormOperator j hj hdense q hu u, hy, inner_zero_left]),
    _root_.map_zero]

/-- **Cauchy sequences through the form.** Let `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with
`c > 0`, and let `β` be real. A sequence `fₙ` of `V` whose image under `j` is Cauchy is Cauchy in
`V` exactly when `re (q (fₙ - fₘ) (fₙ - fₘ)) + β * ‖j (fₙ - fₘ)‖ ^ 2 → 0` as `n, m → ∞`. -/
theorem cauchySeq_iff_tendsto_re_sub_add_of_coercive (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    {c ω : ℝ} (hc : 0 < c) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    {f : ℕ → V} (hf : CauchySeq fun n ↦ j (f n)) (β : ℝ) :
    CauchySeq f ↔ Tendsto (fun k : ℕ × ℕ ↦ RCLike.re (q (f k.1 - f k.2) (f k.1 - f k.2)) +
      β * ‖j (f k.1 - f k.2)‖ ^ 2) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : Tendsto (fun k : ℕ × ℕ ↦ f k.1 - f k.2) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.1 h
    have hcont : Continuous fun u ↦ RCLike.re (q u u) + β * ‖j u‖ ^ 2 :=
      (RCLike.continuous_re.comp (q.continuous.clm_apply continuous_id)).add (by fun_prop)
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hsub
  · have hH : Tendsto (fun k : ℕ × ℕ ↦ ‖j (f k.1 - f k.2)‖ ^ 2) atTop (𝓝 0) := by
      simpa [dist_eq_norm] using (cauchySeq_iff_tendsto_dist_atTop_0.1 hf).pow 2
    have hbound := ((h.add (hH.const_mul (ω - β))).const_mul c⁻¹).sqrt
    rw [mul_zero, add_zero, mul_zero, Real.sqrt_zero] at hbound
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      hbound)
    rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ((le_inv_mul_iff₀ hc).2 ((hcoercive _).trans_eq ?_))
    ring

section Sequence

variable [CompleteSpace V] (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {c ω : ℝ} (hc : 0 < c)
  (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)

include hc hcoercive in
/-- Let `V` be complete, `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `c > 0`, and `β` real. If
`re (q (fₙ - fₘ) (fₙ - fₘ)) + β * ‖j (fₙ - fₘ)‖ ^ 2 → 0` and `j fₙ` converges to `x`, then `fₙ`
converges in `V` to a vector `u` with `j u = x`. -/
theorem exists_tendsto_of_tendsto_re_sub_add_of_coercive (β : ℝ) {f : ℕ → V} {x : H}
    (hfx : Tendsto (fun n ↦ j (f n)) atTop (𝓝 x))
    (hf : Tendsto (fun k : ℕ × ℕ ↦ RCLike.re (q (f k.1 - f k.2) (f k.1 - f k.2)) +
      β * ‖j (f k.1 - f k.2)‖ ^ 2) atTop (𝓝 0)) :
    ∃ u, j u = x ∧ Tendsto f atTop (𝓝 u) := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((cauchySeq_iff_tendsto_re_sub_add_of_coercive j q hc hcoercive hfx.cauchySeq β).2 hf)
  exact ⟨u, tendsto_nhds_unique ((j.continuous.tendsto u).comp hu) hfx, hu⟩

include hc hcoercive in
/-- **A closed form through sequences of a form core: the domain.** Let `V` be complete,
`c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `c > 0`, let `e : D → V` be linear with dense range,
and let `β` be real. A vector `x` lies in the range of `j` exactly when it is the limit in `H` of
`j (e sₙ)` for a sequence `sₙ` of `D` with
`re (q (e (sₙ - sₘ)) (e (sₙ - sₘ))) + β * ‖j (e (sₙ - sₘ))‖ ^ 2 → 0` as `n, m → ∞`. The form need
not be Hermitian. -/
theorem mem_range_iff_exists_tendsto_of_coercive (β : ℝ) {D : Type*} [AddCommGroup D] [Module 𝕜 D]
    {e : D →ₗ[𝕜] V} (he : DenseRange e) {x : H} :
    x ∈ Set.range j ↔ ∃ s : ℕ → D, Tendsto (fun n ↦ j (e (s n))) atTop (𝓝 x) ∧
      Tendsto (fun k : ℕ × ℕ ↦ RCLike.re (q (e (s k.1 - s k.2)) (e (s k.1 - s k.2))) +
        β * ‖j (e (s k.1 - s k.2))‖ ^ 2) atTop (𝓝 0) := by
  simp only [_root_.map_sub e]
  refine ⟨?_, fun ⟨s, hsx, hs⟩ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨y, hy, hyu⟩ := mem_closure_iff_seq_limit.1 (he u)
    choose s hs using hy
    have hsu : Tendsto (fun n ↦ e (s n)) atTop (𝓝 u) := hyu.congr fun n ↦ (hs n).symm
    have hjs := (j.continuous.tendsto u).comp hsu
    exact ⟨s, hjs, (cauchySeq_iff_tendsto_re_sub_add_of_coercive j q hc hcoercive
      hjs.cauchySeq β).1 hsu.cauchySeq⟩
  · obtain ⟨u, hu, -⟩ :=
      exists_tendsto_of_tendsto_re_sub_add_of_coercive j q hc hcoercive β hsx hs
    exact ⟨u, hu⟩

include hc hcoercive in
/-- **A closed form through sequences: the values.** Let `V` be complete, `j` injective,
`c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `c > 0`, and `β` real. If `j fₙ` and `j gₙ` converge
in `H` to `j u` and `j v` and both sequences are Cauchy for the form, then `q fₙ gₙ` tends to
`q u v`. -/
theorem tendsto_apply_of_coercive (hj : Function.Injective j) (β : ℝ) {f g : ℕ → V} {u v : V}
    (hfu : Tendsto (fun n ↦ j (f n)) atTop (𝓝 (j u)))
    (hf : Tendsto (fun k : ℕ × ℕ ↦ RCLike.re (q (f k.1 - f k.2) (f k.1 - f k.2)) +
      β * ‖j (f k.1 - f k.2)‖ ^ 2) atTop (𝓝 0))
    (hgv : Tendsto (fun n ↦ j (g n)) atTop (𝓝 (j v)))
    (hg : Tendsto (fun k : ℕ × ℕ ↦ RCLike.re (q (g k.1 - g k.2) (g k.1 - g k.2)) +
      β * ‖j (g k.1 - g k.2)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ q (f n) (g n)) atTop (𝓝 (q u v)) := by
  obtain ⟨u', hu, hfu'⟩ :=
    exists_tendsto_of_tendsto_re_sub_add_of_coercive j q hc hcoercive β hfu hf
  obtain ⟨v', hv, hgv'⟩ :=
    exists_tendsto_of_tendsto_re_sub_add_of_coercive j q hc hcoercive β hgv hg
  obtain rfl := hj hu
  obtain rfl := hj hv
  have hq : Continuous fun y : V × V ↦ q y.1 y.2 :=
    (q.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hq.tendsto (u', v')).comp (hfu'.prodMk_nhds hgv')

end Sequence

end Definition

section Coercive

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The operator of a coercive form, `c * ‖u‖ ^ 2 ≤ re (q u u)` with `0 < c`, is injective. -/
theorem ker_closedFormOperator_eq_bot_of_coercive (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ u : V, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u)) :
    (closedFormOperator j hj hdense q).ker = ⊥ :=
  ker_closedFormOperator_eq_bot j hj hdense q fun _ hu =>
    InnerProductSpace.eq_zero_of_re_apply_self_nonpos_of_coercive q hc hcoercive (by simp [hu])

end Coercive

/-! ### Scalar shift of a sesquilinear form -/

section ScalarShiftedForm

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The shift `q_z(u, v) = q u v + ⟪z • j u, j v⟫_𝕜` of a sesquilinear form `q` by a scalar
`z : 𝕜`. When `j` is injective with dense range, it is the form of `A + z` for the operator `A`
represented by `q` (`closedFormOperator_scalarShiftedForm`). At real `z` it is `shiftedForm`
(`scalarShiftedForm_ofReal`). -/
def scalarShiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z : 𝕜) :
    V →L⋆[𝕜] V →L[𝕜] 𝕜 :=
  q + (innerSL 𝕜).bilinearComp (z • j) j

/-- Pointwise evaluation of `scalarShiftedForm`. -/
@[simp]
theorem scalarShiftedForm_apply (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z : 𝕜) (u v : V) :
    scalarShiftedForm j q z u v = q u v + ⟪z • j u, j v⟫_𝕜 := by
  simp only [scalarShiftedForm, add_apply, bilinearComp_apply, smul_apply, innerSL_apply_apply]

/-- The shift of the adjoint form by `conj z` is the adjoint form of the shift by `z`. -/
theorem scalarShiftedForm_eq_star (j : V →L[𝕜] H) {q q' : V →L⋆[𝕜] V →L[𝕜] 𝕜}
    (hq : ∀ u v, q' u v = star (q v u)) (z : 𝕜) (u v : V) :
    scalarShiftedForm j q' (starRingEnd 𝕜 z) u v = star (scalarShiftedForm j q z v u) := by
  simp [hq, inner_smul_left]

/-- Shifting `q` by `0` leaves `q` unchanged. -/
@[simp]
theorem scalarShiftedForm_zero (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) :
    scalarShiftedForm j q 0 = q := by
  ext u v
  simp

/-- Successive scalar shifts of `q` add their shift parameters. -/
@[simp]
theorem scalarShiftedForm_scalarShiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z w : 𝕜) :
    scalarShiftedForm j (scalarShiftedForm j q z) w = scalarShiftedForm j q (z + w) := by
  ext u v
  simp [add_smul, inner_add_left, add_assoc]

/-- Diagonal real part of `scalarShiftedForm`: `re (q_z u u) = re (q u u) + re z * ‖j u‖ ^ 2`. -/
theorem re_scalarShiftedForm_self (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z : 𝕜) (u : V) :
    RCLike.re (scalarShiftedForm j q z u u) = RCLike.re (q u u) + RCLike.re z * ‖j u‖ ^ 2 := by
  simp only [scalarShiftedForm_apply, map_add, inner_smul_left, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.re_mul_ofReal, RCLike.conj_re]

end ScalarShiftedForm

section ScalarShiftedOperator

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Shifting `q` by a scalar multiple of `⟪j ·, j ·⟫_𝕜` leaves `closedFormDomain` unchanged. -/
@[simp]
theorem closedFormDomain_scalarShiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z : 𝕜) :
    closedFormDomain j (scalarShiftedForm j q z) = closedFormDomain j q := by
  ext x
  simp only [mem_closedFormDomain_iff, scalarShiftedForm_apply]
  refine exists_congr fun u => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    exact ⟨h - z • j u, fun v => by rw [inner_sub_left, ← hh v, add_sub_cancel_right]⟩
  · rintro ⟨h, hh⟩
    exact ⟨h + z • j u, fun v => by rw [inner_add_left, hh v]⟩

/-- **The operator of a scalar shift.** Shifting `q` by `z` shifts the operator `A` represented
by `q` to `A + z`, that is, `LinearPMap.subScalar A (-z)`. -/
theorem closedFormOperator_scalarShiftedForm (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (z : 𝕜) :
    closedFormOperator j hj hdense (scalarShiftedForm j q z) =
      LinearPMap.subScalar (closedFormOperator j hj hdense q) (-z) := by
  refine LinearPMap.ext (by simp) fun x hx₁ hx₂ => ?_
  rw [LinearPMap.subScalar_apply]
  have hx₀ : x ∈ (closedFormOperator j hj hdense q).domain :=
    LinearPMap.subScalar_domain (closedFormOperator j hj hdense q) (-z) ▸ hx₂
  obtain ⟨u, hu, _⟩ := (mem_domain_closedFormOperator_iff j hj hdense q).mp hx₀
  refine closedFormOperator_apply_eq j hj hdense (scalarShiftedForm j q z) (u := u) hu
    fun v => ?_
  rw [scalarShiftedForm_apply, _root_.neg_smul, sub_neg_eq_add, inner_add_left,
    inner_closedFormOperator j hj hdense q (x := ⟨x, hx₀⟩) hu v, hu]

end ScalarShiftedOperator

/-! ### Shifted sesquilinear form -/

section ShiftedForm

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The shifted sesquilinear form `q_α(u, v) = q u v + α ⟪j u, j v⟫_𝕜` for `α : ℝ`. -/
def shiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (α : ℝ) : V →L⋆[𝕜] V →L[𝕜] 𝕜 :=
  q + (α : 𝕜) • (innerSL 𝕜).bilinearComp j j

/-- Pointwise evaluation of `shiftedForm`. -/
@[simp]
theorem shiftedForm_apply (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (α : ℝ) (u v : V) :
    shiftedForm j q α u v = q u v + (α : 𝕜) * ⟪j u, j v⟫_𝕜 :=
  (rfl)

/-- At a real scalar, `scalarShiftedForm` is the real shift `shiftedForm`. -/
@[simp]
theorem scalarShiftedForm_ofReal (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (α : ℝ) :
    scalarShiftedForm j q (α : 𝕜) = shiftedForm j q α := by
  ext u v
  rw [scalarShiftedForm_apply, shiftedForm_apply, inner_smul_left, RCLike.conj_ofReal]

/-- Shifting `q` by `0` leaves `q` unchanged. -/
@[simp]
theorem shiftedForm_zero (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) :
    shiftedForm j q 0 = q := by
  rw [← scalarShiftedForm_ofReal, RCLike.ofReal_zero, scalarShiftedForm_zero]

/-- Iterated scalar shifts of `q` add their shift parameters. -/
@[simp]
theorem shiftedForm_shiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (α β : ℝ) :
    shiftedForm j (shiftedForm j q α) β = shiftedForm j q (α + β) := by
  simp only [← scalarShiftedForm_ofReal, scalarShiftedForm_scalarShiftedForm, RCLike.ofReal_add]

/-- **Comparison of two shifts.** The shifts by `α` and `β` differ by `(α - β) ⟪j ·, j ·⟫_𝕜`. -/
theorem shiftedForm_sub_shiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (α β : ℝ) :
    shiftedForm j q α - shiftedForm j q β =
      ((α - β : ℝ) : 𝕜) • (innerSL 𝕜).bilinearComp j j := by
  ext u v
  simp only [sub_apply, shiftedForm_apply, smul_apply, bilinearComp_apply, innerSL_apply_apply,
    smul_eq_mul, RCLike.ofReal_sub]
  ring

/-- Diagonal real part of `shiftedForm`: `re (q_α u u) = re (q u u) + α * ‖j u‖ ^ 2`. -/
theorem re_shiftedForm_self (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (α : ℝ) (u : V) :
    RCLike.re (shiftedForm j q α u u) = RCLike.re (q u u) + α * ‖j u‖ ^ 2 := by
  rw [← scalarShiftedForm_ofReal, re_scalarShiftedForm_self, RCLike.ofReal_re]

/-- Shifting a Hermitian form by a real multiple of `⟪j ·, j ·⟫_𝕜` preserves conjugate symmetry. -/
theorem shiftedForm_eq_star (j : V →L[𝕜] H) {q : V →L⋆[𝕜] V →L[𝕜] 𝕜}
    (hHermitian : ∀ u v, q u v = star (q v u)) (α : ℝ) (u v : V) :
    shiftedForm j q α u v = star (shiftedForm j q α v u) := by
  simpa only [scalarShiftedForm_ofReal, RCLike.conj_ofReal] using
    scalarShiftedForm_eq_star j hHermitian (α : 𝕜) u v

/-- If `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` and `ω ≤ α`, then `shiftedForm j q α`
dominates `c * ‖u‖ ^ 2` on the diagonal. -/
theorem mul_norm_sq_le_re_shiftedForm_self (j : V →L[𝕜] H) {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} {ω α c : ℝ}
    (hα : ω ≤ α) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2) (u : V) :
    c * ‖u‖ ^ 2 ≤ RCLike.re (shiftedForm j q α u u) := by
  rw [re_shiftedForm_self]
  have hle : ω * ‖j u‖ ^ 2 ≤ α * ‖j u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hα (sq_nonneg _)
  linarith [hcoercive u]

end ShiftedForm

section ShiftedOperator

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Shifting `q` by a real multiple of `⟪j ·, j ·⟫_𝕜` leaves `closedFormDomain` unchanged. -/
@[simp]
theorem closedFormDomain_shiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (α : ℝ) :
    closedFormDomain j (shiftedForm j q α) = closedFormDomain j q := by
  rw [← scalarShiftedForm_ofReal, closedFormDomain_scalarShiftedForm]

/-- Shifting `q` by `α` shifts `closedFormOperator` by `+(α : 𝕜) • I`, i.e.
`LinearPMap.subScalar _ (-(α : 𝕜))`. -/
theorem closedFormOperator_shiftedForm (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (α : ℝ) :
    closedFormOperator j hj hdense (shiftedForm j q α) =
      LinearPMap.subScalar (closedFormOperator j hj hdense q) (-(α : 𝕜)) := by
  rw [← scalarShiftedForm_ofReal, closedFormOperator_scalarShiftedForm]

end ShiftedOperator

/-! ### Scalar forms -/

section ScalarForm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **The represented operator of a scalar form.** Along `j = a • id`, which is injective only for
`a ≠ 0` unless `H` is trivial, the form `q(u, v) = b ⟪u, v⟫_𝕜` represents the everywhere defined
operator `(conj b / ‖a‖ ^ 2) • id`: for `x = a u` the representative `h` must satisfy
`b ⟪u, v⟫ = ⟪h, a v⟫` for all `v`, so `h = conj (b / a) • u = (conj b / ‖a‖ ^ 2) • x`. -/
theorem closedFormOperator_smul_id_smul_innerSL {a : 𝕜} (b : 𝕜)
    (hj : Function.Injective (a • ContinuousLinearMap.id 𝕜 H))
    (hdense : DenseRange (a • ContinuousLinearMap.id 𝕜 H)) :
    closedFormOperator (a • ContinuousLinearMap.id 𝕜 H) hj hdense (b • innerSL 𝕜) =
      ((starRingEnd 𝕜 b / ((‖a‖ ^ 2 : ℝ) : 𝕜)) • LinearMap.id).toPMap ⊤ := by
  by_cases ha : a = 0
  · -- `a • id` is injective, so `H` is trivial and the two operators agree.
    subst ha
    have : Subsingleton H := ⟨fun x y ↦ hj (by simp)⟩
    exact LinearPMap.ext (Subsingleton.elim _ _) fun _ _ _ ↦ Subsingleton.elim _ _
  have ha' : starRingEnd 𝕜 a ≠ 0 := (map_ne_zero _).2 ha
  have hnorm : ((‖a‖ ^ 2 : ℝ) : 𝕜) = starRingEnd 𝕜 a * a := by
    rw [RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hnorm]
  symm
  refine eq_closedFormOperator_of_mem_graph_iff _ _ _ _ fun x h => ?_
  simp only [LinearPMap.mem_graph_iff, LinearMap.toPMap_domain, LinearMap.toPMap_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, Subtype.exists, Submodule.mem_top,
    exists_true_left, exists_eq_left, coe_id', smul_apply, innerSL_apply_apply]
  constructor
  · rintro rfl
    refine ⟨a⁻¹ • x, by simp [smul_smul, ha], fun v => ?_⟩
    simp only [inner_smul_left, inner_smul_right, map_inv₀, map_div₀, map_mul,
      RCLike.conj_conj, smul_eq_mul]
    field_simp
  · rintro ⟨u, rfl, hu⟩
    refine ext_inner_right 𝕜 fun v => ?_
    have := hu v
    simp only [inner_smul_left, inner_smul_right, map_div₀, map_mul, RCLike.conj_conj,
      smul_eq_mul] at this ⊢
    field_simp
    linear_combination this

end ScalarForm

/-! ### Resolvent, closedness, density, and self-adjointness -/

section Representation

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- **Invertibility on a half-plane.** Let `V` be a Hilbert space and let `q` satisfy Gårding's
inequality `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `0 < c`. If
`γ * ‖j u‖ ^ 2 ≤ re (q u u)` for all `u`, then the Fréchet--Riesz operator of
`scalarShiftedForm j q z` is a unit for every `z` with `-γ < re z`. -/
theorem isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re
    [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] (j : V →L[𝕜] H)
    {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} {z : 𝕜} {ω γ c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    (hγ : ∀ u, γ * ‖j u‖ ^ 2 ≤ RCLike.re (q u u)) (hz : -γ < RCLike.re z) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z)) := by
  -- With `K` as below, the shifted form is coercive with constant `c / K`.
  have hδ : 0 < RCLike.re z + γ := by linarith
  set K : ℝ := max 1 ((ω + γ) / (RCLike.re z + γ))
  have hK : 0 < K := lt_max_of_lt_left one_pos
  have hKδ : ω + γ ≤ K * (RCLike.re z + γ) := (div_le_iff₀ hδ).1 (le_max_right _ _)
  refine InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive _ (div_pos hc hK)
    fun u => ?_
  have hnonneg : 0 ≤ RCLike.re (q u u) - γ * ‖j u‖ ^ 2 := sub_nonneg.2 (hγ u)
  rw [re_scalarShiftedForm_self, div_mul_eq_mul_div, div_le_iff₀ hK]
  calc c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2 := hcoercive u
    _ = 1 * (RCLike.re (q u u) - γ * ‖j u‖ ^ 2) + (ω + γ) * ‖j u‖ ^ 2 := by ring
    _ ≤ K * (RCLike.re (q u u) - γ * ‖j u‖ ^ 2) + K * (RCLike.re z + γ) * ‖j u‖ ^ 2 := by
      gcongr
      exact le_max_left _ _
    _ = (RCLike.re (q u u) + RCLike.re z * ‖j u‖ ^ 2) * K := by ring

variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` (`0 < c`) and `ω ≤ α`, then the Fréchet--Riesz
operator of `shiftedForm j q α` is a unit. -/
theorem isUnit_continuousLinearMapOfBilin_shiftedForm (j : V →L[𝕜] H)
    {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} {ω α c : ℝ} (hc : 0 < c) (hα : ω ≤ α)
    (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α)) :=
  InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive _ hc
    (mul_norm_sq_le_re_shiftedForm_self j hα hcoercive)

private theorem apply_formSolutionMap_scalarShiftedForm (j : V →L[𝕜] H)
    (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z)))
    (h : H) (v : V) :
    q (InnerProductSpace.formSolutionMap (scalarShiftedForm j q z) hunit j h) v =
      ⟪h - z • InnerProductSpace.formSolutionOperator (scalarShiftedForm j q z) hunit j h,
        j v⟫_𝕜 := by
  have hsol := InnerProductSpace.apply_formSolutionMap (scalarShiftedForm j q z) hunit j h v
  rw [scalarShiftedForm_apply] at hsol
  rw [InnerProductSpace.formSolutionOperator_apply, inner_sub_left, ← hsol, add_sub_cancel_right]

/-- The range of the `H`-forcing solution operator of `scalarShiftedForm j q z` is
`closedFormDomain j q`. -/
@[simp]
theorem range_formSolutionOperator_scalarShiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z))) :
    LinearMap.range
      (InnerProductSpace.formSolutionOperator (scalarShiftedForm j q z) hunit j : H →ₗ[𝕜] H) =
      closedFormDomain j q := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨h, rfl⟩
    exact ⟨_, (InnerProductSpace.formSolutionOperator_apply _ hunit j h).symm, _,
      apply_formSolutionMap_scalarShiftedForm j q hunit h⟩
  · rintro x ⟨u, rfl, h₀, hu⟩
    refine ⟨h₀ + z • j u, ?_⟩
    have hsol : u = InnerProductSpace.formSolutionMap (scalarShiftedForm j q z) hunit j
        (h₀ + z • j u) :=
      InnerProductSpace.eq_formSolutionMap (scalarShiftedForm j q z) hunit j fun v => by
        rw [scalarShiftedForm_apply, hu v, inner_add_left]
    simp only [coe_coe, InnerProductSpace.formSolutionOperator_apply, ← hsol]

/-- The `H`-forcing solution operator of `scalarShiftedForm j q z` maps `H` into the domain of
`closedFormOperator`. -/
theorem formSolutionOperator_scalarShiftedForm_mem_domain (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z)))
    (h : H) :
    InnerProductSpace.formSolutionOperator (scalarShiftedForm j q z) hunit j h ∈
      (closedFormOperator j hj hdense q).domain := by
  rw [domain_closedFormOperator, ← range_formSolutionOperator_scalarShiftedForm j q hunit]
  exact LinearMap.mem_range_self _ h

/-- Action of `closedFormOperator` on an element in the image of the `H`-forcing solution operator
of `scalarShiftedForm j q z`. -/
@[simp]
theorem closedFormOperator_formSolutionOperator_scalarShiftedForm (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z)))
    (h : H)
    (hx : InnerProductSpace.formSolutionOperator (scalarShiftedForm j q z) hunit j h ∈
      (closedFormOperator j hj hdense q).domain) :
    closedFormOperator j hj hdense q
      ⟨InnerProductSpace.formSolutionOperator (scalarShiftedForm j q z) hunit j h, hx⟩ =
      h - z • InnerProductSpace.formSolutionOperator (scalarShiftedForm j q z) hunit j h :=
  closedFormOperator_apply_eq j hj hdense q
    (InnerProductSpace.formSolutionOperator_apply (scalarShiftedForm j q z) hunit j h).symm
    (apply_formSolutionMap_scalarShiftedForm j q hunit h)

/-- The `H`-forcing solution operator of `scalarShiftedForm j q z` left-inverts `A + z` on the
domain of `closedFormOperator`. -/
@[simp]
theorem formSolutionOperator_scalarShiftedForm_apply_add_smul (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z)))
    (x : (closedFormOperator j hj hdense q).domain) :
    InnerProductSpace.formSolutionOperator (scalarShiftedForm j q z) hunit j
      (closedFormOperator j hj hdense q x + z • (x : H)) = x := by
  obtain ⟨u, hx, _⟩ := x.property
  have hsol : u = InnerProductSpace.formSolutionMap (scalarShiftedForm j q z) hunit j
      (closedFormOperator j hj hdense q x + z • (x : H)) := by
    refine InnerProductSpace.eq_formSolutionMap (scalarShiftedForm j q z) hunit j fun v => ?_
    rw [scalarShiftedForm_apply, ← inner_closedFormOperator j hj hdense q hx v, inner_add_left,
      ← hx]
  rw [InnerProductSpace.formSolutionOperator_apply, ← hsol, hx]

/-- **Resolvent identity at `-z`.** Minus the `H`-forcing solution operator of
`scalarShiftedForm j q z` is the resolvent of `closedFormOperator` at `-z`, without assuming `q` is
Hermitian or `H` is complete. -/
theorem isResolventAt_closedFormOperator_neg (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z))) :
    LinearPMap.IsResolventAt (closedFormOperator j hj hdense q) (-z)
      (-InnerProductSpace.formSolutionOperator (scalarShiftedForm j q z) hunit j) := by
  refine LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub.mpr ⟨?_, fun x => ?_⟩
  · refine ((closedFormOperator j hj hdense q).surjective_neg_smul_sub_iff_surjective_add_smul
      z).mpr fun y => ?_
    exact ⟨⟨_, formSolutionOperator_scalarShiftedForm_mem_domain j hj hdense q hunit y⟩, by simp⟩
  · have hshift :
        (-z) • (x : H) - closedFormOperator j hj hdense q x =
          -(closedFormOperator j hj hdense q x + z • (x : H)) := by
      rw [_root_.neg_smul]
      abel
    rw [hshift, _root_.neg_apply, map_neg, neg_neg,
      formSolutionOperator_scalarShiftedForm_apply_add_smul]

/-- Whenever `scalarShiftedForm j q z` has invertible Fréchet--Riesz operator, `-z` lies in the
resolvent set of `closedFormOperator`. -/
theorem neg_mem_continuousResolventSet_closedFormOperator (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z))) :
    -z ∈ (closedFormOperator j hj hdense q).continuousResolventSet :=
  (isResolventAt_closedFormOperator_neg j hj hdense q hunit).mem_continuousResolventSet

/-- Formula for the resolvent of `closedFormOperator` at `-z`. -/
theorem resolvent_closedFormOperator_neg (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z))) :
    (closedFormOperator j hj hdense q).resolvent (-z) =
      -InnerProductSpace.formSolutionOperator (scalarShiftedForm j q z) hunit j :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_closedFormOperator_neg j hj hdense q hunit)

/-- Norm bound `‖R(-z)‖ ≤ c⁻¹ * ‖j‖ ^ 2` on the resolvent of `closedFormOperator` from a lower
norm bound `c * ‖u‖ ≤ ‖B_z♯ u‖` on the shifted form's Fréchet--Riesz operator. -/
theorem norm_resolvent_closedFormOperator_neg_le (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜} {c : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z)))
    (hc : 0 < c)
    (hle : ∀ u,
      c * ‖u‖ ≤ ‖InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z) u‖) :
    ‖(closedFormOperator j hj hdense q).resolvent (-z)‖ ≤ c⁻¹ * ‖j‖ ^ 2 := by
  rw [resolvent_closedFormOperator_neg j hj hdense q hunit, norm_neg]
  exact InnerProductSpace.norm_formSolutionOperator_le _ hunit hc hle j

/-- The range of the `H`-forcing solution operator of `shiftedForm j q α` is
`closedFormDomain j q`. -/
@[simp]
theorem range_formSolutionOperator_shiftedForm (j : V →L[𝕜] H) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    {α : ℝ} (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α))) :
    LinearMap.range
      (InnerProductSpace.formSolutionOperator (shiftedForm j q α) hunit j : H →ₗ[𝕜] H) =
      closedFormDomain j q := by
  simpa only [scalarShiftedForm_ofReal] using
    range_formSolutionOperator_scalarShiftedForm j q (z := α) (by rwa [scalarShiftedForm_ofReal])

/-- The `H`-forcing solution operator of `shiftedForm j q α` maps `H` into the domain of
`closedFormOperator`. -/
theorem formSolutionOperator_shiftedForm_mem_domain (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α))) (h : H) :
    InnerProductSpace.formSolutionOperator (shiftedForm j q α) hunit j h ∈
      (closedFormOperator j hj hdense q).domain := by
  simpa only [scalarShiftedForm_ofReal] using formSolutionOperator_scalarShiftedForm_mem_domain
    j hj hdense q (z := α) (by rwa [scalarShiftedForm_ofReal]) h

/-- Action of `closedFormOperator` on an element in the image of the `H`-forcing solution operator
of `shiftedForm j q α`. -/
@[simp]
theorem closedFormOperator_formSolutionOperator_shiftedForm (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α))) (h : H)
    (hx : InnerProductSpace.formSolutionOperator (shiftedForm j q α) hunit j h ∈
      (closedFormOperator j hj hdense q).domain) :
    closedFormOperator j hj hdense q
      ⟨InnerProductSpace.formSolutionOperator (shiftedForm j q α) hunit j h, hx⟩ =
      h - (α : 𝕜) • InnerProductSpace.formSolutionOperator (shiftedForm j q α) hunit j h := by
  simpa only [scalarShiftedForm_ofReal] using
    closedFormOperator_formSolutionOperator_scalarShiftedForm j hj hdense q (z := α)
      (by rwa [scalarShiftedForm_ofReal]) h (by simpa only [scalarShiftedForm_ofReal] using hx)

/-- The `H`-forcing solution operator of `shiftedForm j q α` left-inverts `A + α I` on the domain
of `closedFormOperator`. -/
@[simp]
theorem formSolutionOperator_shiftedForm_apply_add_smul (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α)))
    (x : (closedFormOperator j hj hdense q).domain) :
    InnerProductSpace.formSolutionOperator (shiftedForm j q α) hunit j
      (closedFormOperator j hj hdense q x + (α : 𝕜) • (x : H)) = x := by
  simpa only [scalarShiftedForm_ofReal] using
    formSolutionOperator_scalarShiftedForm_apply_add_smul j hj hdense q (z := α)
      (by rwa [scalarShiftedForm_ofReal]) x

/-- **Resolvent identity at `-α`.** Minus the `H`-forcing solution operator of `shiftedForm j q α`
is the resolvent of `closedFormOperator` at `-(α : 𝕜)`, without assuming `q` is Hermitian or `H`
is complete. -/
theorem isResolventAt_closedFormOperator_neg_ofReal (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α))) :
    LinearPMap.IsResolventAt (closedFormOperator j hj hdense q) (-(α : 𝕜))
      (-InnerProductSpace.formSolutionOperator (shiftedForm j q α) hunit j) := by
  simpa only [scalarShiftedForm_ofReal] using
    isResolventAt_closedFormOperator_neg j hj hdense q (z := α)
      (by rwa [scalarShiftedForm_ofReal])

/-- Whenever `shiftedForm j q α` has invertible Fréchet--Riesz operator, `-(α : 𝕜)` lies in the
resolvent set of `closedFormOperator`. -/
theorem neg_ofReal_mem_continuousResolventSet_closedFormOperator (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α))) :
    (-(α : 𝕜)) ∈ (closedFormOperator j hj hdense q).continuousResolventSet :=
  (isResolventAt_closedFormOperator_neg_ofReal j hj hdense q hunit).mem_continuousResolventSet

/-- Formula for the resolvent of `closedFormOperator` at `-(α : 𝕜)`. -/
theorem resolvent_closedFormOperator_neg_ofReal (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α))) :
    (closedFormOperator j hj hdense q).resolvent (-(α : 𝕜)) =
      -InnerProductSpace.formSolutionOperator (shiftedForm j q α) hunit j :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_closedFormOperator_neg_ofReal j hj hdense q hunit)

/-- Norm bound `‖R(-α)‖ ≤ c⁻¹ * ‖j‖ ^ 2` on the resolvent of `closedFormOperator` from a lower
norm bound `c * ‖u‖ ≤ ‖B_α♯ u‖` on the shifted form's Fréchet--Riesz operator. -/
theorem norm_resolvent_closedFormOperator_neg_ofReal_le (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {α c : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α)))
    (hc : 0 < c)
    (hle : ∀ u, c * ‖u‖ ≤ ‖InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α) u‖) :
    ‖(closedFormOperator j hj hdense q).resolvent (-(α : 𝕜))‖ ≤ c⁻¹ * ‖j‖ ^ 2 := by
  rw [resolvent_closedFormOperator_neg_ofReal j hj hdense q hunit, norm_neg]
  exact InnerProductSpace.norm_formSolutionOperator_le _ hunit hc hle j

/-- **Closedness of `closedFormOperator`.** Whenever some real shift `shiftedForm j q α` has
invertible Fréchet--Riesz operator, `closedFormOperator` is closed (even without Hermiticity of `q`
or completeness of `H`). -/
theorem isClosed_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α))) :
    (closedFormOperator j hj hdense q).IsClosed :=
  LinearPMap.isClosed_of_mem_continuousResolventSet
    (neg_ofReal_mem_continuousResolventSet_closedFormOperator j hj hdense q hunit)

/-- **Compact resolvent.** If the inclusion `j : V →L[𝕜] H` is a compact operator and some real
shift `shiftedForm j q α` has invertible Fréchet--Riesz operator, `closedFormOperator` has compact
resolvent. -/
theorem hasCompactResolvent_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (hcompact : IsCompactOperator j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    {α : ℝ} (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α))) :
    (closedFormOperator j hj hdense q).HasCompactResolvent := by
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (neg_ofReal_mem_continuousResolventSet_closedFormOperator j hj hdense q hunit) ?_
  rw [resolvent_closedFormOperator_neg_ofReal j hj hdense q hunit]
  exact (InnerProductSpace.isCompactOperator_formSolutionOperator _ hunit hcompact).neg

/-- **The operator domain is a form core.** For a complete inner-product space `V` and an
inner-product space `H`, if `j` is injective and some scalar shift `scalarShiftedForm j q z` has
invertible Fréchet--Riesz operator, the vectors
`u : V` with `j u` in `closedFormDomain j q` are dense in the form domain `V` (without assuming that
`q` is Hermitian or that `j` has dense range). The case of a semibounded Hermitian form is
`TauCeti.SemiboundedForm.denseRange_toFormSpace_domain_operator`. -/
theorem dense_preimage_closedFormDomain (j : V →L[𝕜] H) (hj : Function.Injective j)
    (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z))) :
    Dense (j ⁻¹' (closedFormDomain j q : Set H)) :=
  (InnerProductSpace.denseRange_formSolutionMap (scalarShiftedForm j q z) hunit hj).mono <|
    Set.range_subset_iff.2 fun h => by
      rw [Set.mem_preimage, ← InnerProductSpace.formSolutionOperator_apply, SetLike.mem_coe,
        ← range_formSolutionOperator_scalarShiftedForm j q hunit]
      exact LinearMap.mem_range_self _ h

/-- **Dense domain of `closedFormOperator`.** Whenever some scalar shift
`scalarShiftedForm j q z` has invertible Fréchet--Riesz operator, `closedFormOperator` is densely
defined (without assuming Hermiticity or coercivity of `q`, or completeness of `H`). -/
theorem dense_domain_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z))) :
    Dense ((closedFormOperator j hj hdense q).domain : Set H) := by
  rw [domain_closedFormOperator]
  exact (hdense.dense_image j.continuous (dense_preimage_closedFormDomain j hj q hunit)).mono
    (Set.image_preimage_subset _ _)

section CompleteTarget

variable [CompleteSpace H]

/-- **The adjoint of `closedFormOperator` is the operator of the adjoint form.** For Hilbert spaces
`V` and `H`, if some scalar shift `scalarShiftedForm j q z` has invertible Fréchet--Riesz operator
and `q' u v = star (q v u)` for all `u v`, the adjoint of the operator represented by `q` is the
operator represented by `q'`. -/
theorem adjoint_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q q' : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hq : ∀ u v, q' u v = star (q v u))
    {z : 𝕜}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (scalarShiftedForm j q z))) :
    (closedFormOperator j hj hdense q).adjoint = closedFormOperator j hj hdense q' := by
  refine (isFormalAdjoint_closedFormOperator_of_eq_star j hj hdense q q'
    hq).adjoint_eq_of_smul_sub_surjective (c := -z)
    (isResolventAt_closedFormOperator_neg j hj hdense q hunit).smul_sub_surjective fun h ↦ ?_
  -- The Fréchet--Riesz operator of the shift of `q'` by `conj z` is the adjoint of the one of the
  -- shift of `q` by `z`, hence a unit, so `-conj z` is in the resolvent set of the operator of
  -- `q'`.
  have hunit' : IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (scalarShiftedForm j q' (starRingEnd 𝕜 z))) := by
    rw [← InnerProductSpace.adjoint_continuousLinearMapOfBilin_of_eq_star
      (scalarShiftedForm_eq_star j hq z)]
    exact ContinuousLinearMap.isUnit_adjoint_iff.2 hunit
  simpa only [map_neg] using
    (isResolventAt_closedFormOperator_neg j hj hdense q' hunit').smul_sub_surjective h

/-- Let `V` and `H` be Hilbert spaces, `j` injective with dense range, and let `q` satisfy Gårding's
inequality `c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2` with `0 < c`. If `q' u v = star (q v u)` for
all `u v`, then the adjoint of the operator represented by `q` is the operator represented by
`q'`. -/
theorem adjoint_closedFormOperator_of_garding (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q q' : V →L⋆[𝕜] V →L[𝕜] 𝕜) {ω c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    (hq : ∀ u v, q' u v = star (q v u)) :
    (closedFormOperator j hj hdense q).adjoint = closedFormOperator j hj hdense q' :=
  adjoint_closedFormOperator j hj hdense q q' hq (z := ω) <| by
    rw [scalarShiftedForm_ofReal]
    exact isUnit_continuousLinearMapOfBilin_shiftedForm j hc le_rfl hcoercive

/-- **First representation theorem: self-adjointness.** For Hilbert spaces `V` and `H` and a
Hermitian bounded sesquilinear form `q` with an invertible real shift `shiftedForm j q α`,
`closedFormOperator` is self-adjoint. -/
theorem isSelfAdjoint_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hHermitian : ∀ u v, q u v = star (q v u)) {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin (shiftedForm j q α))) :
    IsSelfAdjoint (closedFormOperator j hj hdense q) :=
  LinearPMap.isSelfAdjoint_def.2 <| adjoint_closedFormOperator j hj hdense q q hHermitian (z := α)
    (by rwa [scalarShiftedForm_ofReal])

end CompleteTarget

end Representation

/-- **First representation theorem for closed Hermitian forms** (Teschl, Theorem 2.14; Kato,
Chapter VI, Theorem 2.1). A bounded Hermitian sesquilinear form `q` on a complete inner-product
space `V`, with a continuous injective dense inclusion `j : V →L[𝕜] H` into a Hilbert space `H`
and a positive shifted coercivity bound `c * ‖u‖ ^ 2 ≤ re (q u u) + α * ‖j u‖ ^ 2` (`0 < c`),
represents a unique self-adjoint partial operator on `H`. -/
theorem existsUnique_selfAdjoint_of_closed_form
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (j : V →L[𝕜] H) (hj : Function.Injective j) (hdense : DenseRange j)
    (q : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hHermitian : ∀ u v, q u v = star (q v u))
    (α c : ℝ) (hc : 0 < c)
    (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + α * ‖j u‖ ^ 2) :
    ∃! A : H →ₗ.[𝕜] H, IsSelfAdjoint A ∧
      ∀ x h : H, (x, h) ∈ A.graph ↔
        ∃ u : V, j u = x ∧ ∀ v : V, q u v = inner 𝕜 h (j v) :=
  ⟨closedFormOperator j hj hdense q,
    ⟨isSelfAdjoint_closedFormOperator j hj hdense q hHermitian
      (isUnit_continuousLinearMapOfBilin_shiftedForm j hc le_rfl hcoercive),
      fun x h => mem_graph_closedFormOperator_iff j hj hdense q (p := (x, h))⟩,
    fun _ ⟨_, hA⟩ => eq_closedFormOperator_of_mem_graph_iff j hj hdense q hA⟩

end ContinuousLinearMap
