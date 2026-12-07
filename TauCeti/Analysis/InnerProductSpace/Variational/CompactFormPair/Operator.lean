/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Constructions
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace

/-!
# The operator represented by a compact form pair

Let `P` be a compact form pair (`TauCeti.CompactFormPair 𝕜 V H`): a compact injective map
`j : V → H` of dense range and a bounded Hermitian form `a` on `V` with energy `q(u) = re a(u, u)`
and a shifted coercivity bound `c ‖u‖² ≤ q(u) + ω ‖j u‖²`. The pair represents a partial operator
`A` on `H`, the operator of the closed form `a`
(`ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form`): its graph
is the set of pairs `(j u, f)` with `a(u, v) = ⟪f, j v⟫` for every `v`. For the Dirichlet form of
the Laplacian on a bounded open set, `V = H¹₀`, `H = L²` and `A` is the Dirichlet Laplacian.

This file specializes the general theory of that operator to compact form pairs, where the pair's
own constants discharge its coercivity hypotheses.

* The **form-domain part of the operator domain** (`TauCeti.CompactFormPair.operatorDomainV`) is
  the submodule of the `u : V` with `a(u, ·) = ⟪f, j ·⟫` for some `f : H`; its image under `j` is
  the domain of `A` (`TauCeti.CompactFormPair.map_operatorDomainV`). It contains every variational
  eigenspace and does not change when the form is shifted.
* `A` is self-adjoint when `V` and `H` are complete
  (`TauCeti.CompactFormPair.isSelfAdjoint_closedFormOperator`), it has compact resolvent when `V`
  is complete (`TauCeti.CompactFormPair.hasCompactResolvent_closedFormOperator`), and it is
  bounded below (`TauCeti.CompactFormPair.exists_neg_mul_norm_sq_le_re_inner_closedFormOperator`).
* **The compact shifted inverse**
  (`TauCeti.CompactFormPair.exists_compact_selfAdjoint_shifted_inverse`): for every partial
  operator with the graph above and every shift `α` with `c ‖u‖² ≤ q(u) + α ‖j u‖²`, `c > 0`,
  the operator `A + α` has a compact, self-adjoint, positive two-sided inverse `S_α` on `H`. It is
  the `H`-forcing solution operator `j ∘ S` of the shifted form
  `a_α(u, v) = a(u, v) + α ⟪j u, j v⟫` (`InnerProductSpace.formSolutionOperator`); in the
  convention `R_A(z) = (z - A)⁻¹` it is `-R_A(-α)`
  (`ContinuousLinearMap.resolvent_closedFormOperator_neg_ofReal`), and at `𝕜 = ℝ` it is the
  real solution operator `IsCoercive.formSolutionOperator` of `a_α`
  (`IsCoercive.formSolutionOperator_eq`). The `V`-valued solution map of `a_α` has range exactly
  `TauCeti.CompactFormPair.operatorDomainV`
  (`TauCeti.CompactFormPair.range_formSolutionMap_shiftedForm`).
* **Eigenvectors.** A vector `x` of the domain of `A` satisfies `A x = λ x` exactly when
  `x = j u` for a variational eigenvector `u`, `a(u, v) = λ ⟪j u, j v⟫` for all `v`
  (`TauCeti.CompactFormPair.closedFormOperator_apply_eq_smul_iff`), and then
  `S_α (j u) = (λ + α)⁻¹ j u`
  (`TauCeti.CompactFormPair.formSolutionOperator_shiftedForm_inclusion`). Applied to an
  eigenbasis `(j uₙ)` of `H` made of variational eigenvectors, this identifies it with an
  eigenbasis of `A` and of its compact shifted inverse.

## References

* J. K. Hunter, *Notes on Partial Differential Equations*, Chapter 4, §4.8 (compactness of the
  resolvent, equation (4.26)) and Theorem 4.25.
* T. Kato, *Perturbation Theory for Linear Operators*, Chapter VI, §2.1, Theorem 2.1.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (P : CompactFormPair 𝕜 V H)

/-! ### The form-domain part of the operator domain -/

/-- The **form-domain part of the operator domain** of a compact form pair: the `u : V` whose
functional `v ↦ a(u, v)` is represented in `H`, `a(u, v) = ⟪f, j v⟫` for some `f : H`. Its image
under `j` is the domain of the operator represented by the pair, which sends `j u` to `f`. -/
def operatorDomainV : Submodule 𝕜 V :=
  (ContinuousLinearMap.closedFormDomain P.inclusion P.form).comap (P.inclusion : V →ₗ[𝕜] H)

variable {P} {u : V}

/-- Membership in the form-domain part of the operator domain: `a(u, ·)` has a representative
`f : H`, `a(u, v) = ⟪f, j v⟫` for every `v`. -/
@[simp]
theorem mem_operatorDomainV :
    u ∈ P.operatorDomainV ↔ ∃ f : H, ∀ v, P.form u v = ⟪f, P.inclusion v⟫_𝕜 := by
  rw [operatorDomainV, Submodule.mem_comap, ContinuousLinearMap.mem_closedFormDomain_iff]
  refine ⟨fun ⟨w, hw, hf⟩ ↦ P.injective hw ▸ hf, fun hf ↦ ⟨u, rfl, hf⟩⟩

/-- The image `j u` lies in the domain of the represented operator exactly when `u` lies in the
form-domain part of the operator domain. -/
theorem inclusion_mem_domain_closedFormOperator_iff :
    P.inclusion u ∈ (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).domain ↔ u ∈ P.operatorDomainV := by
  rw [ContinuousLinearMap.domain_closedFormOperator, operatorDomainV, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe]

variable (P) in
/-- The domain of the represented operator is the image of the form-domain part of the operator
domain under `j`. -/
theorem map_operatorDomainV :
    P.operatorDomainV.map (P.inclusion : V →ₗ[𝕜] H) =
      (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).domain := by
  rw [ContinuousLinearMap.domain_closedFormOperator, operatorDomainV,
    Submodule.map_comap_eq_of_le]
  exact ContinuousLinearMap.closedFormDomain_le_range P.inclusion P.form

variable (P) in
/-- Shifting the form by a real multiple of `⟪j ·, j ·⟫` does not change the form-domain part of
the operator domain. -/
@[simp]
theorem operatorDomainV_shift (α : ℝ) : (P.shift α).operatorDomainV = P.operatorDomainV := by
  rw [operatorDomainV, operatorDomainV, shift_inclusion, shift_form,
    ContinuousLinearMap.closedFormDomain_shiftedForm]

/-- Every variational eigenspace lies in the form-domain part of the operator domain: for
`u` with `a(u, v) = λ ⟪j u, j v⟫`, the representative is `λ j u`. -/
theorem formEigenspace_le_operatorDomainV (lam : ℝ) : P.formEigenspace lam ≤ P.operatorDomainV :=
  fun u hu ↦ mem_operatorDomainV.2 ⟨(lam : 𝕜) • P.inclusion u, fun v ↦ by
    rw [mem_formEigenspace.1 hu v, inner_smul_left, conj_ofReal]⟩

/-- **Eigenvectors of the represented operator.** A vector `x` of the domain of the operator `A`
represented by the pair satisfies `A x = λ x` exactly when `x = j u` for a variational eigenvector
`u`, that is `a(u, v) = λ ⟪j u, j v⟫` for every `v`. -/
theorem closedFormOperator_apply_eq_smul_iff {lam : ℝ}
    (x : (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).domain) :
    ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form x =
        (lam : 𝕜) • (x : H) ↔
      ∃ u ∈ P.formEigenspace lam, P.inclusion u = x := by
  constructor
  · intro hx
    obtain ⟨u, hux, -⟩ :=
      (ContinuousLinearMap.mem_domain_closedFormOperator_iff _ _ _ _).1 x.property
    refine ⟨u, mem_formEigenspace.2 fun v ↦ ?_, hux⟩
    rw [← ContinuousLinearMap.inner_closedFormOperator _ _ _ _ hux v, hx, ← hux, inner_smul_left,
      conj_ofReal]
  · rintro ⟨u, hu, hux⟩
    refine ContinuousLinearMap.closedFormOperator_apply_eq _ _ _ _ hux fun v ↦ ?_
    rw [← hux, inner_smul_left, conj_ofReal, mem_formEigenspace.1 hu v]

variable (P) in
/-- **The represented operator is bounded below**: for some real `ω`,
`-ω ‖x‖² ≤ re ⟪A x, x⟫` on its domain. Any shift `ω` of the coercivity bound of the pair works. -/
theorem exists_neg_mul_norm_sq_le_re_inner_closedFormOperator :
    ∃ ω : ℝ, ∀ x : (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).domain,
      -ω * ‖(x : H)‖ ^ 2 ≤
        re ⟪ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form x,
          (x : H)⟫_𝕜 := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_shifted_coercive
  exact ⟨ω, ContinuousLinearMap.neg_mul_norm_sq_le_re_inner_closedFormOperator _ _ _ _ hc.le h⟩

/-! ### The compact shifted inverse -/

section ShiftedInverse

variable [CompleteSpace V]

variable (P) in
/-- Some real shift of the form of a compact form pair has invertible Fréchet–Riesz operator:
any shift `ω` of the coercivity bound of the pair works. -/
theorem exists_isUnit_continuousLinearMapOfBilin_shiftedForm :
    ∃ α : ℝ, IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (ContinuousLinearMap.shiftedForm P.inclusion P.form α)) := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_shifted_coercive
  exact ⟨ω, ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm _ hc le_rfl h⟩

variable (P) in
/-- **The represented operator is self-adjoint.** -/
theorem isSelfAdjoint_closedFormOperator [CompleteSpace H] :
    IsSelfAdjoint
      (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form) :=
  have ⟨_, hunit⟩ := P.exists_isUnit_continuousLinearMapOfBilin_shiftedForm
  ContinuousLinearMap.isSelfAdjoint_closedFormOperator _ _ _ _ P.hermitian hunit

variable (P) in
/-- **The represented operator has compact resolvent**, since `j` is compact. -/
theorem hasCompactResolvent_closedFormOperator :
    (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).HasCompactResolvent :=
  have ⟨_, hunit⟩ := P.exists_isUnit_continuousLinearMapOfBilin_shiftedForm
  ContinuousLinearMap.hasCompactResolvent_closedFormOperator _ _ _ P.isCompactOperator _ hunit

variable (P) in
/-- The solution map `S : H → V` of the shifted form, `a_α(S h, v) = ⟪h, j v⟫`, has range exactly
the form-domain part of the operator domain. -/
theorem range_formSolutionMap_shiftedForm {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (ContinuousLinearMap.shiftedForm P.inclusion P.form α))) :
    LinearMap.range (InnerProductSpace.formSolutionMap
      (ContinuousLinearMap.shiftedForm P.inclusion P.form α) hunit P.inclusion : H →ₗ[𝕜] V) =
      P.operatorDomainV := by
  have h := ContinuousLinearMap.range_formSolutionOperator_shiftedForm P.inclusion P.form hunit
  rw [InnerProductSpace.formSolutionOperator_eq_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp] at h
  rw [operatorDomainV, ← h, Submodule.comap_map_eq_of_injective P.injective]

/-- **The shifted inverse on eigenvectors.** For a variational eigenvector `u` with eigenvalue
`λ`, the solution operator `S_α` of the shifted form satisfies `S_α (j u) = (λ + α)⁻¹ j u`.
When `λ + α = 0` this reads `S_α (j u) = 0`; invertibility of the shifted form then forces
`u = 0`. -/
theorem formSolutionOperator_shiftedForm_inclusion {α lam : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (ContinuousLinearMap.shiftedForm P.inclusion P.form α)))
    (hu : u ∈ P.formEigenspace lam) :
    InnerProductSpace.formSolutionOperator (ContinuousLinearMap.shiftedForm P.inclusion P.form α)
        hunit P.inclusion (P.inclusion u) = ((lam + α : ℝ) : 𝕜)⁻¹ • P.inclusion u := by
  -- On the eigenvector the shifted form is `(λ + α) ⟪j u, j ·⟫`.
  have hα (v : V) : ContinuousLinearMap.shiftedForm P.inclusion P.form α u v =
      ((lam + α : ℝ) : 𝕜) * ⟪P.inclusion u, P.inclusion v⟫_𝕜 := by
    rw [ContinuousLinearMap.shiftedForm_apply, mem_formEigenspace.1 hu v, ofReal_add, add_mul]
  rw [InnerProductSpace.formSolutionOperator_apply, ← map_smul]
  congr 1
  refine (InnerProductSpace.eq_formSolutionMap _ hunit P.inclusion fun v ↦ ?_).symm
  rcases eq_or_ne (lam + α) 0 with h0 | h0
  · -- A solution of the homogeneous shifted equation vanishes.
    have : u = 0 := by
      simpa using InnerProductSpace.eq_formSolutionMap _ hunit P.inclusion (h := 0)
        fun v ↦ by rw [hα v, h0, ofReal_zero, zero_mul, inner_zero_left]
    simp [this]
  · rw [map_smulₛₗ, smul_apply, hα v, smul_eq_mul, map_inv₀, conj_ofReal,
      ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.2 h0), one_mul]

/-- **The compact shifted inverse of the represented operator.** Let `A` be a partial operator on
`H` whose graph is the representing relation of the pair, the pairs `(j u, f)` with
`a(u, v) = ⟪f, j v⟫` for every `v`, and let `α` be a shift with `c ‖u‖² ≤ q(u) + α ‖j u‖²` for some
`c > 0` (every `α` at least the shift `ω` of a coercivity bound of the pair qualifies, with the same
`c`). Then `A + α` has a compact, self-adjoint, positive two-sided inverse `S` on `H`:
`(A + α) S h = h` for every `h : H`, and `S ((A + α) x) = x` on the domain of `A`. -/
theorem exists_compact_selfAdjoint_shifted_inverse [CompleteSpace H] {A : H →ₗ.[𝕜] H}
    (hA : ∀ x f : H, (x, f) ∈ A.graph ↔
      ∃ u : V, P.inclusion u = x ∧ ∀ v, P.form u v = ⟪f, P.inclusion v⟫_𝕜)
    {c α : ℝ} (hc : 0 < c) (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ P.energy u + α * ‖P.inclusion u‖ ^ 2) :
    ∃ S : H →L[𝕜] H, IsCompactOperator S ∧ IsSelfAdjoint S ∧ S.IsPositive ∧
      (∀ h : H, ∃ hS : S h ∈ A.domain, A ⟨S h, hS⟩ + (α : 𝕜) • S h = h) ∧
      ∀ x : A.domain, S (A x + (α : 𝕜) • (x : H)) = x := by
  obtain rfl := ContinuousLinearMap.eq_closedFormOperator_of_mem_graph_iff _ P.injective
    P.denseRange _ hA
  have hunit := ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm P.inclusion hc
    le_rfl fun u ↦ by simpa only [energy_def] using hcoer u
  have hherm := ContinuousLinearMap.shiftedForm_eq_star P.inclusion P.hermitian α
  refine ⟨InnerProductSpace.formSolutionOperator _ hunit P.inclusion,
    InnerProductSpace.isCompactOperator_formSolutionOperator _ hunit P.isCompactOperator,
    InnerProductSpace.isSelfAdjoint_formSolutionOperator _ hunit _ hherm,
    InnerProductSpace.isPositive_formSolutionOperator _ hunit _ hherm fun u ↦ ?_,
    fun h ↦ ⟨ContinuousLinearMap.formSolutionOperator_shiftedForm_mem_domain _ P.injective
      P.denseRange _ hunit h, by simp⟩,
    ContinuousLinearMap.formSolutionOperator_shiftedForm_apply_add_smul _ P.injective
      P.denseRange _ hunit⟩
  rw [ContinuousLinearMap.re_shiftedForm_self, ← energy_def]
  exact (mul_nonneg hc.le (sq_nonneg _)).trans (hcoer u)

end ShiftedInverse

end CompactFormPair

end TauCeti
