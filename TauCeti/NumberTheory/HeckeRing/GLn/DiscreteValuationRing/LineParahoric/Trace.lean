/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.HeckeOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.Analysis.InnerProductSpace.LineRelation
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Traces on spherical vectors from traces on the vectors fixed by the stabiliser of a line

Let `R` be a discrete valuation ring with uniformizer `ϖ` and residue field with `q` elements, `K`
a field containing `R` in which `ϖ` maps to `π`, `ι` a finite index type with `n ≥ 2` elements,
`i ∈ ι`, `J ⊆ GL_ι(R)` the stabiliser of the line `k eᵢ` modulo the maximal ideal
(`HeckeRing.GLn.lineParahoric`) and `t = diag(1, …, π, …, 1)` with `π` in position `i`. Let `σ` be a
unitary representation of `GL_ι(K)` on a complex inner product space `V` whose space `V^J` of
`J`-fixed vectors is finite-dimensional, and let `A` be an operator on `V` commuting with `σ`. Then
`A` acts on `V^J` and on the space of vectors fixed by `GL_ι(R)`. The traces on `V^J` of the
operators `A ^ l * T ^ m`, `l, m ≥ 1`, where `T = [J t J]` is the double coset operator, determine
the trace of `A` on the vectors fixed by `GL_ι(R)`.

This replaces the condition of being spherical by conditions at the smaller level `J`, where the
operators `A ^ l * T ^ m` involve the double coset of `t`.

On `V^J` the operator `T` satisfies `T T* = q^{n-2} (1 + (qⁿ - 1) e)`, for the projection `e` onto
the vectors fixed by `GL_ι(R)`, and the trace of `A` on these vectors is that of `A e` on `V^J`.

## Main result

* `Representation.trace_integralGL_eq_of_trace_lineParahoric_eq`: the comparison of traces.

## Attribution

Adapted from `New.lineRelation_offAction`, `New.trace_offAction_mul_mean` and
`New.trace_eq_of_trace_cutLevel_eq` in `src/Lib/Adelic/TraceFormula/LevelCut.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descended from https://github.com/lsernau/grh-lean, which treat the
component of an adelic unitary group at a split place.
-/

public section

open IsLocalRing Matrix TauCeti HeckeRing.GLn LinearMap
open scoped InnerProductSpace Pointwise

namespace Representation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {i : ι}

/-- The stabiliser of a line modulo the maximal ideal lies in `GL_ι(R)`. -/
private theorem lineParahoric_le : lineParahoric R K i ≤ integralGL R K ι := by
  rw [lineParahoric_def]
  exact Subgroup.map_le_range _ _

section Mean

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL ι K) V}

/-- The index of `J` in `GL_ι(R)` is not zero, as a complex number. -/
private theorem relIndex_ne_zero
    [Finite (integralGL R K ι ⧸ (lineParahoric R K i).subgroupOf (integralGL R K ι))] :
    ((lineParahoric R K i).relIndex (integralGL R K ι) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Subgroup.index_ne_zero_of_finite
    (H := (lineParahoric R K i).subgroupOf (integralGL R K ι)))

variable (σ R i) in
/-- The inclusion of the vectors fixed by `GL_ι(R)` in the `J`-fixed vectors. -/
private noncomputable def lineInclusion :
    invariants (σ.comp (integralGL R K ι).subtype) →ₗ[ℂ]
      invariants (σ.comp (lineParahoric R K i).subtype) :=
  Submodule.inclusion (invariants_comp_subtype_antitone lineParahoric_le)

variable [Fintype (integralGL R K ι ⧸ (lineParahoric R K i).subgroupOf (integralGL R K ι))]

variable (σ i) in
/-- The mean over `GL_ι(R)` of a `J`-fixed vector, as a map onto the vectors fixed by `GL_ι(R)`. -/
private noncomputable def lineMean :
    invariants (σ.comp (lineParahoric R K i).subtype) →ₗ[ℂ]
      invariants (σ.comp (integralGL R K ι).subtype) :=
  (((lineParahoric R K i).relIndex (integralGL R K ι) : ℂ)⁻¹ •
    relNorm (σ.comp (integralGL R K ι).subtype)
      ((lineParahoric R K i).subgroupOf (integralGL R K ι))).restrict fun y hy ↦ by
    refine Submodule.smul_mem _ _ ((mem_invariants _ _).2 fun g ↦ relNorm_apply_eq_self _ ?_ g)
    exact fun h ↦ (mem_invariants _ _).1 hy ⟨_, h.property⟩

/-- The mean fixes the vectors fixed by `GL_ι(R)`. -/
private theorem lineMean_comp_lineInclusion :
    lineMean i σ ∘ₗ lineInclusion R i σ = LinearMap.id := by
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  have h := relNorm_apply_of_forall_apply_eq (σ.comp (integralGL R K ι).subtype)
    (H := (lineParahoric R K i).subgroupOf (integralGL R K ι)) ((mem_invariants _ _).1 y.property)
  simp only [lineMean, lineInclusion, LinearMap.comp_apply, LinearMap.coe_restrict_apply,
    Submodule.coe_inclusion, LinearMap.smul_apply, LinearMap.id_apply, h]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  exact (congrArg (· • (y : V)) (inv_mul_cancel₀ relIndex_ne_zero)).trans (one_smul ℂ _)

/-- The trace of `A` on the vectors fixed by `GL_ι(R)` is the trace on the `J`-fixed vectors of `A`
times the projection. -/
private theorem trace_mul_lineMean [FiniteDimensional ℂ (invariants
      (σ.comp (lineParahoric R K i).subtype))] {A : Module.End ℂ V}
    {A₁ : Module.End ℂ (invariants (σ.comp (lineParahoric R K i).subtype))}
    {A₀ : Module.End ℂ (invariants (σ.comp (integralGL R K ι).subtype))}
    (hA₁ : ∀ y, (A₁ y : V) = A y) (hA₀ : ∀ y, (A₀ y : V) = A y) :
    LinearMap.trace ℂ _ (A₁ * (lineInclusion R i σ ∘ₗ lineMean i σ)) = LinearMap.trace ℂ _ A₀ := by
  have : FiniteDimensional ℂ (invariants (σ.comp (integralGL R K ι).subtype)) :=
    .of_injective (lineInclusion R i σ) (Submodule.inclusion_injective _)
  have h : A₁ ∘ₗ lineInclusion R i σ = lineInclusion R i σ ∘ₗ A₀ :=
    LinearMap.ext fun y ↦ Subtype.ext <| by simp [lineInclusion, hA₁, hA₀]
  rw [Module.End.mul_eq_comp, ← comp_assoc, h, trace_comp_comm', ← comp_assoc,
    lineMean_comp_lineInclusion, id_comp]

end Mean

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']

/-- **The adjoint relation.** On the `J`-fixed vectors of a unitary representation, the operator `T`
of `J t J` satisfies `T T* = q^{n-2} (1 + (qⁿ - 1) e)`, with `e` the projection onto the vectors
fixed by `GL_ι(R)`, and an operator commuting with the representation commutes with `T` and `T*`. -/
private theorem mul_adjoint_eq_and_commute {σ : Representation ℂ (GL ι K) V}
    (hσ : ∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) [Finite (ResidueField R)]
    [Fintype (integralGL R K ι ⧸ (lineParahoric R K i).subgroupOf (integralGL R K ι))]
    [FiniteDimensional ℂ (invariants (σ.comp (lineParahoric R K i).subtype))]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hn : 2 ≤ Fintype.card ι)
    {T : Module.End ℂ (invariants (σ.comp (lineParahoric R K i).subtype))}
    (hT : ∀ y, (T y : V) = σ.doubleCosetOperator (lineParahoric R K i)
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) y)
    {A : Module.End ℂ V} (hA : ∀ g, Commute A (σ g))
    {A₁ : Module.End ℂ (invariants (σ.comp (lineParahoric R K i).subtype))}
    (hA₁ : ∀ y, (A₁ y : V) = A y) :
    T * adjoint T = (((Nat.card (ResidueField R) : ℝ) ^ (Fintype.card ι - 2) : ℝ) : ℂ) •
        (1 + (((Nat.card (ResidueField R) : ℝ) ^ Fintype.card ι - 1 : ℝ) : ℂ) •
          (lineInclusion R i σ ∘ₗ lineMean i σ)) ∧
      Commute A₁ T ∧ Commute A₁ (adjoint T) := by
  set t : GL ι K := GeneralLinearGroup.diagonal (Pi.mulSingle i π)
  have hw (y : invariants (σ.comp (lineParahoric R K i).subtype)) :
      (y : V) ∈ weightSpace (σ.comp (lineParahoric R K i).subtype) 1 := by
    rw [weightSpace_one]
    exact y.property
  let S := (σ.doubleCosetOperator (lineParahoric R K i) t⁻¹).restrict
    (p := invariants (σ.comp (lineParahoric R K i).subtype))
    (q := invariants (σ.comp (lineParahoric R K i).subtype)) fun y hy ↦ by
      rw [← weightSpace_one] at hy ⊢
      exact doubleCosetOperator_apply_mem_weightSpace _ hy
  have hS (y) : (S y : V) = σ.doubleCosetOperator (lineParahoric R K i) t⁻¹ y := rfl
  have h_inv : σ.IsInvariantSesqForm (innerₛₗ ℂ (E := V)) := isInvariantSesqForm_iff.2 hσ
  have h_adj : adjoint T = S := by
    rw [← adjoint_adjoint S]
    congr 1
    refine (eq_adjoint_iff T S).2 fun x y ↦ ?_
    simpa only [Submodule.coe_inner, hT, hS, innerₛₗ_apply_apply] using
      sesqForm_doubleCosetOperator_lineParahoric_left_eq_right_inv σ h_inv hϖ hπ
        (Pi.mulSingle i π) (hw x) (hw y)
  refine ⟨?_, ?_, ?_⟩
  · refine LinearMap.ext fun y ↦ Subtype.ext ?_
    have h := doubleCosetOperator_doubleCosetOperator_inv_lineParahoric_eq_mean σ hϖ hπ hn
      (Units.mk0 _ relIndex_ne_zero) rfl (hw y)
    have hq : 1 ≤ Nat.card (ResidueField R) ^ Fintype.card ι := Nat.one_le_pow _ _ Nat.card_pos
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_sub hq] at h
    simpa [h_adj, hT, hS, lineInclusion, lineMean] using h
  · refine LinearMap.ext fun y ↦ Subtype.ext ?_
    simp only [mul_apply_eq_comp, hA₁, hT]
    exact doubleCosetOperator_apply_map A (fun g _ ↦ LinearMap.congr_fun (hA g).eq) _
  · rw [h_adj]
    refine LinearMap.ext fun y ↦ Subtype.ext ?_
    simp only [mul_apply_eq_comp, hA₁, hS]
    exact doubleCosetOperator_apply_map A (fun g _ ↦ LinearMap.congr_fun (hA g).eq) _

/-- **Traces on spherical vectors from traces at the stabiliser of a line.** Let `σ`, `σ'` be
unitary representations of `GL_ι(K)`, `n = |ι| ≥ 2`, over a discrete valuation ring `R` with finite
residue field, whose vectors fixed by the stabiliser `J` of the line `k eᵢ` modulo the maximal ideal
form finite-dimensional spaces, and let `A`, `A'` be operators commuting with `σ`, `σ'`. Let `T`,
`T'` be the double coset operators of `J diag(1, …, π, …, 1) J` on the `J`-fixed vectors, with `π`
the image of a uniformizer in position `i`. If for all `l, m ≥ 1` the operators `A ^ l * T ^ m` and
`A' ^ l * T' ^ m` have the same trace on the `J`-fixed vectors, then `A` and `A'` have the same
trace on the vectors fixed by `GL_ι(R)`. Here `A₁`, `A₀` are the restrictions of `A` to these two
spaces, and `A₁'`, `A₀'` those of `A'`. -/
theorem trace_integralGL_eq_of_trace_lineParahoric_eq [Finite (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hn : 2 ≤ Fintype.card ι)
    {σ : Representation ℂ (GL ι K) V} {σ' : Representation ℂ (GL ι K) V'}
    (hσ : ∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) (hσ' : ∀ g x y, ⟪σ' g x, σ' g y⟫_ℂ = ⟪x, y⟫_ℂ)
    [FiniteDimensional ℂ (invariants (σ.comp (lineParahoric R K i).subtype))]
    [FiniteDimensional ℂ (invariants (σ'.comp (lineParahoric R K i).subtype))]
    {T A₁ : Module.End ℂ (invariants (σ.comp (lineParahoric R K i).subtype))}
    {T' A₁' : Module.End ℂ (invariants (σ'.comp (lineParahoric R K i).subtype))}
    (hT : ∀ y, (T y : V) = σ.doubleCosetOperator (lineParahoric R K i)
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) y)
    (hT' : ∀ y, (T' y : V') = σ'.doubleCosetOperator (lineParahoric R K i)
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) y)
    {A : Module.End ℂ V} {A' : Module.End ℂ V'}
    (hA : ∀ g, Commute A (σ g)) (hA' : ∀ g, Commute A' (σ' g))
    (hA₁ : ∀ y, (A₁ y : V) = A y) (hA₁' : ∀ y, (A₁' y : V') = A' y)
    {A₀ : Module.End ℂ (invariants (σ.comp (integralGL R K ι).subtype))}
    {A₀' : Module.End ℂ (invariants (σ'.comp (integralGL R K ι).subtype))}
    (hA₀ : ∀ y, (A₀ y : V) = A y) (hA₀' : ∀ y, (A₀' y : V') = A' y)
    (htrace : ∀ l m : ℕ, 0 < l → 0 < m →
      LinearMap.trace ℂ _ (A₁ ^ l * T ^ m) = LinearMap.trace ℂ _ (A₁' ^ l * T' ^ m)) :
    LinearMap.trace ℂ _ A₀ = LinearMap.trace ℂ _ A₀' := by
  have := isFiniteRelIndex_lineParahoric R K i
  have := Fintype.ofFinite (integralGL R K ι ⧸ (lineParahoric R K i).subgroupOf (integralGL R K ι))
  obtain ⟨h_rel, h_comm, h_comm_adj⟩ := mul_adjoint_eq_and_commute hσ hϖ hπ hn hT hA hA₁
  obtain ⟨h_rel', h_comm', h_comm_adj'⟩ := mul_adjoint_eq_and_commute hσ' hϖ hπ hn hT' hA' hA₁'
  have hq : (1 : ℝ) < Nat.card (ResidueField R) := Nat.one_lt_cast.2 Finite.one_lt_card
  have hc : 0 < (Nat.card (ResidueField R) : ℝ) ^ Fintype.card ι - 1 :=
    sub_pos.2 (one_lt_pow₀ hq (by omega))
  rw [← trace_mul_lineMean (i := i) hA₁ hA₀, ← trace_mul_lineMean (i := i) hA₁' hA₀']
  refine trace_mul_eq_of_trace_pow_mul_pow_eq_of_mul_adjoint_eq ?_ ?_ (by positivity)
    (by linarith) hc.ne' h_rel h_rel' h_comm h_comm_adj h_comm' h_comm_adj' htrace
  all_goals rw [IsIdempotentElem, Module.End.mul_eq_comp, comp_assoc, ← comp_assoc (lineMean i _),
    lineMean_comp_lineInclusion, id_comp]

end Representation
