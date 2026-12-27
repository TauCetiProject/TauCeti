/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Analysis.CStarAlgebra.KasparovCycle.DirectSum

/-!
# Operator homotopy of Kasparov cycles

Two Kasparov cycles on the same module with the same grading and the same representation are
*operator homotopic* when their operators are joined by a norm-continuous path of operators each
of which gives a cycle. Perturbations as in `TauCeti.KasparovCycle.perturb`, in particular compact
perturbations and the replacement of `F` by `(F + F*) / 2`, are operator homotopies.

If `W` is an odd self-adjoint unitary that commutes with the representation in the graded sense
and anticommutes with `F`, then `cos (π t / 2) F + sin (π t / 2) W` is an operator homotopy from
the given cycle to the degenerate cycle of `W`. For the direct sum of a cycle and its opposite the
exchange of the two copies of the module is such a `W`: so the sum of `(E, φ, F)` and
`(Eᵒᵖ, φ ∘ α, -F)` is operator homotopic to a degenerate cycle.

## Main declarations

* `TauCeti.KasparovCycle.IsOperatorHomotopic`: operator homotopy, an equivalence relation, with
  its compatibility with `map`, `comap`, `opposite` and `prod`.
* `TauCeti.KasparovCycle.isOperatorHomotopic_perturb`,
  `TauCeti.KasparovCycle.isOperatorHomotopic_selfAdjointPart`: perturbations.
* `TauCeti.KasparovCycle.isOperatorHomotopic_ofDegenerate_of_anticommute`: the rotation homotopy.
* `TauCeti.KasparovCycle.exists_isOperatorHomotopic_prod_opposite`: the sum of a cycle and its
  opposite is operator homotopic to a degenerate cycle.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Definition 17.1.1.
-/

public section

open CStarModule
open scoped unitInterval WithCStarModule

namespace TauCeti.KasparovCycle

open AdjointableMap

variable {A A' B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalRing A'] [StarRing A'] [Module ℂ A']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {α : StarGrading A} {α' : StarGrading A'} {β : StarGrading B} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B F] [CStarModule B F]

/-- Two cycles on the same module are operator homotopic when they have the same grading and the
same representation, and a norm-continuous family `t ↦ R t` of cycles with that grading and
representation joins them. -/
def IsOperatorHomotopic (P Q : KasparovCycle α β E) : Prop :=
  ∃ R : I → KasparovCycle α β E, Continuous (fun t ↦ (R t).op) ∧
    (∀ t, (R t).grading = P.grading) ∧ (∀ t, (R t).rep = P.rep) ∧ R 0 = P ∧ R 1 = Q

theorem isOperatorHomotopic_iff {P Q : KasparovCycle α β E} :
    P.IsOperatorHomotopic Q ↔ ∃ R : I → KasparovCycle α β E, Continuous (fun t ↦ (R t).op) ∧
      (∀ t, (R t).grading = P.grading) ∧ (∀ t, (R t).rep = P.rep) ∧ R 0 = P ∧ R 1 = Q :=
  Iff.rfl

namespace IsOperatorHomotopic

variable {P Q R : KasparovCycle α β E}

theorem grading_eq (h : P.IsOperatorHomotopic Q) : P.grading = Q.grading := by
  obtain ⟨R, -, hS, -, -, rfl⟩ := h
  exact (hS 1).symm

theorem rep_eq (h : P.IsOperatorHomotopic Q) : P.rep = Q.rep := by
  obtain ⟨R, -, -, hφ, -, rfl⟩ := h
  exact (hφ 1).symm

/-- Operator homotopy as a path in the set of operators that form a cycle with the given grading
and representation. -/
theorem _root_.TauCeti.KasparovCycle.isOperatorHomotopic_iff_joinedIn :
    P.IsOperatorHomotopic Q ↔ P.grading = Q.grading ∧ P.rep = Q.rep ∧
      JoinedIn {T | ∃ R : KasparovCycle α β E, R.grading = P.grading ∧ R.rep = P.rep ∧ R.op = T}
        P.op Q.op := by
  refine ⟨fun h ↦ ⟨h.grading_eq, h.rep_eq, ?_⟩, fun ⟨hS, hφ, γ, hγ⟩ ↦ ?_⟩
  · obtain ⟨R, hc, hS, hφ, rfl, rfl⟩ := h
    exact ⟨⟨⟨fun t ↦ (R t).op, hc⟩, rfl, rfl⟩, fun t ↦ ⟨R t, hS t, hφ t, rfl⟩⟩
  · choose R hRS hRφ hRT using hγ
    refine ⟨R, by simpa only [hRT] using γ.continuous, hRS, hRφ, ?_, ?_⟩
    · exact KasparovCycle.ext (hRS 0) (hRφ 0) ((hRT 0).trans γ.source)
    · exact KasparovCycle.ext ((hRS 1).trans hS) ((hRφ 1).trans hφ) ((hRT 1).trans γ.target)

@[refl]
theorem refl (P : KasparovCycle α β E) : P.IsOperatorHomotopic P :=
  ⟨fun _ ↦ P, continuous_const, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl⟩

@[symm]
theorem symm (h : P.IsOperatorHomotopic Q) : Q.IsOperatorHomotopic P := by
  obtain ⟨hS, hφ, hJ⟩ := isOperatorHomotopic_iff_joinedIn.1 h
  exact isOperatorHomotopic_iff_joinedIn.2 ⟨hS.symm, hφ.symm, by simpa only [hS, hφ] using hJ.symm⟩

@[trans]
theorem trans (h : P.IsOperatorHomotopic Q) (h' : Q.IsOperatorHomotopic R) :
    P.IsOperatorHomotopic R := by
  obtain ⟨hS, hφ, hJ⟩ := isOperatorHomotopic_iff_joinedIn.1 h
  obtain ⟨hS', hφ', hJ'⟩ := isOperatorHomotopic_iff_joinedIn.1 h'
  rw [← hS, ← hφ] at hJ'
  exact isOperatorHomotopic_iff_joinedIn.2 ⟨hS.trans hS', hφ.trans hφ', hJ.trans hJ'⟩

/-- Operator homotopy of cycles on a fixed module is an equivalence relation. -/
theorem _root_.TauCeti.KasparovCycle.isOperatorHomotopic_equivalence :
    Equivalence (IsOperatorHomotopic (α := α) (β := β) (E := E)) :=
  ⟨refl, symm, trans⟩

/-- Transport along a module unitary preserves operator homotopy. -/
theorem map (h : P.IsOperatorHomotopic Q)
    (U : CStarModuleUnitary B E F) : (P.map U).IsOperatorHomotopic (Q.map U) := by
  obtain ⟨R, hc, hS, hφ, rfl, rfl⟩ := h
  refine ⟨fun t ↦ (R t).map U, ?_, fun t ↦ by simp [hS t],
    fun t ↦ NonUnitalStarAlgHom.ext fun a ↦ by simp [hφ t], rfl, rfl⟩
  simp only [op_map, CStarModuleUnitary.conjStarAlgEquiv_apply]
  exact continuous_comp.comp
    ((continuous_comp.comp (continuous_const.prodMk hc)).prodMk continuous_const)

/-- Restriction along a graded homomorphism preserves operator homotopy. -/
theorem comap (h : P.IsOperatorHomotopic Q) (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) :
    (P.comap f hf).IsOperatorHomotopic (Q.comap f hf) := by
  obtain ⟨R, hc, hS, hφ, rfl, rfl⟩ := h
  exact ⟨fun t ↦ (R t).comap f hf, by simpa only [op_comap] using hc,
    fun t ↦ by simp [hS t], fun t ↦ by simp [hφ t], rfl, rfl⟩

/-- Opposites of operator homotopic cycles are operator homotopic. -/
theorem opposite (h : P.IsOperatorHomotopic Q) : P.opposite.IsOperatorHomotopic Q.opposite := by
  obtain ⟨R, hc, hS, hφ, rfl, rfl⟩ := h
  exact ⟨fun t ↦ (R t).opposite, by simp only [op_opposite]; exact hc.neg, fun t ↦ by simp [hS t],
    fun t ↦ NonUnitalStarAlgHom.ext fun a ↦ by simp [hφ t], rfl, rfl⟩

/-- Direct sums of operator homotopic cycles are operator homotopic. -/
theorem prod {P' Q' : KasparovCycle α β F} (h : P.IsOperatorHomotopic Q)
    (h' : P'.IsOperatorHomotopic Q') : (P.prod P').IsOperatorHomotopic (Q.prod Q') := by
  obtain ⟨R, hc, hS, hφ, rfl, rfl⟩ := h
  obtain ⟨R', hc', hS', hφ', rfl, rfl⟩ := h'
  exact ⟨fun t ↦ (R t).prod (R' t), by
      simp only [op_prod]; exact continuous_prodMap.comp (hc.prodMk hc'),
    fun t ↦ by simp [hS t, hS' t],
    fun t ↦ NonUnitalStarAlgHom.ext fun a ↦ by simp [hφ t, hφ' t], rfl, rfl⟩

end IsOperatorHomotopic

variable (P : KasparovCycle α β E)

/-- A cycle is operator homotopic to each of its perturbations, along the segment `F + t K`. -/
theorem isOperatorHomotopic_perturb (K : AdjointableMap B E E)
    (hK : K ∈ P.grading.operatorGrading.odd)
    (hKr : ∀ a, K * P.rep a ∈ compactOperator B E E)
    (hKl : ∀ a, P.rep a * K ∈ compactOperator B E E) :
    P.IsOperatorHomotopic (P.perturb K hK hKr hKl) := by
  refine ⟨fun t ↦ P.perturb (((t : ℝ) : ℂ) • K) (Submodule.smul_mem _ _ hK)
    (fun a ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (hKr a))
    (fun a ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ (hKl a)),
    ?_, fun _ ↦ by simp, fun _ ↦ by simp, ?_, ?_⟩
  · simp only [op_perturb]
    fun_prop
  · exact KasparovCycle.ext (by simp) (by simp) (by simp)
  · exact KasparovCycle.ext (by simp) (by simp) (by simp)

/-- A cycle is operator homotopic to the cycle with the self-adjoint operator `(F + F*) / 2`. -/
theorem isOperatorHomotopic_selfAdjointPart : P.IsOperatorHomotopic P.selfAdjointPart := by
  obtain ⟨K, hK, hKr, hKl, h⟩ := P.exists_selfAdjointPart_eq_perturb
  exact h ▸ P.isOperatorHomotopic_perturb K hK hKr hKl

/-! ### The rotation homotopy -/

section Rotation

variable {P} (W : AdjointableMap B E E)

/-- The cycle with the operator `c F + s W`, `c² + s² = 1`, for an odd self-adjoint unitary `W` that
commutes with the representation in the graded sense and anticommutes with `F`. -/
private noncomputable def rotate (hW : W ∈ P.grading.operatorGrading.odd)
    (hsa : IsSelfAdjoint W) (hsq : W * W = 1) (hc : ∀ a, W * P.rep a = P.rep (α a) * W)
    (hF : W * P.op = -(P.op * W)) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : KasparovCycle α β E where
  grading := P.grading
  rep := P.rep
  op := c • P.op + s • W
  isCountablyGenerated := P.isCountablyGenerated
  isGradedHom_rep := P.isGradedHom_rep
  op_mem_odd := by
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    exact add_mem (Submodule.smul_mem _ _ P.op_mem_odd) (Submodule.smul_mem _ _ hW)
  op_mul_rep_sub_mem a := by
    have h : (c • P.op + s • W) * P.rep a - P.rep (α a) * (c • P.op + s • W) =
        (c : ℂ) • (P.op * P.rep a - P.rep (α a) * P.op) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc, Complex.coe_smul]
      module
    rw [h]
    exact Submodule.smul_mem _ _ (P.op_mul_rep_sub_mem a)
  op_mul_self_sub_one_mul_rep_mem a := by
    have h : (c • P.op + s • W) * (c • P.op + s • W) - 1 =
        ((c ^ 2 : ℝ) : ℂ) • (P.op * P.op - 1) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hF, hsq, Complex.coe_smul]
      linear_combination (norm := module) hcs • (1 : AdjointableMap B E E)
    rw [h, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (P.op_mul_self_sub_one_mul_rep_mem a)
  op_sub_star_mul_rep_mem a := by
    have h : c • P.op + s • W - star (c • P.op + s • W) = (c : ℂ) • (P.op - star P.op) := by
      simp only [star_add, star_smul, hsa.star_eq, star_trivial, Complex.coe_smul]
      module
    rw [h, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (P.op_sub_star_mul_rep_mem a)

/-- **The rotation homotopy.** Let `W` be an odd self-adjoint unitary that commutes with the
representation of a cycle `(E, φ, F)` in the graded sense and anticommutes with `F`. Then
`cos (π t / 2) F + sin (π t / 2) W` is an operator homotopy from `(E, φ, F)` to the degenerate
cycle `(E, φ, W)`. -/
theorem isOperatorHomotopic_ofDegenerate_of_anticommute (hW : W ∈ P.grading.operatorGrading.odd)
    (hsa : IsSelfAdjoint W) (hsq : W * W = 1) (hc : ∀ a, W * P.rep a = P.rep (α a) * W)
    (hF : W * P.op = -(P.op * W)) :
    P.IsOperatorHomotopic (ofDegenerate P.grading P.rep W P.isCountablyGenerated
      P.isGradedHom_rep hW hc (fun a ↦ by rw [hsq, one_mul]) (fun a ↦ by rw [hsa.star_eq])) := by
  refine ⟨fun t ↦ rotate W hW hsa hsq hc hF (Real.cos (Real.pi / 2 * t))
    (Real.sin (Real.pi / 2 * t)) (Real.cos_sq_add_sin_sq _), ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · simp only [rotate]
    fun_prop
  · exact KasparovCycle.ext (by simp [rotate]) (by simp [rotate]) (by simp [rotate])
  · exact KasparovCycle.ext (by simp [rotate]) (by simp [rotate]) (by simp [rotate])

end Rotation

/-- **The inverse of a cycle.** The direct sum of a cycle `(E, φ, F)` and its opposite
`(Eᵒᵖ, φ ∘ α, -F)` is operator homotopic to a degenerate cycle, whose operator is the exchange
`(x, y) ↦ (y, x)` of the two copies of `E`. -/
theorem exists_isOperatorHomotopic_prod_opposite :
    ∃ Q : KasparovCycle α β C⋆ᵐᵒᵈ(B, E × E), Q.IsDegenerate ∧
      Q.op = (CStarModuleUnitary.prodComm B E E).toAdjointableMap ∧
        (P.prod P.opposite).IsOperatorHomotopic Q := by
  have hW : (CStarModuleUnitary.prodComm B E E).toAdjointableMap ∈
      (P.prod P.opposite).grading.operatorGrading.odd := by
    rw [CStarModuleGrading.mem_odd_operatorGrading_iff]
    exact fun x ↦ (WithCStarModule.equiv B (E × E)).injective <| Prod.ext (by simp) (by simp)
  have hsa : IsSelfAdjoint (CStarModuleUnitary.prodComm B E E).toAdjointableMap := by
    rw [IsSelfAdjoint, CStarModuleUnitary.star_toAdjointableMap, CStarModuleUnitary.symm_prodComm]
  exact ⟨_, isDegenerate_ofDegenerate _ _ _ _ _ _, op_ofDegenerate ..,
    isOperatorHomotopic_ofDegenerate_of_anticommute _ hW hsa
      (AdjointableMap.ext fun x ↦
        (WithCStarModule.equiv B (E × E)).injective <| Prod.ext (by simp) (by simp))
      (fun a ↦ AdjointableMap.ext fun x ↦ by simp)
      (AdjointableMap.ext fun x ↦
        (WithCStarModule.equiv B (E × E)).injective <| Prod.ext (by simp) (by simp))⟩

end TauCeti.KasparovCycle
