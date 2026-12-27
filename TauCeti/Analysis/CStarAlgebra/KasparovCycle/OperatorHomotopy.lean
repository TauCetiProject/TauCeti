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
perturbations and the replacement of `F` by `(F + F*) / 2`, give operator homotopic cycles.

If two cycles `(E, φ, F)` and `(E, φ, F')` have the same grading and representation, and `F` and
`F'` anticommute modulo module-compact operators on the range of `φ`, then the two cycles are
operator homotopic; the proof uses the rotation `cos (π t / 2) F + sin (π t / 2) F'`. For the
direct sum of a cycle and its opposite the exchange of the two copies of the module anticommutes
with the operator and gives a degenerate cycle: so the sum of `(E, φ, F)` and `(Eᵒᵖ, φ ∘ α, -F)` is
operator homotopic to a degenerate cycle.

## Main declarations

* `TauCeti.KasparovCycle.IsOperatorHomotopic`: operator homotopy, an equivalence relation, with
  its compatibility with `map`, `comap`, `opposite` and `prod`.
* `TauCeti.KasparovCycle.isOperatorHomotopic_perturb`,
  `TauCeti.KasparovCycle.isOperatorHomotopic_selfAdjointPart`: perturbations.
* `TauCeti.KasparovCycle.isOperatorHomotopic_of_anticommute`: the rotation homotopy.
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

/-- A cycle is operator homotopic to each of its perturbations. -/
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

variable {P} {Q : KasparovCycle α β E}

/-- The cycle with the operator `c F + s F'`, `c² + s² = 1`, for two cycles with the same grading
and representation whose operators `F` and `F'` anticommute modulo module-compact operators on the
range of the representation. -/
private noncomputable def rotate (hS : P.grading = Q.grading) (hφ : P.rep = Q.rep)
    (h : ∀ a, (P.op * Q.op + Q.op * P.op) * P.rep a ∈ compactOperator B E E)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : KasparovCycle α β E where
  grading := P.grading
  rep := P.rep
  op := (c : ℂ) • P.op + (s : ℂ) • Q.op
  isCountablyGenerated := P.isCountablyGenerated
  isGradedHom_rep := P.isGradedHom_rep
  op_mem_odd := add_mem (Submodule.smul_mem _ _ P.op_mem_odd)
    (Submodule.smul_mem _ _ (hS ▸ Q.op_mem_odd))
  op_mul_rep_sub_mem a := by
    convert add_mem (Submodule.smul_mem _ (c : ℂ) (P.op_mul_rep_sub_mem a))
      (Submodule.smul_mem _ (s : ℂ) (Q.op_mul_rep_sub_mem a)) using 1
    simp only [← hφ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  op_mul_self_sub_one_mul_rep_mem a := by
    have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    convert add_mem (add_mem
      (Submodule.smul_mem _ ((c : ℂ) ^ 2) (P.op_mul_self_sub_one_mul_rep_mem a))
      (Submodule.smul_mem _ ((s : ℂ) ^ 2) (Q.op_mul_self_sub_one_mul_rep_mem a)))
      (Submodule.smul_mem _ ((c : ℂ) * s) (h a)) using 1
    simp only [← hφ, add_mul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul]
    linear_combination (norm := module) hcs' • P.rep a
  op_sub_star_mul_rep_mem a := by
    convert add_mem (Submodule.smul_mem _ (c : ℂ) (P.op_sub_star_mul_rep_mem a))
      (Submodule.smul_mem _ (s : ℂ) (Q.op_sub_star_mul_rep_mem a)) using 1
    simp only [← hφ, star_add, star_smul, Complex.star_def, Complex.conj_ofReal, add_mul, sub_mul,
      smul_mul_assoc]
    module

/-- **The rotation homotopy.** Let `(E, φ, F)` and `(E, φ, F')` be cycles with the same grading and
representation such that `(F F' + F' F) φ(a)` is module-compact for all `a`. Then the two cycles
are operator homotopic. The proof uses the path `cos (π t / 2) F + sin (π t / 2) F'`. -/
theorem isOperatorHomotopic_of_anticommute (hS : P.grading = Q.grading) (hφ : P.rep = Q.rep)
    (h : ∀ a, (P.op * Q.op + Q.op * P.op) * P.rep a ∈ compactOperator B E E) :
    P.IsOperatorHomotopic Q := by
  refine ⟨fun t ↦ rotate hS hφ h (Real.cos (Real.pi / 2 * t)) (Real.sin (Real.pi / 2 * t))
    (Real.cos_sq_add_sin_sq _), ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · simp only [rotate]
    fun_prop
  · exact KasparovCycle.ext (by simp [rotate]) (by simp [rotate]) (by simp [rotate])
  · exact KasparovCycle.ext (by simp [rotate, hS]) (by simp [rotate, hφ]) (by simp [rotate])

end Rotation

/-- **The inverse of a cycle.** The direct sum of a cycle `(E, φ, F)` and its opposite
`(Eᵒᵖ, φ ∘ α, -F)` is operator homotopic to a degenerate cycle, whose operator is the exchange
`(x, y) ↦ (y, x)` of the two copies of `E`. -/
theorem exists_isOperatorHomotopic_prod_opposite :
    ∃ Q : KasparovCycle α β C⋆ᵐᵒᵈ(B, E × E), Q.IsDegenerate ∧
      Q.op = (CStarModuleUnitary.prodComm B E E).toAdjointableMap ∧
        (P.prod P.opposite).IsOperatorHomotopic Q := by
  set W := (CStarModuleUnitary.prodComm B E E).toAdjointableMap with hW
  have hsa : star W = W := by
    rw [hW, CStarModuleUnitary.star_toAdjointableMap, CStarModuleUnitary.symm_prodComm]
  have hsq : W * W = 1 := AdjointableMap.ext fun x ↦
    (WithCStarModule.equiv B (E × E)).injective <| Prod.ext (by simp [hW]) (by simp [hW])
  have hF : (P.prod P.opposite).op * W + W * (P.prod P.opposite).op = 0 :=
    AdjointableMap.ext fun x ↦
      (WithCStarModule.equiv B (E × E)).injective <| Prod.ext (by simp [hW]) (by simp [hW])
  refine ⟨ofDegenerate (P.prod P.opposite).grading (P.prod P.opposite).rep W
    (P.prod P.opposite).isCountablyGenerated (P.prod P.opposite).isGradedHom_rep
    (by simpa only [grading_prod, grading_opposite] using
      P.grading.toAdjointableMap_prodComm_mem_odd)
    (fun a ↦ AdjointableMap.ext fun x ↦ by simp [hW]) (fun a ↦ by rw [hsq, one_mul])
    (fun a ↦ by rw [hsa]), isDegenerate_ofDegenerate .., op_ofDegenerate ..,
    isOperatorHomotopic_of_anticommute (grading_ofDegenerate ..).symm (rep_ofDegenerate ..).symm
      fun a ↦ ?_⟩
  rw [op_ofDegenerate, hF, zero_mul]
  exact zero_mem _

end TauCeti.KasparovCycle
