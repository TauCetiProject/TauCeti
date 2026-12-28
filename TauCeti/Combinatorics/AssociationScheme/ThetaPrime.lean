/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.ClassGraph
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThetaPrime
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Schrijver's semidefinite form of Delsarte's linear-programming bound

For a symmetric association scheme, a family of primitive idempotents and a set `R` of classes,
this file proves that Schrijver's variant `ϑ′` (`SimpleGraph.thetaPrime`) of the theta function of
the class graph `classGraph rel R` is the maximum of Delsarte's linear program and that both the
semidefinite program and the linear program attain their optima. The identification of `ϑ′` with
Delsarte's bound is due to Schrijver and to McEliece, Rodemich and Rumsey.

## Main definitions

* `TauCeti.delsarteMatrix` sends a real vector to a weighted sum of the adjacency matrices.
* `TauCeti.IsDelsarteFeasible`: feasibility for Delsarte's linear program in the scheme.

## Main results

* `TauCeti.posSemidef_delsarteMatrix` and `TauCeti.sum_inner_adjMat_mul_dualEigenmatrix_nonneg`
  relate the spectral inequalities to positive semidefiniteness without sign constraints on
  the entries. Both maps exchange the zeroth coordinate with trace. The objective is preserved
  by `TauCeti.sum_sum_delsarteMatrix` and `TauCeti.sum_inner_adjMat`.
* `TauCeti.isDelsarteFeasible_iff`: the definition unfolded.
* `TauCeti.isGreatest_thetaPrime_classGraph`: `ϑ′` of the class graph is the greatest value of
  Delsarte's linear program, and both programs attain it.

## References

* A. Schrijver, *A comparison of the Delsarte and Lovász bounds*, IEEE Trans. Inform. Theory 25
  (1979), 425–429.
* R. J. McEliece, E. R. Rodemich and H. C. Rumsey, *The Lovász bound and some generalizations*,
  J. Combin. Inform. System Sci. 3 (1978), 134–152.
* C. Bachoc, D. C. Gijswijt, A. Schrijver and F. Vallentin, *Invariant semidefinite programs*,
  arXiv:1007.2905, §4.1.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, Theorem 3.2.1.
* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  Theorem 7.1.
-/

public section

noncomputable section

open Finset Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- The feasible points of Delsarte's linear program for a set `R` of classes: `a 0 = 1`, all
entries `a i ≥ 0`, `a i = 0` for the nonzero classes of `R`, and `(aQ)_j ≥ 0` for every `j`, where
`Q` is the second eigenmatrix. -/
def IsDelsarteFeasible (rel : X → X → Fin (d + 1))
    (E : Fin (d + 1) → Matrix X X ℝ) (R : Finset (Fin (d + 1)))
    (a : Fin (d + 1) → ℝ) : Prop :=
  a 0 = 1 ∧ (∀ i, 0 ≤ a i) ∧ (∀ i ∈ R, i ≠ 0 → a i = 0) ∧
    ∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j

omit [DecidableEq X] in
/-- Unfolds `IsDelsarteFeasible` to the constraints of Delsarte's linear program. -/
theorem isDelsarteFeasible_iff {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    {R : Finset (Fin (d + 1))} {a : Fin (d + 1) → ℝ} :
    IsDelsarteFeasible rel E R a ↔ a 0 = 1 ∧ (∀ i, 0 ≤ a i) ∧ (∀ i ∈ R, i ≠ 0 → a i = 0) ∧
      ∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j :=
  Iff.rfl

/-- The matrix attached to a vector `a` in the proof of Schrijver's theorem:
`B = |X|⁻¹ ∑_i (a_i / v_i) A_i`. -/
def delsarteMatrix (rel : X → X → Fin (d + 1)) (a : Fin (d + 1) → ℝ) :
    Matrix X X ℝ :=
  (Fintype.card X : ℝ)⁻¹ • ∑ i, (a i / valency rel i) • adjMat rel i

omit [DecidableEq X] in
/-- The entry of `delsarteMatrix rel a` at `(x, y)` is `|X|⁻¹ (a_i / v_i)`, where `i` is the class
of `(x, y)`. -/
theorem delsarteMatrix_apply (rel : X → X → Fin (d + 1)) (a : Fin (d + 1) → ℝ)
    (x y : X) :
    delsarteMatrix rel a x y =
      (Fintype.card X : ℝ)⁻¹ * (a (rel x y) / valency rel (rel x y)) := by
  rw [delsarteMatrix, sum_smul_adjMat rel fun i => a i / valency rel i]
  simp

section Correspondence

variable {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
  {a : Fin (d + 1) → ℝ} {B : Matrix X X ℝ} {R : Set (Fin (d + 1))}

/-- Nonnegativity of the dual transform suffices for positive semidefiniteness.
The coefficient of `E j` in the Bose–Mesner algebra is `(aQ)_j / (|X| m_j)`. -/
theorem posSemidef_delsarteMatrix (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E)
    (ha : ∀ j, 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j) :
    (delsarteMatrix rel a).PosSemidef := by
  have hmem : delsarteMatrix rel a ∈ bmAlgebra rel :=
    Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (adjMat_mem_bmAlgebra rel i)
  have htrace (j : Fin (d + 1)) : (E j * delsarteMatrix rel a).trace =
      (Fintype.card X : ℝ)⁻¹ * ∑ i, a i * dualEigenmatrix rel E i j := by
    simp only [Matrix.trace_mul_comm (E j), delsarteMatrix, Matrix.smul_mul, Finset.sum_mul,
      Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      trace_adjMat_mul_eq_valency_mul_dualEigenmatrix h, ← mul_assoc,
      div_mul_cancel₀ _ (h.valency_ne_zero _)]
  rw [← Submodule.starProjection_eq_self_iff.2 hmem,
    starProjection_bmAlgebra_eq_sum_idempotents h hE]
  refine posSemidef_sum _ fun j _ =>
    (hE.posSemidef h j).smul (div_nonneg ?_ (hE.posSemidef h j).trace_nonneg)
  rw [htrace]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (ha j)

omit [DecidableEq X] in
/-- The zeroth coordinate gives the trace, with no normalization assumption. -/
theorem trace_delsarteMatrix (h : IsAssocScheme rel) (a : Fin (d + 1) → ℝ) :
    (delsarteMatrix rel a).trace = a 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, delsarteMatrix_apply, h.rel_self, h.valency_zero,
    div_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel_left₀ h.natCast_card_ne_zero _

omit [DecidableEq X] in
/-- Vanishing on the nonzero classes in `R` gives zero entries along the edges. -/
theorem delsarteMatrix_eq_zero_of_adj (h : IsAssocScheme rel)
    (ha : ∀ i ∈ R, i ≠ 0 → a i = 0) {x y : X} (hxy : (classGraph rel R).Adj x y) :
    delsarteMatrix rel a x y = 0 := by
  obtain ⟨hne, hR⟩ := (h.classGraph_adj _ x y).1 hxy
  simp [delsarteMatrix_apply, ha _ hR (mt (h.rel_eq_zero_iff x y).1 hne)]

omit [DecidableEq X] in
/-- Summing the entries of the matrix recovers the sum of the coordinates. -/
theorem sum_sum_delsarteMatrix (h : IsAssocScheme rel) (a : Fin (d + 1) → ℝ) :
    ∑ x, ∑ y, delsarteMatrix rel a x y = ∑ i, a i := by
  simp_rw [delsarteMatrix_apply, ← Finset.mul_sum]
  rw [sum_sum_comp_rel rel fun i => a i / valency rel i,
    inv_mul_cancel_left₀ h.natCast_card_ne_zero]
  exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (h.valency_ne_zero i)

omit [DecidableEq X] in
/-- The coordinate of a matrix at the identity relation is its trace. -/
theorem inner_adjMat_zero (h : IsAssocScheme rel) (B : Matrix X X ℝ) :
    ⟪adjMat rel 0, B⟫ = B.trace := by
  classical
  rw [h.adjMat_zero, frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, one_mul]

omit [DecidableEq X] in
/-- A matrix supported off the edges has zero mass on each nonzero class in `R`. -/
theorem inner_adjMat_eq_zero_of_forall_adj (h : IsAssocScheme rel)
    (hBedge : ∀ x y, (classGraph rel R).Adj x y → B x y = 0)
    {i : Fin (d + 1)} (hi : i ∈ R) (hi0 : i ≠ 0) :
    ⟪adjMat rel i, B⟫ = 0 := by
  refine inner_adjMat_eq_zero_of_forall rel B i fun x y hxy ↦ hBedge x y ?_
  exact (h.classGraph_adj R x y).2
    ⟨fun he ↦ hi0 (hxy.symm.trans ((h.rel_eq_zero_iff x y).2 he)), hxy.symm ▸ hi⟩

/-- A positive semidefinite matrix has nonnegative dual transform of its class sums. -/
theorem sum_inner_adjMat_mul_dualEigenmatrix_nonneg (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (hBpsd : B.PosSemidef) (j : Fin (d + 1)) :
    0 ≤ ∑ i, ⟪adjMat rel i, B⟫ * dualEigenmatrix rel E i j := by
  have hp : 0 ≤ ⟪E j, B⟫ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact (hE.posSemidef h j).sum_sum_mul_nonneg hBpsd
  rw [(adjMat_eq_sum_and_eq_sum_adjMat h hE j).2, real_inner_smul_left, sum_inner] at hp
  simp_rw [real_inner_smul_left, mul_comm (dualEigenmatrix rel E _ j)] at hp
  exact nonneg_of_mul_nonneg_right hp
    (inv_pos.2 ((Nat.cast_nonneg _).lt_of_ne' h.natCast_card_ne_zero))

end Correspondence

/-- Any Delsarte-feasible `a` yields a feasible point of the `thetaPrime` program with the same
objective value. -/
private theorem delsarteMatrix_feasible {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {R : Finset (Fin (d + 1))}
    {a : Fin (d + 1) → ℝ} (ha : IsDelsarteFeasible rel E R a) :
    (delsarteMatrix rel a).PosSemidef ∧ (delsarteMatrix rel a).trace = 1 ∧
      (∀ x y, (classGraph rel (R : Set (Fin (d + 1)))).Adj x y →
        delsarteMatrix rel a x y = 0) ∧
      (∀ x y, 0 ≤ delsarteMatrix rel a x y) ∧
      ∑ x, ∑ y, delsarteMatrix rel a x y = ∑ i, a i := by
  refine ⟨posSemidef_delsarteMatrix h hE ha.2.2.2, (trace_delsarteMatrix h a).trans ha.1,
    fun _ _ hxy => delsarteMatrix_eq_zero_of_adj h (R := ↑R) ha.2.2.1 hxy,
    fun x y => ?_, sum_sum_delsarteMatrix h a⟩
  rw [delsarteMatrix_apply, h.valency_eq_card _ x]
  have := ha.2.1 (rel x y)
  positivity

/-- For a matrix `B` that is positive semidefinite, has trace one, vanishes on the edges of the
class graph and has nonnegative entries, the vector of Frobenius inner products
`a i = ⟪A_i, B⟫` is Delsarte-feasible and has the same objective value as `B`. -/
private theorem feasible_of_matrix {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {R : Finset (Fin (d + 1))}
    {B : Matrix X X ℝ} (hBpsd : B.PosSemidef) (hBtr : B.trace = 1)
    (hBedge : ∀ x y, (classGraph rel (R : Set (Fin (d + 1)))).Adj x y → B x y = 0)
    (hBnonneg : ∀ x y, 0 ≤ B x y) :
    IsDelsarteFeasible rel E R (fun i => ⟪adjMat rel i, B⟫) ∧
      ∑ i, ⟪adjMat rel i, B⟫ = ∑ x, ∑ y, B x y := by
  refine ⟨⟨(inner_adjMat_zero h B).trans hBtr, fun i => ?_,
    fun _ hi hi0 => inner_adjMat_eq_zero_of_forall_adj h hBedge hi hi0,
    sum_inner_adjMat_mul_dualEigenmatrix_nonneg h hE hBpsd⟩, sum_inner_adjMat rel B⟩
  simp only [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg ?_ (hBnonneg x y)
  rw [adjMat_apply]
  positivity

/-- The total mass of a Delsarte-feasible vector is at most `|X|`. -/
private theorem sum_le_card_of_isDelsarteFeasible {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {R : Finset (Fin (d + 1))}
    {a : Fin (d + 1) → ℝ} (ha : IsDelsarteFeasible rel E R a) :
    ∑ i, a i ≤ (Fintype.card X : ℝ) := by
  obtain ⟨hpsd, htr, -, -, hsum⟩ := delsarteMatrix_feasible h hE ha
  simpa [htr, hsum] using hpsd.sum_sum_le_card_mul_trace

omit [DecidableEq X] in
/-- The Delsarte feasible set is closed. -/
private theorem isClosed_delsarteFeasible {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (R : Finset (Fin (d + 1))) :
    IsClosed {a : Fin (d + 1) → ℝ | IsDelsarteFeasible rel E R a} := by
  simp only [IsDelsarteFeasible, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter <|
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const).inter <|
    isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)

/-- The Delsarte feasible set is compact. -/
private theorem isCompact_delsarteFeasible {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (R : Finset (Fin (d + 1))) :
    IsCompact {a : Fin (d + 1) → ℝ | IsDelsarteFeasible rel E R a} :=
  (isCompact_Icc (a := 0) (b := fun _ => (Fintype.card X : ℝ))).of_isClosed_subset
    (isClosed_delsarteFeasible R) fun _ ha => ⟨ha.2.1, fun i =>
      (Finset.single_le_sum (fun k _ => ha.2.1 k) (Finset.mem_univ i)).trans
        (sum_le_card_of_isDelsarteFeasible h hE ha)⟩

/-- The Delsarte linear program attains its maximum. -/
private theorem exists_isGreatest_delsarteFeasible {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (R : Finset (Fin (d + 1))) :
    ∃ v : ℝ, IsGreatest {s : ℝ | ∃ a : Fin (d + 1) → ℝ,
      IsDelsarteFeasible rel E R a ∧ ∑ i, a i = s} v := by
  have hfeasible : IsDelsarteFeasible rel E R (Pi.single 0 1) := by
    refine ⟨by simp, Pi.single_nonneg.2 zero_le_one, fun i _ hi0 => by simp [hi0], fun j => ?_⟩
    simpa [Pi.single_apply, dualEigenmatrix_apply_zero_left h] using
      (hE.posSemidef h j).trace_nonneg
  have hobj : Continuous fun a : Fin (d + 1) → ℝ => ∑ i, a i := by fun_prop
  exact ((isCompact_delsarteFeasible h hE R).image hobj).exists_isGreatest
    (Set.Nonempty.image _ ⟨_, hfeasible⟩)

/-- **Schrijver's theorem.** For a symmetric association scheme, a family of primitive
idempotents and any set `R` of classes, the semidefinite program defining `ϑ′` of the graph of
`R` attains its supremum, and `ϑ′` is the maximum of Delsarte's linear program for `R`, which is
attained as well. -/
theorem isGreatest_thetaPrime_classGraph {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (R : Finset (Fin (d + 1))) :
    IsGreatest {s : ℝ | ∃ B : Matrix X X ℝ, B.PosSemidef ∧ B.trace = 1 ∧
        (∀ x y, (classGraph rel (R : Set (Fin (d + 1)))).Adj x y → B x y = 0) ∧
          (∀ x y, 0 ≤ B x y) ∧ ∑ x, ∑ y, B x y = s}
        (classGraph rel (R : Set (Fin (d + 1)))).thetaPrime ∧
      IsGreatest {s : ℝ | ∃ a : Fin (d + 1) → ℝ,
          IsDelsarteFeasible rel E R a ∧ ∑ i, a i = s}
        (classGraph rel (R : Set (Fin (d + 1)))).thetaPrime := by
  obtain ⟨_, hLP⟩ := exists_isGreatest_delsarteFeasible h hE R
  obtain ⟨a, ha, rfl⟩ := hLP.1
  have hSDP : IsGreatest {s : ℝ | ∃ B : Matrix X X ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ x y, (classGraph rel (R : Set (Fin (d + 1)))).Adj x y → B x y = 0) ∧
        (∀ x y, 0 ≤ B x y) ∧ ∑ x, ∑ y, B x y = s} (∑ i, a i) := by
    refine ⟨⟨_, delsarteMatrix_feasible h hE ha⟩, ?_⟩
    rintro _ ⟨B, hBpsd, hBtr, hBedge, hBnonneg, rfl⟩
    exact hLP.2 ⟨_, feasible_of_matrix h hE hBpsd hBtr hBedge hBnonneg⟩
  rw [SimpleGraph.thetaPrime_def, hSDP.csSup_eq]
  exact ⟨hSDP, hLP⟩

end TauCeti
