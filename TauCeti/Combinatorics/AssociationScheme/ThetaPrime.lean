/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.ClassGraph
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Schrijver's semidefinite form of Delsarte's linear-programming bound

For a symmetric association scheme, a family of primitive idempotents and a set `R` of classes,
this file proves that Schrijver's variant `ϑ′` of the theta function of the class graph
`classGraph rel R` is the maximum of Delsarte's linear program and that both the semidefinite
program and the linear program attain their optima.

## Main definitions

* `TauCeti.thetaPrime`: Schrijver's variant `ϑ′`, the supremum of the entry sum of positive
  semidefinite matrices of trace one, vanishing on the edges, with nonnegative entries.
* `TauCeti.IsDelsarteFeasible`: feasibility for Delsarte's linear program in the scheme.

## Main results

* `TauCeti.thetaPrime_def`, `TauCeti.isDelsarteFeasible_iff`: the definitions unfolded.
* `TauCeti.isGreatest_thetaPrime_classGraph`: `ϑ′` of the class graph is the greatest value of
  Delsarte's linear program, and both programs attain it.

## References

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

/-- Schrijver's variant `ϑ′` of the theta function: the supremum of the sum of the entries of
entrywise nonnegative positive semidefinite real matrices `B` with trace `1` and `B i j = 0`
whenever `i` and `j` are adjacent. -/
def thetaPrime {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
    (∀ i j, G.Adj i j → B i j = 0) ∧ (∀ i j, 0 ≤ B i j) ∧ ∑ i, ∑ j, B i j = s}

/-- Unfolds `thetaPrime` to the supremum defining it. -/
theorem thetaPrime_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    thetaPrime G = sSup {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ (∀ i j, 0 ≤ B i j) ∧ ∑ i, ∑ j, B i j = s} :=
  (rfl)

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
private def delsarteMatrix (rel : X → X → Fin (d + 1)) (a : Fin (d + 1) → ℝ) :
    Matrix X X ℝ :=
  (Fintype.card X : ℝ)⁻¹ • ∑ i, (a i / valency rel i) • adjMat rel i

omit [DecidableEq X] in
/-- The entry of `delsarteMatrix rel a` at `(x, y)` is `|X|⁻¹ (a_i / v_i)`, where `i` is the class
of `(x, y)`. -/
private theorem delsarteMatrix_apply (rel : X → X → Fin (d + 1)) (a : Fin (d + 1) → ℝ)
    (x y : X) :
    delsarteMatrix rel a x y =
      (Fintype.card X : ℝ)⁻¹ * (a (rel x y) / valency rel (rel x y)) := by
  rw [delsarteMatrix, sum_smul_adjMat rel fun i => a i / valency rel i]
  simp

/-- Any Delsarte-feasible `a` yields a feasible point of the `thetaPrime` program with the same
objective value. It is positive semidefinite because it lies in the Bose–Mesner algebra and its
coefficient at `E j` is `(aQ)_j / (|X| m_j)`. -/
private theorem delsarteMatrix_feasible {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {R : Finset (Fin (d + 1))}
    {a : Fin (d + 1) → ℝ} (ha : IsDelsarteFeasible rel E R a) :
    (delsarteMatrix rel a).PosSemidef ∧ (delsarteMatrix rel a).trace = 1 ∧
      (∀ x y, (classGraph rel (R : Set (Fin (d + 1)))).Adj x y →
        delsarteMatrix rel a x y = 0) ∧
      (∀ x y, 0 ≤ delsarteMatrix rel a x y) ∧
      ∑ x, ∑ y, delsarteMatrix rel a x y = ∑ i, a i := by
  have hcard := h.natCast_card_ne_zero
  refine ⟨?_, ?_, fun x y hxy => ?_, fun x y => ?_, ?_⟩
  · have hmem : delsarteMatrix rel a ∈ bmAlgebra rel :=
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
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (ha.2.2.2 j)
  · simp [Matrix.trace, delsarteMatrix_apply, h.rel_self, h.valency_zero, ha.1, hcard]
  · obtain ⟨hne, hR⟩ := (h.classGraph_adj _ x y).1 hxy
    simp [delsarteMatrix_apply, ha.2.2.1 _ hR (mt (h.rel_eq_zero_iff x y).1 hne)]
  · rw [delsarteMatrix_apply, h.valency_eq_card _ x]
    have := ha.2.1 (rel x y)
    positivity
  · simp_rw [delsarteMatrix_apply, ← Finset.mul_sum]
    rw [sum_sum_comp_rel rel fun i => a i / valency rel i, inv_mul_cancel_left₀ hcard]
    exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (h.valency_ne_zero i)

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
  refine ⟨⟨?_, fun i => ?_, fun i hi hi0 => ?_, fun j => ?_⟩, ?_⟩
  · simp only [h.adjMat_zero, real_inner_comm B, Matrix.frobenius_real_inner_one_right, hBtr,
      RCLike.one_re]
  · simp only [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg ?_ (hBnonneg x y)
    rw [adjMat_apply]
    positivity
  · simp only [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    obtain rfl | hxy := eq_or_ne (rel x y) i
    · rw [hBedge x y ((h.classGraph_adj _ x y).2 ⟨mt (h.rel_eq_zero_iff x y).2 hi0, hi⟩),
        mul_zero]
    · rw [adjMat_apply, ite_eq_right hxy, zero_mul]
  · have hp : 0 ≤ ⟪E j, B⟫ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      exact (hE.posSemidef h j).sum_sum_mul_nonneg hBpsd
    rw [(adjMat_eq_sum_and_eq_sum_adjMat h hE j).2, real_inner_smul_left, sum_inner] at hp
    simp_rw [real_inner_smul_left, mul_comm (dualEigenmatrix rel E _ j)] at hp
    exact nonneg_of_mul_nonneg_right hp
      (inv_pos.2 ((Nat.cast_nonneg _).lt_of_ne' h.natCast_card_ne_zero))
  · rw [← sum_inner, sum_adjMat, Matrix.frobenius_real_inner_eq_sum_mul]
    simp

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
        (thetaPrime (classGraph rel (R : Set (Fin (d + 1))))) ∧
      IsGreatest {s : ℝ | ∃ a : Fin (d + 1) → ℝ,
          IsDelsarteFeasible rel E R a ∧ ∑ i, a i = s}
        (thetaPrime (classGraph rel (R : Set (Fin (d + 1))))) := by
  obtain ⟨_, hLP⟩ := exists_isGreatest_delsarteFeasible h hE R
  obtain ⟨a, ha, rfl⟩ := hLP.1
  have hSDP : IsGreatest {s : ℝ | ∃ B : Matrix X X ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ x y, (classGraph rel (R : Set (Fin (d + 1)))).Adj x y → B x y = 0) ∧
        (∀ x y, 0 ≤ B x y) ∧ ∑ x, ∑ y, B x y = s} (∑ i, a i) := by
    refine ⟨⟨_, delsarteMatrix_feasible h hE ha⟩, ?_⟩
    rintro _ ⟨B, hBpsd, hBtr, hBedge, hBnonneg, rfl⟩
    exact hLP.2 ⟨_, feasible_of_matrix h hE hBpsd hBtr hBedge hBnonneg⟩
  rw [thetaPrime_def, hSDP.csSup_eq]
  exact ⟨hSDP, hLP⟩

end TauCeti
