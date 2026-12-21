/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.Nash.Submanifold
public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.SharedRoots
import TauCeti.Geometry.RealAlgebraic.Stack.Analytic
import TauCeti.Geometry.RealAlgebraic.Stack.Root.Count

/-!
# Delineations with semialgebraic and Nash coefficients

Let `C ⊆ ℝⁿ` be semialgebraic and let `F` be a finite family of real polynomials parametrized by
`ℝⁿ`, of degrees bounded by `d` on `C`. If the coefficients of `F` are semialgebraic functions on
`C`, then every delineation of `F` over `C` is a semialgebraic stack: its sections and sectors are
semialgebraic subsets of `ℝⁿ⁺¹` (`TauCeti.Delineation.isSemialgebraicStack_of_isSemialgebraicOn`).
This holds in particular when the coefficients are Nash germs at every point of an open
semialgebraic neighbourhood of `C` (`TauCeti.Delineation.isSemialgebraicStack_of_isNashAt`), for
instance for Weierstrass polynomials of Nash germs and for the polynomial expressions in their
coefficients that make up a projection family. If moreover `C` is an analytic submanifold, the root
functions of the delineation are Nash maps on `C` (`TauCeti.Delineation.nashOnSubmanifold_root`):
they are analytic, and their graphs are the sections. Unlike
`TauCeti.Delineation.isSemialgebraicStack`, the coefficients need not be polynomial functions of
the base coordinates.

Each cell is cut out of the cylinder over `C` by the shared-root rank formulas
(`Finset.isSemialgebraic_setOf_mem_biUnion_roots_map_eval`) of a universal family, with one
variable for each coefficient and one for the height, pulled back along the map
`y ↦ (coefficients of F at Fin.tail y, y 0)`, which is semialgebraic on the cylinder over `C`.
Nullified members contribute no roots, and repeated or shared roots are counted once.

## References

* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Chapters 10 and 11 (uniform shared-root descriptions and semialgebraic stacks).
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 36, Springer, 1998, Section 8.1 (Nash functions).
-/

public section

open Set Polynomial

namespace TauCeti.Delineation

variable {n : ℕ} {ι : Type*} [Finite ι] {C : Set (Fin n → ℝ)} {F : ι → (Fin n → ℝ) → ℝ[X]}
  {d : ι → ℕ}

/-- A delineation over a semialgebraic base `C` of a finite polynomial family whose coefficients,
up to a degree bound `d` valid on `C`, form a map semialgebraic on `C`, is a semialgebraic stack.
The family need not have polynomial coefficients, constant degrees, or nonzero members. -/
theorem isSemialgebraicStack_of_isSemialgebraicOn (hC : IsSemialgebraic C)
    (hdeg : ∀ i, ∀ x ∈ C, (F i x).natDegree ≤ d i)
    (hF : IsSemialgebraicOn (fun x (p : Σ i, Fin (d i + 1)) ↦ (F p.1 x).coeff p.2) C)
    (D : Delineation fun i (x : C) ↦ F i x) : IsSemialgebraicStack C D.root := by
  classical
  cases nonempty_fintype ι
  -- A universal family with one variable per coefficient, and one variable for the height.
  let σ := Σ i, Fin (d i + 1)
  let P : ι → (MvPolynomial (σ ⊕ Unit) ℝ)[X] := fun i ↦
    ∑ j : Fin (d i + 1), monomial (j : ℕ) (MvPolynomial.X (Sum.inl ⟨i, j⟩))
  let G := Finset.univ.image P
  let T : MvPolynomial (σ ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
  let ψ : (Fin (n + 1) → ℝ) → σ ⊕ Unit → ℝ := fun y ↦
    Sum.elim (fun p ↦ (F p.1 (Fin.tail y)).coeff p.2) fun _ ↦ y 0
  have hψ : IsSemialgebraicOn ψ (Fin.tail ⁻¹' C) := by
    refine .sumElim (hF.comp ?_ fun y hy ↦ hy) <| by
      simpa using isSemialgebraicOn_eval (fun _ : Unit ↦ MvPolynomial.X 0) hC.preimage_tail
    exact (isSemialgebraicOn_eval (fun j : Fin n ↦ MvPolynomial.X j.succ) hC.preimage_tail).congr
      fun y _ ↦ by simp [Fin.tail_def]
  -- Over the cylinder on `C`, the universal family specializes to `F` and `T` to the height.
  have hroots (y : Fin (n + 1) → ℝ) (hy : Fin.tail y ∈ C) :
      G.biUnion (fun Q ↦ (Q.map (MvPolynomial.eval (ψ y))).roots.toFinset) =
        Finset.univ.biUnion fun i ↦ (F i (Fin.tail y)).roots.toFinset := by
    rw [Finset.image_biUnion]
    refine Finset.biUnion_congr rfl fun i _ ↦ ?_
    congr 2
    simp only [P, ψ, Polynomial.map_sum, Polynomial.map_monomial, MvPolynomial.eval_X,
      Sum.elim_inl]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ monomial j ((F i (Fin.tail y)).coeff j))]
    exact ((F i _).as_sum_range' (d i + 1) (Nat.lt_succ_of_le (hdeg i _ hy))).symm
  have hT (y : Fin (n + 1) → ℝ) : MvPolynomial.eval (ψ y) T = y 0 := by simp [T, ψ]
  -- Each cell is the cylinder over `C` cut out by a universal condition on `ψ`.
  have hpull {A : Set (σ ⊕ Unit → ℝ)} (hA : IsSemialgebraic A) {p : (Fin (n + 1) → ℝ) → Prop}
      (hp : ∀ y : Fin (n + 1) → ℝ, Fin.tail y ∈ C → (p y ↔ ψ y ∈ A)) :
      IsSemialgebraic ({y : Fin (n + 1) → ℝ | Fin.tail y ∈ C} ∩ {y | p y}) := by
    convert hψ.isSemialgebraic_inter_preimage hA using 1
    ext y
    exact and_congr_right (hp y)
  refine ⟨D.continuous_root, D.strictMono_root, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [image_cylinder_sectionSet_eq_setOf_mem_card_lt
      (fun x ↦ Finset.univ.biUnion fun k ↦ (F k x).roots.toFinset)
      D.biUnion_roots_toFinset_eq D.strictMono_root]
    refine hpull ((G.isSemialgebraic_setOf_mem_biUnion_roots_map_eval T).inter
      (G.isSemialgebraic_setOf_card_biUnion_roots_map_eval_lt T i)) fun y hy ↦ ?_
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, hroots y hy, hT]
  · rw [image_cylinder_sectorSet_eq_setOf_notMem_card_lt
      (fun x ↦ Finset.univ.biUnion fun k ↦ (F k x).roots.toFinset)
      D.biUnion_roots_toFinset_eq D.strictMono_root]
    refine hpull ((G.isSemialgebraic_setOf_mem_biUnion_roots_map_eval T).compl.inter
      (G.isSemialgebraic_setOf_card_biUnion_roots_map_eval_lt T j)) fun y hy ↦ ?_
    rw [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, hroots y hy, hT]

/-- A delineation over a semialgebraic base `C` of a finite polynomial family whose coefficients
are Nash germs at every point of an open semialgebraic set `U ⊇ C`, with degrees bounded on `C`,
is a semialgebraic stack. -/
theorem isSemialgebraicStack_of_isNashAt {U : Set (Fin n → ℝ)} (hC : IsSemialgebraic C)
    (hU : IsOpen U) (hU' : IsSemialgebraic U) (hCU : C ⊆ U)
    (hdeg : ∀ i, ∀ x ∈ C, (F i x).natDegree ≤ d i)
    (hF : ∀ x ∈ U, ∀ i j, IsNashAt (fun y ↦ (F i y).coeff j) x)
    (D : Delineation fun i (x : C) ↦ F i x) : IsSemialgebraicStack C D.root := by
  cases nonempty_fintype ι
  exact isSemialgebraicStack_of_isSemialgebraicOn hC hdeg
      (((hU.nashOnSubmanifold_iff (f := fun x (p : Σ i, Fin (d i + 1)) ↦ (F p.1 x).coeff p.2)).2
        ⟨hU', fun x hx p ↦ hF x hx p.1 p.2⟩).isSemialgebraicOn.mono hC hCU) D

/-- The root functions of a delineation over a semialgebraic `e`-dimensional analytic submanifold
`C`, of a finite family whose coefficients are Nash germs at every point of an open semialgebraic
set `U ⊇ C` and whose degrees are bounded on `C`, are Nash maps on `C`. Any ambient extension `r`
of a root function gives the same conclusion. -/
theorem nashOnSubmanifold_root {e : ℕ} {U : Set (Fin n → ℝ)} (hCe : IsAnalyticSubmanifold e C)
    (hC : IsSemialgebraic C) (hU : IsOpen U) (hU' : IsSemialgebraic U) (hCU : C ⊆ U)
    (hdeg : ∀ i, ∀ x ∈ C, (F i x).natDegree ≤ d i)
    (hF : ∀ x ∈ U, ∀ i j, IsNashAt (fun y ↦ (F i y).coeff j) x)
    (D : Delineation fun i (x : C) ↦ F i x) (k : Fin D.count) {r : (Fin n → ℝ) → ℝ}
    (hr : ∀ x : C, r x = D.root k x) : NashOnSubmanifold e (fun x (_ : Unit) ↦ r x) C := by
  have hra : AnalyticOnSubmanifold e r C :=
    D.analyticOnSubmanifold_root hCe (fun i j ↦ AnalyticOnNhd.analyticOnSubmanifold
      (fun x hx ↦ (hF x (hCU hx) i j).analyticAt) hCe) k hr
  refine ⟨((ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ).analyticOnNhd
    univ).comp_analyticOnSubmanifold hra (mapsTo_univ _ _), isSemialgebraicOn_def.2 ⟨hC, ?_⟩⟩
  -- The graph of `r` over `C` is the `k`-th section, with the height coordinate moved last.
  have hsec :=
    (isSemialgebraicStack_of_isNashAt hC hU hU' hCU hdeg hF D).isSemialgebraic_sectionSet k
  let v : Fin (n + 1) → MvPolynomial (Fin n ⊕ Unit) ℝ :=
    Fin.cons (MvPolynomial.X (Sum.inr ())) fun m ↦ MvPolynomial.X (Sum.inl m)
  have hv (q : Fin n ⊕ Unit → ℝ) :
      (fun m ↦ MvPolynomial.eval q (v m)) = Fin.cons (q (Sum.inr ())) (q ∘ Sum.inl) := by
    funext m
    induction m using Fin.cases <;> simp [v]
  have hgraph : Equiv.sumArrowEquivProdArrow (Fin n) Unit ℝ ⁻¹' C.graphOn (fun x _ ↦ r x) =
      (fun q m ↦ MvPolynomial.eval q (v m)) ⁻¹' (cylinder C '' sectionSet D.root k) := by
    ext q
    rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn, mem_preimage, hv, mem_image_cylinder]
    simp only [Fin.tail_cons, Fin.cons_zero, mem_sectionSet]
    exact ⟨fun ⟨hq, hrq⟩ ↦ ⟨hq, (hr ⟨_, hq⟩).symm.trans hrq⟩,
      fun ⟨hq, hrq⟩ ↦ ⟨hq, (hr ⟨_, hq⟩).trans hrq⟩⟩
  rw [hgraph]
  exact hsec.preimage_eval v

end TauCeti.Delineation
