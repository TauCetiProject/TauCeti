/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Dioph
public import TauCeti.NumberTheory.Dioph.Coding
import Mathlib.Computability.Halting
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.RE
import TauCeti.NumberTheory.Dioph.NormalForm
import TauCeti.NumberTheory.Dioph.Partrec

/-!
# The MRDP theorem and undecidability of Hilbert's tenth problem over `ℤ`

Combining `Dioph.rePred` (every Diophantine set is recursively enumerable, via effective syntax
coding and witness search) with `REPred.dioph` (every recursively enumerable set is Diophantine,
via Diophantine computation graphs) yields the theorem of Matiyasevich, Robinson, Davis, and
Putnam (`TauCeti.rePred_iff_dioph`): a subset `S ⊆ (Fin n → ℕ)` is recursively enumerable if and
only if it is Diophantine. The same equivalence holds for partial functions
(`TauCeti.partrec_iff_diophPFun`).

Replacing each natural witness variable by a sum of four integer squares
(`MvPolynomial.fourSquaresSubst`, using Lagrange's four-squares theorem `Nat.sum_four_squares`)
transfers existential solvability from `ℕ` to `ℤ` without changing the free parameters. Applied
to a Diophantine representation of the halting problem, this produces an explicit fixed integer
polynomial family `p(a, x₁, …, xₙ)` whose solvability in `ℤⁿ` is noncomputable as a predicate of
`a ∈ ℤ` (`TauCeti.hilbert_tenth_integers`) and already noncomputable when `a` is restricted to `ℕ`
(`TauCeti.exists_mvPolynomial_not_computablePred_nat_int`). Consequently, integer solvability is
not computable as a predicate on polynomial codes
(`TauCeti.not_computablePred_intPolyCode_solvable`).

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8,
  Theorems 7.2–7.4 and 8.1.
* B. Poonen, *Undecidability in number theory*, Notices Amer. Math. Soc. 55 (2008), author-copy
  p. 3.
-/

public section

namespace MvPolynomial

/-- Replaces each witness variable `inr j` of an integer polynomial `p` on `α ⊕ Fin m` by a sum
of four squared integer variables indexed by `Fin 4 × Fin m ≃ Fin (4 * m)`, leaving all free
variables `inl a` unchanged. -/
noncomputable def fourSquaresSubst {α : Type*} {m : ℕ}
    (p : MvPolynomial (α ⊕ Fin m) ℤ) : MvPolynomial (α ⊕ Fin (4 * m)) ℤ :=
  eval₂Hom C (Sum.elim (fun a => X (.inl a))
    (fun j => ∑ k : Fin 4, X (.inr (finProdFinEquiv (k, j))) ^ 2)) p

/-- Evaluating `fourSquaresSubst p` at `(x, z)` evaluates `p` at `x` and the sums of four
squares of `z`. -/
@[simp]
theorem eval_fourSquaresSubst {α : Type*} {m : ℕ}
    (p : MvPolynomial (α ⊕ Fin m) ℤ) (x : α → ℤ) (z : Fin (4 * m) → ℤ) :
    eval (Sum.elim x z) (fourSquaresSubst p) =
      eval (Sum.elim x fun j => ∑ k : Fin 4, z (finProdFinEquiv (k, j)) ^ 2) p := by
  unfold fourSquaresSubst
  have : (eval (Sum.elim x z)).comp (eval₂Hom C (Sum.elim (fun a => X (.inl a))
      (fun j => ∑ k : Fin 4, X (.inr (finProdFinEquiv (k, j))) ^ 2))) =
    eval (Sum.elim x fun j => ∑ k : Fin 4, z (finProdFinEquiv (k, j)) ^ 2) := by
    ext (a | j) <;> simp
  exact RingHom.congr_fun this p

/-- An integer polynomial after `fourSquaresSubst` has an integer witness tuple `z` if and only if
the original polynomial has a natural-number witness tuple `y`. -/
theorem exists_eval_fourSquaresSubst_eq_zero_iff {α : Type*} {m : ℕ}
    (p : MvPolynomial (α ⊕ Fin m) ℤ) (x : α → ℤ) :
    (∃ z : Fin (4 * m) → ℤ, eval (Sum.elim x z) (fourSquaresSubst p) = 0) ↔
      ∃ y : Fin m → ℕ, eval (Sum.elim x (Nat.cast ∘ y)) p = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    let y : Fin m → ℕ := fun j => (∑ k : Fin 4, z (finProdFinEquiv (k, j)) ^ 2).toNat
    refine ⟨y, ?_⟩
    rw [eval_fourSquaresSubst] at hz
    rw [← hz]
    exact congrArg (fun f => eval f p) (by
      ext (a | j)
      · rfl
      · simp only [Sum.elim_inr, Function.comp_apply, y]
        exact Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · rintro ⟨y, hy⟩
    choose a b c d habcd using fun j : Fin m => Nat.sum_four_squares (y j)
    let f : Fin m → Fin 4 → ℤ := fun j => ![a j, b j, c j, d j]
    let z : Fin (4 * m) → ℤ := fun idx =>
      f (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1
    refine ⟨z, ?_⟩
    rw [eval_fourSquaresSubst, ← hy]
    exact congrArg (fun g => eval g p) (by
      ext (u | j)
      · rfl
      · simp only [Sum.elim_inr, Function.comp_apply, z, Equiv.symm_apply_apply,
          Fin.sum_univ_four, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact_mod_cast habcd j)

end MvPolynomial

namespace TauCeti

/-- **Matiyasevich–Robinson–Davis–Putnam (MRDP) theorem.** A subset of `Fin n → ℕ` is recursively
enumerable if and only if it is Diophantine. -/
theorem rePred_iff_dioph {n : ℕ} (S : Set (Fin n → ℕ)) :
    REPred (fun x => x ∈ S) ↔ Dioph S :=
  ⟨REPred.dioph, Dioph.rePred⟩

/-- A partial function `(Fin n → ℕ) →. ℕ` is partial recursive if and only if its graph is
Diophantine. -/
theorem partrec_iff_diophPFun {n : ℕ} (f : (Fin n → ℕ) →. ℕ) :
    Partrec f ↔ Dioph.DiophPFun f := by
  refine ⟨Partrec.diophPFun, fun hf => ?_⟩
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv n
  have hS : Dioph {w : Fin (n + 1) → ℕ | (w ∘ e.symm) ∈ {v : Option (Fin n) → ℕ |
      (v ∘ some, v none) ∈ f.graph}} :=
    Dioph.reindex_dioph (Fin (n + 1)) e.symm hf
  have hcons : Computable fun p : (Fin n → ℕ) × ℕ => (Fin.cons p.2 p.1 : Fin (n + 1) → ℕ) :=
    ((Primrec.vector_get'.comp (Primrec.vector_cons.comp Primrec.snd
      (Primrec.vector_ofFn'.comp Primrec.fst))).of_eq fun ⟨x, y⟩ => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp).to_comp
  have hgr : REPred fun p : (Fin n → ℕ) × ℕ => (p.1, p.2) ∈ f.graph := by
    have hre : REPred fun p : (Fin n → ℕ) × ℕ =>
        Fin.cons p.2 p.1 ∈ {w : Fin (n + 1) → ℕ | (w ∘ e.symm) ∈ {v : Option (Fin n) → ℕ |
          (v ∘ some, v none) ∈ f.graph}} :=
      hS.rePred.comp hcons
    refine hre.of_eq fun ⟨x, y⟩ => ?_
    simp only [Set.mem_ofPred_eq]
    have hcomp : Fin.cons y x ∘ e.symm = Option.elim' y x := by
      ext o
      cases o with
      | none => simp [e]
      | some j => simp [e]
    rw [hcomp]
    rfl
  obtain ⟨g, hg, hdom, hspec⟩ := hgr.exists_partrec_choice
  refine hg.of_eq fun x => Part.ext fun y => ?_
  constructor
  · intro hy
    exact hspec x y hy
  · intro hy
    have hd : (g x).Dom := (hdom x).2 ⟨y, hy⟩
    have hmem : (g x).get hd ∈ f x := hspec x _ (Part.get_mem hd)
    exact Part.mem_unique hmem hy ▸ Part.get_mem hd

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | j
    · fin_cases i; simp
    · simp
  right_inv k := by
    refine Fin.cases ?_ ?_ k <;> simp

private theorem eval_rename_finOneSumEquiv {n : ℕ} (a : ℤ) (x : Fin n → ℤ)
    (r : MvPolynomial (Fin 1 ⊕ Fin n) ℤ) :
    MvPolynomial.eval (Fin.cons a x) (MvPolynomial.rename (finOneSumEquiv n) r) =
      MvPolynomial.eval (Sum.elim (fun _ => a) x) r := by
  rw [MvPolynomial.eval_rename]
  exact congrArg (fun f => MvPolynomial.eval f r) (by ext (i | j) <;> simp [finOneSumEquiv])

/-- **Undecidability of Hilbert's tenth problem over `ℤ`, with natural parameter.** There is a
fixed integer polynomial `p(a, x₁, …, xₙ)` such that the predicate on `a : ℕ` asserting that
`p(a, x) = 0` has an integer solution `x : Fin n → ℤ` is not computable. -/
theorem exists_mvPolynomial_not_computablePred_nat_int :
    ∃ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ),
      ¬ ComputablePred (fun a : ℕ =>
        ∃ x : Fin n → ℤ, MvPolynomial.eval (Fin.cons (a : ℤ) x) p = 0) := by
  let K : Set (Fin 1 → ℕ) :=
    {x | (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (x 0)) 0).Dom}
  have hK : REPred fun x => x ∈ K :=
    (ComputablePred.halting_problem_re 0).comp
      ((Primrec.ofNat Nat.Partrec.Code).to_comp.comp
        (Primrec.fin_app.comp .id (Primrec.const 0)).to_comp)
  obtain ⟨m, q, hq⟩ := ((rePred_iff_dioph K).1 hK).exists_fin_mvPolynomial
  let p : MvPolynomial (Fin (4 * m + 1)) ℤ :=
    MvPolynomial.rename (finOneSumEquiv (4 * m)) (MvPolynomial.fourSquaresSubst q)
  refine ⟨4 * m, p, fun hcomp => ComputablePred.halting_problem 0 ?_⟩
  classical
  have hdec : ComputablePred fun c : Nat.Partrec.Code =>
      ∃ x : Fin (4 * m) → ℤ, MvPolynomial.eval (Fin.cons (Encodable.encode c : ℤ) x) p = 0 :=
    Computable.computablePred (hcomp.decide.comp Primrec.encode.to_comp)
  refine hdec.of_eq fun c => ?_
  simp only [p, eval_rename_finOneSumEquiv, MvPolynomial.exists_eval_fourSquaresSubst_eq_zero_iff]
  have hcast : ∀ y : Fin m → ℕ,
      (Sum.elim (fun _ : Fin 1 => ((Encodable.encode c : ℕ) : ℤ)) (Nat.cast ∘ y)) =
        (Nat.cast ∘ Sum.elim (fun _ : Fin 1 => Encodable.encode c) y) := fun y => by
    ext (i | j) <;> rfl
  simp only [hcast, ← hq (fun _ => Encodable.encode c)]
  simp [K, Denumerable.ofNat_encode]

/-- **Undecidability of Hilbert's tenth problem over `ℤ`.** There is a fixed integer polynomial
`p(a, x₁, …, xₙ)` such that the predicate on `a : ℤ` asserting that `p(a, x) = 0` has an integer
solution `x : Fin n → ℤ` is not computable. -/
theorem hilbert_tenth_integers :
    ∃ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ),
      ¬ ComputablePred (fun a : ℤ =>
        ∃ x : Fin n → ℤ, MvPolynomial.eval (Fin.cons a x) p = 0) := by
  obtain ⟨n, p, hp⟩ := exists_mvPolynomial_not_computablePred_nat_int
  refine ⟨n, p, fun h => hp ?_⟩
  classical
  exact Computable.computablePred (h.decide.comp Primrec.int_natCast.to_comp)

/-- No computable predicate on `IntPolyCode` decides whether a coded integer polynomial equation
has an integer solution. -/
theorem not_computablePred_intPolyCode_solvable :
    ¬ ComputablePred (fun c : IntPolyCode => ∃ y : List ℤ, c.eval [] y = 0) := by
  intro hcomp
  obtain ⟨n, p, hp⟩ := hilbert_tenth_integers
  let q : MvPolynomial (Fin 1 ⊕ Fin n) ℤ := MvPolynomial.rename (finOneSumEquiv n).symm p
  obtain ⟨c, hc⟩ := IntPolyCode.exists_eval_eq_fin q
  apply hp
  classical
  have hdec : ComputablePred fun a : ℤ => ∃ y : List ℤ, (c.substFreeZero a).eval [] y = 0 :=
    Computable.computablePred (hcomp.decide.comp (IntPolyCode.primrec_substFreeZero c).to_comp)
  refine hdec.of_eq fun a => ?_
  simp only [IntPolyCode.eval_substFreeZero, hc]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun j => y.getD j.val 0, ?_⟩
    rw [MvPolynomial.eval_rename] at hy
    exact (congrArg (fun f => MvPolynomial.eval f p) (by
      ext k
      refine Fin.cases ?_ ?_ k <;> simp [finOneSumEquiv])).trans hy
  · rintro ⟨x, hx⟩
    refine ⟨List.ofFn x, ?_⟩
    rw [MvPolynomial.eval_rename]
    exact (congrArg (fun f => MvPolynomial.eval f p) (by
      ext k
      refine Fin.cases ?_ ?_ k <;> simp [finOneSumEquiv])).trans hx

end TauCeti
