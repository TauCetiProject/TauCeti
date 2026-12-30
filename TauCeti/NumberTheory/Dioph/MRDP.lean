/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Dioph
public import TauCeti.ModelTheory.Algebra.Ring.Encoding
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Data.Fin.Sum
import TauCeti.ModelTheory.Algebra.Ring.MvPolynomial
import TauCeti.NumberTheory.Dioph.NormalForm
import TauCeti.NumberTheory.Dioph.Partrec
import TauCeti.NumberTheory.Dioph.RE

/-!
# The MRDP theorem and undecidability of Hilbert's tenth problem over `ℤ`

Combining `Dioph.rePred` (every Diophantine set is recursively enumerable) with `REPred.dioph`
(every recursively enumerable set is Diophantine, via Diophantine computation graphs) yields the
theorem of Matiyasevich, Robinson, Davis, and
Putnam (`TauCeti.rePred_iff_dioph`): a subset `S ⊆ (Fin n → ℕ)` is recursively enumerable if and
only if it is Diophantine. The same equivalence holds for partial functions
(`TauCeti.partrec_iff_diophPFun`).

Replacing each natural witness variable by a sum of four integer squares
(`MvPolynomial.fourSquaresSubst`, using Lagrange's four-squares theorem `Nat.sum_four_squares`)
transfers existential solvability from `ℕ` to `ℤ` without changing the free parameters
(`Dioph.exists_fin_mvPolynomial_int`). Applied to a Diophantine representation of the halting
problem, this shows that there is a fixed integer polynomial `p(a, x₁, …, xₙ)` whose solvability
in `ℤⁿ` is noncomputable as a predicate of `a ∈ ℤ` (`TauCeti.hilbert_tenth_integers`) and already
noncomputable when `a` is restricted to `ℕ`
(`TauCeti.exists_mvPolynomial_not_computablePred_nat_int`). Consequently, existential integer
solvability (`∃ y : ℕ → ℤ, t.realize y = 0`) is not computable as a predicate on ring-language
terms (`TauCeti.not_computablePred_ringTerm_solvable`).

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8,
  Theorems 7.2–7.4 and 8.1.
* B. Poonen, *Undecidability in number theory*, Notices Amer. Math. Soc. 55 (2008), author-copy
  p. 3.
-/

public section

namespace MvPolynomial

/-- Replaces each witness variable `inr j` of a polynomial `p` on `α ⊕ β` by a sum of four
squared variables indexed by `Fin 4 × β`, leaving all free variables `inl a` unchanged. -/
noncomputable def fourSquaresSubst {α β R : Type*} [CommSemiring R] :
    MvPolynomial (α ⊕ β) R →ₐ[R] MvPolynomial (α ⊕ (Fin 4 × β)) R :=
  aeval (Sum.elim (fun a => X (.inl a)) fun j => ∑ k : Fin 4, X (.inr (k, j)) ^ 2)

theorem fourSquaresSubst_C {α β R : Type*} [CommSemiring R] (c : R) :
    fourSquaresSubst (α := α) (β := β) (C c) = C c := by
  simp [fourSquaresSubst]

@[simp]
theorem fourSquaresSubst_X_inl {α β R : Type*} [CommSemiring R] (a : α) :
    fourSquaresSubst (β := β) (R := R) (X (.inl a)) = X (.inl a) := by
  simp [fourSquaresSubst]

@[simp]
theorem fourSquaresSubst_X_inr {α β R : Type*} [CommSemiring R] (j : β) :
    fourSquaresSubst (α := α) (R := R) (X (.inr j)) = ∑ k : Fin 4, X (.inr (k, j)) ^ 2 := by
  simp [fourSquaresSubst]

/-- Evaluating `fourSquaresSubst p` at `(x, z)` evaluates `p` at `x` and the sums of four
squares of `z`. -/
@[simp]
theorem eval_fourSquaresSubst {α β R : Type*} [CommSemiring R]
    (p : MvPolynomial (α ⊕ β) R) (x : α → R) (z : Fin 4 × β → R) :
    eval (Sum.elim x z) (fourSquaresSubst p) =
      eval (Sum.elim x fun j => ∑ k : Fin 4, z (k, j) ^ 2) p := by
  rw [fourSquaresSubst, ← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
  exact congrArg (fun f => eval f p) (by ext (a | j) <;> simp)

/-- An integer polynomial after `fourSquaresSubst` has an integer witness tuple `z` if and only if
the original polynomial has a natural-number witness tuple `y`. -/
theorem exists_eval_fourSquaresSubst_eq_zero_iff {α β : Type*}
    (p : MvPolynomial (α ⊕ β) ℤ) (x : α → ℤ) :
    (∃ z : Fin 4 × β → ℤ, eval (Sum.elim x z) (fourSquaresSubst p) = 0) ↔
      ∃ y : β → ℕ, eval (Sum.elim x (Nat.cast ∘ y)) p = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    let y : β → ℕ := fun j => (∑ k : Fin 4, z (k, j) ^ 2).toNat
    refine ⟨y, ?_⟩
    rw [eval_fourSquaresSubst] at hz
    rw [← hz]
    exact congrArg (fun f => eval f p) (by
      ext (a | j)
      · rfl
      · simp only [Sum.elim_inr, Function.comp_apply, y]
        exact Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · rintro ⟨y, hy⟩
    choose a b c d habcd using fun j : β => Nat.sum_four_squares (y j)
    let f : β → Fin 4 → ℤ := fun j => ![a j, b j, c j, d j]
    let z : Fin 4 × β → ℤ := fun ⟨k, j⟩ => f j k
    refine ⟨z, ?_⟩
    rw [eval_fourSquaresSubst, ← hy]
    exact congrArg (fun g => eval g p) (by
      ext (u | j)
      · rfl
      · simp only [Sum.elim_inr, Function.comp_apply, z, Fin.sum_univ_four, f,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact_mod_cast habcd j)

end MvPolynomial

namespace Dioph

/-- Every Diophantine set is cut out by an integer polynomial with finitely many integer witness
variables (using Lagrange's four-squares theorem to convert natural witnesses to integers). -/
theorem exists_fin_mvPolynomial_int.{u} {α : Type u} {S : Set (α → ℕ)} (d : Dioph S) :
    ∃ (m : ℕ) (p : MvPolynomial (α ⊕ Fin m) ℤ),
      ∀ x, x ∈ S ↔ ∃ z : Fin m → ℤ, MvPolynomial.eval (Sum.elim (Nat.cast ∘ x) z) p = 0 := by
  obtain ⟨m, q, hq⟩ := d.exists_fin_mvPolynomial
  let e : α ⊕ (Fin 4 × Fin m) ≃ α ⊕ Fin (4 * m) :=
    Equiv.sumCongr (Equiv.refl α) finProdFinEquiv
  refine ⟨4 * m, MvPolynomial.rename e (MvPolynomial.fourSquaresSubst q), fun x => ?_⟩
  rw [hq x]
  simp only [Sum.comp_elim]
  rw [← MvPolynomial.exists_eval_fourSquaresSubst_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z ∘ finProdFinEquiv.symm, ?_⟩
    rw [MvPolynomial.eval_rename]
    have hcomp : Sum.elim (Nat.cast ∘ x) (z ∘ finProdFinEquiv.symm) ∘ e =
        Sum.elim (Nat.cast ∘ x) z := by
      ext (a | ⟨k, j⟩) <;> simp [e]
    rwa [hcomp]
  · rintro ⟨z, hz⟩
    refine ⟨z ∘ finProdFinEquiv, ?_⟩
    rw [MvPolynomial.eval_rename] at hz
    have hcomp : Sum.elim (Nat.cast ∘ x) z ∘ e =
        Sum.elim (Nat.cast ∘ x) (z ∘ finProdFinEquiv) := by
      ext (a | ⟨k, j⟩) <;> simp [e]
    rwa [hcomp] at hz

end Dioph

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
    (Primrec.fin_cons.comp Primrec.snd Primrec.fst).to_comp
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
    simp only [hcomp, Function.comp_def, Option.elim'_some, Option.elim'_none]
  exact partrec_iff_rePred_mem_graph.2 hgr

/-- **Undecidability of Hilbert's tenth problem over `ℤ`, with natural parameter.** There is a
fixed integer polynomial `p(a, x₁, …, xₙ)` such that the predicate on `a : ℕ` asserting that
`p(a, x) = 0` has an integer solution `x : Fin n → ℤ` is not computable. -/
theorem exists_mvPolynomial_not_computablePred_nat_int :
    ∃ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ),
      ¬ ComputablePred (fun a : ℕ =>
        ∃ x : Fin n → ℤ, MvPolynomial.eval (Fin.cons (a : ℤ) x) p = 0) := by
  obtain ⟨m, q, hq⟩ :=
    (ComputablePred.halting_problem_re 0).dioph_encoded.exists_fin_mvPolynomial_int
  let p : MvPolynomial (Fin (m + 1)) ℤ := MvPolynomial.rename (finOneSumEquivFinSucc m) q
  refine ⟨m, p, fun hcomp => ComputablePred.halting_problem 0 ?_⟩
  refine ComputablePred.computable_of_manyOneReducible
    ⟨Encodable.encode, Primrec.encode.to_comp, fun c => ?_⟩ hcomp
  have hqc := hq (fun _ => Encodable.encode c)
  simp only [Set.mem_ofPred_eq, Encodable.encode_inj, exists_eq_left] at hqc
  refine hqc.trans (exists_congr fun x => ?_)
  rw [MvPolynomial.eval_rename, finCons_comp_finOneSumEquivFinSucc]
  simp only [Function.comp_def]

/-- **Undecidability of Hilbert's tenth problem over `ℤ`.** There is a fixed integer polynomial
`p(a, x₁, …, xₙ)` such that the predicate on `a : ℤ` asserting that `p(a, x) = 0` has an integer
solution `x : Fin n → ℤ` is not computable. -/
theorem hilbert_tenth_integers :
    ∃ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ),
      ¬ ComputablePred (fun a : ℤ =>
        ∃ x : Fin n → ℤ, MvPolynomial.eval (Fin.cons a x) p = 0) := by
  obtain ⟨n, p, hp⟩ := exists_mvPolynomial_not_computablePred_nat_int
  exact ⟨n, p, fun h => hp <|
    ComputablePred.computable_of_manyOneReducible
      ⟨Nat.cast, Primrec.int_natCast.to_comp, fun _ => Iff.rfl⟩ h⟩

/-- No computable predicate on `FirstOrder.Language.ring.Term ℕ` decides whether a ring term has
an integer root `y : ℕ → ℤ`. -/
theorem not_computablePred_ringTerm_solvable :
    letI := FirstOrder.Ring.compatibleRingOfRing ℤ
    ¬ ComputablePred (fun t : FirstOrder.Language.ring.Term ℕ =>
      ∃ y : ℕ → ℤ, t.realize y = 0) := by
  let := FirstOrder.Ring.compatibleRingOfRing ℤ
  intro hcomp
  obtain ⟨n, p, hp⟩ := hilbert_tenth_integers
  obtain ⟨t, ht⟩ := MvPolynomial.exists_ringTerm_realize_eq_aeval (MvPolynomial.rename Fin.val p)
  let sub : ℤ → ℕ → FirstOrder.Language.ring.Term ℕ := fun a k =>
    if k = 0 then FirstOrder.Ring.intTerm a else FirstOrder.Language.Term.var (k - 1)
  have hsub : Primrec₂ sub :=
    Primrec.ite (Primrec.eq.comp .snd (.const 0))
      (FirstOrder.Ring.primrec_intTerm.comp .fst)
      (FirstOrder.Language.Term.primrec_var.comp (Primrec.nat_sub.comp .snd (.const 1)))
  have hsubst : Computable fun a : ℤ => t.subst (sub a) :=
    ((FirstOrder.Language.Term.primrec₂_subst hsub).comp .id (.const t)).to_comp
  refine hp (ComputablePred.computable_of_manyOneReducible ⟨fun a => t.subst (sub a), hsubst,
    fun a => ?_⟩ hcomp)
  have heval (y : ℕ → ℤ) :
      (t.subst (sub a)).realize y = MvPolynomial.eval (Fin.cons a (y ∘ Fin.val)) p := by
    rw [FirstOrder.Language.Term.realize_subst, ht, MvPolynomial.aeval_eq_eval,
      MvPolynomial.eval_rename]
    refine congrArg (fun g => MvPolynomial.eval g p) ?_
    ext k
    refine Fin.cases ?_ ?_ k <;> simp [sub]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => if hj : j < n then x ⟨j, hj⟩ else 0, ?_⟩
    rw [heval]
    have hcomp' : ((fun j => if hj : j < n then x ⟨j, hj⟩ else 0) ∘ Fin.val) = x := by
      ext i
      simp [i.isLt]
    rwa [hcomp']
  · rintro ⟨y, hy⟩
    rw [heval] at hy
    exact ⟨y ∘ Fin.val, hy⟩

end TauCeti
