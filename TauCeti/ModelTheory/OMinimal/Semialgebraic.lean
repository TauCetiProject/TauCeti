/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.ModelTheory.OMinimal.Basic

/-!
# Semialgebraic sets in o-minimal structures

Let `R` be a commutative ring carrying a linear order, which need not be compatible with the ring
operations, and let `S` be an o-minimal structure on `R` in which the graphs
`{x ∈ R³ | x 2 = x 0 + x 1}` and `{x ∈ R³ | x 2 = x 0 * x 1}` of addition and multiplication are
definable. Then every semialgebraic subset of `Rⁿ` is definable in `S`. Since the semialgebraic
subsets of `ℝⁿ` are themselves the definable sets of an o-minimal structure
(`TauCeti.exists_oMinimalStructure_isSemialgebraic`), they form the smallest o-minimal expansion of
the real field.

Definable functions are closed under addition and multiplication, so the evaluation `x ↦ p(x)` of
a polynomial is definable, by induction on `p`. The zero set `{p = 0}` and the positivity set
`{0 < p}` are the preimages under this function of the definable sets `{0}` and `(0, ∞)` of `R`,
and the semialgebraic sets form the algebra of sets they generate. No step uses compatibility of
the order with the ring operations.

## Main results

* `TauCeti.OMinimalStructure.DefinableFunOn.add`, `TauCeti.OMinimalStructure.DefinableFunOn.mul`:
  sums and products of definable functions are definable once the graphs of addition and
  multiplication are.
* `TauCeti.OMinimalStructure.definableFunOn_eval`: polynomial functions are definable.
* `TauCeti.OMinimalStructure.definable_of_isSemialgebraic`: semialgebraic sets are definable.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 1, §2 and Chapter 2.
-/

public section

open MvPolynomial Set

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] {S : OMinimalStructure R} {m : ℕ} {A : Set (Fin m → R)}

/-- A binary operation on `R` is definable on `R²` when its graph, with the value in coordinate
`2`, is definable. -/
private theorem definableFunOn_univ_of_definable_graph {g : R → R → R}
    (hg : S.Definable 3 {x | x 2 = g (x 0) (x 1)}) :
    S.DefinableFunOn (fun y : Fin 2 → R => g (y 0) (y 1)) univ := by
  rw [definableFunOn_iff]
  convert hg using 2
  simp [Fin.init]

/-- The sum of two functions definable on `A` is definable on `A`, provided the graph of addition
is definable. -/
theorem DefinableFunOn.add [Add R] (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {f g : (Fin m → R) → R} (hf : S.DefinableFunOn f A) (hg : S.DefinableFunOn g A) :
    S.DefinableFunOn (fun x => f x + g x) A :=
  (definableFunOn_univ_of_definable_graph hadd).comp₂ hf hg

/-- The product of two functions definable on `A` is definable on `A`, provided the graph of
multiplication is definable. -/
theorem DefinableFunOn.mul [Mul R] (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {f g : (Fin m → R) → R} (hf : S.DefinableFunOn f A) (hg : S.DefinableFunOn g A) :
    S.DefinableFunOn (fun x => f x * g x) A :=
  (definableFunOn_univ_of_definable_graph hmul).comp₂ hf hg

section CommSemiring

variable [CommSemiring R] (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
  (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
include hadd hmul

/-- If the graphs of addition and multiplication are definable, then every polynomial function
`x ↦ p(x)` on `Rᵐ` is definable. -/
theorem definableFunOn_eval (p : MvPolynomial (Fin m) R) :
    S.DefinableFunOn (fun x => eval x p) univ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using definableFunOn_const (S.definable_univ m) a
  | add p q hp hq => simpa using hp.add hadd hq
  | mul_X p i hp => simpa using hp.mul hmul (definableFunOn_apply (S.definable_univ m) i)

/-- If the graphs of addition and multiplication are definable, then the zero set of every
polynomial is definable. -/
theorem definable_setOf_eval_eq_zero (p : MvPolynomial (Fin m) R) :
    S.Definable m {x | eval x p = 0} := by
  simpa using (definableFunOn_def.mp (definableFunOn_eval hadd hmul p)).definable_inter_preimage
    (S.definable_setOf_eq_const (0 : Fin 1) 0)

/-- If the graphs of addition and multiplication are definable, then the positivity set of every
polynomial is definable. -/
theorem definable_setOf_eval_pos (p : MvPolynomial (Fin m) R) :
    S.Definable m {x | 0 < eval x p} := by
  have hpos : S.Definable 1 {y : Fin 1 → R | 0 < y 0} :=
    S.definable_one_iff.mpr ⟨∅, {(((0 : R) : WithBot R), ⊤)}, by ext; simp⟩
  simpa using (definableFunOn_def.mp (definableFunOn_eval hadd hmul p)).definable_inter_preimage
    hpos

end CommSemiring

/-- **Semialgebraic sets are definable in every o-minimal structure with definable ring
operations.** Over a commutative ring carrying a linear order, which need not be compatible with
the ring operations, an o-minimal structure in which the graphs of addition and multiplication are
definable contains every semialgebraic set. -/
theorem definable_of_isSemialgebraic [CommRing R] (S : OMinimalStructure R)
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {n : ℕ} {s : Set (Fin n → R)} (hs : IsSemialgebraic s) : S.Definable n s :=
  setOf_isSemialgebraic_subset (S.isSetAlgebra n) (definable_setOf_eval_eq_zero hadd hmul)
    (definable_setOf_eval_pos hadd hmul) hs

end TauCeti.OMinimalStructure
