/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Square
public import Mathlib.Algebra.Category.ModuleCat.Semi
public import Mathlib.Algebra.Module.ULift

/-!
# Positive composable tensor powers

`Power R V n i j` has **n internal vertices**, hence n + 1 arrows. It sums over all
composable strings from i to j, placing the last arrow on the left as in `Square`.
The recursion bundles semimodules so that each new tensor product uses the preceding
module structure. A universe lift on a single arrow allows the vertex type to live
in a larger universe than the arrows. Use `Power.arrow` and `Power.step` to build
tensors, and `Power.word_induction_on` to reason on pure paths of any fixed length.

The length-two comparison extends the conventions of
`TauCeti.CategoryTheory.Graded.Quadratic.Square` (Mazorchuk–Ovsienko–Stroppel,
*Quadratic duals, Koszul dual functors, and applications*, §4.1).
-/

public section

open DirectSum TensorProduct

namespace TauCeti.Quadratic

noncomputable section

universe u v

variable (R : Type*) [CommSemiring R] {ι : Type u} (V : ι → ι → Type v)
  [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]

/-- Composable tensors with n internal vertices. At each step split off the last arrow. -/
@[expose] def Power (n : ℕ) (i j : ι) : SemimoduleCat.{max u v} R :=
  Nat.rec (motive := fun _ => ι → SemimoduleCat.{max u v} R)
    (fun x => SemimoduleCat.of R (ULift.{u} (V i x)))
    (fun _ P y => SemimoduleCat.of R (⨁ x, V x y ⊗[R] P x)) n j

namespace Power

variable {V} {i j : ι} {n : ℕ}

/-- Identify single arrows with tensors of length one. -/
def arrow : V i j ≃ₗ[R] Power R V 0 i j := ULift.moduleEquiv.symm

/-- Adjoin a last arrow to a tensor ending at x. -/
def step (x : ι) : V x j →ₗ[R] Power R V n i x →ₗ[R] Power R V (n + 1) i j :=
  letI := Classical.typeDecidableEq ι
  (TensorProduct.mk R _ _).compr₂ (lof R ι (fun x => V x j ⊗[R] Power R V n i x) x)

theorem step_eq_lof [d : DecidableEq ι] (x : ι) (a : V x j) (b : Power R V n i x) :
    step R x a b = lof R ι (fun x => V x j ⊗[R] Power R V n i x) x (a ⊗ₜ[R] b) := by
  rw [Subsingleton.elim d (Classical.typeDecidableEq ι)]
  rfl

variable {R} {P : Type*} [AddCommMonoid P] [Module R P]

/-- Define a linear map by bilinear maps for each possible last intermediate vertex. -/
def lift (f : ∀ x, V x j →ₗ[R] Power R V n i x →ₗ[R] P) :
    Power R V (n + 1) i j →ₗ[R] P :=
  letI := Classical.typeDecidableEq ι
  toModule R ι P fun x => TensorProduct.lift (f x)

@[simp]
theorem lift_step (f : ∀ x, V x j →ₗ[R] Power R V n i x →ₗ[R] P)
    (x : ι) (a : V x j) (b : Power R V n i x) :
    lift f (step R x a b) = f x a b := by
  let _ := Classical.typeDecidableEq ι
  erw [step_eq_lof, lift, toModule_lof, TensorProduct.lift.tmul]

/-- Induction on sums of tensors with a distinguished last arrow. -/
@[elab_as_elim]
theorem step_induction_on {p : Power R V (n + 1) i j → Prop}
    (t : Power R V (n + 1) i j) (zero : p 0)
    (cons : ∀ x (a : V x j) (b : Power R V n i x), p (step R x a b))
    (add : ∀ x y, p x → p y → p (x + y)) : p t := by
  classical
  refine DirectSum.induction_on t zero (fun x z => ?_) add
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have h := cons x a b
    erw [step_eq_lof, lof_eq_of] at h
    exact h
  | add z w hz hw => rw [map_add]; exact add _ _ hz hw

/-- Testing on a final arrow and an arbitrary preceding tensor suffices. -/
theorem step_ext {f g : Power R V (n + 1) i j →ₗ[R] P}
    (h : ∀ x (a : V x j) (b : Power R V n i x), f (step R x a b) = g (step R x a b)) :
    f = g := by
  ext t
  induction t using step_induction_on with
  | zero => simp
  | cons x a b => exact h x a b
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- A composable string of arrows before imposing multilinearity. -/
inductive Word (V : ι → ι → Type v) : ℕ → ι → ι → Type (max u v)
  | single {i j : ι} (a : V i j) : Word V 0 i j
  | cons {n : ℕ} {i x j : ι} (a : V x j) (w : Word V n i x) : Word V (n + 1) i j

variable (R)

/-- The pure tensor represented by a word. -/
def Word.eval : {n : ℕ} → {i j : ι} → Word V n i j → Power R V n i j
  | _, _, _, .single a => arrow R a
  | _, _, _, .cons (x := x) a w => step R x a (Word.eval w)

@[simp]
theorem Word.eval_single (a : V i j) : (Word.single a).eval R = arrow R a := (rfl)

@[simp]
theorem Word.eval_cons {x : ι} (a : V x j) (w : Word V n i x) :
    (Word.cons a w).eval R = step R x a (w.eval R) := (rfl)

variable {R}

/-- Pure paths span each power additively, including for infinite vertex sets. -/
@[elab_as_elim]
theorem word_induction_on {p : Power R V n i j → Prop} (t : Power R V n i j)
    (zero : p 0) (pure : ∀ w : Word V n i j, p (w.eval R))
    (add : ∀ x y, p x → p y → p (x + y)) : p t := by
  induction n generalizing j with
  | zero =>
    obtain ⟨a, rfl⟩ := (arrow (V := V) (i := i) (j := j) R).surjective t
    exact pure (.single a)
  | succ n ih =>
    refine step_induction_on t zero (fun x a b => ?_) add
    refine ih (p := fun z => p (step R x a z)) b ?_ (fun w => pure (.cons a w)) ?_
    · rwa [map_zero]
    · intro y z hy hz
      rw [map_add]
      exact add _ _ hy hz

/-- Equality on pure paths determines a linear map. -/
theorem word_ext {f g : Power R V n i j →ₗ[R] P}
    (h : ∀ w : Word V n i j, f (w.eval R) = g (w.eval R)) : f = g := by
  apply LinearMap.ext
  intro t
  induction t using word_induction_on with
  | zero => simp
  | pure w => exact h w
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

end Power
end
end TauCeti.Quadratic
