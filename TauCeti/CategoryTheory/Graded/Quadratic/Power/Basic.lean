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
def Power (n : ℕ) (i j : ι) : SemimoduleCat.{max u v} R :=
  Nat.rec (motive := fun _ => ι → SemimoduleCat.{max u v} R)
    (fun x => SemimoduleCat.of R (ULift.{u} (V i x)))
    (fun _ P y => SemimoduleCat.of R (⨁ x, V x y ⊗[R] P x)) n j

namespace Power

section

variable {S : Type*} [CommRing S] {W : ι → ι → Type v}
  [∀ i j, AddCommMonoid (W i j)] [∀ i j, Module S (W i j)]

/-- The semimodule of composable tensors admits subtraction over a ring. -/
instance instAddCommGroup {n : ℕ} {i j : ι} : AddCommGroup (Power S W n i j) :=
  Module.addCommMonoidToAddCommGroup S

end

/-- Split off the last arrow, grouping terms by the vertex where it starts. -/
def stepEquiv (n : ℕ) (i j : ι) :
    Power R V (n + 1) i j ≃ₗ[R] ⨁ x, V x j ⊗[R] Power R V n i x :=
  LinearEquiv.refl R _

variable {V} {i j : ι} {n : ℕ}

/-- Identify single arrows with tensors of length one. -/
def arrow : V i j ≃ₗ[R] Power R V 0 i j := ULift.moduleEquiv.symm

/-- Adjoin a last arrow to a tensor ending at x. -/
def step (x : ι) : V x j →ₗ[R] Power R V n i x →ₗ[R] Power R V (n + 1) i j :=
  letI := Classical.typeDecidableEq ι
  (TensorProduct.mk R _ _).compr₂ ((stepEquiv R V n i j).symm.toLinearMap ∘ₗ
    lof R ι (fun x => V x j ⊗[R] Power R V n i x) x)

@[simp]
theorem stepEquiv_symm_lof_tmul [d : DecidableEq ι] (x : ι) (a : V x j)
    (b : Power R V n i x) :
    (stepEquiv R V n i j).symm (lof R ι (fun x => V x j ⊗[R] Power R V n i x) x (a ⊗ₜ[R] b)) =
      step R x a b := by
  rw [Subsingleton.elim d (Classical.typeDecidableEq ι)]
  rfl

@[simp]
theorem stepEquiv_step [DecidableEq ι] (x : ι) (a : V x j) (b : Power R V n i x) :
    stepEquiv R V n i j (step R x a b) =
      lof R ι (fun x => V x j ⊗[R] Power R V n i x) x (a ⊗ₜ[R] b) :=
  (stepEquiv R V n i j).eq_symm_apply.mp (stepEquiv_symm_lof_tmul R x a b).symm

variable {R} {P : Type*} [AddCommMonoid P] [Module R P]

/-- Define a linear map by bilinear maps for each possible last intermediate vertex. -/
def lift (f : ∀ x, V x j →ₗ[R] Power R V n i x →ₗ[R] P) :
    Power R V (n + 1) i j →ₗ[R] P :=
  letI := Classical.typeDecidableEq ι
  (toModule R ι P (M := fun x => V x j ⊗[R] Power R V n i x) fun x => TensorProduct.lift (f x)) ∘ₗ
    (stepEquiv R V n i j).toLinearMap

@[simp]
theorem lift_step (f : ∀ x, V x j →ₗ[R] Power R V n i x →ₗ[R] P)
    (x : ι) (a : V x j) (b : Power R V n i x) :
    lift f (step R x a b) = f x a b := by
  let _ := Classical.typeDecidableEq ι
  rw [lift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, stepEquiv_step,
    toModule_lof, TensorProduct.lift.tmul]

/-- Induction on sums of tensors with a distinguished last arrow. -/
@[elab_as_elim]
theorem step_induction_on {p : Power R V (n + 1) i j → Prop}
    (t : Power R V (n + 1) i j) (zero : p 0)
    (cons : ∀ x (a : V x j) (b : Power R V n i x), p (step R x a b))
    (add : ∀ x y, p x → p y → p (x + y)) : p t := by
  classical
  obtain ⟨s, rfl⟩ := (stepEquiv R V n i j).symm.surjective t
  induction s using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | add y z hy hz => rw [map_add]; exact add _ _ hy hz
  | of x z =>
    rw [← lof_eq_of R]
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [stepEquiv_symm_lof_tmul]; exact cons x a b
    | add z w hz hw => rw [map_add, map_add]; exact add _ _ hz hw

/-- Testing on a final arrow and an arbitrary preceding tensor suffices. -/
theorem step_ext {f g : Power R V (n + 1) i j →ₗ[R] P}
    (h : ∀ x (a : V x j) (b : Power R V n i x), f (step R x a b) = g (step R x a b)) :
    f = g := by
  ext t
  induction t using step_induction_on with
  | zero => simp
  | cons x a b => exact h x a b
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- Adjoin a first arrow, leaving each successive last arrow in place. -/
def prepend {x : ι} : ∀ (n : ℕ) (j : ι),
    V i x →ₗ[R] Power R V n x j →ₗ[R] Power R V (n + 1) i j
  | 0, _ => ((step R x).flip.comp (arrow R).toLinearMap).compl₂ (arrow R).symm.toLinearMap
  | n + 1, _ =>
    { toFun := fun a => lift fun y => (step R y).compl₂ (prepend n y a)
      map_add' := by
        intro a b
        apply step_ext
        intros
        simp
      map_smul' := by
        intro r a
        apply step_ext
        intros
        simp }

@[simp]
theorem prepend_arrow {x : ι} (a : V i x) (b : V x j) :
    prepend 0 j a (arrow R b) = step R x b (arrow R a) := by
  simp [prepend]

@[simp]
theorem prepend_step {x y : ι} (a : V i x) (b : V y j) (t : Power R V n x y) :
    prepend (n + 1) j a (step R y b t) = step R y b (prepend n y a t) := by
  simp [prepend]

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
