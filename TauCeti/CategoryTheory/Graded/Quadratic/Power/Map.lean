/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Power.Composition

/-!
# Maps of composable tensor powers

Linear maps on the arrows over any map of vertices preserve concatenation. In particular,
inclusion of a full subquiver is an instance of this construction. In length two,
`squareEquiv` identifies the result with the direct sum used for quadratic relations.
-/

public section

namespace TauCeti.Quadratic.Power

noncomputable section

variable {R : Type*} [CommSemiring R] {ι κ σ : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]
  {W : κ → κ → Type*} [∀ i j, AddCommMonoid (W i j)] [∀ i j, Module R (W i j)]
  {U : σ → σ → Type*} [∀ i j, AddCommMonoid (U i j)] [∀ i j, Module R (U i j)]
  (f : ι → κ) (F : ∀ i j, V i j →ₗ[R] W (f i) (f j))

/-- Apply the given arrow maps over a map of vertices to all letters. -/
def map : ∀ (n : ℕ) (i j : ι), Power R V n i j →ₗ[R] Power R W n (f i) (f j)
  | 0, i, j => (arrow R).toLinearMap ∘ₗ F i j ∘ₗ (arrow R).symm.toLinearMap
  | n + 1, i, j =>
    lift fun x => ((step R (f x)).compl₂ (map n i x)).comp (F x j)

@[simp]
theorem map_arrow (i j : ι) (a : V i j) :
    map f F 0 i j (arrow R a) = arrow R (F i j a) := by
  simp [map]

@[simp]
theorem map_step (n : ℕ) (i j x : ι) (a : V x j) (b : Power R V n i x) :
    map f F (n + 1) i j (step R x a b) = step R (f x) (F x j a) (map f F n i x b) := by
  rw [map, lift_step, LinearMap.comp_apply, LinearMap.compl₂_apply]

/-- A family of linear maps on powers commutes with reindexing the degree. -/
theorem apply_cast {i j : ι} {k l : κ} (g : ∀ d, Power R V d i j →ₗ[R] Power R W d k l)
    {m n : ℕ} (h : m = n) (u : Power R V m i j) :
    g n (LinearEquiv.cast (R := R) (M := fun d => ↥(Power R V d i j)) h u) =
      LinearEquiv.cast (R := R) (M := fun d => ↥(Power R W d k l)) h (g m u) := by
  subst n
  rfl

/-- Applying the arrow maps to a concatenation preserves the product, even when
the map of vertices identifies different vertices. -/
@[simp]
theorem map_comp_apply {m n : ℕ} {i j k : ι} (u : Power R V m j k) (v : Power R V n i j) :
    map f F (n + 1 + m) i k (comp u v) =
      comp (map f F m j k u) (map f F n i j v) := by
  induction m generalizing k with
  | zero =>
    obtain ⟨a, rfl⟩ := (arrow (V := V) (i := j) (j := k) R).surjective u
    simp
  | succ m ih =>
    induction u using step_induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | cons x a b =>
      rw [step_comp]
      refine (map_step f F _ i k x a (comp b v)).trans ?_
      rw [ih, map_step, step_comp]

@[simp]
theorem map_prepend (n : ℕ) (i j x : ι) (a : V i x) (t : Power R V n x j) :
    map f F (n + 1) i j (prepend n j a t) =
      prepend n (f j) (F i x a) (map f F n x j t) := by
  rw [← comp_arrow, apply_cast (fun d => map f F d i j), map_comp_apply, map_arrow, comp_arrow]

@[simp]
theorem map_id (n : ℕ) (i j : ι) :
    map id (fun i j => LinearMap.id (M := V i j) (R := R)) n i j = LinearMap.id := by
  apply word_ext
  intro w
  induction w with
  | single a => simp
  | cons a w ih =>
    rw [LinearMap.id_apply] at ih
    rw [Word.eval_cons, map_step, ih, LinearMap.id_apply]
    -- The vertex index `id x` reduces to `x` in the types of the step and its arguments.
    rfl

/-- Composition acts letter by letter, even when vertices are identified. -/
theorem map_comp (g : κ → σ) (G : ∀ i j, W i j →ₗ[R] U (g i) (g j))
    (n : ℕ) (i j : ι) :
    map (g ∘ f) (fun x y => G (f x) (f y) ∘ₗ F x y) n i j =
      map g G n (f i) (f j) ∘ₗ map f F n i j := by
  apply word_ext
  intro w
  induction w with
  | single a => simp
  | cons a w ih =>
    rw [LinearMap.comp_apply] at ih
    rw [Word.eval_cons, LinearMap.comp_apply, map_step, map_step, map_step, ih]
    -- The vertex index `(g ∘ f) x` reduces to `g (f x)` throughout the dependent step.
    rfl

variable (R V) (i j : ι)

private def toSquare : Power R V 1 i j →ₗ[R] Square R V i j :=
  lift fun x => ((Square.liftEquiv.symm (LinearMap.id (M := Square R V i j) (R := R))) x).compl₂
    (arrow R).symm.toLinearMap

private theorem toSquare_step (x : ι) (a : V x j) (b : V i x) :
    toSquare R V i j (step R x a (arrow R b)) = Square.path R x a b := by
  simp [toSquare]

private def ofSquare : Square R V i j →ₗ[R] Power R V 1 i j :=
  Square.lift fun x => (step R x).compl₂ (arrow R).toLinearMap

private theorem ofSquare_path (x : ι) (a : V x j) (b : V i x) :
    ofSquare R V i j (Square.path R x a b) = step R x a (arrow R b) := by
  rw [ofSquare, Square.lift_path, LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap]

/-- Two arrows give exactly the composable square used for quadratic relations. -/
def squareEquiv : Power R V 1 i j ≃ₗ[R] Square R V i j :=
  LinearEquiv.ofLinearMap (toSquare R V i j) (ofSquare R V i j)
    (by
      apply Square.path_ext
      intro x a b
      rw [LinearMap.comp_apply, ofSquare_path, toSquare_step, LinearMap.id_apply])
    (by
      apply step_ext
      intro x a t
      obtain ⟨b, rfl⟩ := (arrow (V := V) (i := i) (j := x) R).surjective t
      rw [LinearMap.comp_apply, toSquare_step, ofSquare_path, LinearMap.id_apply])

@[simp]
theorem squareEquiv_step (x : ι) (a : V x j) (b : V i x) :
    squareEquiv R V i j (step R x a (arrow R b)) = Square.path R x a b :=
  toSquare_step R V i j x a b

@[simp]
theorem squareEquiv_symm_path (x : ι) (a : V x j) (b : V i x) :
    (squareEquiv R V i j).symm (Square.path R x a b) = step R x a (arrow R b) :=
  ofSquare_path R V i j x a b

end
end TauCeti.Quadratic.Power
