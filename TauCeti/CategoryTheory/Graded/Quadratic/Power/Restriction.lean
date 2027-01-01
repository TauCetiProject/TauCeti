/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Power.Map
public import TauCeti.CategoryTheory.Graded.Quadratic.Restriction.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Restriction of composable tensor powers

For a full subquiver, inclusion and projection form a retraction in every positive
length. On adjoining the last arrow, projection tests the new internal vertex before
projecting the shorter tensor. This extends the square maps of
`TauCeti.CategoryTheory.Graded.Quadratic.Restriction.Basic` to longer paths, as needed
for the truncation in Mazorchuk–Ovsienko–Stroppel, Lemma 27.
-/

public section

namespace TauCeti.Quadratic.Power

open Square (restrictArrows)

noncomputable section

variable {ι κ σ : Type*} (e : κ ↪ ι) (V : ι → ι → Type*)
  (R : Type*) [CommSemiring R] [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]

/-- Include the tensors supported on the smaller vertex set. -/
def incl (n : ℕ) (i j : κ) :
    Power R (restrictArrows e V) n i j →ₗ[R] Power R V n (e i) (e j) :=
  map e (fun _ _ => LinearMap.id) n i j

/-- Inclusion acts on each arrow by the identity over the embedding of vertices. -/
theorem incl_eq_map (n : ℕ) (i j : κ) :
    incl e V R n i j = map (W := V) e (fun _ _ => LinearMap.id) n i j := (rfl)

@[simp]
theorem incl_arrow (i j : κ) (a : V (e i) (e j)) :
    incl e V R 0 i j (arrow (V := restrictArrows e V) R a) = arrow R a :=
  map_arrow (W := V) e (fun _ _ => LinearMap.id) i j a

@[simp]
theorem incl_step (n : ℕ) (i j x : κ) (a : V (e x) (e j))
    (b : Power R (restrictArrows e V) n i x) :
    incl e V R (n + 1) i j (step (V := restrictArrows e V) R x a b) =
      step R (e x) a (incl e V R n i x b) :=
  map_step (W := V) e (fun _ _ => LinearMap.id) n i j x a b

/-- Drop paths through omitted vertices. The preimage of a retained vertex is unique. -/
def proj : ∀ (n : ℕ) (i j : κ),
    Power R V n (e i) (e j) →ₗ[R] Power R (restrictArrows e V) n i j
  | 0, i, j => (arrow (V := restrictArrows e V) R).toLinearMap ∘ₗ
      (arrow (V := V) R).symm.toLinearMap
  | n + 1, i, j => by
    classical
    refine lift fun x => ?_
    exact if h : x ∈ Set.range e then
      h.choose_spec ▸ (step (V := restrictArrows e V) R h.choose).compl₂ (proj n i h.choose)
    else 0

@[simp]
theorem proj_arrow (i j : κ) (a : V (e i) (e j)) :
    proj e V R 0 i j (arrow R a) = arrow (V := restrictArrows e V) R a := by
  simp [proj]

@[simp]
theorem proj_step (n : ℕ) (i j x : κ) (a : V (e x) (e j))
    (b : Power R V n (e i) (e x)) :
    proj e V R (n + 1) i j (step R (e x) a b) =
      step (V := restrictArrows e V) R x a (proj e V R n i x b) := by
  have h : e x ∈ Set.range e := ⟨x, rfl⟩
  rw [proj, lift_step, dite_eq_left h]
  generalize_proofs _ _ he
  generalize h.choose = y at he ⊢
  obtain rfl := e.injective he
  -- The transport now uses a proof of `e x = e x`, so it reduces to the identity
  -- by proof irrelevance, leaving just the evaluation of `LinearMap.compl₂`.
  rfl

@[simp]
theorem proj_step_of_notMem (n : ℕ) (i j : κ) {x : ι} (hx : x ∉ Set.range e)
    (a : V x (e j)) (b : Power R V n (e i) x) :
    proj e V R (n + 1) i j (step R x a b) = 0 := by
  rw [proj, lift_step, dite_eq_right hx, LinearMap.zero_apply, LinearMap.zero_apply]

@[simp]
theorem incl_prepend (n : ℕ) (i j x : κ) (a : V (e i) (e x))
    (t : Power R (restrictArrows e V) n x j) :
    incl e V R (n + 1) i j (prepend (V := restrictArrows e V) n j a t) =
      prepend n (e j) a (incl e V R n x j t) :=
  map_prepend (W := V) e (fun _ _ => LinearMap.id) n i j x a t

/-- The full-subquiver inclusion preserves concatenation. -/
@[simp]
theorem incl_comp {m n : ℕ} {i j k : κ} (u : Power R (restrictArrows e V) m j k)
    (v : Power R (restrictArrows e V) n i j) :
    incl e V R (n + 1 + m) i k (comp u v) =
      comp (incl e V R m j k u) (incl e V R n i j v) :=
  map_comp (W := V) e (fun _ _ => LinearMap.id) u v

/-- Projection preserves composition when the joining vertex is retained. -/
@[simp]
theorem proj_comp {m n : ℕ} {i j k : κ} (u : Power R V m (e j) (e k))
    (v : Power R V n (e i) (e j)) :
    proj e V R (n + 1 + m) i k (comp u v) =
      comp (proj e V R m j k u) (proj e V R n i j v) := by
  induction m generalizing k with
  | zero =>
    obtain ⟨a, rfl⟩ := (arrow (V := V) (i := e j) (j := e k) R).surjective u
    rw [arrow_comp, proj_step, proj_arrow, arrow_comp]
  | succ m ih =>
    induction u using step_induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | cons x a b =>
      rw [step_comp]
      -- The degree n + 1 + (m + 1) reduces to (n + 1 + m) + 1. Applying the step
      -- formula directly uses this reduction even when rewriting cannot match the index.
      by_cases hx : x ∈ Set.range e
      · obtain ⟨y, rfl⟩ := hx
        refine (proj_step e V R _ i k y a (comp b v)).trans ?_
        rw [ih, proj_step, step_comp]
      rw [proj_step_of_notMem e V R _ _ _ hx, map_zero, LinearMap.zero_apply]
      exact proj_step_of_notMem e V R _ i k hx a (comp b v)

/-- Projection kills every product through an omitted joining vertex. -/
@[simp]
theorem proj_comp_of_notMem {m n : ℕ} {i k : κ} {x : ι} (hx : x ∉ Set.range e)
    (u : Power R V m x (e k)) (v : Power R V n (e i) x) :
    proj e V R (n + 1 + m) i k (comp u v) = 0 := by
  induction m generalizing k with
  | zero =>
    obtain ⟨a, rfl⟩ := (arrow (V := V) (i := x) (j := e k) R).surjective u
    rw [arrow_comp, proj_step_of_notMem e V R _ _ _ hx]
  | succ m ih =>
    induction u using step_induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz, add_zero]
    | cons y a b =>
      rw [step_comp]
      -- The degree n + 1 + (m + 1) reduces to (n + 1 + m) + 1. Applying the step
      -- formula directly uses this reduction even when rewriting cannot match the index.
      by_cases hy : y ∈ Set.range e
      · obtain ⟨z, rfl⟩ := hy
        refine (proj_step e V R _ i k z a (comp b v)).trans ?_
        rw [ih, map_zero]
      exact proj_step_of_notMem e V R _ i k hy a (comp b v)

@[simp]
theorem proj_prepend (n : ℕ) (i j x : κ) (a : V (e i) (e x))
    (t : Power R V n (e x) (e j)) :
    proj e V R (n + 1) i j (prepend n (e j) a t) =
      prepend (V := restrictArrows e V) n j a (proj e V R n x j t) := by
  rw [← comp_arrow, LinearEquiv.map_cast (fun d => proj e V R d i j),
    proj_comp, proj_arrow, comp_arrow]

@[simp]
theorem proj_prepend_of_notMem (n : ℕ) (i j : κ) {x : ι} (hx : x ∉ Set.range e)
    (a : V (e i) x) (t : Power R V n x (e j)) :
    proj e V R (n + 1) i j (prepend n (e j) a t) = 0 := by
  rw [← comp_arrow, LinearEquiv.map_cast (fun d => proj e V R d i j),
    proj_comp_of_notMem e V R hx, map_zero]

/-- Projecting after inclusion preserves every tensor of the full subquiver. -/
@[simp]
theorem proj_incl (n : ℕ) (i j : κ) (t : Power R (restrictArrows e V) n i j) :
    proj e V R n i j (incl e V R n i j t) = t := by
  induction n generalizing j with
  | zero =>
    obtain ⟨a, rfl⟩ := (arrow (V := restrictArrows e V) (i := i) (j := j) R).surjective t
    rw [incl_arrow, proj_arrow]
  | succ n ih =>
    induction t using step_induction_on with
    | zero => simp
    | cons x a b => rw [incl_step, proj_step, ih]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]

@[simp]
theorem proj_comp_incl (n : ℕ) (i j : κ) :
    proj e V R n i j ∘ₗ incl e V R n i j = LinearMap.id :=
  LinearMap.ext (proj_incl e V R n i j)

theorem incl_injective (n : ℕ) (i j : κ) : Function.Injective (incl e V R n i j) :=
  Function.LeftInverse.injective (proj_incl e V R n i j)

theorem proj_surjective (n : ℕ) (i j : κ) : Function.Surjective (proj e V R n i j) :=
  Function.RightInverse.surjective (proj_incl e V R n i j)

/-- In length two, inclusion agrees with inclusion of composable squares. -/
@[simp]
theorem squareEquiv_incl (i j : κ) (t : Power R (restrictArrows e V) 1 i j) :
    squareEquiv R V (e i) (e j) (incl e V R 1 i j t) =
      Square.incl e V R i j (squareEquiv R (restrictArrows e V) i j t) := by
  induction t using step_induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | cons x a b =>
    obtain ⟨c, rfl⟩ :=
      (arrow (V := restrictArrows e V) (i := i) (j := x) R).surjective b
    rw [incl_step, incl_arrow, squareEquiv_step, squareEquiv_step, Square.incl_path]

/-- In length two, projection agrees with projection of composable squares. -/
@[simp]
theorem squareEquiv_proj (i j : κ) (t : Power R V 1 (e i) (e j)) :
    squareEquiv R (restrictArrows e V) i j (proj e V R 1 i j t) =
      Square.proj e V R i j (squareEquiv R V (e i) (e j) t) := by
  induction t using step_induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | cons x a b =>
    obtain ⟨c, rfl⟩ := (arrow (V := V) (i := e i) (j := x) R).surjective b
    rw [squareEquiv_step]
    by_cases h : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := h
      rw [proj_step, proj_arrow, squareEquiv_step, Square.proj_path]
    rw [proj_step_of_notMem e V R 0 i j h, map_zero, Square.proj_path_of_notMem e V R i j h]

variable (d : σ ↪ κ)

/-- Inclusion along nested full subquivers is inclusion along the composite. -/
theorem incl_trans (n : ℕ) (i j : σ) :
    incl (d.trans e) V R n i j =
      incl e V R n (d i) (d j) ∘ₗ incl d (restrictArrows e V) R n i j :=
  -- The endpoints occur in the types of the powers, so rewriting them alone would
  -- break the types. Unfolding `Embedding.trans` gives `e (d x)`, and `restrictArrows`
  -- along the composite reduces to nested restriction. The arrow maps reduce by
  -- `LinearMap.id ∘ₗ LinearMap.id` being definitionally `LinearMap.id`.
  (map_comp_map (V := restrictArrows (d.trans e) V) (W := restrictArrows e V) (U := V)
    d (fun _ _ => LinearMap.id) e (fun _ _ => LinearMap.id) n i j).symm

-- Induct with the nested restrictions as the codomain so the two projection
-- formulas apply directly at every intermediate vertex. Each case uses the
-- definitional equalities `(d.trans e) x = e (d x)` and
-- `restrictArrows (d.trans e) V = restrictArrows d (restrictArrows e V)`.
-- Rewriting only the endpoints would leave the dependent power types mismatched.
private theorem proj_comp_proj (n : ℕ) (i j : σ) :
    proj d (restrictArrows e V) R n i j ∘ₗ proj e V R n (d i) (d j) =
      proj (d.trans e) V R n i j := by
  induction n generalizing j with
  | zero =>
    apply LinearMap.ext
    intro t
    obtain ⟨a, rfl⟩ := (arrow (V := V) (i := e (d i)) (j := e (d j)) R).surjective t
    rw [LinearMap.comp_apply, proj_arrow, proj_arrow]
    exact (proj_arrow (d.trans e) V R i j a).symm
  | succ n ih =>
    apply step_ext
    intro x a b
    rw [LinearMap.comp_apply]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      rw [proj_step]
      by_cases hy : y ∈ Set.range d
      · obtain ⟨z, rfl⟩ := hy
        have h := LinearMap.congr_fun (ih z) b
        rw [LinearMap.comp_apply] at h
        rw [proj_step, h]
        exact (proj_step (d.trans e) V R n i j z a b).symm
      · have h : e y ∉ Set.range (d.trans e) := by
          rintro ⟨z, hz⟩
          exact hy ⟨z, e.injective hz⟩
        rw [proj_step_of_notMem d _ R n i j hy]
        exact (proj_step_of_notMem (d.trans e) V R n i j h a b).symm
    · have h : x ∉ Set.range (d.trans e) := by
        rintro ⟨z, rfl⟩
        exact hx ⟨d z, rfl⟩
      rw [proj_step_of_notMem e V R n _ _ hx, map_zero]
      exact (proj_step_of_notMem (d.trans e) V R n i j h a b).symm

/-- Two successive projections retain exactly the paths of the smallest subquiver. -/
theorem proj_trans (n : ℕ) (i j : σ) :
    proj (d.trans e) V R n i j =
      proj d (restrictArrows e V) R n i j ∘ₗ proj e V R n (d i) (d j) :=
  (proj_comp_proj e V R d n i j).symm

end
end TauCeti.Quadratic.Power
