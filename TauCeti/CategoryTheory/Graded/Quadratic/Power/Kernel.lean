/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Power.Restriction

/-!
# Paths killed by restriction

For retained endpoints, the kernel of projection is the span of the pure paths
with at least one omitted internal vertex. The proof splits each sum into its
retained and discarded parts without subtraction. No flatness is needed.
This extends the decomposition in
`TauCeti.CategoryTheory.Graded.Quadratic.Restriction.Basic` to arbitrary lengths.
It gives the positive-length tensor version of the excluded paths in
Mazorchuk–Ovsienko–Stroppel, *Quadratic duals, Koszul dual functors, and
applications*, Lemma 27, before imposing relations.
-/

public section

namespace TauCeti.Quadratic.Power

noncomputable section

variable {ι κ : Type*}

section

variable {V : ι → ι → Type*}

/-- Some internal vertex of the word lies outside the specified set. -/
def Word.Exits (s : Set ι) : {n : ℕ} → {i j : ι} → Word V n i j → Prop
  | _, _, _, .single _ => False
  | _, _, _, .cons (x := x) _ w => x ∉ s ∨ Word.Exits s w

@[simp]
theorem Word.not_exits_single (s : Set ι) {i j : ι} (a : V i j) :
    ¬ (Word.single a).Exits s := by
  simp [Exits]

@[simp]
theorem Word.exits_cons (s : Set ι) {n : ℕ} {i j x : ι} (a : V x j) (w : Word V n i x) :
    (Word.cons a w).Exits s ↔ x ∉ s ∨ w.Exits s := by
  rw [Exits]

end

variable (e : κ ↪ ι) (V : ι → ι → Type*) (R : Type*) [CommSemiring R]
  [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)] (n : ℕ) (i j : κ)

/-- Span of pure tensors through at least one omitted internal vertex. -/
def excluded : Submodule R (Power R V n (e i) (e j)) :=
  Submodule.span R {t | ∃ w : Word V n (e i) (e j), w.Exits (Set.range e) ∧ w.eval R = t}

/-- The generating paths of the excluded submodule, with no choice of arrow bases. -/
theorem excluded_eq_span :
    excluded e V R n i j =
      Submodule.span R {t | ∃ w : Word V n (e i) (e j), w.Exits (Set.range e) ∧ w.eval R = t} :=
  (rfl)

theorem eval_mem_excluded (w : Word V n (e i) (e j)) (h : w.Exits (Set.range e)) :
    w.eval R ∈ excluded e V R n i j :=
  Submodule.subset_span ⟨w, h, rfl⟩

/-- A pure path through any excluded vertex projects to zero. -/
theorem proj_eval_of_exits (w : Word V n (e i) (e j)) (h : w.Exits (Set.range e)) :
    proj e V R n i j (w.eval R) = 0 := by
  induction n generalizing j with
  | zero => cases w; simp at h
  | succ n ih =>
    cases w with
    | @cons _ _ x _ a w =>
      rw [Word.eval_cons]
      by_cases hx : x ∈ Set.range e
      · have hw := (Word.exits_cons _ _ _).mp h |>.resolve_left (not_not.mpr hx)
        obtain ⟨y, rfl⟩ := hx
        rw [proj_step, ih y w hw, map_zero]
      exact proj_step_of_notMem e V R n i j hx a _

/-- Inclusion after projection fixes a path whose internal vertices are retained. -/
theorem incl_proj_eval_of_not_exits (w : Word V n (e i) (e j)) (h : ¬ w.Exits (Set.range e)) :
    incl e V R n i j (proj e V R n i j (w.eval R)) = w.eval R := by
  induction n generalizing j with
  | zero =>
    cases w
    rw [Word.eval_single, proj_arrow, incl_arrow]
  | succ n ih =>
    cases w with
    | cons a w =>
      rw [Word.exits_cons, not_or, not_not] at h
      obtain ⟨⟨y, rfl⟩, hw⟩ := h
      rw [Word.eval_cons, proj_step, incl_step, ih y w hw]

/-- Every tensor is the sum of an excluded tensor and the inclusion of its projection. -/
theorem exists_eq_incl_proj_add (t : Power R V n (e i) (e j)) :
    ∃ z ∈ excluded e V R n i j, t = incl e V R n i j (proj e V R n i j t) + z := by
  induction t using word_induction_on with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | pure w =>
    by_cases h : w.Exits (Set.range e)
    · exact ⟨_, eval_mem_excluded e V R n i j w h, by
        rw [proj_eval_of_exits e V R n i j w h, map_zero, zero_add]⟩
    exact ⟨0, Submodule.zero_mem _, by rw [incl_proj_eval_of_not_exits e V R n i j w h, add_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a + b, Submodule.add_mem _ ha hb, ?_⟩
    rw [map_add, map_add, add_add_add_comm]
    exact congrArg₂ (· + ·) hxa hyb

/-- Projection kills precisely the span of paths through excluded vertices. -/
theorem ker_proj : LinearMap.ker (proj e V R n i j) = excluded e V R n i j := by
  apply le_antisymm
  · intro t ht
    obtain ⟨z, hz, he⟩ := exists_eq_incl_proj_add e V R n i j t
    rw [LinearMap.mem_ker] at ht
    rw [ht, map_zero, zero_add] at he
    exact he.symm ▸ hz
  · rw [excluded_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    exact LinearMap.mem_ker.mpr (proj_eval_of_exits e V R n i j w hw)

@[simp]
theorem mem_excluded_iff (t : Power R V n (e i) (e j)) :
    t ∈ excluded e V R n i j ↔ proj e V R n i j t = 0 := by
  rw [← ker_proj, LinearMap.mem_ker]

end
end TauCeti.Quadratic.Power
