/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Basic

/-!
# Graphs and bands as sections and sectors

Let `D` be a subset of `α ^ n`. When the functions of a stack over `D` are restrictions of functions
on `α ^ n`, its ambient cells can be described without mentioning the subtype `D`. A section is the
graph over `D` of one of the functions. For a stack of at most two functions, a sector is a *band*:
the set of points over `D` whose distinguished coordinate lies strictly between a lower and an upper
bound, each of which may be absent.

## Main declarations

* `Set.image_cylinder_sectionSet_domRestrict`: a section is a graph.
* `Set.image_cylinder_sectorSet_domRestrict_zero`,
  `Set.image_cylinder_sectorSet_domRestrict_one`,
  `Set.image_cylinder_sectorSet_domRestrict_pair`: the sectors that are bands with only an upper
  bound, only a lower bound, and both bounds. The band without bounds is
  `TauCeti.image_cylinder_sectorSet_eq_setOf_tail_mem_of_eq_zero`.
* `Set.exists_setOf_band_eq_image_cylinder_sectorSet`: every band whose lower bound is smaller than
  its upper bound is a sector of a stack formed by its bounds.
* `Set.exists_continuous_setOf_band_eq_image_cylinder_sectorSet`: if the bounds are continuous on
  the base, then so are the functions of that stack.
* `Set.image_tail_graph`, `Set.image_tail_band`: a graph projects onto its base, and so does a band
  whose lower bound is smaller than its upper bound, over a nonempty dense linear order without
  endpoints.
* `Set.image_comp_addNat_succ`: the projection forgetting the first `n + 1` coordinates, as a
  composition.
* `Set.image_comp_succ_graph`, `Set.image_comp_cons_band`: the images of a graph and of a band under
  projections to some of the coordinates.
-/

public section

open TauCeti

namespace Set

variable {α : Type*} {n k d : ℕ}

/-- A section of a stack of functions restricted to `D` is the graph over `D` of its function. -/
theorem image_cylinder_sectionSet_domRestrict (D : Set (Fin n → α))
    (f : Fin k → (Fin n → α) → α) (i : Fin k) :
    cylinder D '' sectionSet (fun i ↦ D.domRestrict (f i)) i =
      {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ x 0 = f i (Fin.tail x)} := by
  ext x
  rw [mem_image_cylinder]
  simp [eq_comm]

/-- Forgetting the first `n + 1` coordinates amounts to forgetting coordinate `0` and then the first
`n` of the remaining coordinates. -/
theorem image_comp_addNat_succ {m : ℕ} (C : Set (Fin (m + (n + 1)) → α)) :
    (fun z ↦ z ∘ (Fin.addNat · (n + 1))) '' C =
      (fun z : Fin (m + n) → α ↦ z ∘ (Fin.addNat · n)) '' (Fin.tail '' C) := by
  rw [image_image]
  refine image_congr fun z _ ↦ funext fun i ↦ ?_
  have hi : i.addNat (n + 1) = (i.addNat n).succ := Fin.ext (by simp [add_assoc])
  -- `Fin.tail` is stated for tuples of length `m + n + 1`, which is `m + (n + 1)` by definition.
  have htail (w : Fin (m + n + 1) → α) (j : Fin (m + n)) : w j.succ = Fin.tail w j := by
    rw [Fin.tail_def]
  exact (congrArg z hi).trans (htail z _)

/-- The graph of a function over `D` projects onto `D`. -/
@[simp]
theorem image_tail_graph (D : Set (Fin n → α)) (f : (Fin n → α) → α) :
    Fin.tail '' {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ x 0 = f (Fin.tail x)} = D := by
  rw [← image_cylinder_sectionSet_domRestrict D (fun _ : Fin 1 ↦ f) 0, image_tail_image_cylinder,
    fst_image_sectionSet, Subtype.coe_image_univ]

/-- Coordinate `0` of a graph is determined by the others, so the projections of a graph and of
its base to coordinates of the base agree. -/
theorem image_comp_succ_graph (D : Set (Fin n → α)) (f : (Fin n → α) → α)
    (ι : Fin d → Fin n) :
    (fun x : Fin (n + 1) → α ↦ x ∘ Fin.succ ∘ ι) '' {x | Fin.tail x ∈ D ∧ x 0 = f (Fin.tail x)} =
      (fun x ↦ x ∘ ι) '' D := by
  simpa only [image_image, Fin.tail_def, Function.comp_def] using
    congrArg (image fun x : Fin n → α ↦ x ∘ ι) (image_tail_graph D f)

/-- If `g` is a left inverse on `D` of the projection to the coordinates `ι`, then the projection of
a band over `D` that also keeps the height is the band over the projection of `D` whose bounds are
composed with `g`. -/
theorem image_comp_cons_band [LT α] (D : Set (Fin n → α)) (l u : Option ((Fin n → α) → α))
    {ι : Fin d → Fin n} {g : (Fin d → α) → Fin n → α} (hg : LeftInvOn g (fun x ↦ x ∘ ι) D) :
    (fun x : Fin (n + 1) → α ↦ x ∘ (Fin.cons 0 (Fin.succ ∘ ι) : Fin (d + 1) → Fin (n + 1))) ''
        {x | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧ ∀ f ∈ u, x 0 < f (Fin.tail x)} =
      {y : Fin (d + 1) → α | Fin.tail y ∈ (fun x ↦ x ∘ ι) '' D ∧
        (∀ f ∈ l.map (· ∘ g), f (Fin.tail y) < y 0) ∧
          ∀ f ∈ u.map (· ∘ g), y 0 < f (Fin.tail y)} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∘ Fin.succ ∘ ι = Fin.tail x ∘ ι := by ext; simp [Fin.tail]
    simp only [Fin.comp_cons, hx']
    exact ⟨⟨_, hx.1, by simp⟩, by simpa [hg.eq hx.1] using hx.2⟩
  · rintro ⟨⟨x, hx, hxy⟩, hy⟩
    simp only at hxy
    refine ⟨Fin.cons (y 0) x, ⟨by simpa, by simpa [← hxy, hg.eq hx] using hy⟩, ?_⟩
    have hx' : (Fin.cons (y 0) x : Fin (n + 1) → α) ∘ Fin.succ ∘ ι = Fin.tail y := by
      rw [← hxy]; ext; simp
    simp only [Fin.comp_cons, Fin.cons_zero, hx', Fin.cons_self_tail]

variable [LinearOrder α]

/-- The lower sector of a single function `g` restricted to `D` is the band over `D` below `g`. -/
theorem image_cylinder_sectorSet_domRestrict_zero (D : Set (Fin n → α)) (g : (Fin n → α) → α) :
    cylinder D '' sectorSet (fun _ : Fin 1 ↦ D.domRestrict g) 0 =
      {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ x 0 < g (Fin.tail x)} := by
  ext x
  rw [mem_image_cylinder]
  simp

/-- The upper sector of a single function `f` restricted to `D` is the band over `D` above `f`. -/
theorem image_cylinder_sectorSet_domRestrict_one (D : Set (Fin n → α)) (f : (Fin n → α) → α) :
    cylinder D '' sectorSet (fun _ : Fin 1 ↦ D.domRestrict f) 1 =
      {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ f (Fin.tail x) < x 0} := by
  ext x
  rw [mem_image_cylinder]
  simp

/-- The middle sector of two functions `f` and `g` restricted to `D` is the band over `D` between
`f` and `g`. -/
theorem image_cylinder_sectorSet_domRestrict_pair (D : Set (Fin n → α))
    (f g : (Fin n → α) → α) :
    cylinder D '' sectorSet ![D.domRestrict f, D.domRestrict g] 1 =
      {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ f (Fin.tail x) < x 0 ∧ x 0 < g (Fin.tail x)} := by
  ext x
  rw [mem_image_cylinder]
  simp [Fin.forall_fin_two, and_left_comm]

variable (D : Set (Fin n → α)) {l u : Option ((Fin n → α) → α)}

/-- A band over `D` whose lower bound is smaller than its upper bound on `D`, where either bound may
be absent, is a sector of a pointwise strictly ordered stack over `D` whose functions are the
restrictions of the bounds. -/
theorem exists_setOf_band_eq_image_cylinder_sectorSet
    (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) :
    ∃ (k : ℕ) (θ : Fin k → D → α) (j : Fin (k + 1)), (∀ x, StrictMono fun i ↦ θ i x) ∧
      (∀ i, ∃ f, (f ∈ l ∨ f ∈ u) ∧ θ i = D.domRestrict f) ∧
      {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
        ∀ g ∈ u, x 0 < g (Fin.tail x)} = cylinder D '' sectorSet θ j := by
  cases l with
  | none =>
    cases u with
    | none =>
      refine ⟨0, Fin.elim0, 0, fun x ↦ Subsingleton.strictMono _, fun i ↦ i.elim0, ?_⟩
      simp [range_cylinder]
    | some g =>
      refine ⟨1, fun _ ↦ D.domRestrict g, 0, fun x ↦ Subsingleton.strictMono _,
        fun i ↦ ⟨g, .inr rfl, rfl⟩, ?_⟩
      simp [image_cylinder_sectorSet_domRestrict_zero]
  | some f =>
    cases u with
    | none =>
      refine ⟨1, fun _ ↦ D.domRestrict f, 1, fun x ↦ Subsingleton.strictMono _,
        fun i ↦ ⟨f, .inl rfl, rfl⟩, ?_⟩
      simp [image_cylinder_sectorSet_domRestrict_one]
    | some g =>
      refine ⟨2, ![D.domRestrict f, D.domRestrict g], 1, fun x ↦ ?_, ?_, ?_⟩
      · simpa [Fin.strictMono_iff_lt_succ] using hlu f rfl g rfl x.val x.property
      · simp [Fin.forall_fin_two]
      · simp [image_cylinder_sectorSet_domRestrict_pair]

/-- A band over `D` whose lower bound is smaller than its upper bound on `D`, where either bound may
be absent and the bounds are continuous on `D`, is a sector of a continuous, pointwise strictly
ordered stack over `D`. -/
theorem exists_continuous_setOf_band_eq_image_cylinder_sectorSet [TopologicalSpace α]
    (hl : ∀ f ∈ l, ContinuousOn f D) (hu : ∀ g ∈ u, ContinuousOn g D)
    (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) :
    ∃ (k : ℕ) (θ : Fin k → D → α) (j : Fin (k + 1)), (∀ i, Continuous (θ i)) ∧
      (∀ x, StrictMono fun i ↦ θ i x) ∧
      {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
        ∀ g ∈ u, x 0 < g (Fin.tail x)} = cylinder D '' sectorSet θ j := by
  obtain ⟨k, θ, j, hθ, hf, h⟩ := D.exists_setOf_band_eq_image_cylinder_sectorSet hlu
  refine ⟨k, θ, j, fun i ↦ ?_, hθ, h⟩
  obtain ⟨f, hf, hi⟩ := hf i
  rw [hi]
  exact (hf.elim (hl f) (hu f)).domRestrict

/-- Over a nonempty dense linear order without endpoints, a band over `D` whose lower bound is
smaller than its upper bound on `D`, where either bound may be absent, projects onto `D`. -/
theorem image_tail_band [Nonempty α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) :
    Fin.tail '' {x : Fin (n + 1) → α | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
      ∀ g ∈ u, x 0 < g (Fin.tail x)} = D := by
  obtain ⟨k, θ, j, hθ, -, h⟩ := D.exists_setOf_band_eq_image_cylinder_sectorSet hlu
  rw [h, image_tail_of_mem_stackCells hθ (image_cylinder_sectorSet_mem_stackCells j)]

end Set
