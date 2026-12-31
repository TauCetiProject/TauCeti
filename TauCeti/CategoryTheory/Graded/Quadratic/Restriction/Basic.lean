/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Square

/-!
# Restriction of composable squares

An embedding of vertices selects a full subquiver. Between two retained endpoints,
inclusion keeps each path and projection discards paths through omitted vertices.
The space of quadratic relations restricts by inverse image, even for relations
involving several middle vertices.
-/

public section

open DirectSum TensorProduct

namespace TauCeti.Quadratic.Square

noncomputable section

variable {ι κ σ : Type*} (e : κ ↪ ι) (V : ι → ι → Type*)

/-- The arrows of the full subquiver along a vertex embedding. -/
abbrev restrictArrows (i j : κ) := V (e i) (e j)

variable (R : Type*) [CommSemiring R] [∀ i j, AddCommMonoid (V i j)]
  [∀ i j, Module R (V i j)] (i j : κ)

/-- Include length-two paths of the full subquiver. -/
def incl : Square R (restrictArrows e V) i j →ₗ[R] Square R V (e i) (e j) :=
  letI := Classical.typeDecidableEq ι
  letI := Classical.typeDecidableEq κ
  toModule R κ _ fun x => lof R ι (fun y => V y (e j) ⊗[R] V (e i) y) (e x)

/-- Keep precisely the components indexed by the smaller vertex set. -/
def proj : Square R V (e i) (e j) →ₗ[R] Square R (restrictArrows e V) i j where
  toFun := DFinsupp.comapDomain e e.injective
  map_add' := DFinsupp.comapDomain_add e e.injective
  map_smul' := DFinsupp.comapDomain_smul e e.injective

@[simp]
theorem proj_apply (t : Square R V (e i) (e j)) (x : κ) :
    proj e V R i j t x = t (e x) := by
  -- On the underlying DFinsupp of the direct sum, proj is comapDomain along e.
  rfl

@[simp]
theorem incl_path (x : κ) (a : V (e x) (e j)) (b : V (e i) (e x)) :
    incl e V R i j (path (V := restrictArrows e V) R x a b) = path R (e x) a b := by
  let _ := Classical.typeDecidableEq ι
  let _ := Classical.typeDecidableEq κ
  rw [incl, path_eq_lof, toModule_lof, path_eq_lof]

@[simp]
theorem proj_path (x : κ) (a : V (e x) (e j)) (b : V (e i) (e x)) :
    proj e V R i j (path R (e x) a b) = path (V := restrictArrows e V) R x a b := by
  classical
  apply DirectSum.ext
  intro y
  rw [proj_apply, path_eq_lof, path_eq_lof, lof_eq_of, lof_eq_of]
  by_cases h : y = x
  · subst y
    rw [of_eq_same, of_eq_same]
  rw [of_eq_of_ne _ _ _ (e.injective.ne h), of_eq_of_ne _ _ _ h]

@[simp]
theorem proj_path_of_notMem {x : ι} (hx : x ∉ Set.range e)
    (a : V x (e j)) (b : V (e i) x) :
    proj e V R i j (path R x a b) = 0 := by
  classical
  apply DirectSum.ext
  intro y
  rw [proj_apply, path_eq_lof, lof_eq_of, of_eq_of_ne _ _ _ (show e y ≠ x from
    fun h => hx ⟨y, h⟩), DirectSum.zero_apply]

@[simp]
theorem proj_comp_incl : proj e V R i j ∘ₗ incl e V R i j = LinearMap.id := by
  apply path_ext
  intro x a b
  rw [LinearMap.comp_apply, incl_path, proj_path, LinearMap.id_apply]

@[simp]
theorem proj_incl (t : Square R (restrictArrows e V) i j) :
    proj e V R i j (incl e V R i j t) = t :=
  DFunLike.congr_fun (proj_comp_incl e V R i j) t

@[simp]
theorem incl_apply (t : Square R (restrictArrows e V) i j) (x : κ) :
    incl e V R i j t (e x) = t x := by
  rw [← proj_apply e V R i j, proj_incl]

@[simp]
theorem incl_apply_of_notMem (t : Square R (restrictArrows e V) i j)
    {x : ι} (hx : x ∉ Set.range e) : incl e V R i j t x = 0 := by
  classical
  induction t using path_induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply]
  | pair y a b =>
    rw [incl_path, path_eq_lof, lof_eq_of, of_eq_of_ne _ _ _ (show x ≠ e y from
      fun h => hx ⟨y, h.symm⟩)]
  | add _ _ h₁ h₂ => rw [map_add, DirectSum.add_apply, h₁, h₂, add_zero]

theorem incl_injective : Function.Injective (incl e V R i j) :=
  Function.LeftInverse.injective (proj_incl e V R i j)

theorem proj_surjective : Function.Surjective (proj e V R i j) :=
  Function.RightInverse.surjective (proj_incl e V R i j)

/-- Paths through vertices outside the image, allowing arbitrary finite sums. -/
def excluded : Submodule R (Square R V (e i) (e j)) :=
  Submodule.span R {t | ∃ x ∉ Set.range e, ∃ (a : V x (e j)) (b : V (e i) x),
    path R x a b = t}

theorem path_mem_excluded {x : ι} (hx : x ∉ Set.range e)
    (a : V x (e j)) (b : V (e i) x) :
    path R x a b ∈ excluded e V R i j :=
  Submodule.subset_span ⟨x, hx, a, b, rfl⟩

/-- Decompose a square into its retained part and paths through omitted vertices. -/
theorem exists_eq_incl_proj_add (t : Square R V (e i) (e j)) :
    ∃ w ∈ excluded e V R i j, t = incl e V R i j (proj e V R i j t) + w := by
  induction t using path_induction_on with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | pair x a b =>
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      exact ⟨0, Submodule.zero_mem _, by rw [proj_path, incl_path, add_zero]⟩
    · exact ⟨_, path_mem_excluded e V R i j hx a b, by
        rw [proj_path_of_notMem e V R i j hx, map_zero, zero_add]⟩
  | add x y hx hy =>
    obtain ⟨z, hz, h⟩ := hx
    obtain ⟨w, hw, h'⟩ := hy
    exact ⟨z + w, Submodule.add_mem _ hz hw, by
      rw [map_add, map_add, add_add_add_comm, ← h, ← h']⟩

/-- The kernel of projection is spanned by paths through omitted middle vertices. -/
theorem ker_proj : LinearMap.ker (proj e V R i j) = excluded e V R i j := by
  refine le_antisymm (fun t ht => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨w, hw, h⟩ := exists_eq_incl_proj_add e V R i j t
    rw [LinearMap.mem_ker.mp ht, map_zero, zero_add] at h
    exact h.symm ▸ hw
  · rintro _ ⟨x, hx, a, b, rfl⟩
    exact proj_path_of_notMem e V R i j hx a b

/-- A square is supported on omitted vertices exactly when its projection vanishes. -/
@[simp]
theorem mem_excluded_iff (t : Square R V (e i) (e j)) :
    t ∈ excluded e V R i j ↔ proj e V R i j t = 0 := by
  rw [← ker_proj, LinearMap.mem_ker]

variable (f : σ ↪ κ) (u v : σ)

theorem incl_trans :
    incl (f.trans e) V R u v =
      incl e V R (f u) (f v) ∘ₗ incl f (restrictArrows e V) R u v := by
  apply path_ext
  intro x a b
  erw [LinearMap.comp_apply, incl_path, incl_path, incl_path]
  -- The composite embedding acts by function composition.
  rfl

theorem proj_trans :
    proj (f.trans e) V R u v =
      proj f (restrictArrows e V) R u v ∘ₗ proj e V R (f u) (f v) := by
  ext t x
  -- Unfold `Embedding.trans` and `restrictArrows` to match both the component
  -- index (f.trans e) x = e (f x) and the types of the squares.
  erw [LinearMap.comp_apply, proj_apply, proj_apply, proj_apply]

/-- Taking the inverse image of the relations in two stages gives the same
submodule as restriction along the composite embedding. -/
theorem comap_incl_trans (N : Submodule R (Square R V (e (f u)) (e (f v)))) :
    N.comap (incl (f.trans e) V R u v) =
      (N.comap (incl e V R (f u) (f v))).comap (incl f (restrictArrows e V) R u v) := by
  rw [incl_trans]
  exact Submodule.comap_comp _ _ _

variable {R V} {P : Type*} [AddCommMonoid P] [Module R P]
  (m : ∀ x, V x (e j) →ₗ[R] V (e i) x →ₗ[R] P)

/-- Restrict the family of products, keeping the entire degree-two target. -/
def restrictProduct (x : κ) :
    restrictArrows e V x j →ₗ[R] restrictArrows e V i x →ₗ[R] P := m (e x)

@[simp]
theorem restrictProduct_apply (x : κ) : restrictProduct e i j m x = m (e x) := (rfl)

theorem lift_restrictProduct :
    lift (restrictProduct e i j m) = lift m ∘ₗ incl e V R i j := by
  apply path_ext
  intro x a b
  rw [lift_path, LinearMap.comp_apply, incl_path, lift_path, restrictProduct_apply]

/-- Relations of the restricted product are the inverse image of the ambient relations. -/
theorem relations_restrictProduct :
    relations (restrictProduct e i j m) = (relations m).comap (incl e V R i j) := by
  rw [relations_eq_ker, lift_restrictProduct, LinearMap.ker_comp, relations_eq_ker]

end

end TauCeti.Quadratic.Square
