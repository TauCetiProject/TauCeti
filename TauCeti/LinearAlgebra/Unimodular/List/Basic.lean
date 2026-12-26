/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.Data.List.Perm.Basic

/-!
# Unimodular lists of vectors

A finite sequence of vectors `v₁, …, v_p` of a module `M` over a ring `R` is *unimodular* when it is
a basis of a free direct summand of `M`, equivalently when there are linear functionals dual to it.
For `p = 1` this is `Module.IsUnimodular`. Over a ring which need not be commutative, the unimodular
sequences in `Rⁿ` are the rows of the matrices with a right inverse; the matrices with a left
inverse, `TauCeti.unimodularFrames`, are obtained in the same way from the module of columns over
the opposite ring.

`TauCeti.IsUnimodularList R l` is defined for lists, by recursion: the first vector has a linear
functional which takes the value `1` on it and vanishes on the others, and the remaining vectors
form a unimodular list. This triangular condition is equivalent to the existence of a dual system
of functionals (`TauCeti.isUnimodularList_iff_exists_dual`), does not depend on the
order of the list (`TauCeti.isUnimodularList_perm`), and suits arguments that add one vector at a
time.

## Main definitions

* `TauCeti.IsUnimodularList R l`: the list `l` of vectors is unimodular.

## Main results

* `TauCeti.isUnimodularList_iff_exists_dual`: a list is unimodular exactly when it has a dual system
  of linear functionals.
* `TauCeti.IsUnimodularList.sublist`, `TauCeti.isUnimodularList_perm`: unimodularity passes to
  sublists and does not depend on the order.
* `TauCeti.isUnimodularList_map_equiv`: it is invariant under linear equivalences.
* `TauCeti.isUnimodularList_cons_iff_map`: **splitting off a vector.** If `M = R v ⊕ N`, then
  `v, l` is unimodular in `M` exactly when the image of `l` in `N ≅ M ⧸ R v` is.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  2.4 (unimodular sequences).
-/

public section

namespace TauCeti

variable (R : Type*) [Ring R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- A list of vectors is **unimodular** when it is a basis of a free direct summand. The definition
is recursive: some linear functional takes the value `1` on the first vector and `0` on the others,
which again form a unimodular list. -/
def IsUnimodularList : List M → Prop
  | [] => True
  | v :: l => (∃ f : M →ₗ[R] R, f v = 1 ∧ ∀ x ∈ l, f x = 0) ∧ IsUnimodularList l

@[simp]
theorem isUnimodularList_nil : IsUnimodularList R ([] : List M) := by
  simp [IsUnimodularList]

variable {R}

theorem isUnimodularList_cons {v : M} {l : List M} :
    IsUnimodularList R (v :: l) ↔
      (∃ f : M →ₗ[R] R, f v = 1 ∧ ∀ x ∈ l, f x = 0) ∧ IsUnimodularList R l := by
  simp [IsUnimodularList]

/-- A list with one vector is unimodular exactly when the vector is. -/
@[simp]
theorem isUnimodularList_singleton {v : M} :
    IsUnimodularList R [v] ↔ Module.IsUnimodular R v := by
  simp [isUnimodularList_cons, Module.isUnimodular_iff]

/-- **Unimodular lists are those with a dual system**: a list `l` is unimodular exactly when there
are linear functionals `f i` with `f i l[j] = 1` for `i = j` and `0` otherwise. -/
theorem isUnimodularList_iff_exists_dual {l : List M} :
    IsUnimodularList R l ↔
      ∃ f : Fin l.length → M →ₗ[R] R, ∀ i j : Fin l.length, f i l[j] = if i = j then 1 else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [isUnimodularList_cons, ih]
    refine ⟨fun ⟨⟨f, hv, hf⟩, g, hg⟩ ↦ ⟨Fin.cons f fun i ↦ g i - f.smulRight (g i v),
      fun i j ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨⟨f 0, ?_, fun x hx ↦ ?_⟩, fun i ↦ f i.succ, fun i j ↦ ?_⟩⟩
    · cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp_all [eq_comm (a := (0 : Fin _))]
    · simpa using hf 0 0
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      simpa [eq_comm (a := (0 : Fin _))] using hf 0 (Fin.succ ⟨j, hj⟩)
    · simpa using hf i.succ j.succ

/-- A sublist of a unimodular list is unimodular. -/
theorem IsUnimodularList.sublist {l l' : List M} (h : IsUnimodularList R l) (hl : l'.Sublist l) :
    IsUnimodularList R l' := by
  induction hl with
  | slnil => exact h
  | cons v _ ih => exact ih (isUnimodularList_cons.1 h).2
  | cons_cons v hs ih =>
    obtain ⟨⟨f, hv, hf⟩, h⟩ := isUnimodularList_cons.1 h
    exact isUnimodularList_cons.2 ⟨⟨f, hv, fun x hx ↦ hf x (hs.subset hx)⟩, ih h⟩

private theorem IsUnimodularList.perm {l l' : List M} (h : IsUnimodularList R l) (hl : l.Perm l') :
    IsUnimodularList R l' := by
  induction hl with
  | nil => exact h
  | cons v hs ih =>
    obtain ⟨⟨f, hv, hf⟩, h⟩ := isUnimodularList_cons.1 h
    exact isUnimodularList_cons.2 ⟨⟨f, hv, fun x hx ↦ hf x (hs.mem_iff.2 hx)⟩, ih h⟩
  | swap v w l =>
    obtain ⟨⟨f, hw, hf⟩, h⟩ := isUnimodularList_cons.1 h
    obtain ⟨⟨g, hv, hg⟩, h⟩ := isUnimodularList_cons.1 h
    have hfv : f v = 0 := hf v (by simp)
    have hfl (x) (hx : x ∈ l) : f x = 0 := hf x (by simp [hx])
    -- correct the functional `g` of `v` by a multiple of `f` to make it vanish on `w`
    refine isUnimodularList_cons.2 ⟨⟨g - f.smulRight (g w), by simp [hv, hfv], fun x hx ↦ ?_⟩,
      isUnimodularList_cons.2 ⟨⟨f, hw, hfl⟩, h⟩⟩
    obtain rfl | hx := List.mem_cons.1 hx
    · simp [hw]
    · simp [hfl x hx, hg x hx]
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

/-- Unimodularity of a list does not depend on the order of its vectors. -/
theorem isUnimodularList_perm {l l' : List M} (hl : l.Perm l') :
    IsUnimodularList R l ↔ IsUnimodularList R l' :=
  ⟨fun h ↦ h.perm hl, fun h ↦ h.perm hl.symm⟩

/-- A list whose image under a linear map is unimodular is unimodular. -/
theorem IsUnimodularList.of_map (φ : M →ₗ[R] N) {l : List M}
    (h : IsUnimodularList R (l.map φ)) : IsUnimodularList R l := by
  induction l with
  | nil => exact isUnimodularList_nil R
  | cons v l ih =>
    obtain ⟨⟨f, hv, hf⟩, h⟩ := isUnimodularList_cons.1 h
    exact isUnimodularList_cons.2 ⟨⟨f ∘ₗ φ, by simpa using hv,
      fun x hx ↦ by simpa using hf _ (List.mem_map_of_mem hx)⟩, ih h⟩

/-- Unimodularity of a list is invariant under linear equivalences. -/
@[simp]
theorem isUnimodularList_map_equiv (e : M ≃ₗ[R] N) {l : List M} :
    IsUnimodularList R (l.map e) ↔ IsUnimodularList R l :=
  ⟨fun h ↦ h.of_map e.toLinearMap,
    fun h ↦ .of_map e.symm.toLinearMap (by simpa [Function.comp_def] using h)⟩

/-- Over the zero ring every list is unimodular. -/
theorem isUnimodularList_of_subsingleton [Subsingleton R] (l : List M) : IsUnimodularList R l := by
  induction l with
  | nil => exact isUnimodularList_nil R
  | cons v l ih =>
    exact isUnimodularList_cons.2 ⟨⟨0, Subsingleton.elim _ _, fun _ _ ↦ rfl⟩, ih⟩

/-- A functional on `M` can be replaced on a list with unimodular image in `N` by the pullback of a
functional on `N`. -/
private theorem IsUnimodularList.exists_apply_eq (φ : M →ₗ[R] N) (h : M →ₗ[R] R) {l : List M}
    (hl : IsUnimodularList R (l.map φ)) : ∃ g : N →ₗ[R] R, ∀ x ∈ l, g (φ x) = h x := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons v l ih =>
    obtain ⟨⟨f, hv, hf⟩, hl⟩ := isUnimodularList_cons.1 hl
    obtain ⟨g, hg⟩ := ih hl
    refine ⟨g + f.smulRight (h v - g (φ v)), fun x hx ↦ ?_⟩
    obtain rfl | hx := List.mem_cons.1 hx
    · simp [hv]
    · simp [hf _ (List.mem_map_of_mem hx), hg x hx]

/-- **Splitting off a vector from a unimodular list.** Let `h : M → R`, `φ : M → N` and `ι : N → M`
satisfy `h v = 1`, `φ v = 0` and `x = h x • v + ι (φ x)` for every `x`, so that `M` is the direct
sum of `R v` and `ι (φ M)`. Then `v, l` is unimodular in `M` exactly when the image of `l` in `N`
is. The main example is a decomposition `M = R v ⊕ N` with its projections and inclusion. For
`N = M` and `ι = id` this says that `l` may be changed by multiples of `v`. -/
theorem isUnimodularList_cons_iff_map {v : M} (h : M →ₗ[R] R) (φ : M →ₗ[R] N) (ι : N →ₗ[R] M)
    (hv : h v = 1) (hφ : φ v = 0) (hι : ∀ x, h x • v + ι (φ x) = x) {l : List M} :
    IsUnimodularList R (v :: l) ↔ IsUnimodularList R (l.map φ) := by
  refine ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩
  · induction l with
    | nil => exact isUnimodularList_nil R
    | cons x l ih =>
      have hs : (v :: l).Sublist (v :: x :: l) := (List.sublist_cons_self x l).cons_cons v
      refine isUnimodularList_cons.2 ⟨?_, ih (hl.sublist hs)⟩
      -- a functional vanishing at `v` factors through `φ`
      obtain ⟨⟨f, hx, hf⟩, -⟩ :=
        isUnimodularList_cons.1 ((isUnimodularList_perm (List.Perm.swap x v l)).1 hl)
      have hfφ (y : M) : f (ι (φ y)) = f y := by
        conv_rhs => rw [← hι y, map_add, map_smul, hf v (by simp), smul_zero, zero_add]
      refine ⟨f ∘ₗ ι, by simp [hfφ, hx], fun y hy ↦ ?_⟩
      obtain ⟨y, hyl, rfl⟩ := List.mem_map.1 hy
      simp [hfφ, hf y (by simp [hyl])]
  · obtain ⟨g, hg⟩ := hl.exists_apply_eq φ h
    exact isUnimodularList_cons.2
      ⟨⟨h - g ∘ₗ φ, by simp [hv, hφ], fun x hx ↦ by simp [hg x hx]⟩, hl.of_map φ⟩

end TauCeti
