/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Multilinear maps on quotient modules

A multilinear map on finitely many modules descends to their quotients if it vanishes
whenever one argument belongs to the submodule being divided out. `MultilinearMap.liftQ`
constructs the descended map, characterized by evaluation on quotient classes.
This permits tensor constructions with different quotient modules in different slots.
-/

public section

namespace MultilinearMap

variable {R ι : Type*} [Ring R] [Finite ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  {P : Type*} [AddCommMonoid P] [Module R P]

/-- A multilinear map killing a submodule in each slot takes the same value on tuples
representing the same quotient classes. -/
theorem apply_eq_of_mkQ_eq (f : MultilinearMap (RingHom.id R) M P) (N : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ N i → f (Function.update m i x) = 0)
    {a b : ∀ i, M i} (h : ∀ i, (N i).mkQ (a i) = (N i).mkQ (b i)) : f a = f b := by
  classical
  let := Fintype.ofFinite ι
  have hab (i : ι) : a i - b i ∈ N i := (Submodule.Quotient.eq _).mp (h i)
  have heq : a = (a - b) + b := by simp
  rw [heq, f.map_add_univ, Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
    have hi' : (s.piecewise (a - b) b) i = a i - b i :=
      Finset.piecewise_eq_of_mem s (a - b) b hi
    simpa only [← hi', Function.update_eq_self] using
      hf (s.piecewise (a - b) b) i (a i - b i) (hab i)
  · simp

private theorem apply_update_out_eq (f : MultilinearMap (RingHom.id R) M P)
    (N : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ N i → f (Function.update m i x) = 0)
    [DecidableEq ι] (m : ∀ i, M i ⧸ N i) (i : ι) {z : M i ⧸ N i}
    (w : M i) (hw : (N i).mkQ w = z) :
    f (fun j ↦ (Function.update m i z j).out) =
      f (Function.update (fun j ↦ (m j).out) i w) := by
  apply f.apply_eq_of_mkQ_eq N hf
  intro j
  by_cases hj : j = i
  · subst j; simp [Submodule.Quotient.mk_out, hw]
  · simp [Function.update_of_ne hj]

/-- Descend a multilinear map to a family of quotient modules. The hypothesis requires
vanishing when any one coordinate belongs to its prescribed submodule. -/
noncomputable def liftQ (f : MultilinearMap (RingHom.id R) M P) (N : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ N i → f (Function.update m i x) = 0) :
    MultilinearMap (RingHom.id R) (fun i ↦ M i ⧸ N i) P where
  toFun m := f (fun i ↦ (m i).out)
  map_update_add' m i x y := by
    classical
    rw [apply_update_out_eq f N hf m i (x.out + y.out)
        (by simp [Submodule.Quotient.mk_out]), f.map_update_add,
      apply_update_out_eq f N hf m i x.out (Submodule.Quotient.mk_out x),
      apply_update_out_eq f N hf m i y.out (Submodule.Quotient.mk_out y)]
  map_update_smul' m i c x := by
    classical
    rw [apply_update_out_eq f N hf m i (c • x.out)
        (by simp [Submodule.Quotient.mk_out]), f.map_update_smul,
      apply_update_out_eq f N hf m i x.out (Submodule.Quotient.mk_out x)]

/-- Evaluation of the descended multilinear map on quotient classes. -/
@[simp]
theorem liftQ_apply (f : MultilinearMap (RingHom.id R) M P) (N : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ N i → f (Function.update m i x) = 0) (m : ∀ i, M i) :
    f.liftQ N hf (fun i ↦ Submodule.Quotient.mk (m i)) = f m := by
  dsimp only [liftQ]
  apply f.apply_eq_of_mkQ_eq N hf
  intro i
  exact Submodule.Quotient.mk_out _

/-- A descended multilinear map is uniquely determined by evaluation on quotient classes. -/
theorem liftQ_unique (f : MultilinearMap (RingHom.id R) M P) (N : ∀ i, Submodule R (M i))
    (hf : ∀ [DecidableEq ι] (m : ∀ i, M i) (i : ι) (x : M i),
      x ∈ N i → f (Function.update m i x) = 0)
    (g : MultilinearMap (RingHom.id R) (fun i ↦ M i ⧸ N i) P)
    (hg : g.compLinearMap (fun i ↦ (N i).mkQ) = f) : g = f.liftQ N hf := by
  apply compLinearMap_injective (fun i ↦ (N i).mkQ) (fun i ↦ (N i).mkQ_surjective)
  ext m
  simpa only [compLinearMap_apply, Submodule.mkQ_apply, liftQ_apply] using
    congrArg (fun h ↦ h m) hg


/-- Updating one coordinate of `f` by an element of `I • ⊤` lands in
`I • Submodule.span R (Set.range f)`. -/
theorem apply_update_mem_smul_span_range {R ι : Type*} [CommSemiring R] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {P : Type*} [AddCommMonoid P] [Module R P]
    (f : MultilinearMap (RingHom.id R) M P) (I : Ideal R) (m : ∀ i, M i) (i : ι) {x : M i}
    (hx : x ∈ I • (⊤ : Submodule R (M i))) :
    f (Function.update m i x) ∈ I • Submodule.span R (Set.range f) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) (fun y z hy hz ↦ ?_)
  · rw [f.map_update_smul]
    exact Submodule.smul_mem_smul hr (Submodule.subset_span ⟨_, rfl⟩)
  · rw [f.map_update_add]
    exact Submodule.add_mem _ hy hz

/-- If `a i - b i ∈ I • ⊤` for every `i`, then `f a - f b ∈ I • Submodule.span R (Set.range f)`. -/
theorem sub_mem_smul_span_range_of_sub_mem {R ι : Type*} [CommRing R] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {P : Type*} [AddCommGroup P] [Module R P]
    (f : MultilinearMap (RingHom.id R) M P) (I : Ideal R) {a b : ∀ i, M i}
    (h : ∀ i, a i - b i ∈ I • (⊤ : Submodule R (M i))) :
    f a - f b ∈ I • Submodule.span R (Set.range f) := by
  set S : Submodule R P := I • Submodule.span R (Set.range f)
  have hq : S.mkQ (f a) = S.mkQ (f b) := by
    refine MultilinearMap.apply_eq_of_mkQ_eq (S.mkQ.compMultilinearMap f)
      (fun i ↦ I • (⊤ : Submodule R (M i))) ?_ fun i ↦ (Submodule.Quotient.eq _).mpr (h i)
    intro _ m i x hx
    exact (Submodule.Quotient.mk_eq_zero S).mpr (f.apply_update_mem_smul_span_range I m i hx)
  exact (Submodule.Quotient.eq S).mp hq

end MultilinearMap
