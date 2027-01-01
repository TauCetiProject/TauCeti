/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Pi

/-!
# Grading a product of modules by a degree on its index set

Let `V i` be modules indexed by `i : ι`, and `d : ι → κ` a degree function. The families
`x : ∀ i, V i` supported on the fibre `d⁻¹ {k}` form a submodule `TauCeti.piDegreePiece R V d k`.
When `d` takes finitely many values, every family is the sum of its restrictions to the fibres,
so these submodules form an internal direct sum (`TauCeti.isInternal_piDegreePiece`). For any
decomposition, the part of degree `k` of a family keeps its values at the indices of degree `k`
and replaces the other values by zero (`TauCeti.coe_decompose_piDegreePiece_apply`).

The chains of a Morse complex, families indexed by the critical points and graded by Morse index,
are the motivating example.

## Main definitions and results

* `TauCeti.piDegreePiece`: the families supported on the indices of a given degree.
* `TauCeti.bijective_restrict_piMap_piDegreePiece_iff`: linear maps applied index by index are
  bijective on the piece of degree `k` exactly when they are bijective at the indices of degree
  `k`.
* `TauCeti.isInternal_piDegreePiece`: for a degree function with finite range, these pieces form
  an internal direct sum.
* `TauCeti.coe_decompose_piDegreePiece_apply`: the coordinates of the parts of a family.
-/

public section

open scoped DirectSum

namespace TauCeti

variable {R ι κ : Type*} [Semiring R] {V : ι → Type*} [∀ i, AddCommMonoid (V i)]
  [∀ i, Module R (V i)]

variable (R V) in
/-- The families `x : ∀ i, V i` supported on the indices `i` of degree `d i = k`. -/
def piDegreePiece (d : ι → κ) (k : κ) : Submodule R (∀ i, V i) :=
  Submodule.pi {i | d i ≠ k} fun _ ↦ ⊥

/-- A family lies in the piece of degree `k` exactly when it vanishes at every index whose degree
is not `k`. -/
theorem mem_piDegreePiece_iff {d : ι → κ} {k : κ} {x : ∀ i, V i} :
    x ∈ piDegreePiece R V d k ↔ ∀ i, d i ≠ k → x i = 0 := by
  simp only [piDegreePiece, Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot]

/-- A family supported at the single index `i` lies in the piece of the degree of `i`. -/
theorem single_mem_piDegreePiece [DecidableEq ι] (d : ι → κ) (i : ι) (v : V i) :
    Pi.single i v ∈ piDegreePiece R V d (d i) :=
  mem_piDegreePiece_iff.2 fun _ hj ↦ Pi.single_eq_of_ne (fun hji ↦ hj (congrArg d hji)) v

/-- A family supported at the single index `i`, with a nonzero value there, lies in the piece of
degree `k` exactly when `i` has degree `k`. -/
theorem single_mem_piDegreePiece_iff [DecidableEq ι] {d : ι → κ} {i : ι} {k : κ} {v : V i}
    (hv : v ≠ 0) : Pi.single i v ∈ piDegreePiece R V d k ↔ d i = k := by
  refine ⟨fun h ↦ by_contra fun hik ↦ hv ?_, fun h ↦ h ▸ single_mem_piDegreePiece d i v⟩
  simpa using mem_piDegreePiece_iff.1 h i hik

section PiMap

variable {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- Applying linear maps index by index preserves the piece of every degree. -/
theorem piMap_mem_piDegreePiece (g : ∀ i, V i →ₗ[R] W i) {d : ι → κ} {k : κ} {x : ∀ i, V i}
    (hx : x ∈ piDegreePiece R V d k) : LinearMap.piMap g x ∈ piDegreePiece R W d k :=
  mem_piDegreePiece_iff.2 fun i hi ↦ by
    rw [LinearMap.coe_piMap, Pi.map_apply, mem_piDegreePiece_iff.1 hx i hi, map_zero]

/-- **Applying linear maps index by index is bijective on the piece of degree `k`** exactly when
the maps at the indices of degree `k` are bijective: a family supported at a single index of degree
`k` is an arbitrary element of the module at that index. -/
theorem bijective_restrict_piMap_piDegreePiece_iff (g : ∀ i, V i →ₗ[R] W i) {d : ι → κ}
    {k : κ} :
    Function.Bijective ((LinearMap.piMap g).restrict (p := piDegreePiece R V d k)
        (q := piDegreePiece R W d k) fun _ ↦ piMap_mem_piDegreePiece g) ↔
      ∀ i, d i = k → Function.Bijective (g i) := by
  classical
  constructor
  · rintro ⟨hinj, hsurj⟩ i rfl
    refine ⟨fun v w hvw ↦ ?_, fun φ ↦ ?_⟩
    · have := @hinj ⟨_, single_mem_piDegreePiece d i v⟩ ⟨_, single_mem_piDegreePiece d i w⟩
        (Subtype.ext (funext fun j ↦ ?_))
      · simpa using congrArg (fun x : piDegreePiece R V d (d i) ↦ (x : ∀ i, V i) i) this
      · by_cases hj : j = i
        · subst hj
          simpa using hvw
        · simp [Pi.single_eq_of_ne hj]
    · obtain ⟨a, ha⟩ := hsurj ⟨_, single_mem_piDegreePiece d i φ⟩
      exact ⟨(a : ∀ i, V i) i,
        by simpa using congrArg (fun x : piDegreePiece R W d (d i) ↦ (x : ∀ i, W i) i) ha⟩
  · intro hg
    refine ⟨fun a b hab ↦ Subtype.ext (funext fun i ↦ ?_), fun c ↦ ?_⟩
    · by_cases hi : d i = k
      · exact (hg i hi).1
          (by simpa using congrArg (fun x : piDegreePiece R W d k ↦ (x : ∀ i, W i) i) hab)
      · rw [mem_piDegreePiece_iff.1 a.property i hi, mem_piDegreePiece_iff.1 b.property i hi]
    · refine ⟨⟨fun i ↦ if hi : d i = k then Function.surjInv (hg i hi).2 ((c : ∀ i, W i) i)
          else 0, mem_piDegreePiece_iff.2 fun i hi ↦ dite_eq_right hi⟩,
        Subtype.ext (funext fun i ↦ ?_)⟩
      by_cases hi : d i = k
      · simp [hi, Function.surjInv_eq]
      · simp [hi, mem_piDegreePiece_iff.1 c.property i hi]

end PiMap

variable [DecidableEq κ]

/-- The restriction of a family to the indices of degree `k`, for `k` in a finite set `s`. -/
private noncomputable def piDegreeDecompose (d : ι → κ) (s : Finset κ) :
    (∀ i, V i) →ₗ[R] ⨁ k, piDegreePiece R V d k :=
  DFinsupp.lmk s ∘ₗ LinearMap.pi fun k ↦
    LinearMap.codRestrict _ (LinearMap.pi fun i ↦ if d i = k then LinearMap.proj i else 0)
      fun x ↦ mem_piDegreePiece_iff.2 fun i hi ↦ by
        rw [LinearMap.pi_apply, ite_eq_right hi, LinearMap.zero_apply]

private theorem support_piDegreeDecompose_subset (d : ι → κ) (s : Finset κ) (x : ∀ i, V i)
    [∀ k (y : piDegreePiece R V d k), Decidable (y ≠ 0)] :
    (piDegreeDecompose (R := R) d s x).support ⊆ s := by
  rw [piDegreeDecompose, LinearMap.comp_apply, DFinsupp.lmk_apply]
  exact DFinsupp.support_mk_subset

private theorem coe_piDegreeDecompose_apply {d : ι → κ} {s : Finset κ} (hs : ∀ i, d i ∈ s)
    (x : ∀ i, V i) (k : κ) (i : ι) :
    (piDegreeDecompose (R := R) d s x k : ∀ i, V i) i = if d i = k then x i else 0 := by
  rw [piDegreeDecompose, LinearMap.comp_apply, DFinsupp.lmk_apply, DFinsupp.mk_apply]
  by_cases hk : k ∈ s
  · simp only [hk, ↓reduceDIte, LinearMap.pi_apply, LinearMap.codRestrict_apply]
    split_ifs <;> rfl
  · simp only [hk, ↓reduceDIte]
    split_ifs with h
    · exact absurd (h ▸ hs i) hk
    · rfl

/-- **A degree function with finite range grades a product of modules.** The families supported
on the fibres of `d` form an internal direct sum. -/
theorem isInternal_piDegreePiece {d : ι → κ} (hd : (Set.range d).Finite) :
    DirectSum.IsInternal (piDegreePiece R V d) := by
  classical
  have hs : ∀ i, d i ∈ hd.toFinset := fun i ↦ hd.mem_toFinset.2 ⟨i, rfl⟩
  have h₁ : DirectSum.coeLinearMap (piDegreePiece R V d) ∘ₗ piDegreeDecompose d hd.toFinset =
      LinearMap.id := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rw [LinearMap.comp_apply, DirectSum.coeLinearMap_eq_dfinsuppSum,
      DFinsupp.sum_of_support_subset (support_piDegreeDecompose_subset d _ x)
        fun _ _ ↦ ZeroMemClass.coe_zero _, Finset.sum_apply]
    simp only [coe_piDegreeDecompose_apply hs]
    simp only [Finset.sum_ite_eq, hs i, ↓reduceIte, LinearMap.id_apply]
  have h₂ : piDegreeDecompose d hd.toFinset ∘ₗ DirectSum.coeLinearMap (piDegreePiece R V d) =
      LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun k ↦ LinearMap.ext fun ⟨x, hx⟩ ↦
      DFinsupp.ext fun m ↦ Subtype.ext (funext fun i ↦ ?_)
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
    rw [coe_piDegreeDecompose_apply hs]
    by_cases hm : m = k
    · subst hm
      rw [DirectSum.lof_apply]
      split_ifs with h
      · rfl
      · exact (mem_piDegreePiece_iff.1 hx i h).symm
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm]
      split_ifs with h
      · exact mem_piDegreePiece_iff.1 hx i (h ▸ hm)
      · rfl
  let := DirectSum.Decomposition.ofLinearMap _ _ h₁ h₂
  exact DirectSum.Decomposition.isInternal _

/-- **The parts of a family.** For any decomposition of a product of modules into the pieces of a
degree function, the part of degree `k` of a family keeps its value at an index of degree `k` and
replaces the other values by zero. -/
@[simp]
theorem coe_decompose_piDegreePiece_apply {d : ι → κ}
    [DirectSum.Decomposition (piDegreePiece R V d)] (x : ∀ i, V i) (k : κ) (i : ι) :
    (DirectSum.decompose (piDegreePiece R V d) x k : ∀ i, V i) i =
      if d i = k then x i else 0 := by
  classical
  have hmem (m : κ) (hm : d i ≠ m) :
      (DirectSum.decompose (piDegreePiece R V d) x m : ∀ i, V i) i = 0 :=
    mem_piDegreePiece_iff.1 (DirectSum.decompose (piDegreePiece R V d) x m).property i hm
  split_ifs with h
  · subst h
    have hsum := congr_fun (DirectSum.sum_support_decompose (piDegreePiece R V d) x) i
    rw [Finset.sum_apply] at hsum
    rw [← hsum]
    by_cases hi : d i ∈ (DirectSum.decompose (piDegreePiece R V d) x).support
    · exact (Finset.sum_eq_single_of_mem _ hi fun m _ hm ↦ hmem m (Ne.symm hm)).symm
    · rw [DFinsupp.notMem_support_iff.1 hi, Finset.sum_eq_zero fun m hm ↦
        hmem m fun h ↦ hi (h ▸ hm)]
      rfl
  · exact hmem k h

end TauCeti
