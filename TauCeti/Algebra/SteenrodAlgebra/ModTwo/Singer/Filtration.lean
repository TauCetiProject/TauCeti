/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Submodule
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Graded
public import TauCeti.Algebra.SteenrodAlgebra.Singer.Filtration
import TauCeti.Algebra.Module.ZMod.CompatibleSMul

/-!
# The extended power filtration of the Singer construction at the prime 2

Let `M` be a graded module over the mod 2 Steenrod algebra `A`. The subgroup `F n` of the Singer
construction `R₊(M)` spanned by the terms `x^r ⊗ a` with `a` homogeneous and `|a| - n ≤ r`
(`TauCeti.SingerModule.filtration`) is a graded `A`-submodule. Hence `R₊(M)` is the colimit of the
graded `A`-modules `F n`. If `M` is bounded below, so is every `F n`, although `R₊(M)` is not unless
`M = 0`, and if `M` is moreover finite in each degree, so is every `F n`.

## Main definitions

* `TauCeti.SingerModule.ModTwo.filtrationSubmodule`: the `A`-submodule `F n`.
* `TauCeti.SingerModule.ModTwo.filteredObj`: the graded module `R₊(M)`, filtered by the graded
  `A`-modules `F n`.
* `TauCeti.SingerModule.ModTwo.filteredFunctor`: the filtered Singer construction as a
  functor in `M`.

## Main results

* `TauCeti.SingerModule.ModTwo.smul_mem_filtration`: the filtration is stable under `A`.
* `TauCeti.SingerModule.ModTwo.filteredObjIsColimit`: `R₊(M)` is the colimit of the `F n`.
* `TauCeti.SingerModule.ModTwo.filteredObj_piece_eq_bot`,
  `TauCeti.SingerModule.ModTwo.finite_filteredObj_piece`: boundedness and finiteness.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909.
-/

public section

noncomputable section

open CategoryTheory Limits DirectSum

universe v

namespace TauCeti.SingerModule.ModTwo

open ModTwoSteenrodAlgebra

section Stable

variable {M : Type*} [AddCommGroup M] [Module ModTwoSteenrodAlgebra M] {ℳ : ℤ → AddSubgroup M}
  {n : ℤ}

/-- The squares map the terms which span a step of the filtration into that step. In Singer's
formula for `Sq^s (x^r ⊗ a)`, the term `x^(r + s - j) ⊗ Sq^j a` occurs for `2 j ≤ s` only, so the
exponent grows at least as much as the degree of the second factor. -/
private theorem steenrodSq_smul_single_mem_filtration
    (hℳ : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e, steenrodSq i • a ∈ ℳ (e + i)) (s : ℕ) {r e : ℤ}
    (hr : 1 * (e - n) ≤ r) {a : M} (ha : a ∈ ℳ e) :
    steenrodSq s • single r a ∈ filtration ℳ 1 n := by
  rw [steenrodSq_smul_single]
  refine sum_mem fun j hj ↦ zsmul_mem (single_mem_filtration ?_ (hℳ j e a ha)) _
  have := Finset.mem_range.1 hj
  lia

/-- **The extended power filtration is stable** under the mod 2 Steenrod algebra, if `Sq^i` raises
degrees in `M` by `i`. -/
theorem smul_mem_filtration
    (hℳ : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e, steenrodSq i • a ∈ ℳ (e + i))
    (θ : ModTwoSteenrodAlgebra) {v : SingerModule M} (hv : v ∈ filtration ℳ 1 n) :
    θ • v ∈ filtration ℳ 1 n := by
  refine (filtration ℳ 1 n).smul_mem_of_mem_adjoin_zmod (fun θ hθ w hw ↦ ?_)
    (adjoin_range_steenrodSq ▸ Algebra.mem_top) hv
  rw [← DistribSMul.toAddMonoidHom_apply]
  refine map_mem_of_mem_filtration _ (fun r e hr a ha ↦ ?_) hw
  rw [DistribSMul.toAddMonoidHom_apply]
  obtain ⟨s, rfl⟩ := hθ
  exact steenrodSq_smul_single_mem_filtration hℳ s hr ha

end Stable

variable (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading)

/-- The step `n` of the extended power filtration of the Singer construction of a graded module, as
a submodule: it is spanned by the terms `x^r ⊗ a` with `a` homogeneous and `|a| - n ≤ r`. -/
def filtrationSubmodule (n : ℤ) : Submodule ModTwoSteenrodAlgebra (gradedObj M) where
  __ := filtration (fun d ↦ (M.grading.piece d).toAddSubgroup) 1 n
  smul_mem' θ _ := smul_mem_filtration (steenrodSq_smul_mem_piece M) θ

variable {M} in
/-- The elements of `filtrationSubmodule M n` are those of `TauCeti.SingerModule.filtration`. -/
@[simp]
theorem mem_filtrationSubmodule_iff {n : ℤ} {v : SingerModule M} : v ∈ filtrationSubmodule M n ↔
    v ∈ filtration (fun d ↦ (M.grading.piece d).toAddSubgroup) 1 n :=
  Iff.rfl

/-- The submodules `filtrationSubmodule M n` increase with `n`. -/
theorem monotone_filtrationSubmodule : Monotone (filtrationSubmodule M) := fun _ _ h _ hv ↦
  mem_filtrationSubmodule_iff.2 <|
    monotone_filtration zero_le_one h (mem_filtrationSubmodule_iff.1 hv)

/-- The submodules `filtrationSubmodule M n` are homogeneous. -/
theorem isHomogeneous_filtrationSubmodule (n : ℤ) :
    SetLike.IsHomogeneous (gradedObj M).grading.piece (filtrationSubmodule M n) :=
  (isHomogeneous_gradedObj_iff _).2 fun d _ hv ↦ mem_filtrationSubmodule_iff.2 <|
    isHomogeneous_filtration d (mem_filtrationSubmodule_iff.1 hv)

/-- The submodules `filtrationSubmodule M n` exhaust the Singer construction. -/
theorem iSup_filtrationSubmodule : ⨆ n, filtrationSubmodule M n = ⊤ :=
  top_unique fun v _ ↦ have ⟨n, hn⟩ := exists_natCast_mem_filtration zero_lt_one v
    Submodule.mem_iSup_of_mem (n : ℤ) (mem_filtrationSubmodule_iff.2 hn)

variable {M} in
/-- The map of Singer constructions induced by a graded map preserves the filtration. -/
theorem map_mem_filtrationSubmodule {N : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading}
    (f : M ⟶ N) {n : ℤ} {v : SingerModule M} (hv : v ∈ filtrationSubmodule M n) :
    map f.hom v ∈ filtrationSubmodule N n := by
  rw [mem_filtrationSubmodule_iff] at hv ⊢
  rw [coe_map]
  exact mapAddHom_mem_filtration (fun _ _ ↦ GradedModuleCat.map_mem f) hv

/-- The Singer construction of a graded module, filtered by the graded modules
`filtrationSubmodule M n`. -/
abbrev filteredObj : FilteredObject (GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) ℤ :=
  (gradedObj M).submoduleFilteredObj (monotone_filtrationSubmodule M)
    (isHomogeneous_filtrationSubmodule M)

variable {M} in
/-- An element of the step `n` has degree `d` if and only if it has degree `d` in the Singer
construction. -/
theorem mem_filteredObj_piece_iff {n d : ℤ} {v : filtrationSubmodule M n} :
    v ∈ ((filteredObj M).filtration.obj n).grading.piece d ↔
      v.val ∈ SingerModule.grading (fun d ↦ (M.grading.piece d).toAddSubgroup) d :=
  ((gradedObj M).grading.mem_submodule_piece (filtrationSubmodule M n)
    (isHomogeneous_filtrationSubmodule M n)).trans mem_gradedObj_piece_iff

/-- **The Singer construction is the colimit of its extended power filtration**, as a graded module
over the mod 2 Steenrod algebra. -/
def filteredObjIsColimit : IsColimit (Cocone.mk (gradedObj M) (filteredObj M).filtration.ι) :=
  (gradedObj M).submoduleFilteredObjIsColimit _ _ (iSup_filtrationSubmodule M)

/-- The Singer construction with its extended power filtration, as a functor on graded modules over
the mod 2 Steenrod algebra. -/
@[expose, implicit_reducible]
def filteredFunctor : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading ⥤
    FilteredObject (GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) ℤ where
  obj := filteredObj
  map {M N} f := GradedModuleCat.submoduleFilteredHom (M := gradedObj M) (N := gradedObj N) _ _ _ _
    (gradedFunctor.map f) fun _ _ hv ↦ map_mem_filtrationSubmodule f hv
  map_id M := FilteredObject.hom_ext <|
    (GradedModuleCat.submoduleFilteredHom_hom _ _ _ _ _ _).trans (gradedFunctor.map_id M)
  map_comp f g := FilteredObject.hom_ext <|
    (GradedModuleCat.submoduleFilteredHom_hom _ _ _ _ _ _).trans <|
      (gradedFunctor.map_comp f g).trans <| .symm <| congrArg₂ (· ≫ ·)
        (GradedModuleCat.submoduleFilteredHom_hom _ _ _ _ _ _)
        (GradedModuleCat.submoduleFilteredHom_hom _ _ _ _ _ _)

@[simp]
theorem filteredFunctor_obj : filteredFunctor.obj M = filteredObj M :=
  rfl

variable {M}

/-- The map underlying the filtered map induced by `f` is the map of Singer constructions induced
by `f`. -/
@[simp]
theorem filteredFunctor_map_hom {N : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading}
    (f : M ⟶ N) : (filteredFunctor.map f).hom = gradedFunctor.map f :=
  GradedModuleCat.submoduleFilteredHom_hom _ _ _ _ _ _

/-- On every step of the filtration, the map induced by `f` has the same values as the map of Singer
constructions induced by `f`. For the reason given at
`TauCeti.GradedModuleCat.coe_submoduleFilteredHom_natTrans_app_hom_apply`, this is not a simp
lemma. -/
theorem coe_filteredFunctor_map_natTrans_app_hom_apply
    {N : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading} (f : M ⟶ N) (n : ℤ)
    (v : filtrationSubmodule M n) :
    (((filteredFunctor.map f).natTrans.app n).hom v : filtrationSubmodule N n).val =
      map f.hom v.val :=
  GradedModuleCat.coe_submoduleFilteredHom_natTrans_app_hom_apply _ _ _ _ _ _ n v

variable {b : ℤ} (hb : ∀ e < b, M.grading.piece e = ⊥)
include hb

/-- If `M` vanishes in degrees below `b`, then the step `n` of the extended power filtration
vanishes in degrees below `1 + 2 b - n`. -/
theorem filteredObj_piece_eq_bot {n d : ℤ} (hd : d < 1 + 2 * b - n) :
    ((filteredObj M).filtration.obj n).grading.piece d = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ Subtype.ext ?_
  exact eq_zero_of_mem_filtration_of_mem_grading zero_le_one (b := b) (n := n) (d := d)
    (fun e he ↦ by simp [hb e he]) (by lia) (mem_filtrationSubmodule_iff.1 v.property)
    (mem_filteredObj_piece_iff.1 hv)

/-- If `M` is bounded below and finite in each degree, then every step of the extended power
filtration is finite in each degree. -/
theorem finite_filteredObj_piece [∀ e, Module.Finite (ZMod 2) (M.grading.piece e)]
    (n d : ℤ) : Module.Finite (ZMod 2) (((filteredObj M).filtration.obj n).grading.piece d) := by
  have (e : ℤ) : Finite (M.grading.piece e) := Module.finite_of_finite (ZMod 2)
  have h := finite_filtration_inter_grading (ℳ := fun e ↦ (M.grading.piece e).toAddSubgroup)
    zero_le_one (b := b) (fun e he ↦ by simp [hb e he]) (fun e ↦ by simp [Set.toFinite]) n d
  have : Finite (((filteredObj M).filtration.obj n).grading.piece d) :=
    (gradedObj M).grading.finite_submodule_piece_of_finite_inter
      (isHomogeneous_filtrationSubmodule M n) <| h.subset fun _ hv ↦
        ⟨mem_filtrationSubmodule_iff.1 hv.1, mem_gradedObj_piece_iff.1 hv.2⟩
  exact .of_finite

end TauCeti.SingerModule.ModTwo
