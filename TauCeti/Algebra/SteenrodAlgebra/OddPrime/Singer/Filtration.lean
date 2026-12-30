/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Submodule
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Graded
public import TauCeti.Algebra.SteenrodAlgebra.Singer.Filtration
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Module.ZMod.CompatibleSMul

/-!
# The extended power filtration of the Singer construction at an odd prime

Let `p` be an odd prime and `M` a graded module over the mod `p` Steenrod algebra `A`. The subgroup
`F n` of the Singer construction `R₊(M)` spanned by the terms `t_r ⊗ a` with `a` homogeneous and
`(p - 1) (|a| - n) ≤ r` (`TauCeti.SingerModule.filtration`) is a graded `A`-submodule. Hence `R₊(M)`
is the colimit of the graded `A`-modules `F n`. If `M` is bounded below, so is every `F n`, although
`R₊(M)` is not unless `M = 0`, and if `M` is moreover finite in each degree, so is every `F n`.

## Main definitions

* `TauCeti.SingerModule.OddPrime.filtrationSubmodule`: the `A`-submodule `F n`.
* `TauCeti.SingerModule.OddPrime.filtrationFunctor`: the diagram of the graded `A`-modules `F n`.
* `TauCeti.SingerModule.OddPrime.filtrationCocone`: the cocone given by the inclusions
  `F n ⟶ R₊(M)`.
* `TauCeti.SingerModule.OddPrime.filtrationMap`: the map of filtrations induced by a graded map.

## Main results

* `TauCeti.SingerModule.OddPrime.smul_mem_filtration`: the filtration is stable under `A`.
* `TauCeti.SingerModule.OddPrime.filtrationCoconeIsColimit`: `R₊(M)` is the colimit of the `F n`.
* `TauCeti.SingerModule.OddPrime.filtrationFunctor_obj_piece_eq_bot`,
  `TauCeti.SingerModule.OddPrime.finite_filtrationFunctor_obj_piece`: boundedness and finiteness.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909.
-/

public section

noncomputable section

open CategoryTheory Limits DirectSum

universe v

namespace TauCeti.SingerModule.OddPrime

open OddPrimeSteenrodAlgebra

variable {p : ℕ} [Fact p.Prime]

section Stable

variable {M : Type*} [AddCommGroup M] [Module (OddPrimeSteenrodAlgebra p) M]
  {ℳ : ℤ → AddSubgroup M} {n : ℤ}

variable (p) in
private theorem prime_sub_one_pos : (0 : ℤ) < p - 1 := by
  have := (Fact.out : p.Prime).two_le
  lia

/-- The Bockstein `β` maps the terms which span a step of the filtration into that step: it raises
the exponent of `t_r` and does not change the second factor. -/
private theorem bockstein_smul_single_mem_filtration {t e : ℤ} (ht : (p - 1) * (e - n) ≤ t)
    {a : M} (ha : a ∈ ℳ e) :
    (bockstein : OddPrimeSteenrodAlgebra p) • single t a ∈ filtration ℳ (p - 1) n := by
  obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' t
  · simp
  · rw [bockstein_smul_single_two_mul_add_one]
    exact neg_mem (single_mem_filtration (by lia) ha)

omit [Fact p.Prime] in
/-- The inequality behind the stability of the filtration under the reduced powers. In Singer's
formula for `P^s`, a term with second factor `P^j a` occurs for `p j ≤ s` only. -/
private theorem prime_sub_one_mul_le {s j : ℕ} (hj : j ∈ Finset.range (s / p + 1)) :
    ((p : ℤ) - 1) * j ≤ s - j := by
  have h : p * j ≤ s := (Nat.mul_le_mul_left p (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans
    (Nat.mul_div_le s p)
  have : (p : ℤ) * j ≤ s := mod_cast h
  linarith

/-- The reduced powers map the terms which span a step of the filtration into that step. -/
private theorem reducedPower_smul_single_mem_filtration
    (hβ : ∀ e, ∀ a ∈ ℳ e, (bockstein : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 1))
    (hP : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e,
      (reducedPower i : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 2 * ((p - 1) * i))) (s : ℕ)
    {t e : ℤ} (ht : (p - 1) * (e - n) ≤ t) {a : M} (ha : a ∈ ℳ e) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • single t a ∈ filtration ℳ (p - 1) n := by
  have hp := prime_sub_one_pos p
  obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' t
  · rcases s with - | s
    · simpa using single_mem_filtration ht ha
    rw [reducedPower_succ_smul_single_two_mul]
    refine add_mem (sum_mem fun j hj ↦ zsmul_mem (single_mem_filtration ?_ (hP j e a ha)) _)
      (sum_mem fun j hj ↦ zsmul_mem (single_mem_filtration ?_ (hβ _ _ (hP j e a ha))) _)
    · have h := mul_le_mul_of_nonneg_left (prime_sub_one_mul_le hj) hp.le
      push_cast at h
      linarith
    · have h := mul_le_mul_of_nonneg_left (prime_sub_one_mul_le hj) hp.le
      linarith
  · rw [reducedPower_smul_single_two_mul_add_one]
    refine sum_mem fun j hj ↦ zsmul_mem (single_mem_filtration ?_ (hP j e a ha)) _
    have h := mul_le_mul_of_nonneg_left (prime_sub_one_mul_le hj) hp.le
    linarith

/-- **The extended power filtration is stable** under the mod `p` Steenrod algebra, if `β` raises
degrees in `M` by one and `P^i` raises them by `2 (p - 1) i`. -/
theorem smul_mem_filtration
    (hβ : ∀ e, ∀ a ∈ ℳ e, (bockstein : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 1))
    (hP : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e,
      (reducedPower i : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 2 * ((p - 1) * i)))
    (θ : OddPrimeSteenrodAlgebra p) {v : SingerModule M} (hv : v ∈ filtration ℳ (p - 1) n) :
    θ • v ∈ filtration ℳ (p - 1) n := by
  refine (filtration ℳ (p - 1) n).smul_mem_of_mem_adjoin_zmod (fun θ hθ w hw ↦ ?_)
    (adjoin_insert_bockstein_range_reducedPower ▸ Algebra.mem_top) hv
  rw [← DistribSMul.toAddMonoidHom_apply]
  refine map_mem_of_mem_filtration _ (fun t e ht a ha ↦ ?_) hw
  rw [DistribSMul.toAddMonoidHom_apply]
  obtain rfl | ⟨s, rfl⟩ := hθ
  · exact bockstein_smul_single_mem_filtration ht ha
  · exact reducedPower_smul_single_mem_filtration hβ hP s ht ha

end Stable

variable (M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p))

/-- The step `n` of the extended power filtration of the Singer construction of a graded module, as
a submodule: it is spanned by the terms `t_r ⊗ a` with `a` homogeneous and
`(p - 1) (|a| - n) ≤ r`. -/
def filtrationSubmodule (n : ℤ) : Submodule (OddPrimeSteenrodAlgebra p) (gradedObj M) where
  __ := filtration (fun d ↦ (M.grading.piece d).toAddSubgroup) (p - 1) n
  smul_mem' θ _ := smul_mem_filtration (bockstein_smul_mem_piece M)
    (reducedPower_smul_mem_piece M) θ

variable {M} in
/-- The elements of `filtrationSubmodule M n` are those of `TauCeti.SingerModule.filtration`. -/
@[simp]
theorem mem_filtrationSubmodule_iff {n : ℤ} {v : SingerModule M} : v ∈ filtrationSubmodule M n ↔
    v ∈ filtration (fun d ↦ (M.grading.piece d).toAddSubgroup) (p - 1) n :=
  Iff.rfl

/-- The submodules `filtrationSubmodule M n` increase with `n`. -/
theorem monotone_filtrationSubmodule : Monotone (filtrationSubmodule M) := fun _ _ h _ hv ↦
  mem_filtrationSubmodule_iff.2 <|
    monotone_filtration (prime_sub_one_pos p).le h (mem_filtrationSubmodule_iff.1 hv)

/-- The submodules `filtrationSubmodule M n` are homogeneous. -/
theorem isHomogeneous_filtrationSubmodule (n : ℤ) :
    SetLike.IsHomogeneous (gradedObj M).grading.piece (filtrationSubmodule M n) :=
  (isHomogeneous_gradedObj_iff _).2 fun d _ hv ↦ mem_filtrationSubmodule_iff.2 <|
    isHomogeneous_filtration d (mem_filtrationSubmodule_iff.1 hv)

/-- The submodules `filtrationSubmodule M n` exhaust the Singer construction. -/
theorem iSup_filtrationSubmodule : ⨆ n, filtrationSubmodule M n = ⊤ :=
  top_unique fun v _ ↦ have ⟨n, hn⟩ := exists_natCast_mem_filtration (prime_sub_one_pos p) v
    Submodule.mem_iSup_of_mem (n : ℤ) (mem_filtrationSubmodule_iff.2 hn)

variable {M} in
/-- The map of Singer constructions induced by a graded map preserves the filtration. -/
theorem map_mem_filtrationSubmodule {N : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)}
    (f : M ⟶ N) {n : ℤ} {v : SingerModule M} (hv : v ∈ filtrationSubmodule M n) :
    map f.hom v ∈ filtrationSubmodule N n := by
  rw [mem_filtrationSubmodule_iff] at hv ⊢
  rw [coe_map]
  exact mapAddHom_mem_filtration (fun _ _ ↦ GradedModuleCat.map_mem f) hv

/-- The diagram of graded modules given by the submodules `filtrationSubmodule M n` and their
inclusions. -/
abbrev filtrationFunctor : ℤ ⥤ GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p) :=
  (gradedObj M).submoduleFunctor (monotone_filtrationSubmodule M)
    (isHomogeneous_filtrationSubmodule M)

variable {M} in
/-- An element of the step `n` has degree `d` if and only if it has degree `d` in the Singer
construction. -/
theorem mem_filtrationFunctor_obj_piece_iff {n d : ℤ} {v : filtrationSubmodule M n} :
    v ∈ ((filtrationFunctor M).obj n).grading.piece d ↔
      v.val ∈ SingerModule.grading (fun d ↦ (M.grading.piece d).toAddSubgroup) d :=
  ((gradedObj M).grading.mem_submodule_piece (filtrationSubmodule M n)
    (isHomogeneous_filtrationSubmodule M n)).trans mem_gradedObj_piece_iff

/-- The inclusions of the steps of the extended power filtration into the Singer construction, as a
cocone. -/
abbrev filtrationCocone : Cocone (filtrationFunctor M) :=
  (gradedObj M).submoduleCocone (monotone_filtrationSubmodule M)
    (isHomogeneous_filtrationSubmodule M)

/-- **The Singer construction is the colimit of its extended power filtration**, as a graded module
over the mod `p` Steenrod algebra. -/
def filtrationCoconeIsColimit : IsColimit (filtrationCocone M) :=
  (gradedObj M).submoduleCoconeIsColimit _ _ (iSup_filtrationSubmodule M)

variable {M}

/-- The map between the extended power filtrations of the Singer constructions of `M` and `N`
induced by a graded map `M ⟶ N`. -/
abbrev filtrationMap {N : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)} (f : M ⟶ N) :
    filtrationFunctor M ⟶ filtrationFunctor N :=
  GradedModuleCat.submoduleFunctorMap (M := gradedObj M) (N := gradedObj N) _ _ _ _
    ((gradedFunctor p).map f) fun _ _ hv ↦ map_mem_filtrationSubmodule f hv

/-- The inclusions of the steps of the extended power filtration into the Singer construction are
natural in the graded module. -/
@[reassoc]
theorem filtrationMap_app_comp_ι {N : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)}
    (f : M ⟶ N) (n : ℤ) : (filtrationMap f).app n ≫ (filtrationCocone N).ι.app n =
      (filtrationCocone M).ι.app n ≫ (gradedFunctor p).map f :=
  GradedModuleCat.submoduleFunctorMap_app_comp_submoduleι _ _ _ _ _ _ n

variable (M) in
/-- The identity of `M` induces the identity of the extended power filtration. -/
theorem filtrationMap_id : filtrationMap (𝟙 M) = 𝟙 (filtrationFunctor M) := by
  simp only [filtrationMap, (gradedFunctor p).map_id]
  exact GradedModuleCat.submoduleFunctorMap_id _ _ _

/-- `filtrationMap` is compatible with composition. -/
theorem filtrationMap_comp {N P : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)}
    (f : M ⟶ N) (g : N ⟶ P) : filtrationMap (f ≫ g) = filtrationMap f ≫ filtrationMap g := by
  simp only [filtrationMap, (gradedFunctor p).map_comp]
  exact GradedModuleCat.submoduleFunctorMap_comp _ _ _ _ _ _ _ _ _ _ _

variable {b : ℤ} (hb : ∀ e < b, M.grading.piece e = ⊥)
include hb

/-- If `M` vanishes in degrees below `b`, then the step `n` of the extended power filtration
vanishes in degrees below `1 + b + (p - 1) (b - n)`. -/
theorem filtrationFunctor_obj_piece_eq_bot {n d : ℤ} (hd : d < 1 + b + (p - 1) * (b - n)) :
    ((filtrationFunctor M).obj n).grading.piece d = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ Subtype.ext ?_
  exact eq_zero_of_mem_filtration_of_mem_grading (prime_sub_one_pos p).le (b := b) (n := n) (d := d)
    (fun e he ↦ by simp [hb e he]) hd (mem_filtrationSubmodule_iff.1 v.property)
    (mem_filtrationFunctor_obj_piece_iff.1 hv)

/-- If `M` is bounded below and finite in each degree, then every step of the extended power
filtration is finite in each degree. -/
theorem finite_filtrationFunctor_obj_piece [∀ e, Module.Finite (ZMod p) (M.grading.piece e)]
    (n d : ℤ) : Module.Finite (ZMod p) (((filtrationFunctor M).obj n).grading.piece d) := by
  have (e : ℤ) : Finite (M.grading.piece e) := Module.finite_of_finite (ZMod p)
  have h := finite_filtration_inter_grading (ℳ := fun e ↦ (M.grading.piece e).toAddSubgroup)
    (prime_sub_one_pos p).le (b := b) (fun e he ↦ by simp [hb e he])
    (fun e ↦ by simp [Set.toFinite]) n d
  have : Finite (((filtrationFunctor M).obj n).grading.piece d) :=
    (gradedObj M).grading.finite_submodule_piece_of_finite_inter
      (isHomogeneous_filtrationSubmodule M n) <| h.subset fun _ hv ↦
        ⟨mem_filtrationSubmodule_iff.1 hv.1, mem_gradedObj_piece_iff.1 hv.2⟩
  exact .of_finite

end TauCeti.SingerModule.OddPrime
