/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Category.ModuleCat.FiniteGeneration
import TauCeti.Algebra.Category.ModuleCat.Lcomp

/-!
# Nonzero sections of cofiltered diagrams of vector spaces

For a cofiltered system of finite-dimensional vector spaces, a section can be nonzero at a
specified stage precisely when all transitions into that stage are nonzero. This allows one to
choose coherent vectors even in the absence of a first stage. We dualize the system using
`ModuleCat.lcompFunctor` and detect vanishing in the filtered colimit of the duals by
`CategoryTheory.Limits.IsColimit.exists_comp_map_eq_zero_of_finite`.
-/

open CategoryTheory Limits Opposite

universe u

/-- A cofiltered system of finite-dimensional vector spaces admits a compatible family nonzero
at `j` if and only if no transition into `j` is the zero map. -/
public theorem CategoryTheory.Functor.exists_section_ne_zero_iff_of_finite
    {K : Type u} [Field K] {J : Type u} [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ ModuleCat.{u} K) (hF : ∀ i, Module.Finite K (F.obj i)) (j : J) :
    (∃ x ∈ ModuleCat.sectionsSubmodule F, x j ≠ 0) ↔ ∀ (i : J) (f : i ⟶ j), F.map f ≠ 0 := by
  constructor
  · rintro ⟨x, hx, hn⟩ i f hf
    have he : F.map f (x i) = x j := hx f
    exact hn (by rw [← he, hf]; rfl)
  intro h
  let D := F.op ⋙ ModuleCat.lcompFunctor K K K
  let e (i : J) : D.obj (op i) ≃ₗ[K] Module.Dual K (F.obj i) :=
    ModuleCat.lcompObjEquiv K K K (F.obj i)
  have hn : colimit.ι D (op j) ≠ 0 := by
    have := hF j
    have : Module.Finite K (D.obj (op j)) := Module.Finite.equiv (e j).symm
    intro hz
    obtain ⟨i, f, hf⟩ := (colimit.isColimit D).exists_comp_map_eq_zero_of_finite
      (f := 𝟙 (D.obj (op j))) (by rw [Category.id_comp]; exact hz)
    rw [Category.id_comp] at hf
    apply h i.unop f.unop
    ext x
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro φ
    obtain ⟨ψ, rfl⟩ := (e j).surjective φ
    have he : e i.unop (D.map f ψ) x = e j ψ (F.map f.unop x) :=
      ModuleCat.lcompObjEquiv_map_apply K K K (F.map f.unop) ψ x
    rw [← he, hf]
    simp
  obtain ⟨φ, hφ⟩ := DFunLike.ne_iff.mp (fun h ↦ hn (ModuleCat.hom_ext h))
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one K hφ
  have (i : J) := hF i
  let x (i : J) := (Module.evalEquiv K (F.obj i)).symm
    (p ∘ₗ (colimit.ι D (op i)).hom ∘ₗ (e i).symm.toLinearMap)
  have eval (i : J) (ψ : D.obj (op i)) : e i ψ (x i) = p (colimit.ι D (op i) ψ) := by
    simp only [x, Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  refine ⟨x, ?_, fun hz ↦ one_ne_zero (hp.symm.trans ((eval j φ).symm.trans ?_))⟩
  · intro a b f
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro ψ
    obtain ⟨χ, rfl⟩ := (e b).surjective ψ
    have he : e a (D.map f.op χ) (x a) = e b χ (F.map f (x a)) :=
      ModuleCat.lcompObjEquiv_map_apply K K K (F.map f) χ (x a)
    rw [_root_.map_sub, sub_eq_zero]
    exact he.symm.trans <| (eval a _).trans <| (congrArg p
      (ConcreteCategory.congr_hom (colimit.w D f.op) χ)).trans (eval b χ).symm
  · rw [hz, map_zero]
