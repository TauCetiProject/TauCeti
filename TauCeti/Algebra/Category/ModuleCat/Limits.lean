/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.LinearAlgebra.Pi.Telescope
public import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Limits of modules

A submodule of the point of a limit cone in `ModuleCat R` on which every leg vanishes is zero, by
the uniqueness part of the universal property. So if two ring elements act in the same way on every
module of a diagram, they act in the same way on its limit. No existence or preservation of limits
is assumed, and the index category is arbitrary.

## Main declarations

* `TauCeti.ModuleCat.eq_of_isLimit`: the legs of a limiting cone distinguish elements.
* `TauCeti.ModuleCat.smul_eq_smul_of_isLimit`: two ring elements which act in the same way on every
  module of a diagram act in the same way on its limit. The dual statement for colimits is
  `TauCeti.ModuleCat.smul_eq_smul_of_isColimit`.
* `CategoryTheory.Limits.IsLimit.bijective_seqTelescope`: over a commutative ring, the sequence
  telescope is bijective on a limit when it is bijective on every object of the diagram.
-/

public section

universe v u

open CategoryTheory Limits _root_.ModuleCat

namespace TauCeti.ModuleCat

variable {R : Type u} [Ring R]

/-- The projections of a limiting cone of modules distinguish elements of its vertex. -/
theorem eq_of_isLimit {J : Type*} [Category* J] {F : J ⥤ ModuleCat.{v} R}
    {c : Cone F} (hc : IsLimit c) {x y : c.pt}
    (h : ∀ j, (c.π.app j).hom x = (c.π.app j).hom y) : x = y := by
  let N := Submodule.span R ({x - y} : Set c.pt)
  have hN (j : J) : N ≤ LinearMap.ker (c.π.app j).hom := by
    refine Submodule.span_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact LinearMap.mem_ker.mpr (by rw [map_sub, h j, sub_self])
  have h0 : ofHom N.subtype = 0 := hc.hom_ext fun j ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rw [zero_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    exact LinearMap.mem_ker.mp (hN j z.property)
  let z : N := ⟨x - y, Submodule.subset_span (Set.mem_singleton _)⟩
  have hz := congrArg (fun f ↦ f.hom z) h0
  rw [ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply] at hz
  exact sub_eq_zero.mp hz

/-- If two ring elements act in the same way on every module of a diagram, they act in the same way
on its limit. -/
theorem smul_eq_smul_of_isLimit {J : Type*} [Category* J] {F : J ⥤ ModuleCat.{v} R}
    {c : Cone F} (hc : IsLimit c) {a b : R} (h : ∀ j (x : F.obj j), a • x = b • x)
    (y : c.pt) : a • y = b • y := by
  apply eq_of_isLimit hc
  intro j
  rw [map_smul, map_smul, h j]

end TauCeti.ModuleCat

section

open TauCeti

universe w t

variable {R : Type u} [CommRing R] {J : Type v} [Category.{w} J]
  {F : J ⥤ ModuleCat.{t} R}

/-- The nth coordinate of the inverse telescope gives a cone on the sequence module. -/
private noncomputable def inverseTelescopeCone {c : Cone F} {a : ℕ → R}
    (b : ∀ j, Function.Bijective (seqTelescope (F.obj j) a)) (n : ℕ) : Cone F := by
  let inv (j : J) := (LinearEquiv.ofBijective (seqTelescope (F.obj j) a) (b j)).symm
  let p (j : J) : (ℕ → c.pt) →ₗ[R] (ℕ → F.obj j) := (c.π.app j).hom.compLeft ℕ
  exact
    { pt := ModuleCat.of R (ℕ → c.pt)
      π :=
        { app := fun j ↦ ModuleCat.ofHom
            ((LinearMap.proj n).comp ((inv j).toLinearMap.comp (p j)))
          naturality := fun i j g ↦ by
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
              LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, Functor.const_obj_map]
            rw [ModuleCat.hom_id (M := ModuleCat.of R (ℕ → c.pt)), LinearMap.id_apply]
            have hn : p j x = fun k ↦ (F.map g).hom (p i x k) :=
              funext fun k ↦ by simpa [p] using c.π.naturality_apply g (x k)
            rw [hn]
            have h : Function.Semiconj ((F.map g).hom.compLeft ℕ)
                (seqTelescope (F.obj i) a) (seqTelescope (F.obj j) a) :=
              LinearMap.congr_fun (compLeft_comp_seqTelescope a (F.map g).hom)
            have hi := h.inverses_right
              (LinearEquiv.ofBijective _ (b i)).apply_symm_apply
              (LinearEquiv.ofBijective _ (b j)).symm_apply_apply
            exact (congrFun (hi (p i x)) n).symm } }

/-- The projection of the coordinate cone evaluates the inverse telescope at `n`. -/
private lemma inverseTelescopeCone_π_app_apply {c : Cone F} {a : ℕ → R}
    (b : ∀ j, Function.Bijective (seqTelescope (F.obj j) a)) (n : ℕ) (j : J) (x : ℕ → c.pt) :
    ((inverseTelescopeCone (c := c) b n).π.app j).hom x =
      (LinearEquiv.ofBijective _ (b j)).symm ((c.π.app j).hom.compLeft ℕ x) n :=
  -- The cone leg is the composite of the pointwise projection, inverse and evaluation.
  rfl

/-- The sequence telescope is bijective on a limit if it is bijective on each diagram object. -/
theorem CategoryTheory.Limits.IsLimit.bijective_seqTelescope {c : Cone F} (hc : IsLimit c)
    {a : ℕ → R} (b : ∀ j, Function.Bijective (seqTelescope (F.obj j) a)) :
    Function.Bijective (seqTelescope c.pt a) := by
  let inv (j : J) := (LinearEquiv.ofBijective (seqTelescope (F.obj j) a)
    (b j)).symm
  let d (n : ℕ) := inverseTelescopeCone (c := c) b n
  let lift (n : ℕ) : (ℕ → c.pt) →ₗ[R] c.pt := (hc.lift (d n)).hom
  let y (x : ℕ → c.pt) (n : ℕ) := lift n x
  have hp (j : J) (x : ℕ → c.pt) (n : ℕ) :
      (c.π.app j).hom (y x n) = inv j ((c.π.app j).hom.compLeft ℕ x) n := by
    have fac := congrArg (fun f ↦ f.hom) (hc.fac (d n) j)
    rw [ModuleCat.hom_comp] at fac
    refine (LinearMap.comp_apply (σ₁₃ := RingHom.id R) (c.π.app j).hom (lift n) x).symm.trans ?_
    exact (LinearMap.congr_fun fac x).trans (inverseTelescopeCone_π_app_apply (c := c) b n j x)
  have ht (j : J) (x : ℕ → c.pt) :
      (c.π.app j).hom.compLeft ℕ (seqTelescope c.pt a x) =
        seqTelescope (F.obj j) a ((c.π.app j).hom.compLeft ℕ x) :=
    LinearMap.congr_fun (compLeft_comp_seqTelescope a (c.π.app j).hom) x
  constructor
  · intro x z hxz
    funext n
    apply TauCeti.ModuleCat.eq_of_isLimit hc
    intro j
    have e := (b j).1 ((ht j x).symm.trans
      ((congrArg ((c.π.app j).hom.compLeft ℕ) hxz).trans (ht j z)))
    exact congrFun e n
  · intro x
    refine ⟨y x, funext fun n ↦ TauCeti.ModuleCat.eq_of_isLimit hc fun j ↦ ?_⟩
    refine (congrFun (ht j (y x)) n).trans ?_
    refine (congrArg (fun w ↦ seqTelescope (F.obj j) a w n) (funext (hp j x))).trans ?_
    exact congrFun (LinearEquiv.apply_ofBijective_symm_apply
      (seqTelescope (F.obj j) a) (h := b j) ((c.π.app j).hom.compLeft ℕ x)) n

end
