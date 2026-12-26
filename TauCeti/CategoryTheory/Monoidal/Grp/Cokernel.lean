/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# Cokernels from torsor squares

An effective epimorphism of group objects whose kernel pair is the translation action of a
subgroup is the cokernel of that subgroup's inclusion. The descent of the underlying morphism
preserves multiplication when the square of the quotient map is epi. This criterion applies to
group objects in sheaves, including quotients which are not representable.

The construction uses Mathlib's `isColimitCoforkOfEffectiveEpi` to descend morphisms of carriers.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TauCeti
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Grp

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {N G Q : Grp C}

/-- A torsor projection which is effective epi on carriers is the cokernel of its subgroup
inclusion, provided its product with itself is epi. -/
noncomputable def isColimitCokernelCoforkOfTorsor
    (i : N ⟶ G) (q : G ⟶ Q) (w : i ≫ q = 0)
    (h : IsKernelPair q.hom.hom (fst G.X N.X) (rightTranslationAlong i.hom.hom))
    [EffectiveEpi q.hom.hom] [Epi (q.hom.hom ⊗ₘ q.hom.hom)] :
    IsColimit (CokernelCofork.ofπ q w) := by
  have : Epi q := (forget C).epi_of_epi_map (inferInstanceAs (Epi q.hom.hom))
  refine CokernelCofork.IsColimit.ofπ' q w fun {T} f hf ↦ ?_
  have hf' : i.hom.hom ≫ f.hom.hom = 1 := by
    simpa [Hom.one_def] using congrArg (fun a ↦ a.hom.hom) hf
  let lift := Cofork.IsColimit.desc'
    (isColimitCoforkOfEffectiveEpi q.hom.hom _ h.isLimit) f.hom.hom
    (rightTranslationAlong_comp_of_comp_eq_one i.hom.hom f.hom.hom hf').symm
  let d : Q.X ⟶ T.X := lift.val
  have hd : q.hom.hom ≫ d = f.hom.hom := lift.property
  have : IsMonHom d :=
    { one_hom := by rw [← IsMonHom.one_hom q.hom.hom, Category.assoc, hd, IsMonHom.one_hom]
      mul_hom := by
        rw [← cancel_epi (q.hom.hom ⊗ₘ q.hom.hom), tensorHom_comp_tensorHom_assoc, hd,
          ← IsMonHom.mul_hom, ← IsMonHom.mul_hom_assoc, hd] }
  exact ⟨homMk d, Grp.hom_ext _ _ hd⟩

end CategoryTheory.Grp
