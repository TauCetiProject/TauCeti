/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Injective.Envelope
public import TauCeti.CategoryTheory.Projective.Cover

/-!
# Essential morphisms in the opposite category

A morphism is an essential epimorphism if and only if its opposite is an essential monomorphism.
Thus projective covers in a category are injective envelopes in the opposite category.

## Main results

* `TauCeti.isEssentialMono_op_iff`, `TauCeti.isEssentialEpi_op_iff`: a morphism is essential if and
  only if its opposite is.
* `TauCeti.isEssentialMono_unop_iff`, `TauCeti.isEssentialEpi_unop_iff`: the same for a morphism of
  the opposite category.
-/

public section

open CategoryTheory

namespace TauCeti

variable {C : Type*} [Category* C]

/-- The opposite of a morphism `f` is an essential monomorphism if and only if `f` is an essential
epimorphism. -/
@[simp]
theorem isEssentialMono_op_iff {X Y : C} {f : X ⟶ Y} : IsEssentialMono f.op ↔ IsEssentialEpi f where
  mp hf :=
    { epi := (op_mono_iff f).mp hf.mono
      epi_of_epi_comp g hg := (op_mono_iff g).mp
        (hf.mono_of_mono_comp g.op (by rw [← op_comp]; infer_instance)) }
  mpr hf :=
    { mono := (op_mono_iff f).mpr hf.epi
      mono_of_mono_comp g hg := (unop_epi_iff g).mp
        (hf.epi_of_epi_comp g.unop (by rw [← f.unop_op, ← unop_comp]; infer_instance)) }

/-- The opposite of a morphism `f` is an essential epimorphism if and only if `f` is an essential
monomorphism. -/
@[simp]
theorem isEssentialEpi_op_iff {X Y : C} {f : X ⟶ Y} : IsEssentialEpi f.op ↔ IsEssentialMono f where
  mp hf :=
    { mono := (op_epi_iff f).mp hf.epi
      mono_of_mono_comp g hg := (op_epi_iff g).mp
        (hf.epi_of_epi_comp g.op (by rw [← op_comp]; infer_instance)) }
  mpr hf :=
    { epi := (op_epi_iff f).mpr hf.mono
      epi_of_epi_comp g hg := (unop_mono_iff g).mp
        (hf.mono_of_mono_comp g.unop (by rw [← f.unop_op, ← unop_comp]; infer_instance)) }

/-- For a morphism `f` of the opposite category, `f.unop` is an essential monomorphism if and only
if `f` is an essential epimorphism. -/
@[simp]
theorem isEssentialMono_unop_iff {X Y : Cᵒᵖ} {f : X ⟶ Y} :
    IsEssentialMono f.unop ↔ IsEssentialEpi f :=
  isEssentialEpi_op_iff.symm

/-- For a morphism `f` of the opposite category, `f.unop` is an essential epimorphism if and only if
`f` is an essential monomorphism. -/
@[simp]
theorem isEssentialEpi_unop_iff {X Y : Cᵒᵖ} {f : X ⟶ Y} :
    IsEssentialEpi f.unop ↔ IsEssentialMono f :=
  isEssentialMono_op_iff.symm

end TauCeti
