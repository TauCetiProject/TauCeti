/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Salce completion of short exact sequences

Let `P` and `Q` be object properties in an abelian category. Suppose that `Q` is closed under
extensions, every object embeds into an object of `Q`, and every object is a quotient of an
object of `P` with kernel in `Q`. Salce's pullback construction gives short exact sequences
`0 ⟶ M ⟶ Y ⟶ X ⟶ 0` with `Y` in `Q` and `X` in `P`. The dual construction uses pushouts.

The hypotheses concern the given object properties directly, so enough projectives or
injectives are not needed. The conclusions retain the native short exact sequences and do
not require closure of either property under isomorphisms or retracts.

## References

* H. Krause, *Homological Theory of Representations* (2021), Lemma 7.1.14, pp. 213–214,
  and its dual.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] (P Q : ObjectProperty C)

/-- **Salce's lemma.** Special epimorphisms give short exact sequences starting at every
object when their kernels lie in an extension-closed cogenerating property. -/
theorem exists_shortExact_of_special_epis [Q.IsClosedUnderExtensions]
    (hspecial : ∀ M : C, ∃ (X : C) (p : X ⟶ M), P X ∧ Epi p ∧ Q (kernel p))
    (hcog : ∀ M : C, ∃ (I : C) (i : M ⟶ I), Q I ∧ Mono i) (M : C) :
    ∃ (X Y : C) (f : M ⟶ Y) (g : Y ⟶ X) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧ Q Y ∧ P X := by
  obtain ⟨I, i, hI, hi⟩ := hcog M
  obtain ⟨X, p, hX, hp, hK⟩ := hspecial (cokernel i)
  let S := (ShortComplex.cokernelSequence i).pull p
  -- The other exact sequence in the pullback square has ends `kernel p` and `I`.
  -- Symmetry identifies its middle term with `S.X₂` before applying extension closure.
  let T := (ShortComplex.kernelSequence p).pull (cokernel.π i)
  let e : T.X₂ ≅ S.X₂ := pullbackSymmetry (cokernel.π i) p
  let T' := ShortComplex.mk (T.f ≫ e.hom) (e.inv ≫ T.g) (by simp)
  have hT' : T'.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := T) (S₂ := T') (Iso.refl _) e (Iso.refl _)
      (by simp [T']) (by simp [T']))
    ((TauCeti.kernelSequence_shortExact p).pull (cokernel.π i))
  have hY : Q S.X₂ := Q.prop_X₂_of_shortExact (S := T') hT' hK hI
  exact ⟨X, S.X₂, S.f, S.g, S.zero,
    (TauCeti.cokernelSequence_shortExact i).pull p, hY, hX⟩

/-- The dual of Salce's lemma: special monomorphisms give short exact sequences ending at
every object when their cokernels lie in an extension-closed generating property. -/
theorem exists_shortExact_of_special_monos [P.IsClosedUnderExtensions]
    (hspecial : ∀ M : C, ∃ (Y : C) (i : M ⟶ Y), Q Y ∧ Mono i ∧ P (cokernel i))
    (hgen : ∀ M : C, ∃ (X : C) (p : X ⟶ M), P X ∧ Epi p) (M : C) :
    ∃ (X Y : C) (f : Y ⟶ X) (g : X ⟶ M) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧ P X ∧ Q Y := by
  obtain ⟨X, p, hX, hp⟩ := hgen M
  obtain ⟨Y, i, hY, hi, hK⟩ := hspecial (kernel p)
  let S := (ShortComplex.kernelSequence p).push i
  -- The other exact sequence in the pushout square has ends `X` and `cokernel i`.
  -- Symmetry identifies its middle term with `S.X₂` before applying extension closure.
  let T := (ShortComplex.cokernelSequence i).push (kernel.ι p)
  let e : T.X₂ ≅ S.X₂ := pushoutSymmetry i (kernel.ι p)
  let T' := ShortComplex.mk (T.f ≫ e.hom) (e.inv ≫ T.g) (by simp)
  have hT' : T'.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := T) (S₂ := T') (Iso.refl _) e (Iso.refl _)
      (by simp [T']) (by simp [T']))
    ((TauCeti.cokernelSequence_shortExact i).push (kernel.ι p))
  have hX' : P S.X₂ := P.prop_X₂_of_shortExact (S := T') hT' hX hK
  exact ⟨S.X₂, Y, S.f, S.g, S.zero,
    (TauCeti.kernelSequence_shortExact p).push i, hX', hY⟩

end CategoryTheory.ObjectProperty
