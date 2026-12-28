/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Data.ENat.Monoid
public import TauCeti.CategoryTheory.Subobject.Length
import TauCeti.Algebra.Homology.ShortComplex.SubquotientPresentation
import TauCeti.CategoryTheory.Abelian.Subobject.Coatom
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Sum
import TauCeti.Order.ModularLattice.Basic

/-!
# Additivity of length in abelian categories

The length `CategoryTheory.length X` of an object is the Krull dimension of its lattice of
subobjects (`TauCeti.CategoryTheory.Subobject.Length`). In an abelian category the subobject
lattice of an object is modular, so an object has finite length exactly when it has a composition
series, whose length is then the length of the object (`Order.krullDim_eq_length_of_covBy`). This
file proves that in an abelian category the length is additive on short exact sequences, and
records the consequences for monomorphisms, epimorphisms and images that the Harada–Sai lemma
uses.

## Main results

* `CategoryTheory.length_eq_add_of_shortExact`: **additivity of length** on short exact sequences.
* `CategoryTheory.length_biprod` and `CategoryTheory.length_biproduct`: length is additive on
  binary and finite biproducts.
* `CategoryTheory.length_eq_add_length_cokernel` and `CategoryTheory.length_eq_length_kernel_add`:
  the length of the target of a monomorphism (the source of an epimorphism) splits along its
  cokernel (kernel).
* `CategoryTheory.length_le_of_epi`: length is antitone along epimorphisms.
* `CategoryTheory.isIso_of_mono_of_length_eq` and `CategoryTheory.isIso_of_epi_of_length_eq`: a
  monomorphism or an epimorphism between objects of the same finite length is an isomorphism.
* `CategoryTheory.length_image_le_left`: the image of `f : X ⟶ Y` is at most as long as `X`.
* `CategoryTheory.mono_of_length_image_eq` and `CategoryTheory.epi_of_length_image_eq`: a
  morphism whose image is as long as its finite-length source (target) is a monomorphism
  (epimorphism).
* `CategoryTheory.isIso_image_ι_comp_comp_factorThruImage`: `f : X ⟶ Y` induces an isomorphism
  from the image of `g : M ⟶ X` onto the image of `h : Y ⟶ Z` when the image of `g ≫ f ≫ h` has
  finite length and is at least as long as both.
* `CategoryTheory.exists_shortExact_simple_right` and `CategoryTheory.induction_of_length_ne_top`:
  every nonzero finite-length object has a simple quotient with strictly shorter kernel, yielding
  strong induction on finite length.

## Implementation notes

For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `a` the kernel of `X₂ ⟶ X₃`, the
subobjects of `X₁` are the subobjects of `X₂` below `a`
(`CategoryTheory.ShortComplex.ShortExact.subobjectIicOrderIso`) and, by the correspondence
theorem, those of `X₃` are the subobjects of `X₂` above `a`
(`CategoryTheory.ShortComplex.ShortExact.subobjectIciOrderIso`). Additivity is
then the additivity of Krull dimension in the modular lattice `Subobject X₂`
(`Order.krullDim_eq_krullDim_Iic_add_krullDim_Ici`). Images are Mathlib's
`CategoryTheory.Limits.image`, with `Limits.factorThruImage f` an epimorphism and
`Limits.image.ι f` a monomorphism. The statements about isomorphisms assume finite length.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), Chapter VI, Section 1.
-/

public section

namespace CategoryTheory

open Limits

universe v u

variable {C : Type u} [Category.{v} C]

section Abelian

variable [Abelian C] {X Y : C}

/-- **Length is additive on short exact sequences**: if `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is exact, then
`length X₂ = length X₁ + length X₃`. -/
theorem length_eq_add_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    length S.X₂ = length S.X₁ + length S.X₃ := by
  refine WithBot.coe_injective ?_
  rw [WithBot.coe_add, coe_length, coe_length, coe_length,
    Order.krullDim_eq_krullDim_Iic_add_krullDim_Ici (kernelSubobject S.g),
    Order.krullDim_eq_of_orderIso hS.subobjectIicOrderIso,
    Order.krullDim_eq_of_orderIso hS.subobjectIciOrderIso]

/-- **Length is additive on binary biproducts.** -/
@[simp]
theorem length_biprod (X Y : C) : length (X ⊞ Y) = length X + length Y :=
  length_eq_add_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

section FiniteBiproducts

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **Length is additive on finite biproducts.** -/
@[simp]
theorem length_biproduct {ι : Type*} [Fintype ι] (S : ι → C) :
    length (⨁ S) = ∑ i, length (S i) :=
  TauCeti.apply_biproduct_eq_sum length (fun _ _ e ↦ e.length_eq)
    (fun _ ↦ length_eq_zero_iff.mpr) (fun X Y _ ↦ length_biprod X Y) S

end FiniteBiproducts

/-- The target of a monomorphism is as long as its source plus its cokernel. -/
theorem length_eq_add_length_cokernel (f : X ⟶ Y) [Mono f] :
    length Y = length X + length (cokernel f) :=
  length_eq_add_of_shortExact (S := ShortComplex.mk f (cokernel.π f) (by simp))
    (.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance)

/-- The source of an epimorphism is as long as its kernel plus its target. -/
theorem length_eq_length_kernel_add (f : X ⟶ Y) [Epi f] :
    length X = length (kernel f) + length Y :=
  length_eq_add_of_shortExact (S := ShortComplex.mk (kernel.ι f) f (by simp))
    (.mk' (ShortComplex.exact_kernel f) inferInstance inferInstance)

/-- **Length is antitone along epimorphisms.** -/
theorem length_le_of_epi (f : X ⟶ Y) [Epi f] : length Y ≤ length X := by
  rw [length_eq_length_kernel_add f]
  exact le_add_self

/-- **A monomorphism between objects of the same finite length is an isomorphism.** -/
theorem isIso_of_mono_of_length_eq (f : X ⟶ Y) [Mono f] (h : length X = length Y)
    (hX : length X ≠ ⊤) : IsIso f := by
  have hc : length (cokernel f) = 0 := by
    have := length_eq_add_length_cokernel f
    rw [← h] at this
    exact (add_right_inj_of_ne_top hX).mp (this.symm.trans (add_zero _).symm)
  have : Epi f := (Preadditive.epi_iff_isZero_cokernel f).mpr (length_eq_zero_iff.mp hc)
  exact isIso_of_mono_of_epi f

/-- **An epimorphism between objects of the same finite length is an isomorphism.** -/
theorem isIso_of_epi_of_length_eq (f : X ⟶ Y) [Epi f] (h : length X = length Y)
    (hY : length Y ≠ ⊤) : IsIso f := by
  have hk : length (kernel f) = 0 := by
    have := length_eq_length_kernel_add f
    rw [h] at this
    exact (add_left_inj_of_ne_top hY).mp (this.symm.trans (zero_add _).symm)
  have : Mono f := (Preadditive.mono_iff_isZero_kernel f).mpr (length_eq_zero_iff.mp hk)
  exact isIso_of_mono_of_epi f

/-- **The image of a morphism is at most as long as its source.** -/
theorem length_image_le_left (f : X ⟶ Y) : length (image f) ≤ length X :=
  length_le_of_epi (factorThruImage f)

/-- **A morphism whose image is as long as its source is a monomorphism**, when the source has
finite length. -/
theorem mono_of_length_image_eq (f : X ⟶ Y) (h : length (image f) = length X)
    (hX : length X ≠ ⊤) : Mono f := by
  have := isIso_of_epi_of_length_eq (factorThruImage f) h.symm (h ▸ hX)
  rw [← image.fac f]
  infer_instance

/-- **A morphism whose image is as long as its target is an epimorphism**, when the target has
finite length. -/
theorem epi_of_length_image_eq (f : X ⟶ Y) (h : length (image f) = length Y)
    (hY : length Y ≠ ⊤) : Epi f := by
  have := isIso_of_mono_of_length_eq (image.ι f) h (h ▸ hY)
  rw [← image.fac f]
  infer_instance

/-- **`f` induces an isomorphism from the image of `g` onto the image of `h`** when the image of
`g ≫ f ≫ h` has finite length and is at least as long as both. Precisely, let `g : M ⟶ X`,
`f : X ⟶ Y` and `h : Y ⟶ Z` be morphisms. If the image of `g ≫ f ≫ h` has finite length, and is
at least as long as the images of `g` and of `h`, then the induced morphism
`image.ι g ≫ f ≫ factorThruImage h` from the image of `g` to the image of `h` is an
isomorphism. -/
theorem isIso_image_ι_comp_comp_factorThruImage {M Z : C} {g : M ⟶ X} {f : X ⟶ Y} {h : Y ⟶ Z}
    (hfin : length (image (g ≫ f ≫ h)) ≠ ⊤) (hg : length (image g) ≤ length (image (g ≫ f ≫ h)))
    (hh : length (image h) ≤ length (image (g ≫ f ≫ h))) :
    IsIso (image.ι g ≫ f ≫ factorThruImage h) := by
  set θ := image.ι g ≫ f ≫ factorThruImage h
  -- `g ≫ f ≫ h` factors as `factorThruImage g ≫ θ ≫ image.ι h`, so its image is that of `θ`.
  have hV : length (image (g ≫ f ≫ h)) = length (image θ) :=
    length_image_eq_of_fac (e := factorThruImage g ≫ factorThruImage θ)
      (m := image.ι θ ≫ image.ι h) (by simp [θ])
  have hU := le_antisymm (length_image_le_left θ) (hg.trans hV.le)
  have hW := le_antisymm (length_image_le_right θ) (hh.trans hV.le)
  have := mono_of_length_image_eq θ hU (hU ▸ hV ▸ hfin)
  have := epi_of_length_image_eq θ hW (hW ▸ hV ▸ hfin)
  exact isIso_of_mono_of_epi θ

/-- Every nonzero object of finite length in an abelian category sits in a short exact sequence
with a strictly shorter subobject and a simple quotient. -/
theorem exists_shortExact_simple_right (hX : length X ≠ ⊤) (h0 : ¬ IsZero X) :
    ∃ (S : ShortComplex C), S.ShortExact ∧ S.X₂ = X ∧ length S.X₁ < length X ∧ Simple S.X₃ := by
  have := Subobject.nontrivial_of_not_isZero h0
  have : WellFoundedGT (Subobject X) :=
    (isNoetherianObject.is_iff X).mp (isNoetherianObject_of_length_ne_top hX)
  obtain ⟨K, hK⟩ := IsCoatomic.exists_coatom (Subobject X)
  have hsimple : Simple (cokernel K.arrow) :=
    TauCeti.simple_cokernel_of_isCoatom K.arrow (by rwa [Subobject.mk_arrow])
  refine ⟨ShortComplex.mk K.arrow (cokernel.π K.arrow) (cokernel.condition K.arrow),
    .mk' (ShortComplex.exact_cokernel K.arrow) inferInstance inferInstance, rfl, ?_, hsimple⟩
  have hlen : length X = length (K : C) + 1 := by
    simpa [length_eq_one_iff.2 hsimple] using length_eq_add_length_cokernel K.arrow
  have hKfin : length (K : C) ≠ ⊤ := ne_top_of_le_ne_top hX (length_le_of_mono K.arrow)
  rw [hlen, ← ENat.natCast_toNat hKfin]
  exact_mod_cast Nat.lt_succ_self _

/-- Induction principle for objects of finite length in an abelian category: a property that
holds on zero objects and passes from the subobject to the middle term of any short exact
sequence with finite-length subobject and simple quotient holds on every object of finite
length. -/
@[elab_as_elim]
theorem induction_of_length_ne_top {motive : C → Prop}
    (zero : ∀ ⦃Z : C⦄, IsZero Z → motive Z)
    (step : ∀ ⦃S : ShortComplex C⦄, S.ShortExact → length S.X₁ ≠ ⊤ → motive S.X₁ →
      Simple S.X₃ → motive S.X₂)
    {X : C} (hX : length X ≠ ⊤) : motive X := by
  suffices ∀ n : ℕ, ∀ Y : C, length Y = n → motive Y from
    this (length X).toNat X (ENat.natCast_toNat hX).symm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y hY
    by_cases h0 : IsZero Y
    · exact zero h0
    · obtain ⟨S, hS, rfl, hlt, hsimple⟩ :=
        exists_shortExact_simple_right (hY ▸ ENat.natCast_ne_top n) h0
      have hX₁fin : length S.X₁ ≠ ⊤ :=
        ne_top_of_lt (hlt.trans_eq hY |>.trans (ENat.natCast_lt_top n))
      have hlt' : (length S.X₁).toNat < n := by
        exact_mod_cast (ENat.natCast_toNat hX₁fin).symm ▸ hlt.trans_eq hY
      exact step hS hX₁fin (ih _ hlt' S.X₁ (ENat.natCast_toNat hX₁fin).symm) hsimple

end Abelian

end CategoryTheory
