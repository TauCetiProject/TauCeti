/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Abelian.Subobject
public import TauCeti.CategoryTheory.Projective.Cover
public import TauCeti.Order.Superfluous
import Mathlib.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Abelian.Subobject.Coatom
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Essential epimorphisms in abelian categories

An epimorphism in an abelian category is essential exactly when its kernel is superfluous in the
subobject lattice of its source. This allows one to verify essentiality of a projective cover
by computing the kernel, and applies to epimorphisms with any source. In particular, the
projection onto the cokernel of a monomorphism is essential exactly when the monomorphism is a
superfluous subobject.

For an essential epimorphism `P ⟶ S` onto a simple object, a simple object `T` is isomorphic to
`S` precisely when there is a nonzero map `P ⟶ T`. The map to `S` descends to an essential
epimorphism from every nonzero quotient of `P`. If `P` is projective, a nonzero map `P ⟶ X`
detects the occurrence of `S` as a subquotient of any object `X`.

The module case of the kernel characterization is Wisbauer,
*Foundations of Module and Ring Theory* (1991), §19.2, p. 159.
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C] {P M : C}

/-- An epimorphism in an abelian category is essential exactly when its kernel subobject is
superfluous. -/
theorem isEssentialEpi_iff_isSuperfluous_kernelSubobject (p : P ⟶ M) [Epi p] :
    IsEssentialEpi p ↔ IsSuperfluous (kernelSubobject p) := by
  constructor
  · intro hp
    refine isSuperfluous_iff.mpr fun S hS ↦ ?_
    have h : Epi (S.arrow ≫ p) :=
      (epi_comp_iff_kernelSubobject_sup_imageSubobject_eq_top S.arrow p).2
        (by simpa only [imageSubobject_mono, Subobject.mk_arrow] using hS)
    simpa only [Subobject.epi_iff_mk_eq_top, Subobject.mk_arrow] using hp.epi_of_epi_comp S.arrow h
  · intro hker
    refine ⟨inferInstance, fun g hg ↦ ?_⟩
    exact (imageSubobject_eq_top_iff_epi g).1 (hker.eq_top_of_sup_eq_top
      ((epi_comp_iff_kernelSubobject_sup_imageSubobject_eq_top g p).1 hg))

/-- The projection onto the cokernel of a monomorphism `i` is an essential epimorphism exactly
when `i` is a superfluous subobject: the quotient map `Y ⟶ Y ⧸ X` is essential iff `X` is
superfluous in `Y`. -/
@[simp]
theorem isEssentialEpi_cokernel_π_iff {X Y : C} (i : X ⟶ Y) [Mono i] :
    IsEssentialEpi (cokernel.π i) ↔ IsSuperfluous (Subobject.mk i) := by
  rw [isEssentialEpi_iff_isSuperfluous_kernelSubobject,
    kernelSubobject_cokernel_π_of_isNormalMonoCategory]

namespace IsEssentialEpi

variable {S : C} [Simple S]

/-- Every morphism to a simple object annihilates the kernel of an essential epimorphism. -/
@[reassoc]
theorem kernel_ι_comp_eq_zero_of_simple {π : P ⟶ M} (hπ : IsEssentialEpi π) (g : P ⟶ S) :
    kernel.ι π ≫ g = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  have := hπ.epi
  have := epi_of_ne_zero_to_simple hg
  have hker := (isEssentialEpi_iff_isSuperfluous_kernelSubobject π).1 hπ
  exact (kernelSubobject_factors_iff g _).1 (Subobject.factors_of_le _
    (hker.le_coatom (isCoatom_kernelSubobject g)) (Subobject.mk_factors_self _))

variable {π : P ⟶ S}

/-- A simple object is isomorphic to the simple head of `P` exactly when it receives a
nonzero morphism from `P`. -/
theorem nonempty_iso_iff_exists_ne_zero (hπ : IsEssentialEpi π) (T : C) [Simple T] :
    Nonempty (S ≅ T) ↔ ∃ f : P ⟶ T, f ≠ 0 := by
  have := hπ.epi
  constructor
  · rintro ⟨e⟩
    exact ⟨π ≫ e.hom, fun h ↦ Simple.not_isZero T (IsZero.of_epi_eq_zero _ h)⟩
  · rintro ⟨f, hf⟩
    have hker := hπ.kernel_ι_comp_eq_zero_of_simple f
    let g := Abelian.epiDesc π f hker
    have hg : π ≫ g = f := Abelian.comp_epiDesc π f hker
    have : IsIso g := isIso_of_hom_simple fun h ↦ hf (by rw [← hg, h, comp_zero])
    exact ⟨asIso g⟩

/-- Isomorphic sources of essential epimorphisms onto simple objects have
isomorphic simple heads. -/
theorem nonempty_iso_of_iso_source {Q T : C} [Simple T]
    (hπ : IsEssentialEpi π) {τ : Q ⟶ T} (hτ : IsEssentialEpi τ) (e : P ≅ Q) :
    Nonempty (S ≅ T) := by
  let : Epi τ := hτ.epi
  exact (hπ.nonempty_iso_iff_exists_ne_zero T).2
    ⟨e.hom ≫ τ, fun h ↦ Simple.not_isZero T (IsZero.of_epi_eq_zero _ h)⟩

/-- Any nonzero quotient of an object with simple head has the same simple head,
compatibly with the quotient map. -/
theorem exists_comp_eq_of_epi (hπ : IsEssentialEpi π)
    (g : P ⟶ M) [Epi g] (hg : g ≠ 0) :
    ∃ p : M ⟶ S, g ≫ p = π ∧ IsEssentialEpi p := by
  have hz : kernel.ι g ≫ π = 0 := by
    by_contra h
    exact kernel_not_epi_of_ne_zero hg (hπ.epi_of_epi_comp _ (epi_of_ne_zero_to_simple h))
  let p := Abelian.epiDesc g π hz
  have hp : g ≫ p = π := Abelian.comp_epiDesc g π hz
  have := hπ.epi
  refine ⟨p, hp, epi_of_epi_fac hp, ?_⟩
  intro X f hf
  have hfst : Epi (pullback.fst g f) := by
    apply hπ.epi_of_epi_comp
    rw [← hp, pullback.condition_assoc]
    infer_instance
  exact epi_of_epi_fac (pullback.condition (f := g) (g := f)).symm

/-- Given a projective cover `P ⟶ S` of a simple object, `S` is a subquotient of `X` exactly
when there is a nonzero morphism `P ⟶ X`. No length assumption on `X` is needed. -/
theorem exists_mono_epi_iff_exists_ne_zero [Projective P] (hπ : IsEssentialEpi π) (X : C) :
    (∃ (U : C) (i : U ⟶ X) (q : U ⟶ S), Mono i ∧ Epi q) ↔ ∃ f : P ⟶ X, f ≠ 0 := by
  have := hπ.epi
  constructor
  · rintro ⟨U, i, q, hi, hq⟩
    obtain ⟨g, hg⟩ := Projective.factors π q
    refine ⟨g ≫ i, fun h ↦ Simple.not_isZero S (IsZero.of_epi_eq_zero π ?_)⟩
    rw [← hg, zero_of_comp_mono i h, zero_comp]
  · rintro ⟨f, hf⟩
    have hne : Abelian.coimage.π f ≠ 0 := fun h ↦
      hf (by rw [← Abelian.coimage.fac f, h, zero_comp])
    obtain ⟨q, -, hq⟩ := hπ.exists_comp_eq_of_epi _ hne
    exact ⟨_, Abelian.factorThruCoimage f, q, inferInstance, hq.epi⟩

end IsEssentialEpi

end TauCeti
