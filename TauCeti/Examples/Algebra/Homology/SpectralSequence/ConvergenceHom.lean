/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Filtration.Graded
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom

/-!
# Checks: morphisms of weakly converging spectral sequences with zero graded pieces

The zero spectral sequence (`zeroSpectralSequence`, every page the zero complex) converges weakly,
in any set of degrees, to any family of filtered objects whose graded pieces all vanish
(`zeroWeakConvergence`): both sides of every comparison isomorphism `E_∞ ≅ gr` are zero. The
constant filtration `F^p = M` of a module `M` (`constFiltration M`) has zero graded pieces
(`isZero_gr_constFiltration`), so the zero spectral sequence converges weakly in degrees `{0}` to
`H^n = M` with the constant filtration (`constConverging M`).

* *Weak convergence does not constrain `h`.* Every family of filtered morphisms
  `h n : M ⟶ N` of constant filtrations, together with the identity of the zero spectral sequence,
  is a morphism `constConverging M ⟶ constConverging N` (`exists_hom_h_eq`). In particular the
  identity of `ℤ` and the zero map both give endomorphisms of `constConverging ℤ` with the same
  spectral sequence component, so the forgetful functor to spectral sequences is not faithful
  (`not_faithful_forgetSpectralSequence`).
* *Separation is needed in the comparison theorem.* The morphism
  `constConverging ℤ ⟶ constConverging 0` with `h = 0` is an isomorphism at every position of
  every page, but `h 0 : ℤ ⟶ 0` is not an isomorphism (`not_isIso_h_zeroToZero`); the constant
  filtration of `ℤ` is not separated.

These are Checks of roadmap `SpectralSequencesAndConvergence`, §3.3 (third Check) and §3.5
(second Check).
-/

@[expose] public section

open CategoryTheory Limits FilteredObject

namespace TauCeti.Examples.ConvergingSpectralSequence

section General

variable (C : Type*) [Category* C] [Abelian C] {κ : Type*} (c : ℤ → ComplexShape κ) (r₀ : ℤ)

/-- The **zero spectral sequence**: every page is the zero complex. -/
noncomputable def zeroSpectralSequence : SpectralSequence C c r₀ where
  page _ _ := HomologicalComplex.zero
  iso r _ pq _ _ :=
    ((HomologicalComplex.homologyFunctor C (c r) pq).map_isZero
      HomologicalComplex.isZero_zero).iso (isZero_zero C)

variable {C c r₀}

lemma isZero_zeroSpectralSequence_page_X (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    IsZero (((zeroSpectralSequence C c r₀).page r hr).X pq) :=
  isZero_zero C

/-- The zero spectral sequence has a limit page at every position. -/
lemma hasLimitPageAt_zeroSpectralSequence (pq : κ) :
    (zeroSpectralSequence C c r₀).HasLimitPageAt pq :=
  SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq le_rfl <|
    ((zeroSpectralSequence C c r₀).stabilisesAt_iff pq r₀ le_rfl).mpr fun r _ ↦
      ⟨(isZero_zeroSpectralSequence_page_X r _ pq).eq_of_src _ _,
        (isZero_zeroSpectralSequence_page_X r _ pq).eq_of_tgt _ _⟩

/-- The zero spectral sequence converges weakly, in degrees `I`, to any family of filtered objects
whose graded pieces vanish in the degrees of `I`. -/
noncomputable def zeroWeakConvergence (A : BidegreeAssignment c r₀) (I : Set ℤ)
    (H : ℤ → FilteredObject C ℤᵒᵖ) (hH : ∀ n ∈ I, ∀ s, IsZero ((gr s).obj (H n))) :
    (zeroSpectralSequence C c r₀).WeakConvergence A I H where
  hasLimitPageAt pq _ := hasLimitPageAt_zeroSpectralSequence pq
  comparison pq h :=
    letI := hasLimitPageAt_zeroSpectralSequence (C := C) (c := c) (r₀ := r₀) pq
    IsZero.iso (SpectralSequence.isZero_limitPage_of_isZero_page_X _ pq r₀ le_rfl
      (isZero_zeroSpectralSequence_page_X r₀ le_rfl pq)) (hH _ h _)
  isZero_gr n hn s _ := hH n hn s

end General

/-- The constant filtration `F^p = M` of a `ℤ`-module `M`. -/
noncomputable abbrev constFiltration (M : Type) [AddCommGroup M] :
    FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ :=
  ofAntitone (fun _ : ℤ ↦ (⊤ : Submodule ℤ M)) antitone_const

/-- The graded pieces of a constant filtration vanish. -/
lemma isZero_gr_constFiltration (M : Type) [AddCommGroup M] (p : ℤ) :
    IsZero ((gr p).obj (constFiltration M)) := by
  have : Subsingleton (↥(⊤ : Submodule ℤ M) ⧸
      (⊤ : Submodule ℤ M).comap (⊤ : Submodule ℤ M).subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_self _)
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _) (grIsoOfAntitone _ antitone_const p)

/-- The zero spectral sequence, with the cohomological bidegree assignment, converging weakly in
degree `0` to `H^n = M` with the constant filtration. -/
noncomputable def constConverging (M : Type) [AddCommGroup M] :
    WeaklyConvergingSpectralSequence (ModuleCat.{0} ℤ)
      (BidegreeAssignment.cohomological 2) {0} where
  E := zeroSpectralSequence _ _ 2
  H _ := constFiltration M
  V := zeroWeakConvergence _ _ _ fun _ _ s ↦ isZero_gr_constFiltration M s

/-- Any family of filtered morphisms of the constant filtrations, with the identity of the zero
spectral sequence, is a morphism of the weakly converging spectral sequences. -/
noncomputable def homOfH {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (h : ∀ _ : ℤ, constFiltration M ⟶ constFiltration N) : constConverging M ⟶ constConverging N :=
  WeaklyConvergingSpectralSequence.Hom.mk (𝟙 (zeroSpectralSequence _ _ 2)) h fun _ _ ↦
    (isZero_gr_constFiltration N _).eq_of_tgt _ _

/-- **Weak convergence does not constrain `h`.** Every family of filtered morphisms of the
abutments is the abutment component of a morphism of weakly converging spectral sequences. -/
theorem exists_hom_h_eq {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (h : ∀ _ : ℤ, constFiltration M ⟶ constFiltration N) :
    ∃ φ : constConverging M ⟶ constConverging N, φ.h = h :=
  ⟨homOfH h, rfl⟩

/-- The zero morphism of filtered objects. -/
noncomputable def zeroFilteredHom (M N : Type) [AddCommGroup M] [AddCommGroup N] :
    constFiltration M ⟶ constFiltration N :=
  homMk 0 (fun _ ↦ 0) fun _ ↦ by rw [zero_comp, comp_zero]

/-- The forgetful functor from weakly converging spectral sequences to spectral sequences is not
faithful: the identity of `constConverging ℤ` and the morphism with `h = 0` have the same spectral
sequence component. -/
theorem not_faithful_forgetSpectralSequence :
    ¬ (WeaklyConvergingSpectralSequence.forgetSpectralSequence (ModuleCat.{0} ℤ)
      (BidegreeAssignment.cohomological 2) {0}).Faithful := by
  intro hF
  have h := (WeaklyConvergingSpectralSequence.forgetSpectralSequence (ModuleCat.{0} ℤ)
    (BidegreeAssignment.cohomological 2) {0}).map_injective
    (X := constConverging ℤ) (Y := constConverging ℤ)
    (a₁ := 𝟙 _) (a₂ := homOfH fun _ ↦ zeroFilteredHom ℤ ℤ) rfl
  have h0 : 𝟙 (ModuleCat.of ℤ ℤ) = (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :=
    congrArg (fun φ ↦ (φ.h 0).hom) h
  have h1 := congrArg (fun g ↦ ModuleCat.Hom.hom g (1 : ℤ)) h0
  simp at h1

/-- The morphism `constConverging ℤ ⟶ constConverging 0` with `h = 0`. -/
noncomputable def zeroToZero : constConverging ℤ ⟶ constConverging PUnit :=
  homOfH fun _ ↦ zeroFilteredHom ℤ PUnit

/-- The spectral sequence component of `zeroToZero` is an isomorphism at every position of every
page. -/
theorem isIso_zeroToZero_f (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    IsIso ((zeroToZero.f.hom r hr).f pq) :=
  ⟨⟨0, (isZero_zeroSpectralSequence_page_X r hr pq).eq_of_src _ _,
    (isZero_zeroSpectralSequence_page_X r hr pq).eq_of_src _ _⟩⟩

/-- **Separation is needed in the comparison theorem.** The abutment component of `zeroToZero` in
degree `0` is not an isomorphism, although its spectral sequence component is one on every page. -/
theorem not_isIso_h_zeroToZero : ¬ IsIso (zeroToZero.h 0) := by
  intro h
  have h1 : (zeroToZero.h 0).hom ≫ (inv (zeroToZero.h 0)).hom = 𝟙 _ :=
    congrArg Hom.hom (IsIso.hom_inv_id (zeroToZero.h 0))
  rw [show (zeroToZero.h 0).hom = 0 from rfl, zero_comp] at h1
  have h2 := congrArg (fun g ↦ ModuleCat.Hom.hom g (1 : ℤ)) h1
  exact zero_ne_one (α := ℤ) h2

end TauCeti.Examples.ConvergingSpectralSequence
