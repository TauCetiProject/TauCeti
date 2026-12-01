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

The zero spectral sequence (`CategoryTheory.SpectralSequence.zero`) converges weakly, in any set of
degrees, to any family of filtered objects whose graded pieces all vanish
(`CategoryTheory.SpectralSequence.WeakConvergence.zero`). The constant filtration `F^p = M` of a
`ℤ`-module `M` (`constFiltration M`) has zero graded pieces
(`CategoryTheory.FilteredObject.isZero_gr_ofAntitone_const`), so the zero spectral sequence
converges weakly in degrees `{0}` to `H^n = M` with the constant filtration (`constConverging M`).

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
-/

@[expose] public section

open CategoryTheory Limits FilteredObject

namespace TauCeti.Examples.ConvergingSpectralSequence

/-- The constant filtration `F^p = M` of a `ℤ`-module `M`. -/
noncomputable abbrev constFiltration (M : Type) [AddCommGroup M] :
    FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ :=
  ofAntitone (fun _ : ℤ ↦ (⊤ : Submodule ℤ M)) antitone_const

/-- The zero spectral sequence, with the cohomological bidegree assignment, converging weakly in
degree `0` to `H^n = M` with the constant filtration. -/
noncomputable def constConverging (M : Type) [AddCommGroup M] :
    WeaklyConvergingSpectralSequence (ModuleCat.{0} ℤ)
      (BidegreeAssignment.cohomological 2) {0} where
  E := SpectralSequence.zero _ _ 2
  H _ := constFiltration M
  V := .zero fun _ _ s ↦ isZero_gr_ofAntitone_const ⊤ s

/-- Any family of filtered morphisms of the constant filtrations, with the identity of the zero
spectral sequence, is a morphism of the weakly converging spectral sequences. -/
@[simps]
noncomputable def homOfH {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (h : ∀ _ : ℤ, constFiltration M ⟶ constFiltration N) : constConverging M ⟶ constConverging N :=
  WeaklyConvergingSpectralSequence.Hom.mk (𝟙 (SpectralSequence.zero _ _ 2)) h fun _ _ ↦
    (isZero_gr_ofAntitone_const ⊤ _).eq_of_tgt _ _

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

/-- The underlying morphism of `zeroFilteredHom M N` is zero. -/
@[simp]
lemma zeroFilteredHom_hom (M N : Type) [AddCommGroup M] [AddCommGroup N] :
    (zeroFilteredHom M N).hom = 0 :=
  homMk_hom _ _ _

/-- The module `ℤ` is not a zero object of `ModuleCat ℤ`. -/
lemma not_isZero_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun h ↦
  zero_ne_one (α := ℤ) ((ModuleCat.isZero_iff_subsingleton.mp h).elim 0 1)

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
  have h0 := congrArg (fun φ ↦ (φ.h 0).hom) h
  simp only [WeaklyConvergingSpectralSequence.id_h, id_hom, homOfH_h, zeroFilteredHom_hom] at h0
  exact not_isZero_int ((IsZero.iff_id_eq_zero _).mpr h0)

/-- The morphism `constConverging ℤ ⟶ constConverging 0` with `h = 0`. -/
noncomputable def zeroToZero : constConverging ℤ ⟶ constConverging PUnit :=
  homOfH fun _ ↦ zeroFilteredHom ℤ PUnit

/-- The underlying morphism of every abutment component of `zeroToZero` is zero. -/
@[simp]
lemma zeroToZero_h_hom (n : ℤ) : (zeroToZero.h n).hom = 0 :=
  -- `zeroToZero.h n` is `zeroFilteredHom ℤ PUnit` by `homOfH_h`, but rewriting with it leaves the
  -- abutments of `constConverging`, which are the constant filtrations only up to unfolding, so
  -- `simp` stops at an equation between two zero morphisms of different stated types.
  zeroFilteredHom_hom ℤ PUnit

/-- The spectral sequence component of `zeroToZero` is an isomorphism at every position of every
page. -/
theorem isIso_zeroToZero_f (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    IsIso ((zeroToZero.f.hom r hr).f pq) :=
  ⟨⟨0, (SpectralSequence.isZero_zero_page_X r hr pq).eq_of_src _ _,
    (SpectralSequence.isZero_zero_page_X r hr pq).eq_of_src _ _⟩⟩

/-- **Separation is needed in the comparison theorem.** The abutment component of `zeroToZero` in
degree `0` is not an isomorphism, although its spectral sequence component is one on every page. -/
theorem not_isIso_h_zeroToZero : ¬ IsIso (zeroToZero.h 0) := by
  intro h
  have h1 := congrArg Hom.hom (IsIso.hom_inv_id (zeroToZero.h 0))
  rw [comp_hom, zeroToZero_h_hom, zero_comp, id_hom] at h1
  exact not_isZero_int ((IsZero.iff_id_eq_zero _).mpr h1.symm)

end TauCeti.Examples.ConvergingSpectralSequence
