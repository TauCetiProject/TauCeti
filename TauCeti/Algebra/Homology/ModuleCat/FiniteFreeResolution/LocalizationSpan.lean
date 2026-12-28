/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
import TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution.MappingCone
import TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber
import TauCeti.Algebra.Module.PseudoCoherent.Homology

/-!
# Finite free models of complexes are local on `Spec A`

Let `A` be a commutative ring and `M` a cochain complex of `A`-modules. Call a *finite free model*
of `M` a quasi-isomorphism `P ⟶ M` from a bounded above complex `P` of finitely generated free
modules; such an `M` is a pseudo-coherent complex. This file proves that finite free models can be
found Zariski locally:

* `CochainComplex.exists_quasiIso_finite_free_of_localizationSpan`: if `s ⊆ A` generates the unit
  ideal and, for every `g ∈ s`, the termwise localization `M_g` receives a quasi-isomorphism from a
  bounded above complex of finitely generated projective `A_g`-modules, then `M` has a finite free
  model.

This is the algebraic half of the statement that a pseudo-coherent object of the derived category
of an affine scheme `Spec A` is represented by the sheafification of a bounded above complex of
finitely generated projective `A`-modules.

## Proof

The cohomology of `M` vanishes above some `b`, since it does after localizing at the finitely many
members of `s` needed to generate the unit ideal. By the criterion
`CochainComplex.exists_quasiIso_finite_free_of_finite_homology_mappingCone` of
`TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution.MappingCone`, it then suffices to show:
if `φ : P ⟶ M` is a map from a complex of finite free modules vanishing above `b` whose mapping
cone `C` is exact in every degree `≥ n + 1`, then `Hⁿ(C)` is finitely generated.

Since localization is exact and commutes with mapping cones, `Hⁿ(C)_g` is the cohomology of the
mapping cone of `φ_g`. Because `P_g` is a bounded above complex of projective modules, `φ_g`
factors in the derived category through the local model `L ⟶ M_g` by a chain map `χ : P_g ⟶ L`,
and the mapping cones of `φ_g` and `χ` are isomorphic in the derived category. The mapping cone of
`χ` is a bounded above complex of finitely generated projective modules, exact in degrees
`≥ n + 1`, so its cycles in degree `n` are finitely generated
(`TauCeti.Huber.IsPseudoCoherentOver.ker_d`). Finite generation is local on `Spec A`
(`Module.Finite.of_localizationSpan'`).

## References

* [Stacks Project, Tag 066D](https://stacks.math.columbia.edu/tag/066D), pseudo-coherence is local
  on `Spec A`.
* [Stacks Project, Tag 08E4](https://stacks.math.columbia.edu/tag/08E4), pseudo-coherent complexes
  on schemes.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe u

namespace CochainComplex

namespace LocalizationSpanResolution

open mappingCone

section Finite

open DerivedCategory Pretriangulated

variable {A : Type u} [CommRing A]

/-- Let `ψ : L ⟶ M` be a quasi-isomorphism from a bounded above complex of finitely generated
projective modules, and `φ : P ⟶ M` a map from another one whose mapping cone is exact in every
degree `≥ n`. Then the cohomology of the mapping cone of `φ` in degree `n - 1` is finitely
generated: up to isomorphism in the derived category, the mapping cone is that of a map `P ⟶ L`,
a bounded above complex of finitely generated projective modules. -/
private lemma finite_homology_mappingCone_of_quasiIso {R : Type u} [CommRing R]
    {P M L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : P ⟶ M) (ψ : L ⟶ M) [QuasiIso ψ]
    (n bP bL : ℤ) [P.IsStrictlyLE bP] [L.IsStrictlyLE bL]
    (hP : ∀ i, Module.Projective R (P.X i) ∧ Module.Finite R (P.X i))
    (hL : ∀ i, Module.Projective R (L.X i) ∧ Module.Finite R (L.X i))
    (hφ : ∀ i, n ≤ i → (mappingCone φ).ExactAt i) :
    Module.Finite R ((mappingCone φ).homology (n - 1)) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  have (i : ℤ) : Projective (P.X i) := have := (hP i).1; inferInstance
  have : P.IsKProjective := isKProjective_of_projective P bP
  obtain ⟨χ, hχ⟩ := IsKProjective.Q_map_surjective P L (Q.map φ ≫ inv (Q.map ψ))
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ (mappingCone_triangle_distinguished χ)
    (mappingCone_triangle_distinguished φ) (Arrow.isoMk (Iso.refl _) (asIso (Q.map ψ))
      (by simp [hχ]))
  -- the cohomology of the two mapping cones agrees
  let eH (i : ℤ) : (mappingCone χ).homology i ≅ (mappingCone φ).homology i :=
    ((homologyFunctorFactors _ i).app _).symm ≪≫ (homologyFunctor _ i).mapIso
      (Triangle.π₃.mapIso e) ≪≫ (homologyFunctorFactors _ i).app _
  -- the mapping cone of `χ` is a bounded above complex of finite projective modules
  have hterm (i : ℤ) : Module.Projective R ((mappingCone χ).X i) ∧
      Module.Finite R ((mappingCone χ).X i) := by
    obtain ⟨_, _⟩ := hP (i + 1)
    obtain ⟨_, _⟩ := hL i
    let f := homotopyCofiber.XEquiv χ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)
    exact ⟨Module.Projective.of_equiv f.symm, Module.Finite.equiv f.symm⟩
  have := isStrictlyLE_mappingCone χ bP bL (max bP bL)
  have hex (i : ℤ) (hi : n - 1 < i) : (mappingCone χ).ExactAt i := by
    rw [exactAt_iff_isZero_homology]
    exact ((exactAt_iff_isZero_homology _ _).1 (hφ i (by lia))).of_iso (eH i)
  have hZ := (TauCeti.Huber.IsPseudoCoherentOver.ker_d (mappingCone χ) (max bP bL) (n - 1)
    (fun i _ ↦ have := (hterm i).1; have := (hterm i).2;
      TauCeti.Huber.IsPseudoCoherentOver.of_projective) hex (n - 1) le_rfl).finite
  have : Module.Finite R ((mappingCone χ).homology (n - 1)) :=
    Module.Finite.of_surjective _
      ((mappingCone χ).moduleCatKerHomologyClass_surjective (n := n - 1) (m := n - 1 + 1)
        (by simp))
  exact Module.Finite.equiv (eH (n - 1)).toLinearEquiv

/-- Let `φ : P ⟶ M` be a map from a bounded above complex of finitely generated projective
modules whose mapping cone is exact in every degree `≥ n`. If, for every `g` in a set `s`
generating the unit ideal, the localization of `M` at `g` receives a quasi-isomorphism from a
bounded above complex of finitely generated projective modules, then the cohomology of the mapping
cone of `φ` in degree `n - 1` is finitely generated. -/
private lemma finite_homology_mappingCone {P M : CochainComplex (ModuleCat.{u} A) ℤ}
    (φ : P ⟶ M) (n bP : ℤ) [P.IsStrictlyLE bP]
    (hP : ∀ i, Module.Projective A (P.X i) ∧ Module.Finite A (P.X i))
    (hφ : ∀ i, n ≤ i → (mappingCone φ).ExactAt i) (s : Set A) (hs : Ideal.span s = ⊤)
    (hM : ∀ g ∈ s, ∃ (L : CochainComplex (ModuleCat.{u} (Localization.Away g)) ℤ) (bL : ℤ)
      (ψ : L ⟶ ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex
        _).obj M), L.IsStrictlyLE bL ∧ QuasiIso ψ ∧
        ∀ i, Module.Projective (Localization.Away g) (L.X i) ∧
          Module.Finite (Localization.Away g) (L.X i)) :
    Module.Finite A ((mappingCone φ).homology (n - 1)) := by
  let T := (mappingCone φ).homology (n - 1)
  refine Module.Finite.of_localizationSpan' s hs (Rₚ := fun g ↦ Localization.Away g.val)
    (Mₚ := fun g ↦ T.localizedModule (Submonoid.powers g.val))
    (fun g ↦ T.localizedModuleMkLinearMap (Submonoid.powers g.val)) fun g ↦ ?_
  obtain ⟨L, bL, ψ, hL, hψ, hLfin⟩ := hM g.val g.property
  let G := ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers g.val)
  let P' : CochainComplex _ ℤ := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hP' (i : ℤ) : Module.Projective (Localization.Away g.val) (P'.X i) ∧
      Module.Finite (Localization.Away g.val) (P'.X i) := by
    obtain ⟨_, _⟩ := hP i
    -- the terms of `P'` are, by definition of the localization functor, the localized modules
    -- `(P.X i).localizedModule`, whose `A`-module structure the lemmas below need
    change Module.Projective (Localization (Submonoid.powers g.val))
      ((P.X i).localizedModule (Submonoid.powers g.val)) ∧
      Module.Finite (Localization (Submonoid.powers g.val))
        ((P.X i).localizedModule (Submonoid.powers g.val))
    exact ⟨Module.projective_of_isLocalizedModule (Submonoid.powers g.val)
        ((P.X i).localizedModuleMkLinearMap (Submonoid.powers g.val)),
      Module.Finite.of_isLocalizedModule (Submonoid.powers g.val)
        ((P.X i).localizedModuleMkLinearMap (Submonoid.powers g.val))⟩
  -- localization commutes with mapping cones and cohomology
  let eT (i : ℤ) : G.obj ((mappingCone φ).homology i) ≅
      (mappingCone ((G.mapHomologicalComplex _).map φ)).homology i :=
    ((G.mapHomologicalComplexCompHomologyFunctorIso _ i).app _).symm ≪≫
      (homologyFunctor _ _ i).mapIso (mappingCone.mapHomologicalComplexIso φ G)
  have := finite_homology_mappingCone_of_quasiIso ((G.mapHomologicalComplex _).map φ) ψ n bP bL
    hP' hLfin fun i hi ↦ by
      rw [exactAt_iff_isZero_homology]
      exact (G.map_isZero ((exactAt_iff_isZero_homology _ _).1 (hφ i hi))).of_iso (eT i).symm
  exact Module.Finite.equiv (eT (n - 1)).toLinearEquiv.symm

/-- If the localizations of `M` at a set of elements generating the unit ideal receive
quasi-isomorphisms from bounded above complexes, the cohomology of `M` is bounded above. -/
private lemma exists_isZero_homology (s : Set A) (hs : Ideal.span s = ⊤)
    (M : CochainComplex (ModuleCat.{u} A) ℤ)
    (hM : ∀ g ∈ s, ∃ (L : CochainComplex (ModuleCat.{u} (Localization.Away g)) ℤ) (bL : ℤ)
      (ψ : L ⟶ ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex
        _).obj M), L.IsStrictlyLE bL ∧ QuasiIso ψ ∧
        ∀ i, Module.Projective (Localization.Away g) (L.X i) ∧
          Module.Finite (Localization.Away g) (L.X i)) :
    ∃ b : ℤ, ∀ i, b < i → IsZero (M.homology i) := by
  classical
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).1 hs
  choose L bL ψ hL hψ _ using hM
  let B : A → ℤ := fun g ↦ if h : g ∈ s then bL g h else 0
  refine ⟨∑ g ∈ t, |B g|, fun i hi ↦ ?_⟩
  suffices h : ∀ x : M.homology i, x = 0 by
    have : Subsingleton (M.homology i) := ⟨fun x y ↦ (h x).trans (h y).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  intro x
  refine Module.eq_zero_of_isLocalized_span (t : Set A) ht
    (fun g ↦ (M.homology i).localizedModule (Submonoid.powers g.val))
    (fun g ↦ (M.homology i).localizedModuleMkLinearMap _) x fun g ↦ ?_
  have hg : g.val ∈ s := hts g.property
  let G := ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers g.val)
  have := hL g.val hg
  have := hψ g.val hg
  have hb : bL g.val hg < i := by
    have h₁ : B g.val = bL g.val hg := by simp [B, hg]
    have h₂ : |B g.val| ≤ ∑ g ∈ t, |B g| :=
      Finset.single_le_sum (f := fun g ↦ |B g|) (fun _ _ ↦ abs_nonneg _) g.property
    have := le_abs_self (B g.val)
    lia
  have hz : IsZero (G.obj (M.homology i)) := ((L g.val hg).isZero_of_isLE (bL g.val hg) i hb).of_iso
    (((G.mapHomologicalComplexCompHomologyFunctorIso _ i).app M).symm ≪≫
      (asIso (homologyMap (ψ g.val hg) i)).symm)
  exact (ModuleCat.subsingleton_of_isZero hz).elim _ _

end Finite

end LocalizationSpanResolution

variable {A : Type u} [CommRing A]

open LocalizationSpanResolution in
/-- **Finite free models of complexes descend along Zariski covers.** Let `M` be a complex of
modules over a commutative ring `A`, and `s ⊆ A` a set generating the unit ideal. Suppose that for
every `g ∈ s` the localization `M_g` receives a quasi-isomorphism from a bounded above complex of
finitely generated projective `A_g`-modules. Then `M` receives a quasi-isomorphism from a bounded
above complex of finitely generated free `A`-modules.

This is the locality of pseudo-coherence on `Spec A` (Stacks, Tag 066D), the algebraic input to
the statement that a pseudo-coherent complex on an affine scheme `Spec A` comes from a bounded
above complex of finitely generated projective `A`-modules (Stacks, Section 36.10, Tag 08E4). -/
theorem exists_quasiIso_finite_free_of_localizationSpan (s : Set A) (hs : Ideal.span s = ⊤)
    (M : CochainComplex (ModuleCat.{u} A) ℤ)
    (hM : ∀ g ∈ s, ∃ (L : CochainComplex (ModuleCat.{u} (Localization.Away g)) ℤ) (bL : ℤ)
      (ψ : L ⟶ ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex
        _).obj M), L.IsStrictlyLE bL ∧ QuasiIso ψ ∧
        ∀ i, Module.Projective (Localization.Away g) (L.X i) ∧
          Module.Finite (Localization.Away g) (L.X i)) :
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (φ : P ⟶ M) (b : ℤ), P.IsStrictlyLE b ∧
      QuasiIso φ ∧ ∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i) := by
  obtain ⟨b, hb⟩ := exists_isZero_homology s hs M hM
  obtain ⟨P, φ, hP, hφ, hfree⟩ := exists_quasiIso_finite_free_of_finite_homology_mappingCone M b hb
    fun n P φ _ hP hφ ↦ by
      have := finite_homology_mappingCone φ (n + 1) b
        (fun i ↦ have := (hP i).1; ⟨inferInstance, (hP i).2⟩) hφ s hs hM
      rwa [add_sub_cancel_right] at this
  exact ⟨P, φ, b, hP, hφ, hfree⟩

end CochainComplex
