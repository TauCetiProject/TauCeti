/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.StupidFiltration
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology

/-!
# The filtration of hypercohomology by brutal truncations

Let `K` be a cochain complex of abelian sheaves on a site. Its hypercohomology `ℍ^n(K)`
(`TauCeti.CategoryTheory.hypercohomology`) is the group of morphisms `ℤ[0] ⟶ K[n]` in the derived
category, through Mathlib's tautological shift sequence on `preadditiveCoyoneda`. So the filtration
by brutal truncations `DerivedCategory.homStupidFiltration` for `Z = ℤ[0]` is a filtration of
`ℍ^n(K)`: `TauCeti.CategoryTheory.mem_homStupidFiltration_iff_hypercohomology` identifies its
`p`-th piece with the image of the map `ℍ^n(σ^{≥ p} K) ⟶ ℍ^n(K)` induced by the inclusion of the
brutal truncation `σ^{≥ p} K`. For the de Rham complex `Ω^•` of a complex manifold, this image is
the Hodge filtration `F^p`, the image of the hypercohomology of `Ω^{≥ p}`.

The general results of `TauCeti.Algebra.Homology.DerivedCategory.StupidFiltration` apply as they
stand: the filtration is decreasing, it is everything for `p ≤ q` when `K` vanishes in degrees
`< q`, and since `ℤ[0]` lies in degree `0` it vanishes for `p > n` with no condition on `K`
(`DerivedCategory.homStupidFiltration_singleFunctor_eq_bot`).

If a semiring acts on the complex by cochain endomorphisms, it acts on hypercohomology and the
filtration consists of submodules. This applies to complex scalars on a holomorphic de Rham
complex viewed as a complex of abelian sheaves, even though the category of all abelian sheaves
is not complex linear.

## References

Adapted from `hodgeFiltration` and `hodgeFiltrationComplexSubmodule` in
[HodgeConjecture, Filtration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean),
which defines the Hodge filtration as this image for the holomorphic de Rham complex on the
complex points of a smooth complex variety.
-/

public section

open CategoryTheory DerivedCategory

universe v w

namespace TauCeti.CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]

/-- A class of `ℍ^n(K)` lies in the `p`-th piece of the filtration by brutal truncations of
`Hom(ℤ[0], K[n])` exactly when it is in the image of the map `ℍ^n(σ^{≥ p} K) ⟶ ℍ^n(K)` induced by
the inclusion of the brutal truncation `σ^{≥ p} K`. -/
theorem mem_homStupidFiltration_iff_hypercohomology
    {K : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ} {p n : ℤ}
    (x : ((hypercohomology (J := J)).shift n).obj (Q.obj K)) :
    x ∈ homStupidFiltration ((singleFunctor _ 0).obj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))) K p n ↔
      ∃ y, ((hypercohomology (J := J)).shift n).map
        (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p))) y = x :=
  -- `hypercohomology` is `preadditiveCoyoneda` with Mathlib's tautological shift sequence: a class
  -- of `ℍ^n(K)` is a morphism `ℤ[0] ⟶ K⟦n⟧`, and the map induced by `g` is `· ≫ g⟦n⟧'`, as in
  -- Mathlib's `preadditiveCoyoneda_homologySequenceδ_apply`
  mem_homStupidFiltration

end TauCeti.CategoryTheory

namespace RingHom

open TauCeti.CategoryTheory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
  {R : Type*} [Semiring R] {K L : CochainComplex A ℤ}
  (ρ : R →+* End K) (Z : DerivedCategory A) (n : ℤ)

/-- The brutal-truncation filtration on shifted derived morphisms is stable under an action
on the target complex. -/
noncomputable def derivedHomFiltration (p : ℤ) :
    letI := ρ.derivedHomModule Z n
    Submodule R (Z ⟶ (Q.obj K)⟦n⟧) :=
  letI := ρ.derivedHomModule Z n
  { homStupidFiltration Z K p n with
    smul_mem' := by
      intro r x hx
      rw [derivedHom_smul]
      exact comp_shift_map_mem_homStupidFiltration (ρ r).asHom hx }

/-- The additive subgroup underlying the stable filtration is the usual truncation image. -/
@[simp]
theorem derivedHomFiltration_toAddSubmonoid (p : ℤ) :
    letI := ρ.derivedHomModule Z n
    (ρ.derivedHomFiltration Z n p).toAddSubmonoid =
      (homStupidFiltration Z K p n).toAddSubmonoid := by
  unfold derivedHomFiltration
  rfl

/-- The filtration on shifted derived morphisms is decreasing. -/
theorem antitone_derivedHomFiltration :
    letI := ρ.derivedHomModule Z n
    Antitone (ρ.derivedHomFiltration Z n) :=
  fun _ _ h ↦ antitone_homStupidFiltration Z K n h

/-- An equivariant map of complexes preserves the brutal-truncation filtration. -/
theorem derivedHomLinearMap_mem (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) {p : ℤ} {x : Z ⟶ (Q.obj K)⟦n⟧}
    (hx : letI := ρ.derivedHomModule Z n; x ∈ ρ.derivedHomFiltration Z n p) :
    letI := σ.derivedHomModule Z n
    ρ.derivedHomLinearMap Z n σ f hf x ∈ σ.derivedHomFiltration Z n p := by
  rw [derivedHomLinearMap_apply]
  unfold derivedHomFiltration at hx ⊢
  exact comp_shift_map_mem_homStupidFiltration f hx

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  {K' L' : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ}
  (ρ' : R →+* End K') (n' : ℤ)

/-- The hypercohomology filtration is the submodule given by the image of brutal truncation. -/
noncomputable abbrev hypercohomologyFiltration :=
  ρ'.derivedHomFiltration (hypercohomologySource (J := J)) n'

/-- A class belongs to the hypercohomology filtration exactly when it lifts to the truncation. -/
theorem mem_hypercohomologyFiltration_iff {p : ℤ}
    (x : ((hypercohomology (J := J)).shift n').obj (Q.obj K')) :
    letI := ρ'.hypercohomologyModule n'
    x ∈ ρ'.hypercohomologyFiltration n' p ↔
      ∃ y, ((hypercohomology (J := J)).shift n').map
        (Q.map (K'.ιStupidTrunc (ComplexShape.embeddingUpIntGE p))) y = x := by
  unfold hypercohomologyFiltration derivedHomFiltration
  exact TauCeti.CategoryTheory.mem_homStupidFiltration_iff_hypercohomology x

/-- The hypercohomology filtration is decreasing. -/
theorem antitone_hypercohomologyFiltration :
    letI := ρ'.hypercohomologyModule n'
    Antitone (ρ'.hypercohomologyFiltration n') :=
  ρ'.antitone_derivedHomFiltration (hypercohomologySource (J := J)) n'

/-- An equivariant cochain map preserves the filtration on hypercohomology. -/
theorem hypercohomologyLinearMap_mem (σ : R →+* End L') (f : K' ⟶ L')
    (hf : f ∈ ρ'.equivariantHom σ) {p : ℤ}
    {x : ((hypercohomology (J := J)).shift n').obj (Q.obj K')}
    (hx : letI := ρ'.hypercohomologyModule n'; x ∈ ρ'.hypercohomologyFiltration n' p) :
    letI := σ.hypercohomologyModule n'
    ρ'.hypercohomologyLinearMap n' σ f hf x ∈ σ.hypercohomologyFiltration n' p :=
  ρ'.derivedHomLinearMap_mem (hypercohomologySource (J := J)) n' σ f hf hx

end RingHom
