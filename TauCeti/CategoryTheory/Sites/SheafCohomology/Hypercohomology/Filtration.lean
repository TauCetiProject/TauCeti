/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.StupidFiltration
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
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

section Action

variable {R : Type*} [Semiring R] {K L : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ}
  (ρ : R →+* End K) (n : ℤ)

/-- A semiring action on the complex induces an action by additive maps on hypercohomology. -/
@[expose] noncomputable def hypercohomologyAction :
    R →+* AddMonoid.End (((hypercohomology (J := J)).shift n).obj (Q.obj K)) :=
  let F := Q ⋙ (hypercohomology (J := J)).shift n
  let a := (F.mapEndRingHom K).comp ρ
  { toFun := fun r ↦ (a r).asHom.hom
    map_one' := by rw [map_one]; rfl
    map_mul' := by intro r s; rw [map_mul]; rfl
    map_zero' := by rw [map_zero]; rfl
    map_add' := by intro r s; rw [map_add]; rfl }

private lemma hypercohomologyAction_apply (r : R)
    (x : ((hypercohomology (J := J)).shift n).obj (Q.obj K)) :
    hypercohomologyAction ρ n r x =
      ((((hypercohomology (J := J)).shift n).map (Q.map (ρ r).asHom)).hom) x := by
  let F := Q ⋙ (hypercohomology (J := J)).shift n
  change (((F.mapEndRingHom K) (ρ r)).asHom).hom x = _
  rw [show (F.mapEndRingHom K) (ρ r) = F.mapEnd K (ρ r) from
    congrFun (F.coe_mapEndRingHom K) (ρ r)]
  rfl

/-- The module structure induced by a semiring action on the cochain complex. -/
noncomputable abbrev hypercohomologyModule :
    Module R (((hypercohomology (J := J)).shift n).obj (Q.obj K)) :=
  Module.compHom _ (hypercohomologyAction ρ n)

/-- The filtration by brutal truncations is stable under the action on hypercohomology. -/
@[expose] noncomputable def hypercohomologyFiltration (p : ℤ) :
    letI := hypercohomologyModule ρ n
    Submodule R (((hypercohomology (J := J)).shift n).obj (Q.obj K)) :=
  letI := hypercohomologyModule ρ n
  { homStupidFiltration ((singleFunctor _ 0).obj
      ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))) K p n with
    smul_mem' := by
      intro r x hx
      change hypercohomologyAction ρ n r x ∈ _
      rw [hypercohomologyAction_apply]
      exact comp_shift_map_mem_homStupidFiltration (ρ r).asHom hx }

/-- A class is in the filtered submodule precisely when it lifts to the truncation. -/
theorem mem_hypercohomologyFiltration_iff {p : ℤ}
    (x : ((hypercohomology (J := J)).shift n).obj (Q.obj K)) :
    letI := hypercohomologyModule ρ n
    x ∈ hypercohomologyFiltration ρ n p ↔
      ∃ y, ((hypercohomology (J := J)).shift n).map
        (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p))) y = x :=
  mem_homStupidFiltration_iff_hypercohomology x

/-- An equivariant cochain map induces a linear map on hypercohomology. -/
@[expose] noncomputable def hypercohomologyLinearMap (σ : R →+* End L) (f : K ⟶ L)
    (hf : ∀ r, (ρ r).asHom ≫ f = f ≫ (σ r).asHom) :
    letI := hypercohomologyModule ρ n
    letI := hypercohomologyModule σ n
    ((hypercohomology (J := J)).shift n).obj (Q.obj K) →ₗ[R]
      ((hypercohomology (J := J)).shift n).obj (Q.obj L) :=
  letI := hypercohomologyModule ρ n
  letI := hypercohomologyModule σ n
  { (((hypercohomology (J := J)).shift n).map (Q.map f)).hom with
    map_smul' := fun r x ↦ by
      let F := Q ⋙ (hypercohomology (J := J)).shift n
      change (((hypercohomology (J := J)).shift n).map (Q.map f)).hom
        (hypercohomologyAction ρ n r x) =
        hypercohomologyAction σ n r
          ((((hypercohomology (J := J)).shift n).map (Q.map f)).hom x)
      rw [hypercohomologyAction_apply, hypercohomologyAction_apply]
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (by rw [← F.map_comp, ← F.map_comp, hf r] :
          F.map (ρ r).asHom ≫ F.map f = F.map f ≫ F.map (σ r).asHom)) x }

/-- The filtration of hypercohomology by submodules is decreasing. -/
theorem antitone_hypercohomologyFiltration :
    letI := hypercohomologyModule ρ n
    Antitone (hypercohomologyFiltration ρ n) :=
  fun _ _ h ↦ antitone_homStupidFiltration _ K n h

/-- The induced linear map preserves the filtration, using the truncated cochain map
on a representative of the class. -/
theorem hypercohomologyLinearMap_mem (σ : R →+* End L) (f : K ⟶ L)
    (hf : ∀ r, (ρ r).asHom ≫ f = f ≫ (σ r).asHom) {p : ℤ}
    {x : ((hypercohomology (J := J)).shift n).obj (Q.obj K)}
    (hx : x ∈ hypercohomologyFiltration ρ n p) :
    hypercohomologyLinearMap ρ n σ f hf x ∈ hypercohomologyFiltration σ n p :=
  comp_shift_map_mem_homStupidFiltration f hx

/-- An equivariant quasi-isomorphism gives a linear equivalence on hypercohomology.
No assertion about the inverse preserving the filtration is needed. -/
noncomputable def hypercohomologyLinearEquiv (σ : R →+* End L) (f : K ⟶ L)
    (hf : ∀ r, (ρ r).asHom ≫ f = f ≫ (σ r).asHom) [QuasiIso f] :
    letI := hypercohomologyModule ρ n
    letI := hypercohomologyModule σ n
    ((hypercohomology (J := J)).shift n).obj (Q.obj K) ≃ₗ[R]
      ((hypercohomology (J := J)).shift n).obj (Q.obj L) := by
  letI := hypercohomologyModule ρ n
  letI := hypercohomologyModule σ n
  exact LinearEquiv.ofBijective (hypercohomologyLinearMap ρ n σ f hf)
    (ConcreteCategory.bijective_of_isIso (((hypercohomology (J := J)).shift n).map (Q.map f)))

end Action


end TauCeti.CategoryTheory
