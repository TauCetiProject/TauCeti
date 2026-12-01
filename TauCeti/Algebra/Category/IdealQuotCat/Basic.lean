/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.LinearAlgebra.Quotient.ScalarMap

/-!
# The category of quotients of a module by ideals

Let `M` be a module over a commutative ring `R`. Mazur and Rubin's category `Quot_R(M)` has one
object for each ideal `I` of `R`, standing for the quotient `M ⧸ I M`, and its morphisms
`M ⧸ I M → M ⧸ J M` are the maps given by multiplication by a scalar `r` with `r I ⊆ J`
(`Ideal.smulMapQ`). A morphism is the induced map, not the scalar: different scalars acting by the
same map give the same morphism, and composition multiplies the scalars.

In Mazur and Rubin's theory of Kolyvagin systems `M` is a Galois representation `T` with
coefficients in `R`. Local conditions on `T` propagate to the quotients `T ⧸ I T` along this
category, and a Selmer structure is cartesian when its local conditions are compatible with the
injective morphisms. Over a local ring with maximal ideal `𝔪 = (ϖ)` these include the maps
`ϖ ^ (j - i) : T ⧸ 𝔪 ^ i T → T ⧸ 𝔪 ^ j T` for free `T`, `i ≤ j` and `ϖ ^ (j - 1) ≠ 0`
(`Ideal.smulMapQ_injective_pow`). The functor to representations records that the morphisms are
equivariant for an action on `T` by `R`-linear maps.
The equivariant coefficient projection `T → T ⧸ I T` is the map along which local conditions
are propagated.

## Main definitions

* `TauCeti.IdealQuotCat R M`: the category `Quot_R(M)`, whose objects are the ideals of `R`.
* `TauCeti.IdealQuotCat.scalarHom`: the morphism `M ⧸ I M → M ⧸ J M` given by a scalar `r` with
  `r I ⊆ J`.
* `TauCeti.IdealQuotCat.toModuleCat`: the faithful functor `I ↦ M ⧸ I M` to `R`-modules.
* `TauCeti.IdealQuotCat.toRep`: for a representation `ρ` of a monoid `G` on `M`, the faithful
  functor `I ↦ M ⧸ I M` to representations of `G`; the morphisms of `Quot_R(M)` are
  `G`-equivariant.
* `Representation.idealQuotientProjection`: the equivariant projection `M → M ⧸ I M`.

## Main results

* `TauCeti.IdealQuotCat.exists_eq_scalarHom`: every morphism is given by a scalar.
* `TauCeti.IdealQuotCat.scalarHom_comp_scalarHom`: `r` followed by `s` is `s * r`.
* `TauCeti.IdealQuotCat.scalarHom_one`: the scalar `1` gives the identity.
* `Representation.idealQuotientProjection_comp_map_scalarHom`: the scalar compatibility square
  for coefficient projections.
* `Representation.existsUnique_idealQuotientProjection_comp`: an equivariant map killing `I M`
  factors uniquely through the coefficient projection `M → M ⧸ I M`.

## References

* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. 168 (2004), no. 799,
  Example 1.1.3 and Definition 1.1.4.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti

/-- **The category of quotients of a module.** Mazur and Rubin's `Quot_R(M)` for a module `M`
over a commutative ring `R`: an object is an ideal `I` of `R`, standing for the quotient
`M ⧸ I M`, and the morphisms are given by multiplication by scalars (`TauCeti.IdealQuotCat.Hom`).
-/
structure IdealQuotCat (R : Type u) [Semiring R] (M : Type v) where
  /-- The ideal `I` of an object, which stands for the quotient `M ⧸ I M`. -/
  ideal : Ideal R

namespace IdealQuotCat

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A morphism `I ⟶ J` of `Quot_R(M)`: an `R`-linear map `M ⧸ I M → M ⧸ J M` that is
multiplication by some scalar `r` with `r I ⊆ J`. -/
@[ext]
structure Hom (X Y : IdealQuotCat R M) where
  /-- The underlying linear map `M ⧸ I M → M ⧸ J M`. -/
  hom : M ⧸ X.ideal • (⊤ : Submodule R M) →ₗ[R] M ⧸ Y.ideal • (⊤ : Submodule R M)
  exists_eq_smulMapQ' :
    ∃ (r : R) (h : X.ideal ≤ Y.ideal.colon {r}), hom = Ideal.smulMapQ M r h

instance : Category (IdealQuotCat R M) where
  Hom := Hom
  id X := ⟨LinearMap.id, 1, fun a ha ↦ by simpa using ha, (Ideal.smulMapQ_one_self _).symm⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, by
    obtain ⟨r, hr, hf⟩ := f.exists_eq_smulMapQ'
    obtain ⟨s, hs, hg⟩ := g.exists_eq_smulMapQ'
    exact ⟨s * r, _, by rw [hf, hg, Ideal.smulMapQ_comp_smulMapQ]⟩⟩

variable {X Y Z : IdealQuotCat R M}

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem hom_id (X : IdealQuotCat R M) : (𝟙 X : X ⟶ X).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  (rfl)

/-- The morphism `M ⧸ I M → M ⧸ J M` of `Quot_R(M)` given by multiplication by `r`, for
`r I ⊆ J`. -/
def scalarHom (r : R) (h : X.ideal ≤ Y.ideal.colon {r}) : X ⟶ Y :=
  ⟨Ideal.smulMapQ M r h, r, h, rfl⟩

@[simp]
theorem hom_scalarHom (r : R) (h : X.ideal ≤ Y.ideal.colon {r}) :
    (scalarHom r h).hom = Ideal.smulMapQ M r h :=
  (rfl)

/-- Every morphism of `Quot_R(M)` is multiplication by a scalar. -/
theorem exists_eq_scalarHom (f : X ⟶ Y) :
    ∃ (r : R) (h : X.ideal ≤ Y.ideal.colon {r}), f = scalarHom r h := by
  obtain ⟨r, h, hf⟩ := f.exists_eq_smulMapQ'
  exact ⟨r, h, hom_ext hf⟩

/-- Multiplication by `r` followed by multiplication by `s` is multiplication by `s * r`. -/
@[simp]
theorem scalarHom_comp_scalarHom {r s : R} (hr : X.ideal ≤ Y.ideal.colon {r})
    (hs : Y.ideal ≤ Z.ideal.colon {s}) :
    scalarHom r hr ≫ scalarHom s hs = scalarHom (s * r) (Ideal.le_colon_singleton_mul hr hs) :=
  hom_ext (Ideal.smulMapQ_comp_smulMapQ hr hs)

/-- Multiplication by `1` is the identity morphism. -/
@[simp]
theorem scalarHom_one (h : X.ideal ≤ X.ideal.colon {1}) : scalarHom (1 : R) h = 𝟙 X :=
  hom_ext (Ideal.smulMapQ_one_self h)

variable (R M) in
/-- The functor `Quot_R(M) ⥤ ModuleCat R` sending an ideal `I` to the quotient `M ⧸ I M`. -/
@[expose, simps]
def toModuleCat : IdealQuotCat R M ⥤ ModuleCat.{v} R where
  obj X := ModuleCat.of R (M ⧸ X.ideal • (⊤ : Submodule R M))
  map f := ModuleCat.ofHom f.hom

instance : (toModuleCat R M).Faithful where
  map_injective h := hom_ext (ModuleCat.hom_ext_iff.mp h)

section Rep

variable {G : Type*} [Monoid G] (ρ : Representation R G M)

/-- The functor `Quot_R(M) ⥤ Rep R G` sending an ideal `I` to the representation of `G` on
`M ⧸ I M` induced by `ρ`. That it is a functor says that the morphisms of `Quot_R(M)` are
`G`-equivariant. -/
@[expose] def toRep : IdealQuotCat R M ⥤ Rep.{v} R G where
  obj X := Rep.of (ρ.quotient (X.ideal • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top _ (ρ g))
  map {X Y} f := Rep.ofHom <| f.hom.intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦ by
    obtain ⟨r, h, hf⟩ := f.exists_eq_smulMapQ'
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    simp [hf]

@[simp]
theorem toRep_obj_ρ_apply_mk (X : IdealQuotCat R M) (g : G) (x : M) :
    ((toRep ρ).obj X).ρ g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  (rfl)

@[simp]
theorem toRep_map_hom_apply (f : X ⟶ Y) (x : M ⧸ X.ideal • (⊤ : Submodule R M)) :
    ((toRep ρ).map f).hom x = f.hom x :=
  (rfl)

/-- The representation functor preserves the underlying linear map of a quotient morphism. -/
@[simp]
theorem toRep_map_hom_toLinearMap (f : X ⟶ Y) :
    ((toRep ρ).map f).hom.toLinearMap = f.hom :=
  (rfl)

instance : (toRep ρ).Faithful where
  map_injective {X Y _ _} h := hom_ext <| LinearMap.ext fun x ↦
    congrArg (fun φ : (toRep ρ).obj X ⟶ (toRep ρ).obj Y ↦ φ.hom x) h

end Rep

end IdealQuotCat

end TauCeti

namespace Representation

open TauCeti TauCeti.IdealQuotCat

variable {R : Type u} [CommRing R] {G : Type*} [Monoid G]
  {M : Type v} [AddCommGroup M] [Module R M] (ρ : Representation R G M)

/-- The equivariant coefficient projection from `M` to `M / IM`. -/
def idealQuotientProjection (X : IdealQuotCat R M) : Rep.of ρ ⟶ (toRep ρ).obj X :=
  Rep.mkQ (Rep.of ρ) (X.ideal • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top _ (ρ g)

/-- The underlying linear map of coefficient reduction is the module quotient projection. -/
@[simp]
theorem idealQuotientProjection_hom_toLinearMap (X : IdealQuotCat R M) :
    (idealQuotientProjection ρ X).hom.toLinearMap = (X.ideal • (⊤ : Submodule R M)).mkQ :=
  (rfl)

/-- Coefficient reduction sends a vector to its quotient class. -/
@[simp]
theorem idealQuotientProjection_hom_apply (X : IdealQuotCat R M) (x : M) :
    (idealQuotientProjection ρ X).hom x = Submodule.Quotient.mk x :=
  (rfl)

/-- The coefficient projections commute with scalar-induced maps: projecting to `M ⧸ I M`
then applying `scalarHom r h` equals multiplying by `r` on `M` then projecting to `M ⧸ J M`. -/
theorem idealQuotientProjection_comp_map_scalarHom {X Y : IdealQuotCat R M} (r : R)
    (h : X.ideal ≤ Y.ideal.colon {r}) :
    idealQuotientProjection ρ X ≫ (toRep ρ).map (scalarHom r h) =
      (r • 𝟙 (Rep.of ρ)) ≫ idealQuotientProjection ρ Y := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  simp only [Rep.hom_comp_toLinearMap, toRep_map_hom_toLinearMap, hom_scalarHom,
    idealQuotientProjection_hom_toLinearMap, Rep.smul_hom, IntertwiningMap.toLinearMap_smul,
    Rep.hom_id, IntertwiningMap.toLinearMap_id]
  exact Ideal.smulMapQ_comp_mkQ h

/-- An equivariant map killing `IM` factors uniquely through coefficient reduction. -/
theorem existsUnique_idealQuotientProjection_comp (X : IdealQuotCat R M)
    {N : Rep.{v} R G} (f : Rep.of ρ ⟶ N)
    (hf : X.ideal • (⊤ : Submodule R M) ≤ LinearMap.ker f.hom.toLinearMap) :
    ∃! g : (toRep ρ).obj X ⟶ N, idealQuotientProjection ρ X ≫ g = f := by
  let g : (toRep ρ).obj X ⟶ N := Rep.ofHom
    ⟨(X.ideal • (⊤ : Submodule R M)).liftQ f.hom.toLinearMap hf, by
      intro a
      apply LinearMap.ext
      intro x
      induction x using Submodule.Quotient.induction_on with | H x =>
        simpa using Rep.hom_comm_apply f a x⟩
  refine ⟨g, ?_, ?_⟩
  · ext x
    exact Submodule.liftQ_apply (X.ideal • (⊤ : Submodule R M)) f.hom.toLinearMap (h := hf) x
  · intro g' hg'
    ext x
    induction x using Submodule.Quotient.induction_on with | H x =>
      exact congrArg (fun k ↦ k.hom x) hg'

end Representation
