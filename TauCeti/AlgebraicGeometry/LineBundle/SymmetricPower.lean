/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.TensorPow
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic

/-!
# Symmetric powers of invertible sheaves

For an `𝒪_X`-module `M` on a scheme `X`, multiplying `n` factors in `Sym¹ M ≅ M` gives a morphism

`M^{⊗n} ⟶ Symⁿ M`

(`SheafOfModules.tensorPowToSymmetricPower`, natural in `M` and carrying the block decomposition of
tensor powers to the multiplication of symmetric powers). It is an epimorphism
(`SheafOfModules.epi_tensorPowToSymmetricPower`), because the symmetric algebra is generated in
degree one and tensor products of epimorphisms of sheaves of modules are epimorphisms.

If `M` is invertible, then so is `Symⁿ M`: it is finite locally free of rank `1.multichoose n = 1`
(`TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_symmetricPower`). An epimorphism between
invertible sheaves is an isomorphism, so `M^{⊗n} ⟶ Symⁿ M` is an isomorphism for an invertible
sheaf (`TauCeti.AlgebraicGeometry.isIso_tensorPowToSymmetricPower`). Symmetric powers thus restrict
to endofunctors of invertible sheaves (`TauCeti.AlgebraicGeometry.InvertibleSheaf.symmetricPower`),
and the tensor power `L^{⊗n}` of an invertible sheaf `L` is its `n`-th symmetric power
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.objTensorPowIsoSymmetricPower`), naturally in `L`.
For a morphism `g' : X' ⟶ X`, the graded symmetric algebra of an invertible sheaf commutes with
pullback
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGradedSymmetricAlgebraToQuasicoherentIso`):
this is `pullbackGradedSymmetricAlgebraIso` for the underlying quasicoherent sheaf, natural in `L`.

On `X`, the multiplication `Symⁱ L ⊗ Symʲ L ⟶ Symⁱ⁺ʲ L` of symmetric powers corresponds to the
block decomposition of tensor powers
(`SheafOfModules.tensorPowAddIso_hom_comp_tensorPowToSymmetricPower`). This compares the relatively
ample line bundles of `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple`, defined
through sections of tensor powers, with the section algebra
`TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebra`, built from symmetric powers, whose
relative `Proj` recovers a polarised scheme (SGA 1, Exposé VIII, §7).

## Main declarations

* `TauCeti.AlgebraicGeometry.isIso_tensorPowToSymmetricPower`: for an invertible sheaf `M`, the
  multiplication `M^{⊗n} ⟶ Symⁿ M` is an isomorphism, and so is its version
  `TauCeti.AlgebraicGeometry.isIso_tensorPowToGradedSymmetricAlgebra` with values in the
  degree-`n` component of the graded symmetric algebra.
* `TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_symmetricPower`: symmetric powers of an
  invertible sheaf are invertible.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.symmetricPower`: symmetric powers as endofunctors of
  invertible sheaves.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.objTensorPowIsoSymmetricPower`: the isomorphism
  `L^{⊗n} ≅ Symⁿ L`, natural in `L` (`objTensorPowIsoSymmetricPower_hom_hom_naturality`).
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGradedSymmetricAlgebraToQuasicoherentIso`:
  the isomorphism `g'^* Sym L ≅ Sym (g'^* L)` of graded symmetric algebras, natural in `L`
  (`pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom_naturality`) and compatible with
  composition of pullbacks
  (`pullbackComp_hom_app_comp_pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom`).

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §3.1 and §4.6.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The symmetric powers of an invertible sheaf are invertible: `Symⁿ M` is finite locally free of
rank `1.multichoose n = 1`. -/
instance SheafOfModules.isInvertible_symmetricPower (M : X.Modules)
    [SheafOfModules.isInvertible X M] (n : ℕ) :
    SheafOfModules.isInvertible X ((_root_.SheafOfModules.symmetricPower X.sheaf n).obj M) := by
  let E : FiniteLocallyFreeSheaf X := ⟨M, X.isInvertible_le_isFiniteLocallyFree M ‹_›⟩
  have hE := (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E).mp ‹_›
  have h := (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one
    ((FiniteLocallyFreeSheaf.symmetricPower X n).obj E)).mpr fun x ↦ by
      rw [FiniteLocallyFreeSheaf.rank_symmetricPower_apply, hE x, Nat.multichoose_one]
  rwa [FiniteLocallyFreeSheaf.symmetricPower_obj_obj] at h

/-- For an invertible sheaf `M`, the multiplication `M^{⊗n} ⟶ Symⁿ M` is an isomorphism: it is an
epimorphism between invertible sheaves. -/
instance isIso_tensorPowToSymmetricPower (M : X.Modules) [SheafOfModules.isInvertible X M]
    (n : ℕ) : IsIso (SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) M n) :=
  -- The tensor power of sheaves of modules is the one of `X.Modules` up to unfolding, so the
  -- invertibility of `M^{⊗n}` is supplied explicitly.
  @Scheme.Modules.Hom.isIso_of_epi_of_isInvertible X (TauCeti.tensorPow (C := X.Modules) M n) _
    (InvertibleSheaf.objTensorPow ⟨M, ‹_›⟩ n).property _
    (SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) M n)
    (SheafOfModules.epi_tensorPowToSymmetricPower M n)

/-- For a quasicoherent sheaf `F` whose underlying module is invertible, the multiplication
`F^{⊗n} ⟶ Symⁿ F` into the degree-`n` component of the graded symmetric algebra is an
isomorphism. -/
instance isIso_tensorPowToGradedSymmetricAlgebra (F : QuasicoherentSheaf X)
    [SheafOfModules.isInvertible X F.obj] (n : ℕ) :
    IsIso (tensorPowToGradedSymmetricAlgebra F n) := by
  -- The factors live in the sheaf category, so supply their isomorphism instances explicitly.
  have h {A B : X.Modules} (p : A = B) : IsIso (eqToHom p) := (eqToIso p).isIso_hom
  rw [tensorPowToGradedSymmetricAlgebra_def]
  exact IsIso.comp_isIso' (isIso_tensorPowToSymmetricPower F.obj n) (h _)

namespace InvertibleSheaf

variable (X) in
/-- The `n`-th symmetric power, as an endofunctor of invertible sheaves on `X`. -/
@[expose]
noncomputable def symmetricPower (n : ℕ) : InvertibleSheaf X ⥤ InvertibleSheaf X :=
  (SheafOfModules.isInvertible X).lift
    ((SheafOfModules.isInvertible X).ι ⋙ _root_.SheafOfModules.symmetricPower X.sheaf n)
    fun L ↦ SheafOfModules.isInvertible_symmetricPower L.obj n

/-- The underlying sheaf of the `n`-th symmetric power of `L` is `Symⁿ L`. -/
@[simp]
theorem symmetricPower_obj_obj (n : ℕ) (L : InvertibleSheaf X) :
    ((symmetricPower X n).obj L).obj = (_root_.SheafOfModules.symmetricPower X.sheaf n).obj L.obj :=
  (rfl)

/-- The `n`-th symmetric power of a morphism of invertible sheaves is the symmetric power of the
underlying morphism. -/
@[simp]
theorem symmetricPower_map_hom (n : ℕ) {L L' : InvertibleSheaf X} (φ : L ⟶ L') :
    ((symmetricPower X n).map φ).hom = (_root_.SheafOfModules.symmetricPower X.sheaf n).map φ.hom :=
  (rfl)

/-- **The tensor powers of an invertible sheaf are its symmetric powers.** The multiplication
`L^{⊗n} ⟶ Symⁿ L` is an isomorphism of invertible sheaves. -/
noncomputable def objTensorPowIsoSymmetricPower (L : InvertibleSheaf X) (n : ℕ) :
    L.objTensorPow n ≅ (symmetricPower X n).obj L :=
  -- `tensorPowToSymmetricPower` is a morphism of sheaves of modules out of their tensor power,
  -- which is the tensor power `L.objTensorPow n` of `X.Modules` up to unfolding instances; so it
  -- is made an isomorphism in `X.Modules` explicitly.
  ObjectProperty.isoMk _ (@asIso X.Modules _ _ _
    (SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) L.obj n)
    (isIso_tensorPowToSymmetricPower L.obj n))

/-- The isomorphism `L^{⊗n} ≅ Symⁿ L` is the multiplication of `n` factors. -/
@[simp]
theorem objTensorPowIsoSymmetricPower_hom_hom (L : InvertibleSheaf X) (n : ℕ) :
    (L.objTensorPowIsoSymmetricPower n).hom.hom =
      SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) L.obj n :=
  (rfl)

/-- The isomorphism `L^{⊗n} ≅ Symⁿ L` is natural in `L`. -/
@[reassoc]
theorem objTensorPowIsoSymmetricPower_hom_hom_naturality {L L' : InvertibleSheaf X} (φ : L ⟶ L')
    (n : ℕ) :
    TauCeti.tensorPowMap φ.hom n ≫ (L'.objTensorPowIsoSymmetricPower n).hom.hom =
      (L.objTensorPowIsoSymmetricPower n).hom.hom ≫ ((symmetricPower X n).map φ).hom :=
  SheafOfModules.tensorPowToSymmetricPower_naturality (R := X.sheaf) φ.hom n

variable {X' : Scheme.{u}}

/-- The comparison `g'^* Sym L ≅ Sym (g'^* L)` of graded symmetric algebras with pullback, for an
invertible sheaf `L`: `pullbackGradedSymmetricAlgebraIso` for the underlying quasicoherent sheaf,
followed by the identification of `g'^* L` as a quasicoherent sheaf. -/
noncomputable def pullbackGradedSymmetricAlgebraToQuasicoherentIso (g' : X' ⟶ X)
    (L : InvertibleSheaf X) :
    (GradedQuasicoherentAlgebra.pullback g').obj
        ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)) ≅
      (gradedSymmetricAlgebra X').obj ((toQuasicoherent X').obj ((pullback g').obj L)) :=
  pullbackGradedSymmetricAlgebraIso g' _ ≪≫
    (gradedSymmetricAlgebra X').mapIso ((pullbackToQuasicoherentIso g').app L).symm

/-- The comparison `g'^* Sym L ⟶ Sym (g'^* L)` is that of the underlying quasicoherent sheaf,
followed by the symmetric algebra of the identification of `g'^* L` as a quasicoherent sheaf. -/
theorem pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom (g' : X' ⟶ X)
    (L : InvertibleSheaf X) :
    (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).hom =
      (pullbackGradedSymmetricAlgebraIso g' ((toQuasicoherent X).obj L)).hom ≫
        (gradedSymmetricAlgebra X').map ((pullbackToQuasicoherentIso g').inv.app L) :=
  -- `Iso.trans_hom`, `Functor.mapIso_hom`, `Iso.symm_hom` and `Iso.app_hom` hold by definition
  (rfl)

/-- The comparison `g'^* Sym L ≅ Sym (g'^* L)` is natural in the invertible sheaf `L`. -/
@[reassoc]
theorem pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom_naturality (g' : X' ⟶ X)
    {L K : InvertibleSheaf X} (φ : L ⟶ K) :
    (GradedQuasicoherentAlgebra.pullback g').map
        ((gradedSymmetricAlgebra X).map ((toQuasicoherent X).map φ)) ≫
        (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' K).hom =
      (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).hom ≫
        (gradedSymmetricAlgebra X').map ((toQuasicoherent X').map ((pullback g').map φ)) := by
  rw [pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom,
    pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom,
    pullbackGradedSymmetricAlgebraIso_hom_naturality_assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (_ ≫ (gradedSymmetricAlgebra X').map ·)
    ((pullbackToQuasicoherentIso g').inv.naturality φ)

/-- The comparison `g'^* Sym L ≅ Sym (g'^* L)` is compatible with composition: for
`g'' : X'' ⟶ X'`, the comparison along `g'' ≫ g'`, preceded by `g''^* g'^* ≅ (g'' ≫ g')^*`, is
the pullback along `g''` of the comparison along `g'`, followed by the comparison along `g''` for
`g'^* L` and by the symmetric algebra of `g''^* g'^* L ≅ (g'' ≫ g')^* L`. -/
theorem pullbackComp_hom_app_comp_pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom
    {X'' : Scheme.{u}} (g'' : X'' ⟶ X') (g' : X' ⟶ X) (L : InvertibleSheaf X) :
    (GradedQuasicoherentAlgebra.pullbackComp g'' g').hom.app _ ≫
        (pullbackGradedSymmetricAlgebraToQuasicoherentIso (g'' ≫ g') L).hom =
      (GradedQuasicoherentAlgebra.pullback g'').map
          (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).hom ≫
        (pullbackGradedSymmetricAlgebraToQuasicoherentIso g'' ((pullback g').obj L)).hom ≫
          (gradedSymmetricAlgebra X'').map
            ((toQuasicoherent X'').map ((pullbackComp g'' g').hom.app L)) := by
  rw [pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom,
    pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom,
    pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom,
    reassoc_of% pullbackComp_hom_app_comp_pullbackGradedSymmetricAlgebraIso_hom, Functor.map_comp,
    Category.assoc, Category.assoc]
  have nat := pullbackGradedSymmetricAlgebraIso_hom_naturality g'' _
    ((pullbackToQuasicoherentIso g').inv.app L)
  dsimp only [Functor.comp_obj] at nat
  rw [reassoc_of% nat, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    pullbackComp_hom_app_comp_pullbackToQuasicoherentIso_inv_app]

end InvertibleSheaf

end TauCeti.AlgebraicGeometry
