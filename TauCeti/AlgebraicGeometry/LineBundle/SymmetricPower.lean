/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.TensorPow
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.SectionAlgebra
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
import TauCeti.CategoryTheory.Monoidal.Epi

/-!
# Symmetric powers of invertible sheaves

For an `𝒪_X`-module `M` on a scheme `X`, multiplying `n` factors in `Sym¹ M ≅ M` gives a morphism

`M^{⊗n} ⟶ Symⁿ M`

(`SheafOfModules.tensorPowToSymmetricPower`, natural in `M` and carrying the block decomposition of
tensor powers to the multiplication of symmetric powers). On a scheme it is an epimorphism
(`TauCeti.AlgebraicGeometry.epi_tensorPowToSymmetricPower`), because the symmetric algebra is
generated in degree one and tensor products of epimorphisms of `𝒪_X`-modules are epimorphisms.

If `M` is invertible, then so is `Symⁿ M`: it is finite locally free of rank `1.multichoose n = 1`
(`TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_symmetricPower`). An epimorphism between
invertible sheaves is an isomorphism, so `M^{⊗n} ⟶ Symⁿ M` is an isomorphism for an invertible
sheaf (`TauCeti.AlgebraicGeometry.isIso_tensorPowToSymmetricPower`). Symmetric powers thus restrict
to endofunctors of invertible sheaves (`TauCeti.AlgebraicGeometry.InvertibleSheaf.symmetricPower`),
and the tensor power `L^{⊗n}` of an invertible sheaf `L` is its `n`-th symmetric power
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.objTensorPowIsoSymmetricPower`).

Consequently the section algebra `⨁ₙ f_* Symⁿ L` of an invertible sheaf `L` relative to
`f : X ⟶ S` (`TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebra`) has the direct images
`f_* L^{⊗n}` of the tensor powers of `L` as homogeneous components
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraObjXIso`), and under these
identifications its multiplication is the block decomposition of tensor powers
(`SheafOfModules.tensorPowAddIso_hom_comp_tensorPowToSymmetricPower`). This compares the relatively
ample line bundles of `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple`, defined through
sections of tensor powers, with the graded algebra whose relative `Proj` recovers a polarised
scheme (SGA 1, Exposé VIII, §7).

## Main declarations

* `TauCeti.AlgebraicGeometry.isIso_tensorPowToSymmetricPower`: for an invertible sheaf `M`, the
  multiplication `M^{⊗n} ⟶ Symⁿ M` is an isomorphism.
* `TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_symmetricPower`: symmetric powers of an
  invertible sheaf are invertible.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.symmetricPower`: symmetric powers as endofunctors of
  invertible sheaves.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.objTensorPowIsoSymmetricPower`: the isomorphism
  `L^{⊗n} ≅ Symⁿ L`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraObjXIso`: the degree-`n` component of
  the section algebra of `L` is `f_* L^{⊗n}`.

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

/-- On a scheme, the multiplication `M^{⊗n} ⟶ Symⁿ M` is an epimorphism: the symmetric algebra is
generated in degree one. -/
instance epi_tensorPowToSymmetricPower
    (M : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) (n : ℕ) :
    Epi (SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) M n) := by
  induction n with
  | zero =>
    rw [SheafOfModules.tensorPowToSymmetricPower_zero (R := X.sheaf) M]
    exact ((SheafOfModules.symmetricPowerZeroIso X.sheaf).app M).symm.isIso_hom.epi_of_iso
  | succ n ih =>
    rw [SheafOfModules.tensorPowToSymmetricPower_succ (R := X.sheaf) M n]
    -- Tensor products of epimorphisms are epimorphisms in the abelian category `X.Modules`; the
    -- instance is found there, and transported to sheaves of modules by unfolding.
    have h : ∀ {A B C D : X.Modules} (f : A ⟶ B) (g : C ⟶ D), Epi f → Epi g → Epi (f ⊗ₘ g) :=
      fun _ _ _ _ ↦ inferInstance
    exact epi_comp'
      (h _ _ ((SheafOfModules.symmetricPowerOneIso X.sheaf).app M).symm.isIso_hom.epi_of_iso ih)
      (epi_comp' (SheafOfModules.epi_symmetricPowerMul (R := X.sheaf) M 1 n)
        (eqToIso (congrArg (fun k ↦ (SheafOfModules.symmetricPower X.sheaf k).obj M)
          (add_comm 1 n))).isIso_hom.epi_of_iso)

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
    (epi_tensorPowToSymmetricPower M n)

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
  ObjectProperty.isoMk _ (@asIso X.Modules _ _ _
    (SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) L.obj n)
    (isIso_tensorPowToSymmetricPower L.obj n))

/-- The isomorphism `L^{⊗n} ≅ Symⁿ L` is the multiplication of `n` factors. -/
@[simp]
theorem objTensorPowIsoSymmetricPower_hom_hom (L : InvertibleSheaf X) (n : ℕ) :
    (L.objTensorPowIsoSymmetricPower n).hom.hom =
      SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) L.obj n :=
  (rfl)

/-- The degree-`n` component of the section algebra `⨁ₙ f_* Symⁿ L` of an invertible sheaf `L` is
the direct image `f_* L^{⊗n}` of its `n`-th tensor power. -/
noncomputable def sectionAlgebraObjXIso {S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] (L : InvertibleSheaf X) (n : ℕ) :
    (Scheme.Modules.pushforward f).obj (TauCeti.tensorPow L.obj n) ≅
      ((sectionAlgebra f).obj L).obj.X n :=
  (Scheme.Modules.pushforward f).mapIso (@asIso X.Modules _ _ _
    (SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) L.obj n)
    (isIso_tensorPowToSymmetricPower L.obj n)) ≪≫
    eqToIso (sectionAlgebra_obj_obj_X f L n).symm

/-- The identification of `f_* L^{⊗n}` with the degree-`n` component of the section algebra is
the direct image of the multiplication `L^{⊗n} ⟶ Symⁿ L`. -/
@[simp]
theorem sectionAlgebraObjXIso_hom {S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] (L : InvertibleSheaf X) (n : ℕ) :
    (sectionAlgebraObjXIso f L n).hom =
      (Scheme.Modules.pushforward f).map
          (SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) L.obj n) ≫
        eqToHom (sectionAlgebra_obj_obj_X f L n).symm :=
  (rfl)

end InvertibleSheaf

end TauCeti.AlgebraicGeometry
