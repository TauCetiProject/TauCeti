/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank
public import TauCeti.RingTheory.FormalGroup.Hom.Kernel

/-!
# The kernel of an isogeny of formal group laws as a group scheme

Let `R` be a complete local ring and `f` an isogeny out of a commutative formal group law over `R`.
Its kernel is the finite locally free commutative group scheme `Spec (R⟦X⟧ ⧸ (f))` over `Spec R`
(`TauCeti.FormalGroupHom.kernelGroupScheme`), for the Hopf algebra structure of
`TauCeti.RingTheory.FormalGroup.Hom.Kernel`. Its rank is the order of vanishing of the reduction of
`f` modulo the maximal ideal. The kernel is the ordinary spectrum and not the formal one, so that
over a domain `R` it has a generic fibre.

## Main definitions

* `TauCeti.FormalGroupHom.kernelGroupScheme`: the kernel of an isogeny.
* `TauCeti.FormalGroupHom.kernelGroupSchemeIsoHopfSpec`: it is the spectrum of `R⟦X⟧ ⧸ (f)`.
* `TauCeti.FormalGroupHom.kernelGroupSchemeMap`: the homomorphism of kernels given by a homomorphism
  of their coordinate Hopf algebras.

## Main results

* `TauCeti.FormalGroupHom.finrank_kernelGroupScheme`: the rank of the kernel of an isogeny.
* `TauCeti.FormalGroupHom.kernelGroupSchemeMap_comp_kernelGroupSchemeIsoHopfSpec_hom`: homomorphisms
  between kernels are the spectra of the homomorphisms of Hopf algebras.
* `TauCeti.FormalGroupHom.coordinateHopfAlgebraKernelGroupSchemeIso_hom_naturality`: on coordinate
  Hopf algebras they are the given homomorphisms.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer (1967), 158–183, §2.2.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite

universe u

namespace TauCeti

open FiniteLocallyFreeCommAffineGroupSchemeCat
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  {F G : FormalGroup R}

namespace FormalGroupHom

variable (f : FormalGroupHom F G) [f.IsIsogeny] [F.IsComm]

/-- The kernel of an isogeny `f` out of a commutative formal group law over a complete local ring
`R`: the finite locally free commutative group scheme `Spec (R⟦X⟧ ⧸ (f))` over `Spec R`. -/
def kernelGroupScheme : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).functor.obj (op (.of R f.KernelAlgebra))

/-- The coordinate Hopf algebra of the kernel of `f` is `R⟦X⟧ ⧸ (f)`. -/
def coordinateHopfAlgebraKernelGroupSchemeIso :
    coordinateHopfAlgebra R f.kernelGroupScheme ≅ .of R f.KernelAlgebra :=
  ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).unitIso.app (op (.of R f.KernelAlgebra))).unop

/-- The rank of the kernel of an isogeny is the order of vanishing of its reduction modulo the
maximal ideal. -/
theorem finrank_kernelGroupScheme (x : PrimeSpectrum R) :
    f.kernelGroupScheme.obj.obj.X.hom.finrank x =
      (f.toPowerSeries.map (residue R)).order.toNat := by
  let e := CommHopfAlgCat.ofIso ((forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat R)
    (CommHopfAlgCat R)).mapIso f.coordinateHopfAlgebraKernelGroupSchemeIso)
  calc
    _ = Module.rankAtStalk (R := R) (coordinateHopfAlgebra R f.kernelGroupScheme) x :=
      finrank_eq_rankAtStalk_coordinateHopfAlgebra R f.kernelGroupScheme x
    _ = Module.rankAtStalk (R := R) f.KernelAlgebra x :=
      congrFun (Module.rankAtStalk_eq_of_equiv e.toAlgEquiv.toLinearEquiv) x
    _ = Module.finrank R f.KernelAlgebra :=
      congrFun Module.rankAtStalk_eq_finrank_of_free x
    _ = _ := KernelAlgebra.finrank_eq_toNat_order_map f

/-- The kernel of an isogeny is the spectrum of the Hopf algebra `R⟦X⟧ ⧸ (f)`, as a group scheme
over `Spec R`. -/
def kernelGroupSchemeIsoHopfSpec :
    (affineGroupSchemeProperty (CommRingCat.of R)).ι.obj f.kernelGroupScheme.obj ≅
      (hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R f.KernelAlgebra)) :=
  (functorCompιIso R).app (op (.of R f.KernelAlgebra))

variable {f} {F' G' F'' G'' : FormalGroup R} {f' : FormalGroupHom F' G'} [f'.IsIsogeny] [F'.IsComm]
  {f'' : FormalGroupHom F'' G''} [f''.IsIsogeny] [F''.IsComm]

/-- The homomorphism of group schemes `ker f → ker f'` given by a homomorphism of the coordinate
Hopf algebras. -/
def kernelGroupSchemeMap (φ : f'.KernelAlgebra →ₐc[R] f.KernelAlgebra) :
    f.kernelGroupScheme ⟶ f'.kernelGroupScheme :=
  (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom φ).op

/-- The homomorphism of kernels given by `φ` is the spectrum of `φ`. -/
@[reassoc]
theorem kernelGroupSchemeMap_comp_kernelGroupSchemeIsoHopfSpec_hom
    (φ : f'.KernelAlgebra →ₐc[R] f.KernelAlgebra) :
    (affineGroupSchemeProperty (CommRingCat.of R)).ι.map (kernelGroupSchemeMap φ).hom ≫
        f'.kernelGroupSchemeIsoHopfSpec.hom =
      f.kernelGroupSchemeIsoHopfSpec.hom ≫
        (hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom φ).op :=
  (functorCompιIso R).hom.naturality (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom φ).op

/-- The identification of the coordinate Hopf algebra of the kernel with `R⟦X⟧ ⧸ (f)` is natural:
the homomorphism of kernels given by `φ` induces `φ` on coordinate Hopf algebras. -/
@[reassoc]
theorem coordinateHopfAlgebraKernelGroupSchemeIso_hom_naturality
    (φ : f'.KernelAlgebra →ₐc[R] f.KernelAlgebra) :
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).inverse.map (kernelGroupSchemeMap φ)).unop ≫
        f.coordinateHopfAlgebraKernelGroupSchemeIso.hom =
      f'.coordinateHopfAlgebraKernelGroupSchemeIso.hom ≫
        FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom φ :=
  Quiver.Hom.op_inj <|
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).unitIso.hom.naturality (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom φ).op).symm

variable (f) in
@[simp]
theorem kernelGroupSchemeMap_id :
    kernelGroupSchemeMap (BialgHom.id R f.KernelAlgebra) = 𝟙 f.kernelGroupScheme :=
  CategoryTheory.Functor.map_id _ _

@[reassoc]
theorem kernelGroupSchemeMap_comp (φ : f'.KernelAlgebra →ₐc[R] f.KernelAlgebra)
    (ψ : f''.KernelAlgebra →ₐc[R] f'.KernelAlgebra) :
    kernelGroupSchemeMap φ ≫ kernelGroupSchemeMap ψ = kernelGroupSchemeMap (φ.comp ψ) :=
  (Functor.map_comp _ _ _).symm

end FormalGroupHom

end TauCeti
