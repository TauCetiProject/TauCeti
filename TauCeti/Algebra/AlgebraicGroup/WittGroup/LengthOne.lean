/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.WittGroup.Frobenius
public import TauCeti.Algebra.AlgebraicGroup.WittGroup.Scheme

/-!
# Witt vectors of length one: `W_1 ≅ 𝔾ₐ` and `W_1^1 ≅ αₚ`

A Witt vector of length one is just its zeroth coordinate, and the zeroth coordinate of a sum of
Witt vectors is the sum of the zeroth coordinates. So the Witt vector group `W_1`
(`TauCeti.WittGroup.coordinateHopfAlgebra`) is the additive group `𝔾ₐ`
(`TauCeti.AdditiveGroup.coordinateHopfAlgebra`): its coordinate Hopf algebra `R[X₀]`, with
comultiplication `X₀ ↦ X₀ ⊗ 1 + 1 ⊗ X₀`, is identified with `R[x] = Sym_R(R)` by `X₀ ↦ x`.
On `A`-points this is the identification `W_1(A) ≅ A` of a Witt vector of length one with its
zeroth coordinate (`TruncatedWittVector.oneEquiv`).

Over a base of prime characteristic `p` the identification carries the relative Frobenius `F` of
`W_1`, which raises the coordinate to its `p`-th power, to the Frobenius `x ↦ xᵖ` of `𝔾ₐ`. Hence
it restricts to the Frobenius kernels: the finite Witt group `W_1^1 = ker(F : W_1 → W_1)`
(`TauCeti.WittGroup.frobeniusKernelHopfAlgebra`), with coordinate algebra `R[X₀]/(X₀ᵖ)`, is the
group `αₚ` (`TauCeti.AlphaP.CoordinateRing`), with coordinate algebra `R[x]/(xᵖ)`.

So `αₚ` is the smallest of the finite Witt groups `W_n^m`, out of which the contravariant
Dieudonné module of a finite commutative local–local group scheme over a perfect field is built.
(`W_1` itself is not finite: it is the length-one case of the Witt vector groups `W_n`.)

## Main declarations

* `TauCeti.WittGroup.coordinateHopfAlgebraIsoAdditiveGroup`: the isomorphism `W_1 ≅ 𝔾ₐ` of
  coordinate Hopf algebras, sending the coordinate `X₀` to `x`
  (`TauCeti.WittGroup.coordinateHopfAlgebraIsoAdditiveGroup_hom_X`), and
  `TauCeti.WittGroup.groupSchemeIsoAdditiveGroup`, the same isomorphism of group schemes.
* `TauCeti.WittGroup.toAdd_pointsMulEquiv_mapDomain_coordinateHopfAlgebraIsoAdditiveGroup_hom`:
  on `A`-points it is the identification `W_1(A) ≅ A` by the zeroth coordinate.
* `TauCeti.WittGroup.iterateFrobenius_comp_coordinateHopfAlgebraIsoAdditiveGroup_hom`: it
  intertwines the Frobenius of `W_1` with the Frobenius of `𝔾ₐ`.
* `TauCeti.WittGroup.frobeniusKernelHopfAlgebraIsoAlphaP`: the induced isomorphism `W_1^1 ≅ αₚ`,
  compatible with the inclusions into `W_1` and `𝔾ₐ`
  (`TauCeti.WittGroup.mkQuotient_comp_frobeniusKernelHopfAlgebraIsoAlphaP_hom`).

## References

* R. Pink, *Finite group schemes*, lecture course WS 2004/05, ETH Zürich lecture notes, §22,
  <https://people.math.ethz.ch/~pink/ftp/FGS/CompleteNotes.pdf>.
* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Mathematics 302, Springer,
  1972, Chapter III, §1.
-/

public section

noncomputable section

open CategoryTheory MvPolynomial WithConv

namespace TauCeti

namespace WittGroup

universe u v

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]

/-- The coordinate algebra isomorphism `R[X₀] ≃ R[x]`, `X₀ ↦ x`, underlying
`TauCeti.WittGroup.coordinateHopfAlgebraIsoAdditiveGroup`. -/
private def additiveGroupAlgEquiv :
    coordinateHopfAlgebra p 1 R ≃ₐ[R] SymmetricAlgebra R R :=
  (coordinateAlgEquiv p 1 R).symm.trans <|
    (renameEquiv R Equiv.ulift.symm).trans (AdditiveGroup.coordinateAlgEquiv R).symm

private theorem additiveGroupAlgEquiv_X :
    additiveGroupAlgEquiv p R (coordinateAlgEquiv p 1 R (X 0)) = SymmetricAlgebra.ι R R 1 := by
  apply (AdditiveGroup.coordinateAlgEquiv R).injective
  simp only [additiveGroupAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.apply_symm_apply, renameEquiv_apply, rename_X, AdditiveGroup.coordinateAlgEquiv_ι_one]
  exact congrArg X (Subsingleton.elim _ _)

private theorem counitAlgHom_comp_additiveGroupAlgEquiv :
    (Bialgebra.counitAlgHom R (SymmetricAlgebra R R)).comp
        (additiveGroupAlgEquiv p R).toAlgHom =
      Bialgebra.counitAlgHom R (coordinateHopfAlgebra p 1 R) := by
  refine coordinateHopfAlgebra_algHom_ext p 1 R fun i ↦ ?_
  rw [Subsingleton.elim i 0, AlgHom.comp_apply]
  simp [additiveGroupAlgEquiv_X, SymmetricAlgebra.algebraMapInv_ι]

private theorem map_comp_comul_additiveGroupAlgEquiv :
    (Algebra.TensorProduct.map (additiveGroupAlgEquiv p R).toAlgHom
        (additiveGroupAlgEquiv p R).toAlgHom).comp
        (Bialgebra.comulAlgHom R (coordinateHopfAlgebra p 1 R)) =
      (Bialgebra.comulAlgHom R (SymmetricAlgebra R R)).comp
        (additiveGroupAlgEquiv p R).toAlgHom := by
  refine coordinateHopfAlgebra_algHom_ext p 1 R fun i ↦ ?_
  rw [Subsingleton.elim i 0]
  simp [additiveGroupAlgEquiv_X, SymmetricAlgebra.comul_ι]

/-- **The Witt vector group of length one is the additive group**, `W_1 ≅ 𝔾ₐ`: the coordinate
Hopf algebra `R[X₀]` of `W_1` is identified with the coordinate Hopf algebra `R[x]` of `𝔾ₐ` by
`X₀ ↦ x`. This is a Hopf algebra isomorphism because the zeroth coordinate of a sum of Witt
vectors is the sum of the zeroth coordinates. -/
def coordinateHopfAlgebraIsoAdditiveGroup :
    coordinateHopfAlgebra p 1 R ≅ AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.isoMk <| BialgEquiv.ofAlgEquiv (additiveGroupAlgEquiv p R)
    (counitAlgHom_comp_additiveGroupAlgEquiv p R) (map_comp_comul_additiveGroupAlgEquiv p R)

-- The `simp` lemmas below fix the function type of the coercion to the carriers in `simp`
-- normal form: `simp` first rewrites the carrier `↑(AdditiveGroup.coordinateHopfAlgebra R)` of
-- the bundled object to `SymmetricAlgebra R R` (and the carrier of the bundled `αₚ` to the
-- quotient ring), after which a statement phrased with the bundled carriers no longer matches.

/-- The isomorphism `W_1 ≅ 𝔾ₐ` sends the coordinate `X₀` of `W_1` to the coordinate `x` of
`𝔾ₐ`. -/
@[simp]
theorem coordinateHopfAlgebraIsoAdditiveGroup_hom_X (i : Fin 1) :
    DFunLike.coe (F := coordinateHopfAlgebra p 1 R →ₐc[R] SymmetricAlgebra R R)
        (coordinateHopfAlgebraIsoAdditiveGroup p R).hom.hom (coordinateAlgEquiv p 1 R (X i)) =
      SymmetricAlgebra.ι R R 1 := by
  rw [Subsingleton.elim i 0]
  exact additiveGroupAlgEquiv_X p R

/-- The inverse of the isomorphism `W_1 ≅ 𝔾ₐ` sends the coordinate `x` of `𝔾ₐ` to the
coordinate `X₀` of `W_1`. -/
@[simp]
theorem coordinateHopfAlgebraIsoAdditiveGroup_inv_ι :
    DFunLike.coe (F := SymmetricAlgebra R R →ₐc[R] coordinateHopfAlgebra p 1 R)
        (coordinateHopfAlgebraIsoAdditiveGroup p R).inv.hom (SymmetricAlgebra.ι R R 1) =
      coordinateAlgEquiv p 1 R (X 0) := by
  rw [← coordinateHopfAlgebraIsoAdditiveGroup_hom_X p R 0]
  exact CommHopfAlgCat.inv_hom_apply _ _

/-- **The Witt vector group scheme of length one is the additive group scheme**, `W_1 ≅ 𝔾ₐ`, as
group schemes over `Spec R`: the relative spectrum of
`TauCeti.WittGroup.coordinateHopfAlgebraIsoAdditiveGroup`. -/
def groupSchemeIsoAdditiveGroup : groupScheme p 1 R ≅ AdditiveGroup.groupScheme R :=
  eqToIso (groupScheme_def p 1 R) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
      (coordinateHopfAlgebraIsoAdditiveGroup p R).op.symm ≪≫
    eqToIso (AdditiveGroup.groupScheme_def R).symm

/-- `TauCeti.WittGroup.groupSchemeIsoAdditiveGroup` is the relative spectrum of the coordinate
Hopf algebra isomorphism `TauCeti.WittGroup.coordinateHopfAlgebraIsoAdditiveGroup`, transported
along the definitions of the two group schemes as relative spectra. -/
theorem groupSchemeIsoAdditiveGroup_def :
    groupSchemeIsoAdditiveGroup p R =
      eqToIso (groupScheme_def p 1 R) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
          (coordinateHopfAlgebraIsoAdditiveGroup p R).op.symm ≪≫
        eqToIso (AdditiveGroup.groupScheme_def R).symm := (rfl)

section Points

variable {p R} {A : Type v} [CommRing A] [Algebra R A]

/-- **The isomorphism `W_1 ≅ 𝔾ₐ` on points.** The `A`-point of `W_1` corresponding to an
`A`-point of `𝔾ₐ` is the Witt vector of length one whose zeroth coordinate is the element of `A`
given by the `𝔾ₐ`-point: on points the isomorphism is the inverse of the zeroth-coordinate
identification `TruncatedWittVector.oneEquiv : W_1(A) ≃+* A`.

This is not a `simp` lemma: the `@[simp]` lemma `BialgHom.mapDomain_apply` already rewrites its
left-hand side. -/
theorem toAdd_pointsMulEquiv_mapDomain_coordinateHopfAlgebraIsoAdditiveGroup_hom
    (F : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    (pointsMulEquiv
        (BialgHom.mapDomain (coordinateHopfAlgebraIsoAdditiveGroup p R).hom.hom F)).toAdd =
      (TruncatedWittVector.oneEquiv p A).symm (AdditiveGroup.gaPointsMulEquiv F).toAdd := by
  rw [RingEquiv.eq_symm_apply]
  simp

end Points

section Frobenius

variable [CharP R p]

/-- The isomorphism `W_1 ≅ 𝔾ₐ` intertwines the relative Frobenius `F` of `W_1` with the
Frobenius `x ↦ xᵖ` of `𝔾ₐ`. -/
@[reassoc]
theorem iterateFrobenius_comp_coordinateHopfAlgebraIsoAdditiveGroup_hom :
    iterateFrobenius p 1 R 1 ≫ (coordinateHopfAlgebraIsoAdditiveGroup p R).hom =
      (coordinateHopfAlgebraIsoAdditiveGroup p R).hom ≫
        CommHopfAlgCat.ofHom (AdditiveGroup.frobeniusBialgHom R p) :=
  coordinateHopfAlgebra_hom_ext p 1 R fun _ ↦ by simp

/-- Under the isomorphism `W_1 ≅ 𝔾ₐ`, the ideal `(xᵖ)` cutting out `αₚ` pulls back to the kernel
Hopf ideal of the Frobenius of `W_1`, which cuts out `W_1^1`. -/
private theorem hopfIdeal_comapOfSurjective_coordinateHopfAlgebraIsoAdditiveGroup :
    (AlphaP.hopfIdeal (R := R) p).comapOfSurjective
        (coordinateHopfAlgebraIsoAdditiveGroup p R).hom.hom
        (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraIsoAdditiveGroup p R).hom).2 =
      CommHopfAlgCat.kernelHopfIdeal (iterateFrobenius p 1 R 1) := by
  have he := ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraIsoAdditiveGroup p R).hom
  have h := congrArg CommHopfAlgCat.kernelHopfIdeal
    (iterateFrobenius_comp_coordinateHopfAlgebraIsoAdditiveGroup_hom p R)
  rw [CommHopfAlgCat.kernelHopfIdeal_comp, CommHopfAlgCat.kernelHopfIdeal_comp_of_surjective _ he.2,
    CommHopfAlgCat.kernelHopfIdeal_def (CommHopfAlgCat.ofHom _), CommHopfAlgCat.hom_ofHom,
    AlphaP.map_augmentation_frobeniusBialgHom_eq_hopfIdeal] at h
  rw [← h]
  exact HopfIdeal.comapOfSurjective_map_of_bijective _ _ he

/-- **The finite Witt group `W_1^1` is `αₚ`.** Over a base of prime characteristic `p`, the
isomorphism `W_1 ≅ 𝔾ₐ` identifies the Frobenius kernel `W_1^1 = ker(F : W_1 → W_1)`, with
coordinate algebra `R[X₀]/(X₀ᵖ)`, with `αₚ`, with coordinate algebra `R[x]/(xᵖ)`. -/
def frobeniusKernelHopfAlgebraIsoAlphaP :
    frobeniusKernelHopfAlgebra p 1 R 1 ≅ CommHopfAlgCat.of R (AlphaP.CoordinateRing (R := R) p) :=
  CommHopfAlgCat.quotientIsoOfComapEq (coordinateHopfAlgebraIsoAdditiveGroup p R)
    (AlphaP.hopfIdeal p) (hopfIdeal_comapOfSurjective_coordinateHopfAlgebraIsoAdditiveGroup p R)

/-- The isomorphism `W_1^1 ≅ αₚ` is compatible with the isomorphism `W_1 ≅ 𝔾ₐ` and the
inclusions `W_1^1 ↪ W_1` and `αₚ ↪ 𝔾ₐ`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_frobeniusKernelHopfAlgebraIsoAlphaP_hom :
    CommHopfAlgCat.mkQuotient _ _ ≫ (frobeniusKernelHopfAlgebraIsoAlphaP p R).hom =
      (coordinateHopfAlgebraIsoAdditiveGroup p R).hom ≫
        CommHopfAlgCat.mkQuotient (AdditiveGroup.coordinateHopfAlgebra R) (AlphaP.hopfIdeal p) :=
  CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom _ _ _

/-- The isomorphism `W_1^1 ≅ αₚ` sends the class of the coordinate `X₀` of `W_1` to the class of
the coordinate `x` of `𝔾ₐ`.

The ideal `(xᵖ)` is written as `Ideal.span {xᵖ}` rather than `(AlphaP.hopfIdeal p).toIdeal`,
which the `simp` lemma `TauCeti.AlphaP.hopfIdeal_toIdeal` rewrites to it. -/
@[simp]
theorem frobeniusKernelHopfAlgebraIsoAlphaP_hom_mk_X (i : Fin 1) :
    DFunLike.coe (F := coordinateHopfAlgebra p 1 R ⧸
          (CommHopfAlgCat.kernelHopfIdeal (iterateFrobenius p 1 R 1)).toIdeal →ₐc[R]
        AlphaP.CoordinateRing (R := R) p) (frobeniusKernelHopfAlgebraIsoAlphaP p R).hom.hom
        (Ideal.Quotient.mk (CommHopfAlgCat.kernelHopfIdeal (iterateFrobenius p 1 R 1)).toIdeal
          (coordinateAlgEquiv p 1 R (X i))) =
      Ideal.Quotient.mk (Ideal.span {(SymmetricAlgebra.ι R R 1 : SymmetricAlgebra R R) ^ p})
        (SymmetricAlgebra.ι R R 1) := by
  rw [frobeniusKernelHopfAlgebraIsoAlphaP, CommHopfAlgCat.quotientIsoOfComapEq_hom_mk,
    coordinateHopfAlgebraIsoAdditiveGroup_hom_X]
  -- The two quotient maps agree because `AlphaP.hopfIdeal_toIdeal` holds by `rfl`; rewriting with
  -- it is blocked by the quotient's two-sidedness instance, which mentions the Hopf ideal.
  rfl

/-- The inverse of the isomorphism `W_1^1 ≅ αₚ` sends the class of the coordinate `x` of `𝔾ₐ` to
the class of the coordinate `X₀` of `W_1`.

This is not a `simp` lemma: `simp` rewrites the carrier of the bundled `αₚ`, through
`TauCeti.AlphaP.hopfIdeal_toIdeal`, to a quotient ring that the left-hand side cannot be stated
over. -/
theorem frobeniusKernelHopfAlgebraIsoAlphaP_inv_mk_ι :
    DFunLike.coe (F := AlphaP.CoordinateRing (R := R) p →ₐc[R] coordinateHopfAlgebra p 1 R ⧸
          (CommHopfAlgCat.kernelHopfIdeal (iterateFrobenius p 1 R 1)).toIdeal)
        (frobeniusKernelHopfAlgebraIsoAlphaP p R).inv.hom
        (Ideal.Quotient.mk (Ideal.span {(SymmetricAlgebra.ι R R 1 : SymmetricAlgebra R R) ^ p})
          (SymmetricAlgebra.ι R R 1)) =
      Ideal.Quotient.mk (CommHopfAlgCat.kernelHopfIdeal (iterateFrobenius p 1 R 1)).toIdeal
        (coordinateAlgEquiv p 1 R (X 0)) := by
  rw [← frobeniusKernelHopfAlgebraIsoAlphaP_hom_mk_X p R 0]
  exact CommHopfAlgCat.inv_hom_apply _ _

end Frobenius

end WittGroup

end TauCeti
