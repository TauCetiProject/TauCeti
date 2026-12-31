/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Evaluation
import TauCeti.AlgebraicGeometry.AbelianScheme.GlobalSections

/-!
# Invariant differentials of an abelian scheme

Let `π : A ⟶ S` be an abelian scheme with zero section `e`, and let `ω_{A/S} = e^* Ω_{A/S}` be its
module of invariant differentials (`TauCeti.GroupScheme.invariantDifferentials`). As for every group
scheme, translation gives an isomorphism `π^* ω_{A/S} ≅ Ω_{A/S}`
(`TauCeti.GroupScheme.pullbackInvariantDifferentialsIso`). Here we show that `ω_{A/S}`, which is
finite locally free, has rank the relative dimension of `A` at every point of `S`, and that
evaluation at the zero section is an isomorphism `π_* Ω_{A/S} ≅ ω_{A/S}`, when `S` is locally
Noetherian.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.pushforwardRelativeDifferentialsIso`: the isomorphism
  `π_* Ω_{A/S} ≅ ω_{A/S}` given by evaluation at the zero section.
* `TauCeti.AlgebraicGeometry.AbelianScheme.invariantDifferentialsBundleIsoFree` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.relativeDifferentialsBundleIsoFree`: over the spectrum of
  a local ring, `ω_{A/S}` and `Ω_{A/S}` are free on as many generators as the relative dimension.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.rank_relativeDifferentialsBundle_apply`: the rank of
  `Ω_{A/S}` at `x` is the relative dimension of `A` at `π x`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.rank_invariantDifferentialsBundle_apply`: the rank of
  `ω_{A/S}` at `s` is the relative dimension of `A` at `s`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isZero_invariantDifferentials_iff`: `ω_{A/S}` vanishes
  exactly when the relative dimension is zero.

## References

* G. Faltings and C.-L. Chai, *Degeneration of abelian varieties*, Chapter I, §1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti.GroupScheme

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} (A : AbelianScheme S)

/-- **The rank of `Ω_{A/S}`** at a point `x` of `A` is the relative dimension of `A` at the image of
`x` in `S`. -/
@[simp]
theorem rank_relativeDifferentialsBundle_apply (x : A.toScheme) :
    A.toOver.hom.relativeDifferentialsBundle.rank x = A.relativeDimension (A.toOver.hom x) := by
  -- Compute the rank on the fibre through `x`, which is smooth of constant relative dimension.
  let i := S.fromSpecResidueField (A.toOver.hom x)
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.toOver.hom) (g := i) x
    (IsLocalRing.closedPoint _) (S.fromSpecResidueField_apply _ _).symm
  have : SmoothOfRelativeDimension (A.relativeDimension (A.toOver.hom x))
      (pullback.snd A.toOver.hom i) :=
    A.smoothOfRelativeDimension_baseChange_fromSpecResidueField _
  rw [← hy, ← (IsPullback.of_hasPullback A.toOver.hom i).rank_relativeDifferentialsBundle, hy]
  exact (pullback.snd A.toOver.hom i).rank_relativeDifferentialsBundle_apply _ y

/-- **The rank of `ω_{A/S}`** at a point `s` is the relative dimension of `A` at `s`. -/
@[simp]
theorem rank_invariantDifferentialsBundle_apply (s : S) :
    (invariantDifferentialsBundle A.toOver).rank s = A.relativeDimension s := by
  rw [rank_invariantDifferentialsBundle_eq, rank_relativeDifferentialsBundle_apply,
    ← Scheme.Hom.comp_apply, A.zeroSection_comp_toOver_hom]
  rfl

/-- The module of invariant differentials of an abelian scheme vanishes exactly when the relative
dimension is zero at every point of the base. -/
theorem isZero_invariantDifferentials_iff :
    IsZero (invariantDifferentials A.toOver) ↔ ∀ s, A.relativeDimension s = 0 := by
  rw [← invariantDifferentialsBundle_obj, FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero]
  simp only [rank_invariantDifferentialsBundle_apply]

/-- Over the spectrum of a local ring `R`, for instance a discrete valuation ring, the module of
invariant differentials of an abelian scheme is free on `g` generators, where `g` is the relative
dimension at the closed point. -/
def invariantDifferentialsBundleIsoFree {R : CommRingCat.{u}} [IsLocalRing R]
    (A : AbelianScheme (Spec R)) :
    invariantDifferentialsBundle A.toOver ≅ FiniteLocallyFreeSheaf.free (Spec R)
      (ULift.{u} (Fin (A.relativeDimension (IsLocalRing.closedPoint R)))) :=
  FiniteLocallyFreeSheaf.isoFreeOfIsLocalRing _ (A.rank_invariantDifferentialsBundle_apply _)

/-- The trivialization of `ω_{A/S}` is the one of a finite locally free sheaf over a local ring. -/
lemma invariantDifferentialsBundleIsoFree_def {R : CommRingCat.{u}} [IsLocalRing R]
    (A : AbelianScheme (Spec R)) :
    A.invariantDifferentialsBundleIsoFree =
      FiniteLocallyFreeSheaf.isoFreeOfIsLocalRing _
        (A.rank_invariantDifferentialsBundle_apply _) :=
  (rfl)

/-- Over the spectrum of a local ring, for instance a field, the relative differentials of an
abelian scheme are free on `g` generators, where `g` is the relative dimension at the closed
point. -/
def relativeDifferentialsBundleIsoFree {R : CommRingCat.{u}} [IsLocalRing R]
    (A : AbelianScheme (Spec R)) :
    A.toOver.hom.relativeDifferentialsBundle ≅ FiniteLocallyFreeSheaf.free A.toScheme
      (ULift.{u} (Fin (A.relativeDimension (IsLocalRing.closedPoint R)))) :=
  GroupScheme.relativeDifferentialsBundleIsoFree A.toOver
    (A.rank_invariantDifferentialsBundle_apply _)

/-- The trivialization of `Ω_{A/S}` is the pullback of the trivialization of `ω_{A/S}`, read through
`π^* ω_{A/S} ≅ Ω_{A/S}`. -/
lemma relativeDifferentialsBundleIsoFree_def {R : CommRingCat.{u}} [IsLocalRing R]
    (A : AbelianScheme (Spec R)) :
    A.relativeDifferentialsBundleIsoFree =
      (pullbackInvariantDifferentialsBundleIso A.toOver).symm ≪≫
        (FiniteLocallyFreeSheaf.pullback A.toOver.hom).mapIso
            A.invariantDifferentialsBundleIsoFree ≪≫
          FiniteLocallyFreeSheaf.pullbackFreeIso A.toOver.hom _ :=
  GroupScheme.relativeDifferentialsBundleIsoFree_def _ _

/-- **Relative differentials on an abelian scheme are invariant.** For an abelian scheme
`π : A ⟶ S` over a locally Noetherian base, evaluation at the zero section is an isomorphism
`π_* Ω_{A/S} ≅ ω_{A/S}`. Its inverse sends a cotangent vector along the zero section to its
invariant extension. -/
def pushforwardRelativeDifferentialsIso [IsLocallyNoetherian S] :
    (Modules.pushforward A.toOver.hom).obj A.toOver.hom.relativeDifferentials ≅
      invariantDifferentials A.toOver :=
  GroupScheme.pushforwardRelativeDifferentialsIso A.toOver A.isIso_app

@[simp]
lemma pushforwardRelativeDifferentialsIso_hom [IsLocallyNoetherian S] :
    A.pushforwardRelativeDifferentialsIso.hom = evalOneRelativeDifferentials A.toOver :=
  GroupScheme.pushforwardRelativeDifferentialsIso_hom _ _

@[simp]
lemma pushforwardRelativeDifferentialsIso_inv [IsLocallyNoetherian S] :
    A.pushforwardRelativeDifferentialsIso.inv = invariantExtension A.toOver :=
  GroupScheme.pushforwardRelativeDifferentialsIso_inv _ _

end TauCeti.AlgebraicGeometry.AbelianScheme
