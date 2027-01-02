/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Centralizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.GroupTheory.Finiteness

/-!
# Central homomorphisms from diagonalizable groups and the adjoint representation

## Over a field

Let `G` be a geometrically connected affine group of finite type over a field `k`, and let
`D(X) → G` be a homomorphism from the diagonalizable group of a commutative group `X`, with
coordinate map `π : H →ₐc[k] k[X]`. This file proves that the homomorphism is central exactly when
`D(X)` acts trivially on the Lie algebra of `G`.

The Lie algebra of the centralizer of `D(X)` is the subspace of `Lie G` of trivial weight. If this
is all of `Lie G`, the centralizer is `G`, by
`BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`. The group `G` need not
be smooth, no hypothesis on the characteristic is needed, and `D(X)` may be non-reduced or not of
finite type. For example, `D(X)` may be the protorus with character group `ℚ`.

## Over a commutative ring

Let `G` be an affine group of finite type over a commutative ring `R`. A homomorphism `D(X) → G` is
central if it is central in the fibre over every point of `Spec R`. Here `G` need not be flat and
`R` need not be reduced. The conjugation action of `D(X)` grades the coordinate ring `H` by `X`, and
the centralizer is cut out by the components of nontrivial weight. These are direct summands of `H`
which vanish in every fibre, and the ideal they generate is finitely generated, so it is zero by
Nakayama's lemma (`TauCeti.Comodule.fixedPointIdeal_eq_bot_of_forall_residueField`).

So if the cotangent space of `G` is projective and the fibres of `G` are connected, the criterion on
the Lie algebra holds over `R` too. Over `ℤ` it applies to a split maximal torus of a split
reductive group and to its subgroups, such as the kernel `μₙ` of a multiple of a character.

## Main declarations

* `BialgHom.lieSubalgebra_centralizerHopfIdeal_eq_top_iff`: the Lie algebra of the centralizer is
  `Lie G` if and only if `D(X)` has no nontrivial adjoint weights.
* `BialgHom.nontrivialAdjointWeights_eq_empty_of_isCentralPoint`: a central homomorphism has no
  nontrivial adjoint weights, over any commutative ring.
* `BialgHom.isCentralPoint_iff_forall_residueField`: **a homomorphism from a diagonalizable group is
  central exactly when it is central in every fibre.**
* `BialgHom.isCentralPoint_iff_nontrivialAdjointWeights_eq_empty_of_forall_residueField`: **over a
  commutative ring, if the fibres of `G` are connected, `D(X) → G` is central if and only if `D(X)`
  has no nontrivial adjoint weights.**
* `BialgHom.isCentralPoint_mapDomainBialgHom_comp_iff_subset_ker`,
  `BialgHom.isCentralPoint_mapDomain_of_forall_charOfPoint_eq_one`: the central subgroups and the
  central points of `D(X)` in terms of the nontrivial adjoint weights.
* `BialgHom.isCentralPoint_iff_nontrivialAdjointWeights_eq_empty`: the coordinate map is a central
  point of `G` if and only if `D(X)` has no nontrivial adjoint weights.
* `BialgHom.isCentralPoint_of_comp`: a homomorphism `D(X) → G` is central if its composite with a
  homomorphism `G → G'` with central kernel is.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé IX, §5.
-/

public section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

namespace BialgHom

universe u v w

/-- **Centrality can be tested on the fibres.** Let `G` be an affine group of finite type over a
commutative ring `R`. A homomorphism `D(X) → G` from a diagonalizable group is central exactly when
its base change to the residue field of every point of `Spec R` is. The group `G` need not be flat
over `R`, and `R` need not be reduced or Noetherian. -/
theorem isCentralPoint_iff_forall_residueField {R : Type u} {H : Type v} {X : Type w} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [Algebra.FiniteType R H] [CommGroup X]
    (π : H →ₐc[R] MonoidAlgebra R X) :
    HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) ↔ ∀ p : PrimeSpectrum R,
      HopfAlgebra.IsCentralPoint
        (toConv (π.monoidAlgebraBaseChange p.asIdeal.ResidueField).toAlgHom) := by
  simp only [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
    centralizerHopfIdeal_monoidAlgebraBaseChange]
  refine ⟨fun h p ↦ h ▸ CommHopfAlgCat.baseChangeHopfIdeal_bot, fun h ↦ ?_⟩
  -- The centralizer is the fixed locus of the conjugation action on `G`.
  let _ := conjugationComoduleAlgebra π
  have hfix := centralizerHopfIdeal_toIdeal_eq_fixedPointIdeal π
  refine HopfIdeal.toIdeal_eq_bot_iff.mp (hfix.trans ?_)
  refine Comodule.fixedPointIdeal_eq_bot_of_forall_residueField
    (hfix ▸ centralizerHopfIdeal_toIdeal_fg π) fun p a ha ↦ ?_
  have hp := congrArg HopfIdeal.toIdeal (h p)
  rw [CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, HopfIdeal.bot_toIdeal,
    Ideal.map_eq_bot_iff_le_ker, hfix] at hp
  exact RingHom.mem_ker.mp (hp ha)

section CommRing

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] {X : Type w} [CommGroup X]
  [Small.{u} X]

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The Lie algebra of the centralizer, for characters in any universe.** The Lie algebra of the
centralizer of `D(X)` is all of `Lie G` exactly when `D(X)` has no nontrivial adjoint weights. -/
theorem lieSubalgebra_centralizerHopfIdeal_eq_top_iff (π : H →ₐc[R] MonoidAlgebra R X) :
    (centralizerHopfIdeal π).lieSubalgebra (B := R) = ⊤ ↔
      Derivation.nontrivialAdjointWeights π = ∅ := by
  have he : ⇑(Shrink.mulEquiv.symm : X ≃* Shrink.{u} X).toMonoidHom ⁻¹' {1} = {1} :=
    Set.ext fun _ ↦ map_eq_one_iff _ Shrink.mulEquiv.symm.injective
  rw [← centralizerHopfIdeal_mapDomainBialgHom_shrink_comp.{_, _, _, u},
    ← LieSubalgebra.toSubmodule_inj,
    lieSubalgebra_centralizerHopfIdeal_toSubmodule,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp, he, iSup_singleton,
    Derivation.nontrivialAdjointWeights_eq_empty_iff]
  exact Submodule.map_eq_top_iff

/-- **A central homomorphism from a diagonalizable group acts trivially on the Lie algebra.** The
base is any commutative ring, and `G` need not be smooth or connected. -/
theorem nontrivialAdjointWeights_eq_empty_of_isCentralPoint (π : H →ₐc[R] MonoidAlgebra R X)
    (hπ : HopfAlgebra.IsCentralPoint (toConv π.toAlgHom)) :
    Derivation.nontrivialAdjointWeights π = ∅ := by
  rw [← lieSubalgebra_centralizerHopfIdeal_eq_top_iff,
    (centralizerHopfIdeal_eq_bot_iff_isCentralPoint π).mpr hπ, HopfIdeal.lieSubalgebra_bot]

end CommRing

section Fiberwise

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [Algebra.FiniteType R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {X : Type w} [CommGroup X]
  (hconn : ∀ p : PrimeSpectrum R, ConnectedSpace (PrimeSpectrum (p.asIdeal.ResidueField ⊗[R] H)))
  (π : H →ₐc[R] MonoidAlgebra R X)

include hconn

/-- **The adjoint criterion for centrality over a commutative ring.** Let `G` be an affine group of
finite type over `R` with projective cotangent space and connected fibres. A homomorphism `D(X) → G`
from a diagonalizable group is central exactly when it has no nontrivial adjoint weights, that is,
when `D(X)` acts trivially on the Lie algebra of `G`. -/
theorem isCentralPoint_iff_nontrivialAdjointWeights_eq_empty_of_forall_residueField :
    HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) ↔
      Derivation.nontrivialAdjointWeights π = ∅ := by
  -- The coordinate map factors through the group algebra of a finitely generated subgroup `M` of
  -- `X`, which is countable, so it has a model in the universe of `R`.
  obtain ⟨M, hM, π, rfl⟩ := π.exists_fg_mapDomainBialgHom_comp_eq
  have : Group.FG M := (Group.fg_iff_subgroup_fg M).mpr hM
  have : Countable M := IsMulFG.countable M
  rw [isCentralPoint_mapDomainBialgHom_comp_iff _ M.subtype_injective,
    Derivation.nontrivialAdjointWeights_mapDomainBialgHom_comp_eq_empty_iff, M.ker_subtype]
  refine ⟨fun h ↦ by simp [nontrivialAdjointWeights_eq_empty_of_isCentralPoint π h], fun h ↦
    (isCentralPoint_iff_forall_residueField π).mpr fun p ↦ ?_⟩
  have h : Derivation.nontrivialAdjointWeights π = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
    (Derivation.mem_nontrivialAdjointWeights.mp hx).1 (Subgroup.mem_bot.mp (h hx))
  have := hconn p
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty, ← Set.subset_empty_iff, ← h]
  exact Derivation.nontrivialAdjointWeights_baseChange_subset π _ fun a ↦ by simp

/-- **The central subgroups of a diagonalizable subgroup, over a commutative ring.** Let `G` be an
affine group of finite type over `R` with projective cotangent space and connected fibres. For a
homomorphism `q : X →* Y` of character groups, the composite `D(Y) → D(X) → G` is central exactly
when `q` kills every nontrivial adjoint weight of `D(X)`. -/
theorem isCentralPoint_mapDomainBialgHom_comp_iff_subset_ker {Y : Type*}
    [CommGroup Y] (q : X →* Y) :
    HopfAlgebra.IsCentralPoint
        (toConv ((MonoidAlgebra.mapDomainBialgHom R q).comp π).toAlgHom) ↔
      Derivation.nontrivialAdjointWeights π ⊆ q.ker := by
  rw [isCentralPoint_iff_nontrivialAdjointWeights_eq_empty_of_forall_residueField hconn,
    Derivation.nontrivialAdjointWeights_mapDomainBialgHom_comp_eq_empty_iff]

/-- **The points on which the nontrivial adjoint weights are trivial are central.** Let `G` be an
affine group of finite type over `R` with projective cotangent space and connected fibres, and let
`D(X) → G` be a homomorphism from a diagonalizable group. If every nontrivial adjoint weight takes
the value `1` at a point of `D(X)` over an `R`-algebra, then the image of the point in `G` is
central. Over a field the converse holds, by `BialgHom.isCentralPoint_mapDomain_iff`. -/
theorem isCentralPoint_mapDomain_of_forall_charOfPoint_eq_one {A : Type*} [CommRing A] [Algebra R A]
    {t : WithConv (MonoidAlgebra R X →ₐ[R] A)}
    (ht : ∀ x ∈ Derivation.nontrivialAdjointWeights π,
      DiagonalizableGroup.charOfPoint t.ofConv x = 1) :
    HopfAlgebra.IsCentralPoint (BialgHom.mapDomain π t) := by
  let Q := Subgroup.closure (Derivation.nontrivialAdjointWeights π)
  refine isCentralPoint_mapDomain_of_ker_le_ker_charOfPoint (q := QuotientGroup.mk' Q)
    ((isCentralPoint_mapDomainBialgHom_comp_iff_subset_ker hconn π _).mpr ?_) ?_
  · rw [QuotientGroup.ker_mk']
    exact Subgroup.subset_closure
  · rw [QuotientGroup.ker_mk', Subgroup.closure_le]
    exact fun x hx ↦ MonoidHom.mem_ker.mpr (ht x hx)

end Fiberwise

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
variable {X : Type w} [CommGroup X] [Small.{u} X]

/-- **A homomorphism from a diagonalizable group to a geometrically connected affine group of finite
type is central exactly when it has no nontrivial adjoint weights.** The group need not be
smooth. -/
theorem isCentralPoint_iff_nontrivialAdjointWeights_eq_empty
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (π : H →ₐc[k] MonoidAlgebra k X) :
    HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) ↔
      Derivation.nontrivialAdjointWeights π = ∅ := by
  have := hH.connectedSpace
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty]

/-- **Centrality can be tested modulo a central subgroup.** Let `G → G'` be a homomorphism with
central kernel, with coordinate morphism `f`, where `G` is geometrically connected of finite type. A
homomorphism `D(X) → G` is central as soon as the composite `D(X) → G → G'` is. The kernel may be
non-reduced, `G` need not be smooth, and `G → G'` need not be surjective. -/
theorem isCentralPoint_of_comp (π : H →ₐc[k] MonoidAlgebra k X)
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) {K : _root_.CommHopfAlgCat.{u} k}
    [Module.Finite k (Bialgebra.CotangentSpace k K)] {f : K ⟶ H.obj}
    (hf : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral)
    (hπ : HopfAlgebra.IsCentralPoint (toConv (π.comp f.hom).toAlgHom)) :
    HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) := by
  have := hH.connectedSpace
  -- Relabel the characters by a group in the universe of `k`.
  let i := MonoidAlgebra.mapDomainBialgHom k (Shrink.mulEquiv.symm : X ≃* Shrink.{u} X).toMonoidHom
  have hi : HopfAlgebra.IsCentralPoint (toConv ((i.comp π).comp f.hom).toAlgHom) := by
    have h := hπ.mapValue i.toAlgHom
    rwa [AlgHom.mapValue_apply, ofConv_toConv, ← BialgHom.comp_toAlgHom, ← BialgHom.comp_assoc] at h
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
    ← centralizerHopfIdeal_mapDomainBialgHom_shrink_comp.{_, _, _, u},
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty]
  exact Set.subset_empty_iff.mp <|
    (CommHopfAlgCat.nontrivialAdjointWeights_subset_comp_of_isCentral_kernel f hf (i.comp π)).trans
      (nontrivialAdjointWeights_eq_empty_of_isCentralPoint _ hi).subset

end BialgHom
