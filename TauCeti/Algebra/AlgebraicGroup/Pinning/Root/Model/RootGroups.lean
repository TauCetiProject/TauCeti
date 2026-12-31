/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# The based root datum realized by a system of root groups

Let `T` be a split maximal torus of a smooth connected affine group over a field, let `P` be a
reduced root datum on the character lattice of `T`, and let `x_i : 𝔾ₐ → G` be a system of root
groups for `T` and `P` (`TauCeti.SplitMaximalTorus.RootGroups`). Let `b` be a base of `P`, and let
`B` be a closed subgroup whose Lie algebra contains the root vector `X_i` exactly when `α_i` is
positive for `b`. Then `T` and `B` realize the based root datum `(P, b)` in the sense of
`TauCeti.SplitMaximalTorus.RootModel`: the roots of `P` are the nontrivial adjoint weights, the
members of `b` are the simple roots relative to `B`, and the Weyl group of `T` is that of `P`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.ofWeylGroupEq`: the realization of a based root datum whose
  roots, simple roots and Weyl group are those of `T` and `B`.
* `TauCeti.SplitMaximalTorus.RootGroups.rootModel`: the realization of `(P, b)`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.4 and §8.1.
-/

public section

universe u v w

namespace TauCeti.SplitMaximalTorus

section WeylGroup

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus R H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {B : HopfIdeal R H} {b : P.Base}

/-- **A based root datum on the character lattice of a split maximal torus is realized by the
torus** if its roots are the nontrivial adjoint weights, its base consists of the simple roots
relative to `B`, and its Weyl group is that of the torus. The character lattices are identified by
the identity. -/
noncomputable def RootModel.ofWeylGroupEq
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hsimple : ∀ i, T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support)
    (hweyl : BialgHom.weylGroup T.coordinateMap.hom T.surjective = P.weylGroup.map
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :
    T.RootModel B b where
  characterEquiv := .refl ℤ _
  range_root_eq := hroots.symm
  isSimpleRoot_root_iff := hsimple
  weylGroupEquiv := (MulEquiv.subgroupCongr hweyl).trans (P.weylGroup.equivMapOfInjective _
    (MulDistribMulAction.toMulAut_multiplicative_injective (A := ULift.{u} (Fin r) →₀ ℤ))).symm
  weylGroupEquiv_apply w x := by
    obtain ⟨w, rfl⟩ := ((MulEquiv.subgroupCongr hweyl).trans (P.weylGroup.equivMapOfInjective _
      (MulDistribMulAction.toMulAut_multiplicative_injective
        (A := ULift.{u} (Fin r) →₀ ℤ))).symm).symm.surjective w
    rw [MulEquiv.apply_symm_apply]
    -- The equivalence sends `w` to its action on `Multiplicative` of the character lattice, which
    -- is by definition the action of `w` on the lattice.
    rfl

/-- The realization identifies the character lattices by the identity. -/
@[simp]
theorem RootModel.ofWeylGroupEq_characterEquiv
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hsimple : ∀ i, T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support)
    (hweyl : BialgHom.weylGroup T.coordinateMap.hom T.surjective = P.weylGroup.map
      (MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :
    (RootModel.ofWeylGroupEq hroots hsimple hweyl).characterEquiv = .refl ℤ _ :=
  (rfl)

end WeylGroup

namespace RootGroups

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} [P.IsReduced] (D : T.RootGroups P)
  {B : HopfIdeal k H} {b : P.Base} (hB : ∀ i, D.rootVector i ∈ B.lieSubalgebra ↔ b.IsPos i)

/-- **A system of root groups realizes its based root datum.** If the roots `α_i` with
`X_i ∈ Lie B` are the positive roots of the base `b`, then `T` and `B` realize `(P, b)`, with the
identity as the identification of the character lattices. -/
noncomputable def rootModel : T.RootModel B b :=
  .ofWeylGroupEq D.nontrivialAdjointWeights_eq_range_root (D.isSimpleRoot_root_iff hB)
    D.weylGroup_eq_map_weylGroup

/-- The realization of `(P, b)` identifies the character lattices by the identity. -/
@[simp]
theorem rootModel_characterEquiv : (D.rootModel hB).characterEquiv = .refl ℤ _ :=
  RootModel.ofWeylGroupEq_characterEquiv _ _ _

end RootGroups

end TauCeti.SplitMaximalTorus
