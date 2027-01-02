/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.SelfDual
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.SimpleRootHom
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Adjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.TwoWeylCocharacter
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Differential
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup

/-!
# `GL_n` is its own dual group

The standard pinning of `GL_{n+1}` over a ring `R` with connected spectrum, for example `R = ℤ`,
realizes the diagonal based root datum: characters of the diagonal torus are integer vectors, the
roots are the differences `e_i - e_j`, the simple roots for the upper triangular Borel subgroup are
the `e_i - e_{i+1}`, and the Weyl group is the symmetric group.

The based root datum of `GL_{n+1}` is isomorphic to its dual. So the same torus and Borel subgroup
realize the dual based root datum as well: `GL_{n+1}` is a dual group of itself.

## Main definitions

* `TauCeti.GeneralLinear.rootModel`: the standard torus and Borel subgroup of `GL_{n+1}` realize the
  diagonal based root datum.
* `TauCeti.GeneralLinear.dualRootModel`: they also realize the dual based root datum.

## Main results

* `TauCeti.GeneralLinear.rootModel_simpleRootVector` and
  `TauCeti.GeneralLinear.pointsMulEquiv_rootModel_torusPoints`: the simple root vectors are matrix
  units, and the torus embedding is given by diagonal matrices.
* `TauCeti.GeneralLinear.dualRootModel_characterEquiv_apply`: the dual realization takes a
  cocharacter `y : ℤ^{n+1}` of the diagonal torus to the character with the same coordinates.
* `TauCeti.GeneralLinear.pointsMulEquiv_rootModel_cocharacterPoints`: the cocharacter with
  coordinates `y` is `u ↦ diag(u ^ y₀, …, u ^ yₙ)`.
* `TauCeti.GeneralLinear.pointsMulEquiv_rootModel_cocharacterPoints_twoWeylVector`: the cocharacter
  `2ρ^∨` is `u ↦ diag(u ^ n, u ^ (n - 2), …, u ^ (-n))`.
* `TauCeti.GeneralLinear.isSimpleRootHom_rootModel` and
  `TauCeti.GeneralLinear.isSimpleRootHom_dualRootModel`: in both realizations the simple root
  homomorphisms are the `a ↦ 1 + a e_{j,j+1}`.
* `TauCeti.GeneralLinear.isPinnedIso_baseChange_rootModel` and
  `TauCeti.GeneralLinear.isPinnedIso_baseChange_dualRootModel`: both realizations are compatible
  with base change.

## References

* B. Conrad, *Reductive group schemes*, Theorem 6.1.17.
* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open CategoryTheory RootPairing

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] (n : ℕ)

/-- **The standard pinning of `GL_{n+1}` realizes the diagonal based root datum**, over every
ring with connected spectrum. The identification of the weight lattice with the
characters of the torus is the identity. -/
def rootModel : (standardPinning R n).torus.RootModel (standardPinning R n).borel
    (diagonalRootBase.{u} n) where
  characterEquiv := .refl ℤ _
  range_root_eq := by
    simp only [standardPinning_torus, splitMaximalTorus_coordinateMap]
    exact range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights
  isSimpleRoot_root_iff i := by
    simp only [standardPinning_torus, standardPinning_borel]
    exact isSimpleRoot_diagonalRoot_iff i
  weylGroupEquiv := (MulEquiv.subgroupCongr (by
    simp only [standardPinning_torus, splitMaximalTorus_coordinateMap])).trans
      (diagonalTorusWeylGroupMulEquivWeylGroup.{u} (R := R))
  weylGroupEquiv_apply w x := by
    rw [MulEquiv.trans_apply, diagonalTorusWeylGroupMulEquivWeylGroup_smul]
    -- The identification of weights with characters is the identity.
    rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply]
    exact congrArg (fun v : MulAut _ ↦ Multiplicative.toAdd (v (.ofAdd x)))
      (MulEquiv.subgroupCongr_apply _ w)

/-- The weights of the diagonal root datum are the characters of the diagonal torus. -/
@[simp]
theorem rootModel_characterEquiv : (rootModel R n).characterEquiv = .refl ℤ _ := (rfl)

/-- The simple root vectors of the standard model of `GL_{n+1}` are the matrix units of the
consecutive pairs of indices. -/
theorem rootModel_simpleRootVector (i : (diagonalRootBase.{u} n).support) {j : Fin n}
    (h : (i : DiagonalRootIndex.{u} (n + 1)) = diagonalSimpleRootIndex n j) :
    (rootModel R n).simpleRootVector i = matrixUnitTangent j.castSucc j.succ := by
  rw [SplitMaximalTorus.RootModel.simpleRootVector_eq_rootVector, ← standardPinning_rootVector]
  congr 1
  refine Subtype.ext ?_
  dsimp only
  rw [standardPinningSimpleRootEquiv_apply, rootModel_characterEquiv, LinearEquiv.refl_apply, h]

/-- The simple root homomorphisms of the standard model of `GL_{n+1}` are the `a ↦ 1 + a e_{j,j+1}`
for the consecutive pairs of indices. -/
theorem isSimpleRootHom_rootModel (i : (diagonalRootBase.{u} n).support) {j : Fin n}
    (h : (i : DiagonalRootIndex.{u} (n + 1)) = diagonalSimpleRootIndex n j) :
    (rootModel R n).IsSimpleRootHom i
      (rootSubgroupCoordinateMap (R := R) (Fin.castSucc_lt_succ (i := j)).ne) := by
  have hr : (standardPinningRootGroups R n).rootHom (diagonalSimpleRootIndex n j) =
      rootSubgroupCoordinateMap (R := R) (Fin.castSucc_lt_succ (i := j)).ne := by
    simp [diagonalSimpleRootIndex_fst, diagonalSimpleRootIndex_snd]
  rw [← hr]
  refine SplitMaximalTorus.RootGroups.isSimpleRootHom_rootHom _ ?_
  rw [rootModel_simpleRootVector R n i h, SplitMaximalTorus.RootGroups.rootVector_def, hr]
  exact cotangentDual_rootSubgroup_unit _

/-- The torus embedding of the standard model of `GL_{n+1}` is the diagonal matrix of the values on
the standard characters. -/
theorem pointsMulEquiv_rootModel_torusPoints (A : Type*) [CommRing A] [Algebra R A]
    (t : Multiplicative (ULift.{u} (Fin (n + 1)) →₀ ℤ) →* Aˣ) :
    pointsMulEquiv (n + 1) ((rootModel R n).torusPoints t) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ t (.ofAdd (Finsupp.single ⟨i⟩ 1)) := by
  let f := (rootModel R n).torusPointsMulEquiv t
  have hf : (rootModel R n).torusPoints t = diagonalTorusPoints f := by
    rw [← mapPointsFunctor_diagonalTorusCoordinateMap_app (CommAlgCat.of R A) f,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
    ext x
    rw [SplitMaximalTorus.RootModel.torusPoints_apply]
    -- The torus of the pinning occurs in the type of `f`, so it cannot be rewritten in place.
    exact congrArg (fun π : coordinateHopfAlgebra R (n + 1) ⟶ _ ↦ f.ofConv (π.hom x))
      ((congrArg SplitMaximalTorus.coordinateMap standardPinning_torus).trans
        (splitMaximalTorus_coordinateMap R (n + 1)))
  rw [hf, pointsMulEquiv_diagonalTorusPoints]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [diagonalTorusCoordinates_apply, SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv,
    freeAbelianCharEquiv_apply, SplitMaximalTorus.RootModel.pointsMulEquiv_torusPointsMulEquiv,
    rootModel_characterEquiv, LinearEquiv.refl_symm, LinearEquiv.refl_apply]

/-- **`GL_{n+1}` is its own dual group**: over every ring with connected spectrum, the
standard pinning of `GL_{n+1}` also realizes the dual of the diagonal based root datum. -/
def dualRootModel : (standardPinning R n).torus.RootModel (standardPinning R n).borel
    (diagonalRootBase.{u} n).flip :=
  (rootModel R n).map (diagonalRootDatumEquivFlip (n + 1))
    (diagonalRootBase_map_diagonalRootDatumEquivFlip n)

/-- The dual realization is the transport of the standard one along the self-duality of the
diagonal based root datum. -/
theorem dualRootModel_eq_map :
    dualRootModel R n = (rootModel R n).map (diagonalRootDatumEquivFlip (n + 1))
      (diagonalRootBase_map_diagonalRootDatumEquivFlip n) :=
  (rfl)

/-- The simple root homomorphisms of `GL_{n+1}` as its own dual group are the `a ↦ 1 + a e_{j,j+1}`,
as for the standard realization. -/
theorem isSimpleRootHom_dualRootModel (i : (diagonalRootBase.{u} n).flip.support) {j : Fin n}
    (h : (i : DiagonalRootIndex.{u} (n + 1)) = diagonalSimpleRootIndex n j) :
    (dualRootModel R n).IsSimpleRootHom i
      (rootSubgroupCoordinateMap (R := R) (Fin.castSucc_lt_succ (i := j)).ne) := by
  have hi : (i : DiagonalRootIndex.{u} (n + 1)) ∈ (diagonalRootBase.{u} n).support := by
    simpa only [RootPairing.Base.flip_support] using i.property
  rw [dualRootModel_eq_map]
  exact ((rootModel R n).isSimpleRootHom_map_iff (i := ⟨i, hi⟩) (diagonalRootDatumEquivFlip (n + 1))
    _ (by simp)).mpr (isSimpleRootHom_rootModel R n _ h)

/-- The dual realization takes a cocharacter of the diagonal torus of `GL_{n+1}` to the character
with the same coordinates. -/
@[simp]
theorem dualRootModel_characterEquiv_apply (y : ULift.{u} (Fin (n + 1)) → ℤ) :
    ⇑((dualRootModel R n).characterEquiv y) = y := by
  rw [dualRootModel, SplitMaximalTorus.RootModel.map_characterEquiv, rootModel_characterEquiv,
    LinearEquiv.trans_apply, LinearEquiv.refl_apply, ← diagonalRootDatumEquivFlip_weightMap_apply,
    RootPairing.Equiv.weightMap_weightEquiv_symm]

/-- The character of the diagonal torus of `GL_{n+1}` with coordinates `f` comes from the
cocharacter with the same coordinates. -/
@[simp]
theorem dualRootModel_characterEquiv_symm_apply (f : ULift.{u} (Fin (n + 1)) →₀ ℤ) :
    (dualRootModel R n).characterEquiv.symm f = ⇑f := by
  rw [← dualRootModel_characterEquiv_apply R n ((dualRootModel R n).characterEquiv.symm f),
    LinearEquiv.apply_symm_apply]

/-! ### Cocharacters on points -/

/-- The cocharacter of the diagonal torus of `GL_{n+1}` with coordinates `y` is
`u ↦ diag(u ^ y₀, …, u ^ yₙ)`. -/
theorem pointsMulEquiv_rootModel_cocharacterPoints {A : Type*} [CommRing A] [Algebra R A]
    (y : ULift.{u} (Fin (n + 1)) → ℤ) (u : Aˣ) :
    pointsMulEquiv (n + 1) ((rootModel R n).cocharacterPoints y u) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ u ^ y ⟨i⟩ := by
  rw [SplitMaximalTorus.RootModel.cocharacterPoints_apply, pointsMulEquiv_rootModel_torusPoints]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [RootPairing.cocharacterHom_apply, diagonalRootDatum_toLinearMap]
  simp

/-- **The cocharacter `2ρ^∨` of `GL_{n+1}`** is `u ↦ diag(u ^ n, u ^ (n - 2), …, u ^ (-n))`. For
`n = 1` it is `u ↦ diag(u, u⁻¹)`, so it takes values in `SL₂` and acts on the standard
representation with the eigenvalues `u` and `u⁻¹`. -/
theorem pointsMulEquiv_rootModel_cocharacterPoints_twoWeylVector {A : Type*} [CommRing A]
    [Algebra R A] (u : Aˣ) :
    pointsMulEquiv (n + 1) ((rootModel R n).cocharacterPoints
        (twoWeylVector (diagonalRootDatum.{u} (n + 1)).flip
          (diagonalRootBase.{u} n).flip) u) =
      Matrix.GeneralLinearGroup.diagonal fun i : Fin (n + 1) ↦ u ^ (n - 2 * (i : ℕ) : ℤ) := by
  rw [pointsMulEquiv_rootModel_cocharacterPoints,
    ← RootPairing.cocharEquiv_twoWeylCocharacter (diagonalRootBase.{u} n)
      (diagonalRootDatum_toLinearMap _)]
  simp only [cocharEquiv_twoWeylCocharacter_diagonalRootBase_apply]

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S] [Nontrivial S] [ConnectedSpace (PrimeSpectrum S)]

variable {R n S} in
/-- Two root models on the standard pinnings over `R` and `S` with the same identification of the
characters correspond under base change. -/
private theorem isPinnedIso_baseChange_of_characterEquiv_eq {ι X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
    {M : (standardPinning R n).torus.RootModel (standardPinning R n).borel b}
    {N : (standardPinning S n).torus.RootModel (standardPinning S n).borel b}
    (h : N.characterEquiv = M.characterEquiv) :
    (M.baseChange S).IsPinnedIso N (RootPairing.Equiv.id P)
      (coordinateHopfAlgebraBaseChangeIso R S (n + 1)) := by
  have h' : N.IsPinnedIso (M.baseChange S) (RootPairing.Equiv.id P)
      (coordinateHopfAlgebraBaseChangeIso R S (n + 1)).symm := by
    rw [SplitMaximalTorus.RootModel.isPinnedIso_iff, comapOfIso_baseChange_standardPinning,
      SplitMaximalTorus.RootModel.characterCongr_congr (M := N) (M' := N) rfl
        ((M.baseChange_characterEquiv S).trans h.symm),
      SplitMaximalTorus.RootModel.characterCongr_id, Pinning.reindex_refl]
  simpa only [Iso.symm_symm_eq] using h'.symm_of_id

/-- **The standard model of `GL_{n+1}` is compatible with base change**: the identification of the
base change of `GL_{n+1}` over `R` with `GL_{n+1}` over `S` is pinned over the identity. -/
theorem isPinnedIso_baseChange_rootModel :
    ((rootModel R n).baseChange S).IsPinnedIso (rootModel S n) (RootPairing.Equiv.id _)
      (coordinateHopfAlgebraBaseChangeIso R S (n + 1)) :=
  isPinnedIso_baseChange_of_characterEquiv_eq (by simp)

/-- **The dual model of `GL_{n+1}` is compatible with base change.** So `GL_{n+1}` over `S`, as the
dual group of a general linear group, is the base change of the dual group over `R`. -/
theorem isPinnedIso_baseChange_dualRootModel :
    ((dualRootModel R n).baseChange S).IsPinnedIso (dualRootModel S n) (RootPairing.Equiv.id _)
      (coordinateHopfAlgebraBaseChangeIso R S (n + 1)) :=
  isPinnedIso_baseChange_of_characterEquiv_eq <| LinearEquiv.ext fun y ↦ by
    refine DFunLike.coe_injective ?_
    rw [dualRootModel_characterEquiv_apply, dualRootModel_characterEquiv_apply]

end BaseChange

end TauCeti.GeneralLinear
