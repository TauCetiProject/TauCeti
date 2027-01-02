/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Base
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.RootSubgroup.RootGroups
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.Pinning.Rigidity
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Semisimple

/-!
# The standard pinning of the projective general linear group

Over a field `k`, in every characteristic, the group `PGL_{r+1}` has a standard pinning. Its torus
is the diagonal torus, its Borel subgroup is the image of the upper-triangular matrices, and its
root vectors are the tangent vectors given by the matrix units `E_(i,i+1)`.

The pinning comes from the system of root groups `TauCeti.ProjectiveGeneralLinear.rootGroups`
through `TauCeti.SplitMaximalTorus.RootGroups.pinning`. To see that its simple roots are the
`ε_i - ε_(i+1)`, we show that the root vector of `ε_i - ε_j` is tangent to the upper-triangular
subgroup exactly when `i < j`. If `i > j`, then the coefficient of `E_ij` in the conjugate
`g E_jj g⁻¹` is a function on `PGL_{r+1}` which vanishes on the upper-triangular subgroup and whose
derivative along the root vector is `1`.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.standardPinning`: the pinning, with `standardPinning_torus` and
  `standardPinning_borel`.
* `TauCeti.ProjectiveGeneralLinear.standardPinningSimpleRootEquiv`: the numbering of its simple
  roots.

## Main results

* `TauCeti.ProjectiveGeneralLinear.UpperTriangular.rootGroups_rootVector_mem_lieSubalgebra_iff`:
  the root vectors tangent to the upper-triangular subgroup.
* `TauCeti.ProjectiveGeneralLinear.standardPinning_rootVector` and
  `TauCeti.ProjectiveGeneralLinear.standardPinning_rootSpaceEquiv_apply_coe`: the root vectors of
  the pinning and the trivializations of its simple root spaces.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §5.1.
* J. S. Milne, *Algebraic Groups* (2017), §21.
-/

public section

noncomputable section

namespace TauCeti.ProjectiveGeneralLinear

universe u

variable (k : Type u) [Field k] (r : ℕ)

/-- The upper-triangular subgroup of `PGL_{r+1}` contains the diagonal torus. -/
theorem UpperTriangular.definingHopfIdeal_le_splitMaximalTorus_definingIdeal :
    UpperTriangular.definingHopfIdeal k (r + 1) ≤ (splitMaximalTorus r k).definingIdeal := by
  intro x hx
  rw [SplitMaximalTorus.mem_definingIdeal, splitMaximalTorus_coordinateMap]
  exact UpperTriangular.definingHopfIdeal_le_ker_diagonalTorusCoordinateMap k r hx

variable {k r}

/-- **The root vectors tangent to the upper-triangular subgroup of `PGL_{r+1}`** are those of the
positive roots `ε_i - ε_j`, with `i < j`. -/
theorem UpperTriangular.rootGroups_rootVector_mem_lieSubalgebra_iff
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    (rootGroups r k).rootVector p ∈ (UpperTriangular.definingHopfIdeal k (r + 1)).lieSubalgebra ↔
      (diagonalRootBase.{u} r).IsPos p := by
  rw [diagonalRootBase_isPos_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (rootGroups r k).rootVector_mem_lieSubalgebra_of_forall_eq_zero
    fun x hx ↦ ?_⟩
  · by_contra hp
    have hlt : p.val.2 < p.val.1 := lt_of_le_of_ne (not_lt.mp hp) p.property.symm
    set f := (CommHopfAlgCat.mkQuotient _ (ProjectiveGeneralLinear.definingHopfIdeal (r + 1) k)).hom
        (GeneralLinear.genericMatrix k ((r + 1) * (r + 1))
          (finProdFinEquiv (p.val.1, p.val.2)) (finProdFinEquiv (p.val.2, p.val.2))) with hf
    have hmem : f ∈ (UpperTriangular.definingHopfIdeal k (r + 1)).toIdeal := by
      refine (UpperTriangular.mem_definingHopfIdeal k (r + 1) f).mpr ?_
      have h := congrFun (congrFun (map_genericMatrix_conjugationMap (r + 1) k)
        (finProdFinEquiv (p.val.1, p.val.2))) (finProdFinEquiv (p.val.2, p.val.2))
      rw [Matrix.map_apply, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, ← hf,
        conjugationMatrix_apply] at h
      simp only [Equiv.symm_apply_apply, GeneralLinear.genericMatrix_apply] at h
      rw [h]
      refine Ideal.mul_mem_right _ _ ?_
      -- `Ideal.mul_mem_right` leaves the carrier of the Hopf ideal, which is its underlying ideal.
      change _ ∈ (GeneralLinear.UpperTriangular.definingHopfIdeal k (r + 1)).toIdeal
      rw [GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal]
      exact Ideal.subset_span ((GeneralLinear.UpperTriangular.mem_definingRelationSet_iff _ _ _).mpr
        ⟨_, _, hlt, rfl⟩)
    have h0 := (HopfIdeal.mem_lieSubalgebra_iff _ _).mp h f hmem
    rw [SplitMaximalTorus.RootGroups.rootVector_def, rootGroups_rootHom] at h0
    -- The coordinate `f` restricts to the parameter of the root group, where the derivative is `1`.
    have h1 := algEquivSelf_derivationComp_apply (B := k)
      (ProjectiveGeneralLinear.rootSubgroupCoordinateMap (R := k) p.property).hom
      (AdditiveGroup.gaTangentLinearEquiv.symm 1) f
    rw [h0, map_zero, hf, BialgHom.coe_toAlgHom, rootSubgroupCoordinateMap_parameter,
      ← AdditiveGroup.gaTangentLinearEquiv_apply, LinearEquiv.apply_symm_apply] at h1
    exact zero_ne_one h1
  · rw [rootGroups_rootHom]
    exact UpperTriangular.definingHopfIdeal_le_ker_rootSubgroupCoordinateMap k h hx

variable (k r)

private theorem reductive_of :
    reductiveCommHopfAlgPropertyOver k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra (r + 1) k)) :=
  reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr
    (reductiveCommHopfAlgProperty_coordinateHopfAlgebra (r + 1) k)

/-- **The standard pinning of `PGL_{r+1}`** over a field: the diagonal torus, the upper-triangular
Borel subgroup, and the differentials of the root subgroups. -/
def standardPinning : Pinning k (coordinateHopfAlgebra (r + 1) k) r :=
  (rootGroups r k).pinning (reductive_of k r)
    (UpperTriangular.isBorelOver_definingHopfIdeal k r)
    (UpperTriangular.definingHopfIdeal_le_splitMaximalTorus_definingIdeal k r)

/-- The torus of the standard pinning is the diagonal torus. -/
@[simp]
theorem standardPinning_torus : (standardPinning k r).torus = splitMaximalTorus r k :=
  SplitMaximalTorus.RootGroups.pinning_torus ..

/-- The Borel subgroup of the standard pinning is the upper-triangular one. -/
@[simp]
theorem standardPinning_borel :
    (standardPinning k r).borel = UpperTriangular.definingHopfIdeal k (r + 1) :=
  SplitMaximalTorus.RootGroups.pinning_borel ..

/-- The numbering of the members of the base. -/
private def supportEquiv : Fin r ≃ (diagonalRootBase.{u} r).support :=
  .ofBijective (fun i ↦ ⟨SpecialLinear.diagonalSimpleRootIndex r i, by simp⟩)
    ⟨fun _ _ h ↦ SpecialLinear.diagonalSimpleRootIndex_injective r (congrArg Subtype.val h),
      fun p ↦ let ⟨i, hi⟩ := (mem_diagonalRootBase_support.{u} r p).mp p.property
        ⟨i, Subtype.ext hi⟩⟩

private theorem coe_supportEquiv_apply (i : Fin r) :
    (supportEquiv.{u} r i).val = SpecialLinear.diagonalSimpleRootIndex r i :=
  (rfl)

/-- **The numbering of the simple roots of `PGL_{r+1}`**: the number `i` goes to
`ε_i - ε_(i+1)`. -/
def standardPinningSimpleRootEquiv :
    Fin r ≃ {α // (standardPinning k r).torus.IsSimpleRoot (standardPinning k r).borel α} :=
  (supportEquiv r).trans ((rootGroups r k).pinningSimpleRootEquiv (reductive_of k r)
    (UpperTriangular.isBorelOver_definingHopfIdeal k r)
    (UpperTriangular.definingHopfIdeal_le_splitMaximalTorus_definingIdeal k r)
    UpperTriangular.rootGroups_rootVector_mem_lieSubalgebra_iff)

/-- The simple root with number `i` is `ε_i - ε_(i+1)`. -/
@[simp]
theorem standardPinningSimpleRootEquiv_apply (i : Fin r) :
    (standardPinningSimpleRootEquiv k r i).val =
      (diagonalRootDatum.{u} r).root (SpecialLinear.diagonalSimpleRootIndex r i) :=
  -- The numbering is by definition that of the pinning of `rootGroups r k`, after `supportEquiv`.
  ((rootGroups r k).coe_pinningSimpleRootEquiv_apply _ _ _ _ (supportEquiv r i)).trans
    (congrArg _ (coe_supportEquiv_apply.{u} r i))

/-- **The root vectors of the standard pinning of `PGL_{r+1}`** are the tangent vectors
`TauCeti.ProjectiveGeneralLinear.rootVector` of the simple roots, that is, those given by the matrix
units `E_(i,i+1)`. The attribute is `simp↓` so that `simp` applies it before it rewrites the torus
of the pinning in the type of the left side. -/
@[simp↓]
theorem standardPinning_rootVector (i : Fin r) :
    (standardPinning k r).rootVector (standardPinningSimpleRootEquiv k r i) =
      rootVector (SpecialLinear.diagonalSimpleRootIndex r i) := by
  refine ((rootGroups r k).pinning_rootVector _ _ _ _ (supportEquiv r i)).trans ?_
  rw [SplitMaximalTorus.RootGroups.rootVector_def, rootGroups_rootHom]
  refine (cotangentLinearEquiv_symm_derivationComp_rootSubgroup _ _).trans ?_
  rw [LinearEquiv.apply_symm_apply, one_smul, coe_supportEquiv_apply]

/-- The trivialization of the root space of the simple root with number `i` sends `c` to `c` times
the tangent vector of the matrix unit `E_(i,i+1)`. The attribute is `simp↓` for the same reason as
in `standardPinning_rootVector`. -/
@[simp↓]
theorem standardPinning_rootSpaceEquiv_apply_coe (i : Fin r) (c : k) :
    ((standardPinning k r).rootSpaceEquiv (standardPinningSimpleRootEquiv k r i) c :
        Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra (r + 1) k))) =
      c • rootVector (SpecialLinear.diagonalSimpleRootIndex r i) := by
  rw [Pinning.coe_rootSpaceEquiv_apply, standardPinning_rootVector]

/-- The standard pinning of `PGL₂` has no nontrivial automorphisms after base change to a
Noetherian ring with connected spectrum, for instance to a field of any characteristic. -/
instance subsingleton_pinnedAut_baseChange_standardPinning_one (S : Type u) [CommRing S]
    [Algebra k S] [ConnectedSpace (PrimeSpectrum S)] [IsNoetherianRing S] :
    Subsingleton ((standardPinning k 1).baseChange S).pinnedAut :=
  (standardPinning k 1).subsingleton_pinnedAut_baseChange_of_rootGroups
    ((standardPinning_torus k 1).symm ▸ rootGroups 1 k) (diagonalRootBase 1)
    (fun i ↦ by
      rw [standardPinning_torus, standardPinning_borel, (rootGroups 1 k).isSimpleRoot_root_iff
        UpperTriangular.rootGroups_rootVector_mem_lieSubalgebra_iff])
    ((mem_diagonalRootBase_support 1 _).2 ⟨0, rfl⟩) S

end TauCeti.ProjectiveGeneralLinear
