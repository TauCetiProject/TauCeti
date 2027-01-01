/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Topology.Homotopy.Punctured.StarConvex

/-!
# The relative homology of a disk and its boundary

The relative singular homology of the `n`-disk modulo its boundary is one copy of the coefficient
object in degree `n` and vanishes in every other degree.

The degree-zero relative homology of a positive-dimensional disk vanishes relative to its
boundary, since the disk is path connected and its boundary is nonempty
(`TopPair.isZero_singularHomology_zero`).  The lower bound is
sharp: for `n = 0`, the disk is a point and its boundary is empty, so the degree-zero group is one
copy of the coefficient object, identified by the augmentation.

In positive degrees, the disk is contractible, so the reduced connecting morphism of the pair
identifies `Hₖ₊₁(Dⁿ, Sⁿ⁻¹)` with the reduced homology `H~ₖ(Sⁿ⁻¹)` of the boundary sphere, which is
computed in `TauCeti/AlgebraicTopology/Singular/Sphere.lean`.  The isomorphism
`Hₙ(Dⁿ, Sⁿ⁻¹) ≅ R` in the top degree is this connecting morphism followed by the standard generator
`TauCeti.reducedSingularHomologyTopCatSphereIso` of `H~ₙ₋₁(Sⁿ⁻¹)`, so the connecting morphism
carries the generator of the pair to the standard generator of the sphere.

## Main results

* `TauCeti.isZero_singularHomology_diskBoundaryPair_zero`: `H₀(Dⁿ, Sⁿ⁻¹) = 0` for `n ≥ 1`.
* `TauCeti.isZero_singularHomology_diskBoundaryPair_of_ne`: `Hₖ(Dⁿ, Sⁿ⁻¹) = 0` for `k ≠ n`.
* `TauCeti.singularHomologyDiskBoundaryPairIso`: `Hₙ(Dⁿ, Sⁿ⁻¹) ≅ R`.
* `TauCeti.isIso_singularHomologyδ_diskBoundaryPair`: the connecting morphism
  `Hₙ(Dⁿ, Sⁿ⁻¹) ⟶ Hₙ₋₁(Sⁿ⁻¹)` is an isomorphism for `n ≥ 2`.
* `TauCeti.singularHomologyCubeBoundaryPairIso` and
  `TauCeti.isZero_singularHomology_cubeBoundaryPair_of_ne`: the same for the cube pair
  `(Iⁿ, ∂Iⁿ)`, transported along `TauCeti.diskBoundaryPairIsoCube`.
* `TauCeti.isIso_singularHomologyMap_diskBoundaryPairToComplDiskCenter`: the inclusion
  `(Dⁿ, Sⁿ⁻¹) ⟶ (Dⁿ, Dⁿ ∖ {0})` induces isomorphisms on relative homology, since the boundary
  sphere is a deformation retract of the punctured disk (`StarConvex.sphereHomotopyEquiv`).
* `TauCeti.diskBoundaryPairSphereCone`: the cone over a self-map of `Sᵐ⁻¹`, as a self-map of the
  pair `(Dᵐ, Sᵐ⁻¹)`.
* `TauCeti.singularHomologyMap_diskBoundaryPairSphereCone`: the cone over a self-map of the sphere
  of degree `a` acts on the top relative homology of the disk pair by `a`.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Corollary 2.24 and Example 2.23.
-/

public section

noncomputable section
open CategoryTheory Limits
universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The inclusion from the boundary of a disk of dimension at least two is an isomorphism on
zeroth singular homology. -/
lemma diskBoundary_singularHomologyMap_zero_isIso {n : ℕ} (hn : 2 ≤ n) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map
      (TopCat.diskBoundaryInclusion (n := n) :
        (TopCat.diskBoundary n : TopCat.{w}) ⟶ (TopCat.disk n : TopCat.{w}))) := by
  let i : (TopCat.diskBoundary n : TopCat.{w}) ⟶ (TopCat.disk n : TopCat.{w}) :=
    TopCat.diskBoundaryInclusion n
  let hp : IsIso (TopCat.singularHomology₀ε (TopCat.disk n : TopCat.{w}) R) := by
    let _ : ContractibleSpace (TopCat.disk n : TopCat.{w}) :=
      TauCeti.TopCat.contractibleSpace_disk n
    infer_instance
  let hq : IsIso (TopCat.singularHomology₀ε (TopCat.diskBoundary n : TopCat.{w}) R) := by
    let _ : PathConnectedSpace (TopCat.diskBoundary n : TopCat.{w}) :=
      TauCeti.TopCat.pathConnectedSpace_diskBoundary hn
    infer_instance
  let hcomp : IsIso
      (((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map i ≫
        TopCat.singularHomology₀ε (TopCat.disk n : TopCat.{w}) R) := by
    rw [TauCeti.singularHomologyMap_singularHomology₀ε R i]
    exact hq
  exact IsIso.of_isIso_comp_right
    (((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map i)
    (TopCat.singularHomology₀ε (TopCat.disk n : TopCat.{w}) R)

/-- The degree-zero relative homology of a positive-dimensional disk and its boundary vanishes. -/
lemma isZero_singularHomology_diskBoundaryPair_zero {n : ℕ} (hn : 1 ≤ n) :
    IsZero ((diskBoundaryPair n).singularHomology R 0) := by
  have : Nonempty (diskBoundaryPair.{w} n).snd := nonempty_diskBoundary_iff.2 (by omega)
  exact TopPair.isZero_singularHomology_zero _ R

section HigherDegrees

/-- The relative homology of the pair of the `0`-disk and its empty boundary is the ordinary
homology of the point `D⁰`: the quotient map from ambient to relative singular homology is an
isomorphism, and this is its inverse (`TauCeti.singularHomologyDiskBoundaryPairZeroIso_inv`). -/
def singularHomologyDiskBoundaryPairZeroIso (k : ℕ) :
    (diskBoundaryPair.{w} 0).singularHomology R k ≅
      ((AlgebraicTopology.singularHomologyFunctor C k).obj R).obj (TopCat.disk.{w} 0) :=
  (asIso ((diskBoundaryPair.{w} 0).singularHomologyπ R k)).symm

/-- The comparison from the relative homology of the `0`-disk pair to the ordinary homology of the
point is the inverse of the quotient map. -/
@[simp]
lemma singularHomologyDiskBoundaryPairZeroIso_hom (k : ℕ) :
    (singularHomologyDiskBoundaryPairZeroIso R k).hom =
      inv ((diskBoundaryPair.{w} 0).singularHomologyπ R k) := (rfl)

/-- The comparison from the ordinary homology of the point to the relative homology of the
`0`-disk pair is the quotient map from ambient to relative singular homology. -/
@[simp]
lemma singularHomologyDiskBoundaryPairZeroIso_inv (k : ℕ) :
    (singularHomologyDiskBoundaryPairZeroIso R k).inv =
      (diskBoundaryPair.{w} 0).singularHomologyπ R k := (rfl)

/-- **The relative homology of a disk modulo its boundary vanishes outside its dimension**:
`Hₖ(Dⁿ, Sⁿ⁻¹) = 0` for `k ≠ n`. -/
theorem isZero_singularHomology_diskBoundaryPair_of_ne {n k : ℕ} (hk : k ≠ n) :
    IsZero ((diskBoundaryPair.{w} n).singularHomology R k) := by
  cases n with
  | zero =>
    exact (isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.disk.{w} 0) hk).of_iso
      (singularHomologyDiskBoundaryPairZeroIso R k)
  | succ m =>
    cases k with
    | zero => exact isZero_singularHomology_diskBoundaryPair_zero R m.succ_pos
    | succ k =>
      exact (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne R (n := m) (k := k)
        fun h ↦ hk (by omega)).of_iso
        (@asIso _ _ _ _ ((diskBoundaryPair.{w} (m + 1)).reducedSingularHomologyδ R k)
          (TopPair.isIso_reducedSingularHomologyδ_of_contractibleSpace _ R k))

/-- **The relative homology of a disk modulo its boundary in its dimension**: `Hₙ(Dⁿ, Sⁿ⁻¹) ≅ R`.
For `n = m + 1` it is the reduced connecting isomorphism onto `H~ₘ(Sᵐ)` followed by the standard
generator `TauCeti.reducedSingularHomologyTopCatSphereIso` of the sphere
(`TauCeti.singularHomologyDiskBoundaryPairIso_succ_hom`); for `n = 0` the pair is a point modulo
the empty set and the isomorphism is the augmentation. -/
def singularHomologyDiskBoundaryPairIso :
    (n : ℕ) → ((diskBoundaryPair.{w} n).singularHomology R n ≅ R)
  | 0 => singularHomologyDiskBoundaryPairZeroIso R 0 ≪≫
      asIso ((TopCat.disk.{w} 0).singularHomology₀ε R)
  | m + 1 =>
    haveI := TopPair.isIso_reducedSingularHomologyδ_of_contractibleSpace
      (diskBoundaryPair.{w} (m + 1)) R m
    asIso ((diskBoundaryPair.{w} (m + 1)).reducedSingularHomologyδ R m) ≪≫
      reducedSingularHomologyTopCatSphereIso R m

/-- In positive dimension, the identification `Hₘ₊₁(Dᵐ⁺¹, Sᵐ) ≅ R` is the reduced connecting
morphism of the pair followed by the standard generator of `H~ₘ(Sᵐ)`. -/
@[simp]
lemma singularHomologyDiskBoundaryPairIso_succ_hom (m : ℕ) :
    (singularHomologyDiskBoundaryPairIso R (m + 1)).hom =
      (diskBoundaryPair.{w} (m + 1)).reducedSingularHomologyδ R m ≫
        (reducedSingularHomologyTopCatSphereIso R m).hom := by
  rfl

/-- The ordinary connecting morphism sends the disk generator to the boundary-sphere generator,
viewed in unreduced homology.  In dimension one this is the reduced class of the two endpoints. -/
@[reassoc]
lemma singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ (m : ℕ) :
    (singularHomologyDiskBoundaryPairIso R (m + 1)).inv ≫
        (diskBoundaryPair.{w} (m + 1)).singularHomologyδ R (m + 1) m =
      (reducedSingularHomologyTopCatSphereIso R m).inv ≫
        (reducedSingularHomologyι R m).app (TopCat.diskBoundary.{w} (m + 1)) := by
  have h : (singularHomologyDiskBoundaryPairIso R (m + 1)).inv ≫
      (diskBoundaryPair.{w} (m + 1)).reducedSingularHomologyδ R m =
        (reducedSingularHomologyTopCatSphereIso R m).inv := by
    apply (cancel_mono (reducedSingularHomologyTopCatSphereIso R m).hom).1
    -- `TopCat.sphere m` is the boundary of the `(m + 1)`-disk; these object presentations
    -- occur under the reduced homology functor on opposite sides of the associativity rewrite.
    erw [Category.assoc, ← singularHomologyDiskBoundaryPairIso_succ_hom,
      Iso.inv_hom_id, Iso.inv_hom_id]
  -- The ordinary singular homology target is also presented through the singular simplicial
  -- set of the boundary; `erw` identifies the two functor presentations.
  erw [← TopPair.reducedSingularHomologyδ_comp_ι, ← Category.assoc, h]
  rfl

/-- The connecting morphism `Hₘ₊₂(Dᵐ⁺², Sᵐ⁺¹) ⟶ Hₘ₊₁(Sᵐ⁺¹)` of the disk pair is an isomorphism. In
dimension one the corresponding morphism `H₁(D¹, S⁰) ⟶ H₀(S⁰)` is not onto. -/
instance isIso_singularHomologyδ_diskBoundaryPair (m : ℕ) :
    IsIso ((diskBoundaryPair.{w} (m + 2)).singularHomologyδ R (m + 2) (m + 1)) := by
  have : IsIso ((reducedSingularHomologyι R (m + 1)).app (TopCat.diskBoundary.{w} (m + 2))) := by
    rw [reducedSingularHomologyι_succ_app]
    infer_instance
  rw [← isIso_comp_left_iff (singularHomologyDiskBoundaryPairIso R (m + 2)).inv,
    singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ]
  -- The factors meet in the reduced homology of `TopCat.sphere (m + 1)` and of
  -- `TopCat.diskBoundary (m + 2)`, equal only up to unfolding, so the instances are given by hand.
  exact IsIso.comp_isIso' inferInstance this

/-- In dimension zero, the identification `H₀(D⁰, ∅) ≅ R` is the inverse of the quotient map from
the ordinary homology of the point followed by the augmentation. -/
@[simp]
lemma singularHomologyDiskBoundaryPairIso_zero_hom :
    (singularHomologyDiskBoundaryPairIso R 0).hom =
      inv ((diskBoundaryPair.{w} 0).singularHomologyπ R 0) ≫
        (TopCat.disk.{w} 0).singularHomology₀ε R := by
  rfl

/-- In dimension zero, the inverse of the identification `H₀(D⁰, ∅) ≅ R` is the class of the point
of `D⁰`. -/
lemma singularHomologyDiskBoundaryPairIso_zero_inv :
    (singularHomologyDiskBoundaryPairIso R 0).inv =
      singularHomology₀Section R (diskCenter.{w} 0) ≫
        (diskBoundaryPair.{w} 0).singularHomologyπ R 0 := by
  refine ((Iso.comp_hom_eq_id _).1 ?_).symm
  rw [singularHomologyDiskBoundaryPairIso_zero_hom]
  -- The relative and absolute homology of `D⁰` agree only up to unfolding.
  erw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact singularHomology₀Section_singularHomology₀ε R _

end HigherDegrees

section CubePairHomology

variable (n : ℕ)

/-- **The relative homology of a cube modulo its boundary in its dimension**:
`Hₙ(Iⁿ, ∂Iⁿ; R) ≅ R`, transported from `TauCeti.singularHomologyDiskBoundaryPairIso` along the
isomorphism of pairs `TauCeti.diskBoundaryPairIsoCube`. -/
def singularHomologyCubeBoundaryPairIso : (cubeBoundaryPair.{w} n).singularHomology R n ≅ R :=
  (SSetPair.homologyFunctor R n).mapIso
      (TopPair.toSSetPair.mapIso (diskBoundaryPairIsoCube n)).symm ≪≫
    singularHomologyDiskBoundaryPairIso R n

/-- `TauCeti.singularHomologyCubeBoundaryPairIso` is the map induced by the inverse of
`TauCeti.diskBoundaryPairIsoCube`, followed by `TauCeti.singularHomologyDiskBoundaryPairIso`. -/
lemma singularHomologyCubeBoundaryPairIso_hom :
    (singularHomologyCubeBoundaryPairIso R n).hom =
      TopPair.singularHomologyMap (diskBoundaryPairIsoCube.{w} n).inv R n ≫
        (singularHomologyDiskBoundaryPairIso R n).hom :=
  -- This is the composite defining `singularHomologyCubeBoundaryPairIso`.
  (rfl)

/-- The generator of `Hₙ(Iⁿ, ∂Iⁿ; R)` is the image of the generator of `Hₙ(Dⁿ, Sⁿ⁻¹; R)` under
`TauCeti.diskBoundaryPairToCube`. -/
lemma singularHomologyCubeBoundaryPairIso_inv :
    (singularHomologyCubeBoundaryPairIso R n).inv =
      (singularHomologyDiskBoundaryPairIso R n).inv ≫
        TopPair.singularHomologyMap (diskBoundaryPairToCube.{w} n) R n := by
  rw [← diskBoundaryPairIsoCube_hom]
  -- This is the inverse of the composite defining `singularHomologyCubeBoundaryPairIso`.
  rfl

/-- The relative homology of a cube modulo its boundary vanishes outside its dimension:
`Hₖ(Iⁿ, ∂Iⁿ; R) = 0` for `k ≠ n`. -/
theorem isZero_singularHomology_cubeBoundaryPair_of_ne {k : ℕ} (hk : k ≠ n) :
    IsZero ((cubeBoundaryPair.{w} n).singularHomology R k) :=
  (isZero_singularHomology_diskBoundaryPair_of_ne R hk).of_iso
    ((SSetPair.homologyFunctor R k).mapIso
      (TopPair.toSSetPair.mapIso (diskBoundaryPairIsoCube n))).symm

end CubePairHomology

section PuncturedDisk

variable (n : ℕ)

/-- The inclusion of pairs `(Dⁿ, Sⁿ⁻¹) ⟶ (Dⁿ, Dⁿ ∖ {0})`. -/
def diskBoundaryPairToComplDiskCenter :
    diskBoundaryPair.{w} n ⟶ TopPair.ofSubset ({diskCenter n}ᶜ : Set (TopCat.disk.{w} n)) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun s ↦ ⟨TopCat.diskBoundaryInclusion n s,
    fun h ↦ diskCenter_notMem_range_diskBoundaryInclusion n ⟨s, h⟩⟩,
    (TopCat.diskBoundaryInclusion n).hom.continuous.subtype_mk _⟩) rfl

@[simp]
lemma diskBoundaryPairToComplDiskCenter_fst :
    TopPair.Hom.fst (diskBoundaryPairToComplDiskCenter.{w} n) = 𝟙 _ :=
  (rfl)

/-- The punctured closed ball of `EuclideanSpace ℝ (Fin n)` is the punctured disk `Dⁿ ∖ {0}`. -/
private def complDiskCenterHomeomorph :
    ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) ≃ₜ
      ↥({diskCenter n}ᶜ : Set (TopCat.disk.{w} n)) where
  toFun z := ⟨(ULift.up ⟨z, z.property.1⟩ :
      ULift.{w} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)),
    fun h ↦ z.property.2 ((congrArg (fun w : TopCat.disk.{w} n ↦
      ((w : ULift.{w} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n))) h).trans (coe_diskCenter_down n))⟩
  invFun w := ⟨((w : TopCat.disk.{w} n) :
      ULift.{w} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down,
    ((w : TopCat.disk.{w} n) :
      ULift.{w} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down.property,
    fun h ↦ w.property (ULift.ext (Subtype.ext ((Set.mem_singleton_iff.1 h).trans
      (coe_diskCenter_down n).symm)))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The subspace inclusion from the boundary sphere into the punctured disk is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_diskBoundaryPairToComplDiskCenter :
    ∃ e : ContinuousMap.HomotopyEquiv (TopCat.diskBoundary.{w} n)
        ↥({diskCenter n}ᶜ : Set (TopCat.disk.{w} n)),
      TopCat.ofHom e.toFun = TopPair.Hom.snd (diskBoundaryPairToComplDiskCenter.{w} n) := by
  let e := (Homeomorph.ulift.{w} (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      TopCat.diskBoundary.{w} n ≃ₜ _).toHomotopyEquiv.trans
    ((((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).starConvex
      (Metric.mem_closedBall_self zero_le_one)).sphereHomotopyEquiv one_pos
        Metric.sphere_subset_closedBall).trans (complDiskCenterHomeomorph.{w} n).toHomotopyEquiv)
  refine ⟨e, ?_⟩
  ext s
  apply ULift.ext
  apply Subtype.ext
  exact (StarConvex.coe_sphereHomotopyEquiv_apply _ _ _ _).trans
    (TopCat.coe_diskBoundaryInclusion_apply_down n s).symm

/-- **The punctured disk retracts onto its boundary**: the inclusion `(Dⁿ, Sⁿ⁻¹) ⟶ (Dⁿ, Dⁿ ∖ {0})`
induces isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_diskBoundaryPairToComplDiskCenter (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (diskBoundaryPairToComplDiskCenter.{w} n) R k) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_diskBoundaryPairToComplDiskCenter.{w} n
  exact TopPair.isIso_singularHomologyMap_of_homotopyEquiv
    (diskBoundaryPairToComplDiskCenter.{w} n) (.refl (TopCat.disk.{w} n)) e
    (diskBoundaryPairToComplDiskCenter_fst n) he.symm R k

end PuncturedDisk

section DiskCone

variable {m : ℕ}
  (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
    Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))

/-- The cone over a self-map `g` of the unit sphere `Sᵐ⁻¹`, as a self-map of the pair `(Dᵐ, Sᵐ⁻¹)`:
it is `C g` on the disk and `g` on its boundary sphere. -/
def diskBoundaryPairSphereCone : diskBoundaryPair.{w} m ⟶ diskBoundaryPair.{w} m :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ULift.up ⟨g.sphereCone x.down, by
      simpa using mem_closedBall_zero_iff.1 x.down.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun s ↦ ULift.up (g s.down), by fun_prop⟩)
    (TopCat.ext fun s ↦ ULift.ext (Subtype.ext
      (ContinuousMap.sphereCone_apply_coe g s.down).symm))

/-- On the disk, `TauCeti.diskBoundaryPairSphereCone g` is the cone over `g`. -/
@[simp]
theorem coe_diskBoundaryPairSphereCone_fst_apply_down (x : TopCat.disk.{w} m) :
    ((ConcreteCategory.hom (X := TopCat.disk.{w} m) (Y := TopCat.disk.{w} m)
      (TopPair.Hom.fst (diskBoundaryPairSphereCone.{w} g)) x).down : EuclideanSpace ℝ (Fin m)) =
      g.sphereCone x.down :=
  (rfl)

/-- On the boundary sphere, `TauCeti.diskBoundaryPairSphereCone g` is `g`. -/
@[simp]
theorem diskBoundaryPairSphereCone_snd_apply_down (s : TopCat.diskBoundary.{w} m) :
    (ConcreteCategory.hom (X := TopCat.diskBoundary.{w} m) (Y := TopCat.diskBoundary.{w} m)
      (TopPair.Hom.snd (diskBoundaryPairSphereCone.{w} g)) s).down = g s.down :=
  (rfl)

end DiskCone

section DiskConeDegree

variable {A : Type*} [Category A] [HasCoproducts.{0} A] [Abelian A] (R : A) {m : ℕ}
  (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1,
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1))
  {a : ℤ} (hg : ((AlgebraicTopology.singularHomologyFunctor A (m + 1)).obj R).map
    (TopCat.ofHom g) = a • 𝟙 _)

include hg in
/-- On the boundary sphere, the cone over a self-map `g` of `Sᵐ⁺¹` of degree `a` acts on reduced
homology by `a`. -/
private theorem reducedSingularHomologyFunctor_map_diskBoundaryPairSphereCone_snd :
    (reducedSingularHomologyFunctor R (m + 1)).map
        (TopPair.Hom.snd (diskBoundaryPairSphereCone.{0} g)) = a • 𝟙 _ := by
  -- On the boundary, the cone is `g` conjugated by the homeomorphism `ULift.down`.
  let e : TopCat.diskBoundary.{0} (m + 1 + 1) ≅ TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ
      (Fin (m + 1 + 1))) 1) :=
    TopCat.isoOfHomeo Homeomorph.ulift
  have hsnd : TopPair.Hom.snd (diskBoundaryPairSphereCone.{0} g) = e.hom ≫ TopCat.ofHom g ≫ e.inv :=
    rfl
  have hmap : ((AlgebraicTopology.singularHomologyFunctor A (m + 1)).obj R).map
      (TopPair.Hom.snd (diskBoundaryPairSphereCone.{0} g)) = a • 𝟙 _ := by
    rw [hsnd, Functor.map_comp, Functor.map_comp, hg, Preadditive.zsmul_comp, Category.id_comp,
      Preadditive.comp_zsmul, ← Functor.map_comp, e.hom_inv_id]
    exact congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)
  rw [← cancel_mono ((reducedSingularHomologySuccIso R m).hom.app _),
    (reducedSingularHomologySuccIso R m).hom.naturality, hmap, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

include hg in
/-- **The cone over a map of degree `a` has degree `a` on the disk pair.** If `g : Sᵐ⁺¹ → Sᵐ⁺¹`
acts on `Hₘ₊₁(Sᵐ⁺¹; R)` by `a`, then the cone over `g` acts on `Hₘ₊₂(Dᵐ⁺², Sᵐ⁺¹; R)` by `a`. -/
theorem singularHomologyMap_diskBoundaryPairSphereCone :
    TopPair.singularHomologyMap (diskBoundaryPairSphereCone.{0} g) R (m + 1 + 1) = a • 𝟙 _ :=
  (TopPair.singularHomologyMap_succ_eq_smul_iff R _ a (m + 1)).2
    (reducedSingularHomologyFunctor_map_diskBoundaryPairSphereCone_snd R g hg)

end DiskConeDegree

end TauCeti
