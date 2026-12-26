/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Algebra.Group.ZMultiples
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.AbelianSpace
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Hurewicz classes as images of the sphere generator

A generalized loop `p : (Iⁿ⁺¹, ∂Iⁿ⁺¹) → (X, x)` is also a pointed map `Sⁿ⁺¹ → X`, the attaching
map `GenLoop.diskBoundaryMap p` of the cell that kills its class. With integer coefficients, the
image under this map of the standard generator `[Sⁿ⁺¹]` of the homology of the sphere
`TopCat.diskBoundary (n + 2)` (`TauCeti.reducedSingularHomologyTopCatSphereIso`) is the Hurewicz
class of `p`, up to a sign that depends neither on the space nor on the loop
(`TauCeti.exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz`). In particular
the two classes lie in the same submodules
(`GenLoop.singularHomologyMap_diskBoundaryMap_mem_iff`).

Both classes are natural in based maps, and every generalized loop factors through the
tautological loop of the sphere (`GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp`), so it
suffices to compare them on the sphere. There both generate the infinite cyclic group
`Hₙ₊₁(Sⁿ⁺¹; ℤ)` (`TauCeti.isIso_hurewicz_sphereGenLoop`), so they differ by a unit.

This identifies the homology classes killed by attaching cells along generalized loops, as
computed by `TauCeti.ker_singularHomologyMap_cellAttachmentIncl`, with Hurewicz classes.

Conversely, every map `h : Sⁿ⁺² → Z`, based or not, is the attaching map of the generalized loop it
defines at the image of the north pole. When `Z` is `(n + 1)`-connected, the Hurewicz theorem then
shows that `h` is null-homotopic exactly when `h_*[Sⁿ⁺²] = 0`
(`TopCat.Hom.nullhomotopic_iff_singularHomologyMap_eq_zero`): a map out of a sphere extends over
the disk exactly when it is null-homologous, which is how maps are extended over cells attached
along spheres.

A based map `Sⁿ⁺² → Z` into such a space induces an isomorphism on integral `Hₙ₊₂` exactly
when the image of the tautological class freely generates `πₙ₊₂(Z)`
(`TopCat.Hom.isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom`). If integral
homology vanishes above degree `n + 2` in `Z`, the same test detects isomorphisms in every
degree (`TopCat.Hom.forall_isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom`).
By the homological Whitehead theorem, it therefore detects weak homotopy equivalences
(`TopCat.Hom.isWeakHomotopyEquivalence_sphere_iff_bijective_zmultiplesHom`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, the Hurewicz map, Theorem 4.32 and Corollary 4.33.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti
open scoped Topology.Homotopy

namespace TauCeti

open _root_.GenLoop

/-- The sphere `TopCat.diskBoundary (n + 2)`, read as the unit sphere of
`EuclideanSpace ℝ (Fin (n + 2))`. -/
private abbrev diskBoundaryIso (n : ℕ) :
    TopCat.diskBoundary.{0} (n + 2) ≅
      TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  TopCat.isoOfHomeo Homeomorph.ulift

/-- The generator `[Sⁿ⁺¹]` of the integral homology of the sphere `TopCat.diskBoundary (n + 2)`,
read on the unit sphere of `EuclideanSpace ℝ (Fin (n + 2))`. -/
private abbrev sphereClass (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).map
    (diskBoundaryIso n).hom).hom
    ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 1)).app (TopCat.diskBoundary.{0} (n + 2))
      ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1)).inv 1))

/-- On the sphere, the image of the generator `[Sⁿ⁺¹]` is a unit multiple of the Hurewicz class
of the tautological loop. -/
private lemma exists_sphereClass_eq_units_smul (n : ℕ) :
    ∃ ε : ℤˣ, sphereClass n =
      (ε : ℤ) • (hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 1))).hom 1 := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)
  -- `k ↦ k • g` and `k ↦ k • sphereClass n` are both isomorphisms `ℤ ≅ Hₙ₊₁(Sⁿ⁺¹; ℤ)`.
  let eg := (asIso (hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 1)))).toLinearEquiv
  have : IsIso ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 1)).app
      (TopCat.sphere.{0} (n + 1))) := by
    rw [← reducedSingularHomologySuccIso_hom]
    infer_instance
  let es := ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1)).symm ≪≫
    asIso ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 1)).app (TopCat.sphere.{0} (n + 1))) ≪≫
      H.mapIso (diskBoundaryIso n)).toLinearEquiv
  have hes : es 1 = sphereClass n := by
    rw [Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, asIso_hom]
    -- `TopCat.sphere (n + 1)` is `TopCat.diskBoundary (n + 2)` by the definition of
    -- `TopCat.sphere`, so the composite only typechecks up to this unfolding: `erw` splits it, and
    -- `rfl` matches the two sides, which differ only in how this object is written.
    erw [Functor.mapIso_hom, ModuleCat.comp_apply, ModuleCat.comp_apply]
    rfl
  have heg : ⇑eg = fun k : ℤ ↦ k • (hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 1))).hom 1 := by
    funext k
    rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [Iso.toLinearEquiv_apply, asIso_hom]
  obtain ⟨ε, hε⟩ := AddMonoidHom.exists_eq_units_smul_of_map_eq
    (es.symm.trans eg).toLinearMap.toAddMonoidHom (x := sphereClass n) (heg ▸ eg.bijective) <| by
      rw [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, ← hes,
        LinearEquiv.symm_apply_apply, heg]
      exact one_smul _ _
  refine ⟨ε⁻¹, ?_⟩
  rw [hε, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- **The attaching sphere of a generalized loop carries its Hurewicz class, up to a universal
sign.** There is a unit `ε` of `ℤ` such that for every generalized loop
`p : (Iⁿ⁺¹, ∂Iⁿ⁺¹) → (X, x)`, the image of the generator `[Sⁿ⁺¹]` of the homology of the sphere
under the attaching map `GenLoop.diskBoundaryMap p` is `ε` times the Hurewicz class of `p`. -/
theorem exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz (n : ℕ) :
    ∃ ε : ℤˣ, ∀ (X : TopCat.{0}) (x : X) (p : Ω^ (Fin (n + 1)) X x),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).map
          (diskBoundaryMap p)).hom
        ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 1)).app (TopCat.diskBoundary.{0} (n + 2))
          ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1)).inv 1)) =
        (ε : ℤ) • (hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 := by
  obtain ⟨ε, hε⟩ := exists_sphereClass_eq_units_smul n
  refine ⟨ε, fun X x p ↦ ?_⟩
  -- The attaching map is the map out of the sphere read on `TopCat.diskBoundary`, and both
  -- classes are images of the corresponding classes of the sphere.
  have hd : diskBoundaryMap p = (diskBoundaryIso n).hom ≫ TopCat.ofHom (toSphere p) := by
    ext s
    exact diskBoundaryMap_apply p s
  rw [hurewicz_eq_hurewicz_sphereGenLoop_comp, ModuleCat.comp_apply, ← map_zsmul, ← hε, hd]
  -- `TopCat.ofHom (toSphere p)` has target `TopCat.of X`, which is `X` only up to unfolding.
  erw [Functor.map_comp]
  rfl

/-- **The attaching sphere of a generalized loop and its Hurewicz class lie in the same
submodules.** Since the two classes differ by a unit of `ℤ`, the image of the generator `[Sⁿ⁺¹]`
under `GenLoop.diskBoundaryMap p` lies in a submodule `S` of `Hₙ₊₁(X; ℤ)` exactly when the
Hurewicz class of `p` does. -/
theorem _root_.GenLoop.singularHomologyMap_diskBoundaryMap_mem_iff {n : ℕ} {X : TopCat.{0}} {x : X}
    (p : Ω^ (Fin (n + 1)) X x)
    (S : Submodule ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj X)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).map
          (diskBoundaryMap p)).hom
        ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 1)).app (TopCat.diskBoundary.{0} (n + 2))
          ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1)).inv 1)) ∈ S ↔
      (hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 ∈ S := by
  obtain ⟨ε, hε⟩ := exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz n
  rw [hε X x p, ← Units.smul_def]
  exact S.smul_mem_iff' ε

/-- **A sphere in an `(n + 1)`-connected space is null-homotopic exactly when it is
null-homologous.** If the homotopy groups `πₖ(Z, z)` vanish for every `k < n + 2`, a map
`h : Sⁿ⁺² → Z` is null-homotopic if and only if it sends the generator `[Sⁿ⁺²]` of the integral
homology of the sphere to zero. The map `h` need not be based, and `z` need not be in its image. -/
theorem _root_.TopCat.Hom.nullhomotopic_iff_singularHomologyMap_eq_zero {n : ℕ} {Z : TopCat.{0}}
    {z : Z} (hZ : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Z z))
    (h : TopCat.diskBoundary.{0} (n + 3) ⟶ Z) :
    h.hom.Nullhomotopic ↔
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).map h).hom
        ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 2)).app (TopCat.diskBoundary.{0} (n + 3))
          ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 2)).inv 1)) = 0 := by
  -- `h` is the attaching map of the generalized loop it defines at the image of the north pole.
  let z' := h ⟨sphereNorthPole (n + 2)⟩
  obtain ⟨p, hp⟩ := exists_diskBoundaryMap_eq h
  -- The homotopy groups below `n + 2` also vanish at `z'`, since `Z` is path connected.
  have hpc : PathConnectedSpace Z :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).2 (hZ 0 (by omega))
  have hZ' : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Z z') := fun k hk ↦
    subsingleton_homotopyGroup_of_pathConnectedSpace (hZ k hk)
  -- The attaching sphere vanishes exactly when its Hurewicz class does, and by the Hurewicz
  -- theorem at `z'` that happens exactly when the class of `p` is trivial.
  rw [← hp, ← Submodule.mem_bot ℤ, GenLoop.singularHomologyMap_diskBoundaryMap_mem_iff,
    Submodule.mem_bot, ← HomotopyGroup.hurewiczAddEquiv_ofMul_mk hZ', AddEquiv.map_eq_zero_iff]
  exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_diskBoundaryMap p).symm.trans
    (ofMul_eq_zero (A := HomotopyGroup (Fin (n + 2)) Z z')).symm

end TauCeti

namespace TopCat.Hom

open CategoryTheory.Limits

universe u

variable {X : TopCat.{u}} {x : X} {n : ℕ}

/-- A based sphere map into an `(n + 1)`-connected space is an integral homology isomorphism
in degree `n + 2` exactly when the image of the tautological loop freely generates `πₙ₊₂`. -/
theorem isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom
    (f : TopCat.sphere (n + 2) ⟶ X) (hf : f (diskBoundaryNorthPole (n + 2)) = x)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 2)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map f) ↔
      Function.Bijective (zmultiplesHom (Additive (HomotopyGroup (Fin (n + 2)) X x))
        (Additive.ofMul (HomotopyGroup.map f.hom hf ⟦diskBoundaryGenLoop (n + 2)⟧))) := by
  -- The tautological loop is typed on the disk boundary, the definition of `TopCat.sphere`.
  unfold TopCat.sphere at f hf ⊢
  rw [HomotopyGroup.map_mk, ← HomotopyGroup.isIso_hurewicz_ulift_iff_bijective_zmultiplesHom hX]
  rw [GenLoop.hurewicz_map, TopCat.ofHom_hom, isIso_comp_left_iff]

/-- If `X` is `(n + 1)`-connected with no integral homology above degree `n + 2`, a sphere
map into `X` is an integral homology isomorphism in all degrees exactly when its based class
freely generates `πₙ₊₂(X, x)`. -/
theorem forall_isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom
    (f : TopCat.sphere (n + 2) ⟶ X) (hf : f (diskBoundaryNorthPole (n + 2)) = x)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hgt : ∀ k > n + 2, IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X)) :
    (∀ k, IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map f)) ↔
      Function.Bijective (zmultiplesHom (Additive (HomotopyGroup (Fin (n + 2)) X x))
        (Additive.ofMul (HomotopyGroup.map f.hom hf ⟦diskBoundaryGenLoop (n + 2)⟧))) := by
  rw [← f.isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom hf hX]
  refine ⟨fun h ↦ h _, fun h k ↦ ?_⟩
  cases k with
  | zero =>
    have : PathConnectedSpace X :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).2 (hX 0 (by omega))
    exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε _ f)
  | succ k =>
    by_cases hk : k + 1 = n + 2
    · rwa [hk]
    refine (isZero_singularHomologyFunctor_topCatSphere_of_ne _ hk).isIso ?_ _
    rcases lt_or_gt_of_ne hk with hlt | hgt'
    · exact isZero_singularHomologyFunctor_ulift_of_subsingleton_homotopyGroup hX ℤ
        k.succ_ne_zero hlt
    · exact hgt _ hgt'

/-- A based map from `Sⁿ⁺²` into an `(n + 1)`-connected space with no integral homology above
degree `n + 2` is a weak homotopy equivalence exactly when its class freely generates
`πₙ₊₂(X, x)`. -/
theorem isWeakHomotopyEquivalence_sphere_iff_bijective_zmultiplesHom
    (f : TopCat.sphere (n + 2) ⟶ X) (hf : f (diskBoundaryNorthPole (n + 2)) = x)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hgt : ∀ k > n + 2, IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X)) :
    f.hom.IsWeakHomotopyEquivalence ↔
      Function.Bijective (zmultiplesHom (Additive (HomotopyGroup (Fin (n + 2)) X x))
        (Additive.ofMul (HomotopyGroup.map f.hom hf ⟦diskBoundaryGenLoop (n + 2)⟧))) := by
  have : PathConnectedSpace X :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).2 (hX 0 (by omega))
  have := hX 1 (by omega)
  have : Subsingleton (FundamentalGroup X x) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toEquiv.subsingleton
  have : SimplyConnectedSpace X := simplyConnectedSpace_of_subsingleton_fundamentalGroup x
  let e : TopCat.sphere.{u} (n + 2) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1 :=
    Homeomorph.ulift
  have : SimplyConnectedSpace (TopCat.sphere.{u} (n + 2)) :=
    e.toHomotopyEquiv.simplyConnectedSpace_of_sphere_euclideanSpace (n := n + 2) (by omega)
  rw [← f.forall_isIso_singularHomologyMap_sphere_iff_bijective_zmultiplesHom hf hX hgt,
    ContinuousMap.isWeakHomotopyEquivalence_iff_isIso_singularHomologyMap
      (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ), TopCat.ofHom_hom]
  exact (forall_congr' (TopCat.isIso_singularHomologyMap_ulift_iff ℤ f)).symm

end TopCat.Hom
