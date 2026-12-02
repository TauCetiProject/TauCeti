/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Determinant
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.OrientationReversing
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Manifold.Instances.KleinBottle
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Homology

/-!
# The integral homology of the Klein bottle

The Klein bottle `K` (`TauCeti.KleinBottle`) is the mapping torus of complex conjugation of the unit
circle `S¹ ⊆ ℂ`, a reflection, which acts by `-1` on `H₁(S¹; ℤ) ≃ ℤ`. This file computes its
integral homology from the Wang sequence of the mapping torus:

* `H₀(K; ℤ) ≃ ℤ` (`TauCeti.KleinBottle.singularHomologyZeroLinearEquiv`);
* `H₁(K; ℤ) ≃ ℤ × ℤ/2` (`TauCeti.KleinBottle.singularHomologyOneLinearEquiv`);
* `Hₖ(K; ℤ) = 0` for `k ≥ 2` (`TauCeti.KleinBottle.isZero_singularHomology_of_two_le`).

In degree one the Wang sequence of the mapping torus `T_φ` of a homeomorphism `φ` of a
path-connected space `F` is the short exact sequence

`0 ⟶ H₁(F) ⧸ (𝟙 - φ_*) ⟶ H₁(T_φ) ⟶ H₀(F) ⟶ 0`

(`TauCeti.MappingTorus.wangCokernelShortComplex_shortExact`). When `φ` acts by `-1` on
`H₁(F; ℤ) ≃ ℤ`, the cokernel of `𝟙 - φ_* = 2` is `ℤ/2`, and the sequence splits because
`H₀(F; ℤ) ≃ ℤ` is free, so `H₁(T_φ; ℤ) ≃ ℤ × ℤ/2`
(`TauCeti.MappingTorus.homologyOneLinearEquivOfNeg`). The splitting is fixed by a class
`x₀ ∈ H₁(T_φ; ℤ)` of Wang class `1`, which goes to `(1, 0)`
(`TauCeti.MappingTorus.homologyOneLinearEquivOfNeg_self`). The `ℤ` coordinate is the Wang class
`ε ∘ δ : H₁(T_φ) → ℤ` (`TauCeti.MappingTorus.homologyOneLinearEquivOfNeg_apply_fst`), and the
image of `y ∈ H₁(F)` under the fibre inclusion goes to `(0, e y mod 2)`
(`TauCeti.MappingTorus.homologyOneLinearEquivOfNeg_homologyMap_fibreInclusionChainMap`). For the
Klein bottle, `x₀` comes from the closed orbit `t ↦ [t, 1]` through the fixed point `1` of
conjugation, so the equivalence involves no choice. Loops `t ↦ [t, 1]` land in the free summand
`ℤ × 0`
(`TauCeti.KleinBottle.singularHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_one`).
The `ℤ` coordinate of a class is the Wang class of its projection to the base circle
(`TauCeti.KleinBottle.singularHomologyOneLinearEquiv_apply_fst`). The fibre circle carries the
torsion summand `0 × ℤ/2` (`TauCeti.KleinBottle.map_range_singularHomologyMap_mk_zero`): a class of
`H₁(S¹; ℤ) ≅ ℤ` with value `n` goes to `(0, n mod 2)`
(`TauCeti.KleinBottle.singularHomologyOneLinearEquiv_singularHomologyMap_mk_zero`).

**The closed orbits through `1` and `-1`.** Conjugation fixes `1` and `-1`, so `t ↦ [t, 1]` and
`t ↦ [t, -1]` are closed orbits of the suspension flow, the critical circles of the height function
`[t, z] ↦ Re z`. Traversed `d` times in the direction of increasing `t`, their classes
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass`) are `(-d, 0)` and `(-d, d mod 2)`
(`TauCeti.KleinBottle.singularHomologyOneLinearEquiv_closedOrbitHomologyClass_one`,
`TauCeti.KleinBottle.singularHomologyOneLinearEquiv_closedOrbitHomologyClass_neg_one`); the sign
comes from the Wang class of the circle, which is minus the winding number. Their difference is
computed by the square `(t, s) ↦ [t, e^{iπs}]`, whose two vertical edges are the upper semicircle
in the fibre over `0` and, after the identification `[1, z] = [0, conj z]`, the lower one
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass`). So the two
closed orbits differ by the class of the fibre circle, which is a generator of `H₁(S¹; ℤ)`, and
this difference has additive order `2`, so the closed orbits agree modulo torsion but are not
homologous:
`TauCeti.KleinBottle.addOrderOf_closedOrbitHomologyClass_neg_one_sub_closedOrbitHomologyClass_one`.

In degree two, `𝟙 - φ_*` is injective on `H₁(S¹; ℤ)`, so the Wang connecting morphism vanishes and
`H₂(K; ℤ)` is a quotient of `H₂(S¹; ℤ) = 0`.

For the torus, the mapping torus of the identity, `𝟙 - φ_*` vanishes and `H₁ = ℤ²`; the summand
`ℤ/2` of the Klein bottle is the cokernel of `𝟙 - φ_* = 2`. These groups are the target of the
comparison with the Morse–Bott complex of the height function `[t, z] ↦ Re z` on `K`
(`TauCeti.KleinBottle.height`), whose critical circle of index one has a nonorientable negative
normal line.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2: Example 2.37 for the homology of the Klein bottle
  and Example 2.48 for the Wang sequence of a mapping torus.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Metric

universe v u

namespace TauCeti

namespace KleinBottle

attribute [local instance] finrank_real_complex_fact'

/-- Complex conjugation acts by `-1` on `H₁(S¹)`: the monodromy of the Klein bottle, as the
topological mapping torus `TauCeti.SmoothMappingTorus.homeomorphMappingTorus`, reverses the
orientation of the fibre circle. -/
theorem homologyMap_monodromyChainMap_one_eq_neg {A : Type u} [Category.{v} A]
    [HasCoproducts.{0} A] [Abelian A] (R : A) :
    homologyMap (MappingTorus.monodromyChainMap conjCircleDiffeomorph.toHomeomorph.symm R) 1 =
      -𝟙 _ := by
  have h : (TopCat.ofHom ⟨conjCircleDiffeomorph.toHomeomorph.symm,
      conjCircleDiffeomorph.toHomeomorph.symm.continuous⟩ : TopCat.of (sphere (0 : ℂ) 1) ⟶ _) =
      TopCat.ofHom ⟨Complex.conjLIE.toLinearIsometry.unitSphereMap,
        Complex.conjLIE.toLinearIsometry.continuous_unitSphereMap⟩ := by
    ext z
    simp
  have hdet : LinearMap.det Complex.conjLIE.toLinearIsometry.toLinearMap = -1 := by
    have : Complex.conjLIE.toLinearIsometry.toLinearMap =
        Complex.conjAe.toLinearEquiv.toLinearMap :=
      LinearMap.ext fun z ↦ by simp
    rw [this, Complex.det_conjAe]
  rw [MappingTorus.monodromyChainMap_def, h, ← singularHomologyFunctor_obj_map_eq_homologyMap,
    singularHomologyFunctor_map_unitSphereMap R (n := 0) Complex.finrank_real_complex, hdet,
    sign_neg neg_one_lt_zero, SignType.coe_neg_one, neg_one_zsmul]
  -- The two sides are `-𝟙` of the singular homology object and of the homology of the singular
  -- chain complex. These objects agree by unfolding `singularHomologyFunctor`, an identification
  -- of objects rather than morphisms, so no rewrite closes the goal.
  rfl

/-- `H₁(S¹; ℤ) ≃ ℤ` for the unit circle of `ℂ`. -/
private def circleHomologyOneLinearEquiv :
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : ℂ) 1))).homology 1 ≃ₗ[ℤ] ℤ :=
  ((ContinuousMap.HomotopyEquiv.refl _).singularHomologySphereIso (ModuleCat.of ℤ ℤ)
    Complex.finrank_real_complex le_rfl).toLinearEquiv

/-- `circleHomologyOneLinearEquiv` is the isomorphism
`ContinuousMap.HomotopyEquiv.singularHomologySphereIso` for the unit circle of `ℂ`, stated on the
singular homology object, which unfolds to the homology of the singular chain complex. -/
private theorem circleHomologyOneLinearEquiv_apply
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : ℂ) 1))) :
    circleHomologyOneLinearEquiv y =
      ((ContinuousMap.HomotopyEquiv.refl _).singularHomologySphereIso (ModuleCat.of ℤ ℤ)
        Complex.finrank_real_complex le_rfl).hom.hom y :=
  Iso.toLinearEquiv_apply _ _

/-- The Klein bottle as the topological mapping torus, as an isomorphism in `TopCat`. -/
private def isoMappingTorus :
    TopCat.of KleinBottle ≅ TopCat.of (MappingTorus conjCircleDiffeomorph.toHomeomorph.symm) :=
  TopCat.isoOfHomeo (SmoothMappingTorus.homeomorphMappingTorus conjCircleDiffeomorph)

/-- The loop `t ↦ [1, t]` of the topological mapping torus through the point `1`, which
conjugation fixes, read on the circle `ℝ/ℤ` as the mapping torus of the identity of a point. -/
private def baseLoop : C(UnitAddCircle, MappingTorus conjCircleDiffeomorph.toHomeomorph.symm) :=
  (MappingTorus.map (Homeomorph.refl PUnit.{1}) _ (ContinuousMap.const _ 1) fun _ ↦
    (conjCircleDiffeomorph.toHomeomorph.symm_apply_eq.2 conjCircleDiffeomorph_one.symm).symm).comp
    MappingTorus.projPUnitHomeomorph.symm

/-- The loop through `1` sends `t` to `[1, t]`. -/
private theorem baseLoop_coe (t : ℝ) :
    baseLoop t = MappingTorus.mk conjCircleDiffeomorph.toHomeomorph.symm 1 t := by
  have : MappingTorus.projPUnitHomeomorph.symm (t : UnitAddCircle) =
      MappingTorus.mk _ PUnit.unit t :=
    MappingTorus.projPUnitHomeomorph.symm_apply_eq.2 (by simp)
  simp [baseLoop, this]

/-- The loop through `1` is a section of the projection to the base circle. -/
private theorem baseLoop_comp_proj :
    TopCat.ofHom baseLoop ≫ TopCat.ofHom ⟨MappingTorus.proj _,
      MappingTorus.continuous_proj conjCircleDiffeomorph.toHomeomorph.symm⟩ = 𝟙 _ :=
  ConcreteCategory.hom_ext _ _ fun θ ↦ by
    induction θ using QuotientAddGroup.induction_on with
    | H t => simp [baseLoop_coe]

/-- The class of the loop through `1` whose projection to the base circle has Wang class `1`. -/
private def baseLoopClass :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus conjCircleDiffeomorph.toHomeomorph.symm)) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom baseLoop)).hom
      ((asIso (MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ))).inv.hom 1)

/-- On the classes of the loop through `1`, the Wang class is the Wang class of the circle. -/
private theorem singularHomologyMap_baseLoop_comp_wangClass :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom baseLoop) ≫
      MappingTorus.wangClass (ModuleCat.of ℤ ℤ) conjCircleDiffeomorph.toHomeomorph.symm =
        MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ) := by
  rw [MappingTorus.wangClass_eq_singularHomologyMap_proj_comp_circleWangClass,
    ← Functor.map_comp_assoc, baseLoop_comp_proj, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- The class of the loop through `1` has Wang class `1`, so it splits the Wang sequence. -/
private theorem wangClass_baseLoopClass :
    (MappingTorus.wangClass (ModuleCat.of ℤ ℤ) conjCircleDiffeomorph.toHomeomorph.symm).hom
      baseLoopClass = 1 :=
  (ConcreteCategory.congr_hom singularHomologyMap_baseLoop_comp_wangClass _).trans
    (Iso.inv_hom_id_apply (asIso (MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ))) 1)

/-- **`H₀` of the Klein bottle.** The Klein bottle is path-connected, so `H₀(K; ℤ) ≃ ℤ`. -/
def singularHomologyZeroLinearEquiv :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of KleinBottle) ≃ₗ[ℤ] ℤ :=
  (asIso ((TopCat.of KleinBottle).singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv

/-- `H₀(K; ℤ) ≃ ℤ` is the augmentation. -/
@[simp]
theorem singularHomologyZeroLinearEquiv_apply (x) :
    singularHomologyZeroLinearEquiv x =
      (TopCat.of KleinBottle).singularHomology₀ε (ModuleCat.of ℤ ℤ) x :=
  (rfl)

/-- **`H₁` of the Klein bottle.** `H₁(K; ℤ) ≃ ℤ × ℤ/2`. The Wang sequence is split along the closed
orbit `t ↦ [t, 1]` through the fixed point `1` of conjugation. -/
def singularHomologyOneLinearEquiv :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of KleinBottle) ≃ₗ[ℤ] ℤ × ZMod 2 :=
  (((singularHomologyFunctor _ 1).obj _).mapIso isoMappingTorus).toLinearEquiv ≪≫ₗ
    MappingTorus.homologyOneLinearEquivOfNeg _ circleHomologyOneLinearEquiv
      (homologyMap_monodromyChainMap_one_eq_neg _) baseLoopClass wangClass_baseLoopClass

/-- `singularHomologyOneLinearEquiv` transports along the homeomorphism with the topological
mapping torus, then applies `TauCeti.MappingTorus.homologyOneLinearEquivOfNeg`. -/
private theorem singularHomologyOneLinearEquiv_apply (x) :
    singularHomologyOneLinearEquiv x =
          MappingTorus.homologyOneLinearEquivOfNeg _ circleHomologyOneLinearEquiv
        (homologyMap_monodromyChainMap_one_eq_neg _) baseLoopClass wangClass_baseLoopClass
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          isoMappingTorus.hom).hom x) :=
  rfl

/-- **The fibre circle of the Klein bottle in `H₁`.** Under `H₁(K; ℤ) ≃ ℤ × ℤ/2`, the image of
`y ∈ H₁(S¹; ℤ)` under the fibre inclusion `z ↦ [0, z]` is `(0, n mod 2)`, where `n ∈ ℤ` is the
class of `y` under `H₁(S¹; ℤ) ≅ ℤ`
(`ContinuousMap.HomotopyEquiv.singularHomologySphereIso`). -/
@[simp]
theorem singularHomologyOneLinearEquiv_singularHomologyMap_mk_zero (y) :
    singularHomologyOneLinearEquiv ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨mk 0,
          (SmoothMappingTorus.isClosedEmbedding_mk _ 0).continuous⟩)).hom y) =
      (0, (((ContinuousMap.HomotopyEquiv.refl _).singularHomologySphereIso (ModuleCat.of ℤ ℤ)
        Complex.finrank_real_complex le_rfl).hom.hom y : ZMod 2)) := by
  have h : TopCat.ofHom ⟨mk 0, (SmoothMappingTorus.isClosedEmbedding_mk _ 0).continuous⟩ ≫
      isoMappingTorus.hom =
        TopCat.ofHom (MappingTorus.incl conjCircleDiffeomorph.toHomeomorph.symm) :=
    ConcreteCategory.hom_ext _ _ fun z ↦ by
      simp [isoMappingTorus]
  have key := congrArg (fun f ↦ ModuleCat.Hom.hom f y)
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map_comp
      (TopCat.ofHom ⟨mk 0, (SmoothMappingTorus.isClosedEmbedding_mk _ 0).continuous⟩)
      isoMappingTorus.hom)
  rw [h] at key
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  rw [singularHomologyOneLinearEquiv_apply]
  have hfib := MappingTorus.homologyOneLinearEquivOfNeg_homologyMap_fibreInclusionChainMap _
    circleHomologyOneLinearEquiv (homologyMap_monodromyChainMap_one_eq_neg _) baseLoopClass
    wangClass_baseLoopClass y
  rw [MappingTorus.fibreInclusionChainMap_def,
    ← singularHomologyFunctor_obj_map_eq_homologyMap, circleHomologyOneLinearEquiv_apply] at hfib
  rw [← key]
  exact hfib

/-- **The free coordinate of `H₁` of the Klein bottle is the degree over the base circle.** The
first coordinate of `H₁(K; ℤ) ≃ ℤ × ℤ/2` is the map induced by the projection `K → ℝ/ℤ`, followed
by the isomorphism `TauCeti.MappingTorus.circleWangClass : H₁(ℝ/ℤ; ℤ) ≅ ℤ`. -/
@[simp]
theorem singularHomologyOneLinearEquiv_apply_fst (x) :
    (singularHomologyOneLinearEquiv x).1 =
      (MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨SmoothMappingTorus.proj conjCircleDiffeomorph,
            SmoothMappingTorus.continuous_proj _⟩)).hom x) := by
  have h : isoMappingTorus.hom ≫ TopCat.ofHom ⟨MappingTorus.proj _, MappingTorus.continuous_proj
      conjCircleDiffeomorph.toHomeomorph.symm⟩ =
        TopCat.ofHom ⟨SmoothMappingTorus.proj conjCircleDiffeomorph,
          SmoothMappingTorus.continuous_proj _⟩ :=
    ConcreteCategory.hom_ext _ _ fun z ↦ by
      simp [isoMappingTorus]
  rw [singularHomologyOneLinearEquiv_apply, MappingTorus.homologyOneLinearEquivOfNeg_apply_fst,
    MappingTorus.wangClass_eq_singularHomologyMap_proj_comp_circleWangClass, ← h,
    Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply]

/-- **The closed orbit through `1` carries the free summand of `H₁` of the Klein bottle.** Under
`H₁(K; ℤ) ≃ ℤ × ℤ/2`, the image of `c ∈ H₁(ℝ/ℤ; ℤ)` under a loop `γ : ℝ/ℤ → K` of the form
`t ↦ [t, 1]` is `(circleWangClass c, 0)`, where `1` is a fixed point of conjugation. -/
theorem singularHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_one
    (γ : C(UnitAddCircle, KleinBottle)) (hγ : ∀ t : ℝ, γ t = mk t 1) (c) :
    singularHomologyOneLinearEquiv ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom γ)).hom c) =
      ((MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ)).hom c, 0) := by
  have h : TopCat.ofHom γ ≫ isoMappingTorus.hom = TopCat.ofHom baseLoop :=
    ConcreteCategory.hom_ext _ _ fun θ ↦ by
      induction θ using QuotientAddGroup.induction_on with
      | H t => simp [isoMappingTorus, hγ, baseLoop_coe]
  have hγ₁ := congrArg (fun f ↦ ModuleCat.Hom.hom f
      ((asIso (MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ))).inv.hom 1))
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map_comp
      (TopCat.ofHom γ) isoMappingTorus.hom)
  rw [h, ModuleCat.hom_comp, LinearMap.comp_apply] at hγ₁
  -- Both sides are `ℤ`-linear in `circleWangClass c ∈ ℤ`, and agree on `1`, the Wang class of the
  -- class of the loop through `1`.
  have key : singularHomologyOneLinearEquiv.toLinearMap ∘ₗ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom γ)).hom ∘ₗ
        (asIso (MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ))).inv.hom =
      LinearMap.inl ℤ ℤ (ZMod 2) :=
    LinearMap.ext_ring <| (singularHomologyOneLinearEquiv_apply _).trans <|
      (congrArg _ hγ₁.symm).trans (MappingTorus.homologyOneLinearEquivOfNeg_self _ _ _ _ _)
  exact (congrArg _ (congrArg _ (Iso.hom_inv_id_apply
    (asIso (MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ))) c).symm)).trans
    (LinearMap.congr_fun key _)

/-- **The fibre circle of the Klein bottle carries the torsion of `H₁`.** Under
`H₁(K; ℤ) ≃ ℤ × ℤ/2`, the image of `H₁(S¹; ℤ)` under the fibre inclusion `z ↦ [0, z]` is the
torsion summand `0 × ℤ/2`. -/
theorem map_range_singularHomologyMap_mk_zero :
    (LinearMap.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨mk 0,
          (SmoothMappingTorus.isClosedEmbedding_mk _ 0).continuous⟩)).hom).map
        (singularHomologyOneLinearEquiv : _ →ₗ[ℤ] ℤ × ZMod 2) =
      LinearMap.range (LinearMap.inr ℤ ℤ (ZMod 2)) := by
  ext ⟨a, b⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, LinearMap.inr_apply]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, h⟩
    rw [singularHomologyOneLinearEquiv_singularHomologyMap_mk_zero] at h
    exact ⟨_, h⟩
  · rintro ⟨c, h⟩
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
    exact ⟨_, ⟨circleHomologyOneLinearEquiv.symm n, rfl⟩,
      (singularHomologyOneLinearEquiv_singularHomologyMap_mk_zero _).trans <|
        (congrArg (fun m : ℤ ↦ ((0 : ℤ), (m : ZMod 2)))
          ((circleHomologyOneLinearEquiv_apply _).symm.trans
            (circleHomologyOneLinearEquiv.apply_symm_apply n))).trans h⟩

/-! ### The closed orbits through `1` and `-1` -/

section ClosedOrbit

open SmoothMappingTorus HurewiczOne

/-- `singularHomologyOneLinearEquiv` on the homology of the singular chain complex of `K`, where the
classes of closed orbits live. -/
private def chainsHomologyOneLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of KleinBottle)).homology 1 ≃ₗ[ℤ] ℤ × ZMod 2 :=
  singularHomologyOneLinearEquiv

/-- The two spellings of `H₁(K; ℤ)`, through `singularHomologyFunctor` and as the homology of the
singular chain complex, agree by unfolding `singularHomologyFunctor`. Rewriting with this lemma
moves a closed-orbit class to the second spelling, where the additive structure of the class
matches that of the equivalence. -/
private theorem singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv
    (x : ((singularChains ℤ).obj (TopCat.of KleinBottle)).homology 1) :
    singularHomologyOneLinearEquiv x = chainsHomologyOneLinearEquiv x :=
  rfl

/-- `TauCeti.KleinBottle.singularHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_one` on
the homology of the singular chain complexes. -/
private theorem chainsHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_one
    (γ : C(UnitAddCircle, KleinBottle)) (hγ : ∀ t : ℝ, γ t = mk t 1)
    (c : ((singularChains ℤ).obj (TopCat.of UnitAddCircle)).homology 1) :
    chainsHomologyOneLinearEquiv (ContinuousMap.singularHomologyMap ℤ 1 γ c) =
      ((MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ)).hom c, 0) := by
  rw [← singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact singularHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_one γ hγ c

/-- Conjugation reverses the parametrization `[s] ↦ e^{2πis}` of the circle. -/
private theorem conjCircleDiffeomorph_homeomorphUnitSphere (θ : UnitAddCircle) :
    conjCircleDiffeomorph (AddCircle.homeomorphUnitSphere one_ne_zero θ) =
      AddCircle.homeomorphUnitSphere one_ne_zero (-θ) := by
  have h (φ : UnitAddCircle) : AddCircle.homeomorphUnitSphere one_ne_zero φ =
      Circle.homeomorphSphere φ.toCircle :=
    Subtype.ext (by
      rw [AddCircle.coe_homeomorphUnitSphere_apply, Circle.coe_homeomorphSphere_apply])
  rw [h, h, conjCircleDiffeomorph_homeomorphSphere, AddCircle.toCircle_neg]

/-- The upper semicircle `t ↦ e^{iπt}` from `1` to `-1`. -/
private def upperArc : Path (1 : sphere (0 : ℂ) 1) (-1) where
  toFun t := AddCircle.homeomorphUnitSphere one_ne_zero ((t / 2 : ℝ) : UnitAddCircle)
  continuous_toFun := (AddCircle.homeomorphUnitSphere one_ne_zero).continuous.comp
    ((AddCircle.continuous_mk' 1).comp (continuous_subtypeVal.div_const 2))
  source' := by simp
  target' := by simpa using AddCircle.homeomorphUnitSphere_half (T := 1) one_ne_zero

/-- The lower semicircle `t ↦ e^{-iπt}` from `1` to `-1`, the conjugate of the upper one. -/
private def lowerArc : Path (1 : sphere (0 : ℂ) 1) (-1) where
  toFun t := AddCircle.homeomorphUnitSphere one_ne_zero ((-(t / 2) : ℝ) : UnitAddCircle)
  continuous_toFun := (AddCircle.homeomorphUnitSphere one_ne_zero).continuous.comp
    ((AddCircle.continuous_mk' 1).comp (continuous_subtypeVal.div_const 2).neg)
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, AddCircle.coe_neg]
    rw [← conjCircleDiffeomorph_homeomorphUnitSphere,
      AddCircle.homeomorphUnitSphere_half (T := 1) one_ne_zero, conjCircleDiffeomorph_neg_one]

private theorem upperArc_apply (t : unitInterval) :
    upperArc t = AddCircle.homeomorphUnitSphere one_ne_zero ((t / 2 : ℝ) : UnitAddCircle) :=
  rfl

private theorem lowerArc_apply (t : unitInterval) :
    lowerArc t = AddCircle.homeomorphUnitSphere one_ne_zero ((-(t / 2) : ℝ) : UnitAddCircle) :=
  rfl

/-- The lower semicircle is the image of the upper one under conjugation. -/
private theorem lowerArc_apply_eq_iterate (t : unitInterval) :
    lowerArc t = (⇑conjCircleDiffeomorph)^[1] (upperArc t) := by
  rw [Function.iterate_one, upperArc_apply, lowerArc_apply,
    conjCircleDiffeomorph_homeomorphUnitSphere, AddCircle.coe_neg]

/-- The loop along the lower semicircle from `1` to `-1` and back along the upper one winds once
clockwise around the circle, so it is `t ↦ e^{-2πit}`. -/
private theorem lowerArc_trans_upperArc_symm_apply (t : unitInterval) :
    lowerArc.trans upperArc.symm t = (AddCircle.zsmulLoop 1 0 (-1)).map
      (AddCircle.homeomorphUnitSphere one_ne_zero :
        C(UnitAddCircle, sphere (0 : ℂ) 1)).continuous t := by
  rw [Path.map_coe, Function.comp_apply, AddCircle.zsmulLoop_zero_apply_eq_coe, Path.trans_apply,
    ContinuousMap.coe_ofClass]
  split_ifs
  · rw [lowerArc_apply]
    congr 2
    push_cast
    ring
  · rw [Path.symm_apply, Function.comp_apply, upperArc_apply, unitInterval.coe_symm_eq,
      show ((1 - (2 * (t : ℝ) - 1)) / 2 : ℝ) = 1 + ((-1 : ℤ) * 1 * t : ℝ) by push_cast; ring,
      AddCircle.coe_add, AddCircle.coe_period, zero_add]

/-- The clockwise loop `lowerArc.trans upperArc.symm` generates `H₁(S¹; ℤ) ≅ ℤ`: it is the image of
the reversed circuit of `ℝ/ℤ` under the homeomorphism `AddCircle.homeomorphUnitSphere`, and every
surjective additive map `H₁(ℝ/ℤ; ℤ) → ℤ` sends the circuit to a unit. -/
private theorem isUnit_circleHomologyOneLinearEquiv_loopClass :
    IsUnit (circleHomologyOneLinearEquiv (H₁AddEquivHomology ℤ _
      (loopClass ℤ (X := TopCat.of (sphere (0 : ℂ) 1)) (lowerArc.trans upperArc.symm)))) := by
  let e : UnitAddCircle ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphUnitSphere one_ne_zero
  rw [loopClass_eq_of_apply_eq _ _ lowerArc_trans_upperArc_symm_apply,
    ← ContinuousMap.singularHomologyMap_loopClass, AddCircle.H₁AddEquivHomology_loopClass_zsmulLoop,
    map_zsmul, map_zsmul, neg_one_zsmul, IsUnit.neg_iff]
  exact AddCircle.isUnit_apply_fundamentalClass 1 (circleHomologyOneLinearEquiv.toLinearMap ∘ₗ
    ContinuousMap.singularHomologyMap ℤ 1 (e : C(UnitAddCircle, sphere (0 : ℂ) 1)))
    (circleHomologyOneLinearEquiv.surjective.comp
      (Function.RightInverse.surjective e.singularHomologyMap_apply_symm_apply))

/-- **The closed orbit through `1`.** Under `H₁(K; ℤ) ≃ ℤ × ℤ/2`, the class of the closed orbit
`[t] ↦ [t, 1]` of period `d`, traversed in the direction of increasing `t`, is `(-d, 0)`: it
lies in the free summand, and its Wang class is `-d` because the Wang class of the circle is minus
the winding number (`TauCeti.MappingTorus.circleWangClass_hom_fundamentalClass`). -/
@[simp]
theorem singularHomologyOneLinearEquiv_closedOrbitHomologyClass_one {d : ℕ}
    (hx : Function.IsPeriodicPt conjCircleDiffeomorph d 1) :
    singularHomologyOneLinearEquiv (closedOrbitHomologyClass hx) = (-(d : ℤ), 0) := by
  have h₁ : Function.IsPeriodicPt conjCircleDiffeomorph 1 1 := conjCircleDiffeomorph_one
  have hper : Function.Periodic (fun t : ℝ ↦ mk t 1) 1 := by simp
  let γ : C(UnitAddCircle, KleinBottle) :=
    ⟨hper.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
      ((continuous_uncurry_mk conjCircleDiffeomorph).comp
        (continuous_id.prodMk (continuous_const (y := (1 : sphere (0 : ℂ) 1)))))⟩
  have hγ (t : ℝ) : γ t = mk t 1 := hper.lift_coe t
  rw [singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv,
    closedOrbitHomologyClass_eq_nsmul hx h₁ (mul_one d), map_nsmul,
    ← singularHomologyMap_fundamentalClass_of_apply_eq_mk γ h₁ hγ,
    chainsHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_one γ hγ,
    MappingTorus.circleWangClass_hom_fundamentalClass]
  simp

/-- **The fibre class separates the two closed orbits.** The closed orbit of period `1` through
`-1` minus the one through `1` goes to `(0, 1)` under `H₁(K; ℤ) ≃ ℤ × ℤ/2`. The difference is the
image under the inclusion of the fibre of a loop running once around the circle
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass`), along the
lower semicircle from `1` to `-1`, the conjugate of the upper one, and back along the upper one. -/
theorem
    singularHomologyOneLinearEquiv_closedOrbitHomologyClass_neg_one_sub_closedOrbitHomologyClass_one
    (hx : Function.IsPeriodicPt conjCircleDiffeomorph 1 (-1))
    (hy : Function.IsPeriodicPt conjCircleDiffeomorph 1 1) :
    singularHomologyOneLinearEquiv (closedOrbitHomologyClass hx - closedOrbitHomologyClass hy) =
      (0, 1) := by
  have hfib : fiberInclusion conjCircleDiffeomorph =
      ⟨mk 0, (SmoothMappingTorus.isClosedEmbedding_mk _ 0).continuous⟩ :=
    ContinuousMap.ext fun _ ↦ fiberInclusion_apply _
  rw [closedOrbitHomologyClass_sub_closedOrbitHomologyClass hx hy upperArc lowerArc
    lowerArc_apply_eq_iterate, hfib,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  refine (singularHomologyOneLinearEquiv_singularHomologyMap_mk_zero _).trans ?_
  -- The loop winds once around the circle, so its class is `±1 ≡ 1 mod 2`.
  rcases Int.isUnit_iff.1 isUnit_circleHomologyOneLinearEquiv_loopClass with h | h <;>
    exact (congrArg (fun n : ℤ ↦ ((0 : ℤ), (n : ZMod 2)))
      ((circleHomologyOneLinearEquiv_apply _).symm.trans h)).trans (by decide)

/-- **The closed orbit through `-1`.** Under `H₁(K; ℤ) ≃ ℤ × ℤ/2`, the class of the closed orbit
`[t] ↦ [t, -1]` of period `d`, traversed in the direction of increasing `t`, is `(-d, d mod 2)`.
It has the same Wang class as the closed orbit through `1`, but differs from it by `d` times the
torsion class of the fibre circle. -/
@[simp]
theorem singularHomologyOneLinearEquiv_closedOrbitHomologyClass_neg_one {d : ℕ}
    (hx : Function.IsPeriodicPt conjCircleDiffeomorph d (-1)) :
    singularHomologyOneLinearEquiv (closedOrbitHomologyClass hx) = (-(d : ℤ), (d : ZMod 2)) := by
  have h₀ : Function.IsPeriodicPt conjCircleDiffeomorph 1 (-1) := conjCircleDiffeomorph_neg_one
  have h₁ : Function.IsPeriodicPt conjCircleDiffeomorph 1 1 := conjCircleDiffeomorph_one
  have h :=
    singularHomologyOneLinearEquiv_closedOrbitHomologyClass_neg_one_sub_closedOrbitHomologyClass_one
      h₀ h₁
  rw [singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv, map_sub,
    ← singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv,
    ← singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv,
    singularHomologyOneLinearEquiv_closedOrbitHomologyClass_one, sub_eq_iff_eq_add] at h
  rw [singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv,
    closedOrbitHomologyClass_eq_nsmul hx h₀ (mul_one d), map_nsmul,
    ← singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv, h]
  simp

/-- **The closed orbits through `1` and `-1` differ by the nonzero torsion class.** Their
difference in `H₁(K; ℤ)` has additive order `2`: the two closed orbits agree modulo torsion, but
they are not homologous. -/
theorem addOrderOf_closedOrbitHomologyClass_neg_one_sub_closedOrbitHomologyClass_one
    (hx : Function.IsPeriodicPt conjCircleDiffeomorph 1 (-1))
    (hy : Function.IsPeriodicPt conjCircleDiffeomorph 1 1) :
    addOrderOf (closedOrbitHomologyClass hx - closedOrbitHomologyClass hy) = 2 := by
  have h :=
    singularHomologyOneLinearEquiv_closedOrbitHomologyClass_neg_one_sub_closedOrbitHomologyClass_one
      hx hy
  rw [singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv] at h
  rw [← AddEquiv.addOrderOf_eq chainsHomologyOneLinearEquiv.toAddEquiv]
  simp [h, Prod.addOrderOf_mk]

/-- The form on the homology of the singular chain complexes of
`TauCeti.KleinBottle.singularHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_neg_one`. -/
private theorem chainsHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_neg_one
    (γ : C(UnitAddCircle, KleinBottle)) (hγ : ∀ t : ℝ, γ t = mk t (-1))
    (c : ((singularChains ℤ).obj (TopCat.of UnitAddCircle)).homology 1) :
    chainsHomologyOneLinearEquiv (ContinuousMap.singularHomologyMap ℤ 1 γ c) =
      ((MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ)).hom c,
        ((MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ)).hom c : ZMod 2)) := by
  have h₀ : Function.IsPeriodicPt conjCircleDiffeomorph 1 (-1) := conjCircleDiffeomorph_neg_one
  -- Both sides are `ℤ`-linear in `c`, a multiple of the circuit class.
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, c = n • AddCircle.fundamentalClass 1 :=
    ⟨_, AddCircle.eq_firstHomologyAddEquiv_zsmul_fundamentalClass 1 c⟩
  rw [map_zsmul, map_zsmul, singularHomologyMap_fundamentalClass_of_apply_eq_mk γ h₀ hγ,
    ← singularHomologyOneLinearEquiv_eq_chainsHomologyOneLinearEquiv,
    singularHomologyOneLinearEquiv_closedOrbitHomologyClass_neg_one,
    MappingTorus.circleWangClass_hom_apply, map_zsmul,
    AddCircle.firstHomologyAddEquiv_fundamentalClass]
  simp [ZMod.neg_eq_self_mod_two]

/-- **The closed orbit through `-1` in `H₁`.** Under `H₁(K; ℤ) ≃ ℤ × ℤ/2`, the image of
`c ∈ H₁(ℝ/ℤ; ℤ)` under a loop `γ : ℝ/ℤ → K` of the form `t ↦ [t, -1]` is
`(circleWangClass c, circleWangClass c mod 2)`, where `-1` is a fixed point of conjugation. Compare
`TauCeti.KleinBottle.singularHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_one` for the
closed orbit through `1`, whose classes have torsion coordinate `0`. -/
theorem singularHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_neg_one
    (γ : C(UnitAddCircle, KleinBottle)) (hγ : ∀ t : ℝ, γ t = mk t (-1)) (c) :
    singularHomologyOneLinearEquiv ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom γ)).hom c) =
      ((MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ)).hom c,
        ((MappingTorus.circleWangClass (ModuleCat.of ℤ ℤ)).hom c : ZMod 2)) := by
  rw [← ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact chainsHomologyOneLinearEquiv_singularHomologyMap_of_apply_eq_mk_neg_one γ hγ c

end ClosedOrbit

/-- **Higher homology of the Klein bottle.** `Hₖ(K; ℤ) = 0` for `k ≥ 2`. -/
theorem isZero_singularHomology_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of KleinBottle)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine IsZero.of_iso ?_ (((singularHomologyFunctor _ (n + 2)).obj _).mapIso isoMappingTorus)
  have hF : ∀ m, IsZero ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (sphere (0 : ℂ) 1))).homology (m + 2)) := fun m ↦
    (ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne
      (ModuleCat.of ℤ ℤ) Complex.finrank_real_complex (by lia) (by lia)
  -- `𝟙 - φ_*` is multiplication by `2` on `H₁(S¹; ℤ) ≃ ℤ`, and the zero map on `Hₙ₊₂(S¹; ℤ) = 0`.
  have : Mono (homologyMap (MappingTorus.wangEndomorphism
      conjCircleDiffeomorph.toHomeomorph.symm (ModuleCat.of ℤ ℤ)) (n + 1)) := by
    rcases n with _ | n
    · rw [MappingTorus.mono_homologyMap_wangEndomorphism_iff,
        homologyMap_monodromyChainMap_one_eq_neg]
      intro x y hxy
      apply circleHomologyOneLinearEquiv.injective
      have := congrArg circleHomologyOneLinearEquiv hxy
      simp only [ModuleCat.hom_neg, ModuleCat.hom_id, sub_neg_eq_add, LinearMap.add_apply,
        LinearMap.id_apply, map_add] at this
      lia
    · exact ⟨fun _ _ _ ↦ (hF n).eq_of_tgt _ _⟩
  exact MappingTorus.isZero_homology_succ _ _ (n + 1) (hF n)

end KleinBottle

end TauCeti
