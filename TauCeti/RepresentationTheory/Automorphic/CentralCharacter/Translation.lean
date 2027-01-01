/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Algebra.Lie.BaseChange.MaxTrivSubmodule
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.GroupTheory.Index.Sup.Basic
import TauCeti.RepresentationTheory.Automorphic.FiniteDimensional
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteComponents
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Central translates of a function finite under the centre of the enveloping algebra

Let `G` be the archimedean group and `D` the group of finite adelic points. The centre of `G × D`
acts on the smooth functions of finite level on `G × D` by right translation. Let `f` be such a
function that is left invariant under a subgroup `Γ` and finite under the centre `Z(U(𝔤))` of the
enveloping algebra. This file gives a condition under which the translates of `f` by a central
subgroup span a finite-dimensional space.

The space `S = Z(U(𝔤)) f` is finite-dimensional, and the following central elements map `f` into `S`
under translation.

* The elements of the identity component of the centre of `G`. They are exponentials of elements `X`
  of the centre of the Lie algebra, and differentiation along `X` is the action of an element of
  `Z(U(𝔤))`, so it preserves `S`.
* The central elements of `Γ`, which fix every function in `S`, because right translation by a
  central element is left translation.
* The central elements of an open subgroup `J` of `D` under which `f` is invariant.

So it is enough that these elements generate a subgroup of finite index. For the adelic points of
the centre of a reductive group this follows from the finiteness of a class number.

Here `f` need not be finite under a maximal compact subgroup or of moderate growth, and the
finiteness theorem of Harish-Chandra is not used. Compare
`TauCeti.GKModule.CommutingAction.isGFinite_of_isCenterFinite`, which deduces the finiteness of
central translates from the multiplicities of `K`-types.

## Main results

* `TauCeti.adelicSmoothFunctions.rightTranslate_mem_of_centralAction_mem`: a finite-dimensional
  space of functions stable under `Z(U(𝔤))` is stable under the identity component of the centre of
  `G`.
* `TauCeti.adelicSmoothFunctions.isGFinite_rightTranslate_comp_of_isCenterFinite`: finiteness under
  central translations, if the elements above generate a subgroup of finite index.
* `TauCeti.adelicSmoothFunctions.isGFinite_rightTranslate_prodMap_of_isCenterFinite`: the case of a
  product `A × B` mapping to the centres of `G` and `D`, where `A` has finitely many connected
  components and the part of `A × B` over `Γ` has finite index in `B` modulo every open subgroup.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] instLieGroupOne ContMDiffMul.boundarylessManifold

/-- **Translation by the identity component of the centre.** A finite-dimensional space `S` of
functions that is stable under the centre of the enveloping algebra is stable under right
translation by the identity component of the centre of `G`. -/
theorem rightTranslate_mem_of_centralAction_mem {S : Submodule ℂ (adelicSmoothFunctions I G D)}
    [FiniteDimensional ℂ S]
    (hS : ∀ z, ∀ f ∈ S,
      centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) z f ∈ S)
    {c : G} (hc : c ∈ (Subgroup.center G).ambientConnectedComponentOfOne)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ S) : rightTranslate I G D (c, 1) f ∈ S := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : T2Space G := I.t2Space_of_lieGroup ∞
  let C := (Subgroup.center G).ambientConnectedComponentOfOne
  have hC : C ≤ Subgroup.center G := Subgroup.ambientConnectedComponentOfOne_le _
  have : IsMulCommutative C := isMulCommutative_anti hC
  rw [← SetLike.mem_coe, ← Lie.image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected (I := I)
    (Subgroup.isClosed_ambientConnectedComponentOfOne Subgroup.isClosed_center)
    (Subgroup.isPreconnected_ambientConnectedComponentOfOne _)] at hc
  obtain ⟨X, hX, rfl⟩ := hc
  rw [lieExp_eq_mulInvariantExp]
  -- The derivative `X` lies in the centre of the Lie algebra, so it acts through the centre of the
  -- enveloping algebra.
  refine rightTranslate_mulInvariantExp_mem (fun g hg ↦ ?_) hf
  have hXc := Lie.lieSubalgebraOfSubgroup_center_le (Lie.lieSubalgebraOfSubgroup_mono hC hX)
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hY : e X ∈ LieModule.maxTrivSubmodule ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) :=
    (LieModule.mem_maxTrivSubmodule ℝ _ _ _).2 fun Y ↦ by
      rw [← e.apply_symm_apply Y, ← LieEquiv.map_lie,
        (LieModule.mem_maxTrivSubmodule ℝ _ _ _).1 hXc, map_zero]
  rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  have hc := ι_mem_center_of_mem_center (LieModule.baseChange_maxTrivSubmodule_le ℝ ℂ _ _
    (Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) hY))
  have h := hS ⟨_, hc⟩ g hg
  rwa [centralAction_apply, representation_ι_apply, lie_eq_derivedAction] at h

omit [IsTopologicalGroup G] [TopologicalSpace G] [TopologicalSpace D]
  [ContinuousConstSMul (ConjAct D) D] in
/-- The preimage of any subgroup under a homomorphism with central values is normal. -/
private theorem normal_comap_of_mem_center {P : Type*} [Group P] {ζ : P →* G × D}
    (hζ : ∀ p, ζ p ∈ Subgroup.center (G × D)) (Γ : Subgroup (G × D)) : (Γ.comap ζ).Normal :=
  ⟨fun p hp q ↦ by
    rwa [Subgroup.mem_comap, map_mul, map_mul, Subgroup.mem_center_iff.1 (hζ p), map_inv,
      mul_inv_cancel_right]⟩

/-- **Finiteness under central translations.** Let `f` be left invariant under `Γ`, of level `J` and
finite under the centre of the enveloping algebra, and let `ζ : P → G × D` be a homomorphism with
central values. Suppose that the elements of `P` with image in `Γ`, and those with image in the
product of the identity component of the centre of `G` with `J`, generate a subgroup of finite
index. Then the right translates of `f` by `P` span a finite-dimensional space. -/
theorem isGFinite_rightTranslate_comp_of_isCenterFinite {P : Type*} [Group P] {ζ : P →* G × D}
    (hζ : ∀ p, ζ p ∈ Subgroup.center (G × D)) {Γ : Subgroup (G × D)} {J : Subgroup D}
    {f : adelicSmoothFunctions I G D}
    (hf : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) (hfΓ : f ∈ leftInvariant I Γ)
    (hfJ : f.val ∈ level I G J)
    [(Γ.comap ζ ⊔
      ((Subgroup.center G).ambientConnectedComponentOfOne.prod J).comap ζ).FiniteIndex] :
    Representation.IsGFinite ((rightTranslate I G D).comp ζ) f := by
  let S := LinearMap.range
    ((centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
      (adelicSmoothFunctions I G D)).toLinearMap.flip f)
  have : FiniteDimensional ℂ S := Module.Finite.iff_fg.2 (isCenterFinite_iff_fg_range.1 hf)
  have hfS : f ∈ S := ⟨1, by simp⟩
  have hS (z) : ∀ g ∈ S,
      centralAction ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) z g ∈ S := by
    rintro _ ⟨w, rfl⟩
    exact ⟨z * w, by simp⟩
  have hSΓ : ∀ g ∈ S, g ∈ leftInvariant I Γ := by
    rintro _ ⟨w, rfl⟩
    simpa using representation_mem_leftInvariant hfΓ w.val
  have := normal_comap_of_mem_center hζ Γ
  have hmem {p : P} (hp : p ∈ Γ.comap ζ ⊔
      ((Subgroup.center G).ambientConnectedComponentOfOne.prod J).comap ζ) :
      rightTranslate I G D (ζ p) f ∈ S := by
    obtain ⟨γ, hγ, u, ⟨hu₁, hu₂⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hp
    have hu : rightTranslate I G D (ζ u) f ∈ S := by
      have h : ζ u = ((ζ u).1, 1) * (1, (ζ u).2) := by simp
      rw [h, map_mul, mul_apply_eq_comp]
      refine rightTranslate_mem_of_centralAction_mem hS hu₁ ?_
      rwa [rightTranslate_one_mk, finiteRightTranslate_eq_self_of_mem_level hfJ hu₂]
    rw [map_mul, map_mul, mul_apply_eq_comp]
    convert hu using 1
    refine Subtype.ext (funext fun x ↦ ?_)
    rw [rightTranslate_apply, ← Prod.mul_def, Subgroup.mem_center_iff.1 (hζ γ)]
    exact mem_leftInvariant_iff.1 (hSΓ _ hu) _ hγ x
  exact (Representation.isGFinite_comp_subtype_iff (ρ := (rightTranslate I G D).comp ζ)).1
    (.of_forall_apply_mem (W := S) fun p ↦ hmem p.property)

omit [IsTopologicalGroup G] in
/-- **Finiteness under central translations**, for a product. Let `z₁ : A → G` and `z₂ : B → D` be
continuous homomorphisms with central values, where `A` has finitely many connected components, and
let `Λ` be the preimage of `Γ` in `A × B`. Suppose that the projection of `Λ` to `B` has finite
index modulo every open subgroup of `B`. If `f` is left invariant under `Γ` and finite under the
centre of the enveloping algebra, then its right translates by `A × B` span a finite-dimensional
space. -/
theorem isGFinite_rightTranslate_prodMap_of_isCenterFinite {A B : Type*} [Group A]
    [TopologicalSpace A] [Finite (ConnectedComponents A)] [Group B] [TopologicalSpace B]
    {z₁ : A →* G} {z₂ : B →* D} (h₁ : Continuous z₁) (h₂ : Continuous z₂)
    (hz₁ : ∀ a, z₁ a ∈ Subgroup.center G) (hz₂ : ∀ b, z₂ b ∈ Subgroup.center D)
    {Γ : Subgroup (G × D)}
    (hΓ : ∀ U : Subgroup B, IsOpen (U : Set B) →
      ((Γ.comap (z₁.prodMap z₂)).map (MonoidHom.snd A B) ⊔ U).FiniteIndex)
    {f : adelicSmoothFunctions I G D}
    (hf : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) (hfΓ : f ∈ leftInvariant I Γ) :
    Representation.IsGFinite ((rightTranslate I G D).comp (z₁.prodMap z₂)) f := by
  have := topologicalGroup_of_lieGroup I (n := ∞) (G := G)
  have hz (p) : z₁.prodMap z₂ p ∈ Subgroup.center (G × D) :=
    Subgroup.center_prod.ge ⟨hz₁ p.1, hz₂ p.2⟩
  obtain ⟨J, hJ⟩ := mem_iff.1 f.property
  have := hΓ (J.toSubgroup.comap z₂) (J.isOpen.preimage h₂)
  have := Subgroup.finiteIndex_comap_ambientConnectedComponentOfOne h₁ hz₁
  -- The preimage of a product under `z₁ × z₂` is the product of the preimages, by definition.
  have : (Γ.comap (z₁.prodMap z₂) ⊔ ((Subgroup.center G).ambientConnectedComponentOfOne.prod
      J.toSubgroup).comap (z₁.prodMap z₂)).FiniteIndex :=
    Subgroup.finiteIndex_sup_prod (Γ.comap (z₁.prodMap z₂))
      ((Subgroup.center G).ambientConnectedComponentOfOne.comap z₁) (J.toSubgroup.comap z₂)
  exact isGFinite_rightTranslate_comp_of_isCenterFinite hz hf hfΓ hJ

end TauCeti.adelicSmoothFunctions
