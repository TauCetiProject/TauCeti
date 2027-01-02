/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantInner
public import TauCeti.RepresentationTheory.Automorphic.CompactQuotient
public import TauCeti.RepresentationTheory.Isotypic
import TauCeti.Geometry.Lie.TestFunction.Casimir
import TauCeti.Geometry.Manifold.Topology
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.RingTheory.Finiteness.Cofinite
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteComponents
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Functions killed by a cofinite central ideal on a group compact modulo its centre

Let `G` be a real Lie group, `D` a topological group and `𝔞` an ideal of finite codimension in the
centre `Z` of the enveloping algebra of the complexified Lie algebra of `G`. Suppose that the Lie
algebra of `G` has an inner product `B` invariant under `Ad`. Then the smooth functions on `G × D`
killed by `𝔞` are all reproduced by one test function on `G`
(`TauCeti.AdInvariantInner.exists_lieTestFunction_forall_integral_mul_eq`). For a general reductive
group this needs finiteness under a maximal compact subgroup in addition.

If `G` is compact modulo a connected central subgroup `A`, for instance if `G` is compact and
`A = 1`, such an inner product exists
(`TauCeti.nonempty_adInvariantInner_of_compactSpace_quotient`), and there are strong consequences:

* the smooth functions on `G` killed by `𝔞` form a finite-dimensional space;
* the functions on `G × D` killed by `𝔞` are finite under right translation by `G`, uniformly for
  given `𝔞`, so every function finite under `Z` is finite under `G`;
* only finitely many irreducible representations of `G` occur in the functions on `G × D` killed by
  `𝔞`.

The subgroup `A` acts on the functions killed by `𝔞` through finitely many of its translates, by
`TauCeti.adelicSmoothFunctions.isUniformlyGFiniteOn_of_le_center_of_isPreconnected`. The group `G`
need not be connected, and then `G` may act nontrivially on `Z`. One therefore first replaces `𝔞`
by a smaller ideal that is stable under `G`.

## Main results

* `TauCeti.adelicSmoothFunctions.exists_lieTestFunction_forall_centralAction_integral_mul_eq`: the
  reproducing test function.
* `TauCeti.adelicSmoothFunctions.finiteDimensional_of_forall_centralAction_eq_zero`: functions of
  one open level, left invariant under `Γ` and killed by `𝔞` form a finite-dimensional space if the
  quotient of `G × D` by `Γ` and `A` is compact.
* `TauCeti.Lie.finiteDimensional_of_forall_centralAction_eq_zero`: finiteness on `G` itself.
* `TauCeti.adelicSmoothFunctions.isUniformlyGFiniteOn_of_forall_centralAction_eq_zero`,
  `TauCeti.adelicSmoothFunctions.isGFinite_of_isCenterFinite`: finiteness under `G`.
* `TauCeti.adelicSmoothFunctions.finite_setOf_exists_mem_isotypicComponent`: finitely many types.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§1.6, 1.8 and 4.3.
* Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §8.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter III.
-/

public section

open MeasureTheory Module Set

open scoped ContDiff Manifold TensorProduct Pointwise

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ L)

/-- **Functions killed by a cofinite ideal of the centre are reproduced by a test function**, if the
Lie algebra of `G` has an `Ad`-invariant inner product. -/
theorem exists_lieTestFunction_forall_centralAction_integral_mul_eq (B : AdInvariantInner I G)
    [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞)) :
    ∃ α : LieTestFunction I G, ∀ f : adelicSmoothFunctions I G D,
      (∀ z ∈ 𝔞, centralAction ℂ L _ z f = 0) →
        ∀ x t, ∫ y, α y * f.val (x * y, t) ∂μ = f.val (x, t) := by
  obtain ⟨α, hα⟩ := B.exists_lieTestFunction_forall_integral_mul_eq μ h𝔞
  refine ⟨α, fun f hf x t ↦ ?_⟩
  simpa using hα (slice I G t f) (fun z hz ↦ by
    rw [centralAction_apply, ← slice_representation, ← centralAction_apply, hf z hz, map_zero]) x

/-- **Finiteness for a compact quotient, without a type.** Suppose that the Lie algebra of the
σ-compact group `G` has an `Ad`-invariant inner product. Let `A` be a connected central subgroup of
`G` such that the quotient of `G × D` by `Γ` and `A` is compact. Then the smooth functions on
`G × D` that are left invariant under `Γ`, right invariant under the open subgroup `J` of `D` and
killed by an ideal of finite codimension in the centre of the enveloping algebra form a
finite-dimensional space. -/
theorem finiteDimensional_of_forall_centralAction_eq_zero [IsTopologicalGroup D]
    (B : AdInvariantInner I G) [SigmaCompactSpace G]
    {Γ : Subgroup (G × D)} {J : OpenSubgroup D} {A : Subgroup G} (hA : A ≤ Subgroup.center G)
    (hAc : IsPreconnected (A : Set G))
    [CompactSpace (MulAction.orbitRel.Quotient ↥(Γ ⊔ A.prod ⊥) (G × D))]
    {P : Submodule ℂ (adelicSmoothFunctions I G D)} (hP : P ≤ leftInvariantLevel I Γ J.toSubgroup)
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞))
    (hP𝔞 : ∀ f ∈ P, ∀ z ∈ 𝔞, centralAction ℂ L _ z f = 0) : FiniteDimensional ℂ P := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  borelize G
  obtain ⟨α, hα⟩ :=
    exists_lieTestFunction_forall_centralAction_integral_mul_eq (D := D) B Measure.haar h𝔞
  exact finiteDimensional_of_integral_mul_eq_of_compactSpace hA hP
    (fun f hf ↦ hα f (hP𝔞 f hf)) (isUniformlyGFiniteOn_of_le_center_of_isPreconnected h𝔞 hA hAc hP𝔞)

/-! ### Groups compact modulo a connected central subgroup -/

section CompactModCenter

variable {A : Subgroup G} (hA : A ≤ Subgroup.center G)
  (hAc : IsPreconnected (A : Set G)) [CompactSpace (G ⧸ A)]

include hA hAc

/-- **Finiteness on a group compact modulo its centre.** Let `G` be compact modulo a connected
central subgroup `A`; for compact `G` one can take `A = 1`. Then the smooth functions on `G` killed
by an ideal of finite codimension in the centre of the enveloping algebra form a finite-dimensional
space. -/
theorem _root_.TauCeti.Lie.finiteDimensional_of_forall_centralAction_eq_zero
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞)) {P : Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : ∀ u ∈ P, ∀ z ∈ 𝔞, centralAction ℂ L _ z u = 0) : FiniteDimensional ℂ P := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have := I.locallyPathConnectedSpace_of_chartedSpace G
  have := Subgroup.finite_quotient_connectedComponentOfOne_of_isPreconnected hAc
  have : SigmaCompactSpace G :=
    IsTopologicalGroup.sigmaCompactSpace_of_countable_quotient_connectedComponentOfOne
  obtain ⟨B⟩ := nonempty_adInvariantInner_of_compactSpace_quotient (I := I) hA
  -- Regard the functions as functions on `G × 1`.
  let s := (slice I G (1 : Unit)).toLinearMap
  have hs : Function.Surjective s := fun u ↦ ⟨ofSlices fun _ ↦ u, slice_ofSlices _ _⟩
  have : CompactSpace (MulAction.orbitRel.Quotient
      ↥((⊥ : Subgroup (G × Unit)) ⊔ A.prod (⊥ : Subgroup Unit)) (G × Unit)) := by
    obtain ⟨K, hK, hKA⟩ :=
      QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ.1 ‹CompactSpace (G ⧸ A)›
    refine MulAction.compactSpace_orbitRelQuotient_of_isCompact (hK.prod isCompact_univ) ?_
    rintro ⟨x, t⟩
    obtain ⟨a, ha, k, hk, rfl⟩ := hKA.ge (mem_univ x)
    exact ⟨⟨(a⁻¹, 1), Subgroup.mem_sup_right ⟨A.inv_mem ha, rfl⟩⟩, by simpa [Subgroup.smul_def]⟩
  have hlevel : P.comap s ≤ leftInvariantLevel I ⊥ (⊤ : OpenSubgroup Unit).toSubgroup := fun f _ ↦
    mem_leftInvariantLevel_iff.2 ⟨by simp [mem_leftInvariant_iff], mem_level_iff.2
      ⟨contMDiff_slice f, fun _ _ _ ↦ mem_rightTranslationStabilizer.2 fun _ ↦ rfl⟩⟩
  have hfin : FiniteDimensional ℂ (P.comap s) :=
    adelicSmoothFunctions.finiteDimensional_of_forall_centralAction_eq_zero B hA hAc hlevel h𝔞
      fun f hf z hz ↦ adelicSmoothFunctions.ext fun t ↦ by
        rw [centralAction_apply, slice_representation, ← centralAction_apply, map_zero]
        exact hP _ hf z hz
  rw [← Submodule.map_comap_eq_of_surjective hs P]
  infer_instance

/-- The smooth functions on `G` killed by a cofinite ideal form a finite-dimensional space. -/
private theorem exists_finiteDimensional_forall_mem_iff {𝔞 : Ideal Z}
    (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞)) : ∃ W : Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
      FiniteDimensional ℂ W ∧ ∀ u, u ∈ W ↔ ∀ z ∈ 𝔞, centralAction ℂ L _ z u = 0 := by
  let W : Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := ⨅ z ∈ 𝔞, LinearMap.ker (centralAction ℂ L _ z)
  have hW u : u ∈ W ↔ ∀ z ∈ 𝔞, centralAction ℂ L _ z u = 0 := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨W, Lie.finiteDimensional_of_forall_centralAction_eq_zero hA hAc h𝔞 fun u ↦ (hW u).1, hW⟩

/-- On a group compact modulo a connected central subgroup, the smooth functions killed by an ideal
of finite codimension in the centre of the enveloping algebra are uniformly finite under right
translation. The ideal need not be stable under the adjoint action. -/
theorem _root_.TauCeti.Lie.isUniformlyGFiniteOn_of_forall_centralAction_eq_zero
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞)) {P : Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : ∀ u ∈ P, ∀ z ∈ 𝔞, centralAction ℂ L _ z u = 0) :
    (smoothRightTranslate I G).IsUniformlyGFiniteOn P := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := I.locallyPathConnectedSpace_of_chartedSpace G
  have := Subgroup.finite_quotient_connectedComponentOfOne_of_isPreconnected hAc
  have := Lie.finiteIndex_ker_centerAd I G
  obtain ⟨𝔟, h𝔟𝔞, h𝔟, hstab⟩ :=
    Ideal.exists_le_finite_quotient_forall_map_eq (Lie.centerAd I G) 𝔞
  -- The functions killed by the stable ideal `𝔟` are a finite-dimensional representation.
  obtain ⟨W, hWfin, hW⟩ := exists_finiteDimensional_forall_mem_iff hA hAc h𝔟
  refine Representation.IsUniformlyGFiniteOn.mono (Q := P) (P := W) ?_
    fun u hu ↦ (hW u).2 fun z hz ↦ hP u hu z (h𝔟𝔞 hz)
  refine .of_forall_apply_mem fun g u hu ↦ (hW _).2 fun z hz ↦ ?_
  have hw : Lie.centerAd I G g⁻¹ z ∈ 𝔟 := (hstab g⁻¹).le (Ideal.mem_map_of_mem _ hz)
  have h := Lie.smoothRightTranslate_centralAction g (Lie.centerAd I G g⁻¹ z) u
  rw [(hW u).1 hu _ hw, map_zero, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    AlgEquiv.one_apply] at h
  exact h.symm

/-- **Functions killed by a cofinite central ideal are uniformly finite under `G`**, if `G` is
compact modulo a connected central subgroup: the right translations by `G` span a finite-dimensional
space of operators on them. -/
theorem isUniformlyGFiniteOn_of_forall_centralAction_eq_zero [ContinuousConstSMul (ConjAct D) D]
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞)) {P : Submodule ℂ (adelicSmoothFunctions I G D)}
    (hP : ∀ f ∈ P, ∀ z ∈ 𝔞, centralAction ℂ L _ z f = 0) :
    Representation.IsUniformlyGFiniteOn ((rightTranslate I G D).comp (MonoidHom.inl G D)) P := by
  obtain ⟨W, -, hW⟩ := exists_finiteDimensional_forall_mem_iff hA hAc h𝔞
  obtain ⟨n, s, hs⟩ := Representation.isUniformlyGFiniteOn_iff_exists_fin.1
    (Lie.isUniformlyGFiniteOn_of_forall_centralAction_eq_zero hA hAc h𝔞 fun u ↦ (hW u).1)
  refine Representation.isUniformlyGFiniteOn_iff_exists_fin.2 ⟨n, s, fun g ↦
    (hs g).imp fun c hc f hf ↦ adelicSmoothFunctions.ext fun t ↦ ?_⟩
  have hfW : slice I G t f ∈ W := (hW _).2 fun z hz ↦ by
    rw [centralAction_apply, ← slice_representation, ← centralAction_apply, hP f hf z hz, map_zero]
  ext x
  simpa using congr($(hc _ hfW) x)

/-- **Finiteness under the centre of the enveloping algebra implies finiteness under `G`**, if
`G` is compact modulo a connected central subgroup. -/
theorem isGFinite_of_isCenterFinite [ContinuousConstSMul (ConjAct D) D]
    {f : adelicSmoothFunctions I G D} (hf : IsCenterFinite ℂ L f) :
    Representation.IsGFinite ((rightTranslate I G D).comp (MonoidHom.inl G D)) f := by
  obtain ⟨𝔞, h𝔞, hf𝔞⟩ := isCenterFinite_iff.1 hf
  refine Representation.isUniformlyGFiniteOn_span_singleton_iff.1 <|
    isUniformlyGFiniteOn_of_forall_centralAction_eq_zero hA hAc h𝔞 fun g hg z hz ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
  rw [map_smul, hf𝔞 z hz, smul_zero]

/-- **A cofinite central ideal cuts out finitely many types.** Let `G` be compact modulo a connected
central subgroup `A`; for compact `G` one can take `A = 1`. Let `σ i` be pairwise inequivalent
irreducible representations of `G`, and let `𝔞` be an ideal of finite codimension in the centre of
the enveloping algebra. Then for only finitely many `i` there is a nonzero smooth function on
`G × D` of type `σ i` under right translation by `G` that is killed by `𝔞`. -/
theorem finite_setOf_exists_mem_isotypicComponent [ContinuousConstSMul (ConjAct D) D]
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞)) {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (σ : ∀ i, Representation ℂ G (W i))
    [∀ i, (σ i).IsIrreducible] (hσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) :
    {i | ∃ f ∈ Representation.isotypicComponent
      ((rightTranslate I G D).comp (MonoidHom.inl G D)) (σ i), f ≠ 0 ∧
        ∀ z ∈ 𝔞, centralAction ℂ L _ z f = 0}.Finite := by
  obtain ⟨V, _, hV⟩ := exists_finiteDimensional_forall_mem_iff hA hAc h𝔞
  have hind := Representation.iSupIndep_isotypicComponent (ρ := smoothRightTranslate I G) hσ
  refine (Submodule.finite_ne_bot_of_iSupIndep (hind.comap_subtype (S := V))).subset
    fun i ⟨f, hf, hf0, hf𝔞⟩ hbot ↦ ?_
  -- Every slice of `f` lies in `V` and in the isotypic component, so it is zero.
  refine hf0 (adelicSmoothFunctions.ext fun t ↦ ?_)
  rw [map_zero]
  have hfV : slice I G t f ∈ V := (hV _).2 fun z hz ↦ by
    rw [centralAction_apply, ← slice_representation, ← centralAction_apply, hf𝔞 z hz, map_zero]
  exact congrArg Subtype.val <| (Submodule.eq_bot_iff _).1 hbot ⟨_, hfV⟩ <|
    ((slice I G t).toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
      fun g f ↦ by ext x; simp).map_mem_isotypicComponent _ hf

end CompactModCenter

end TauCeti.adelicSmoothFunctions
