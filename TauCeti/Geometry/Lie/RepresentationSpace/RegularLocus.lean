/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.CenterProjection
public import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.RepresentationTheory.Invariants

/-!
# The regular locus of a space of representations in a Lie group

Let `G` be a finite-dimensional real Lie group with Lie algebra `𝔤`, whose centre is `𝔷`, and let
`Γ` be a group. A homomorphism `ρ : Γ →* G` makes `𝔤` a representation `Ad ∘ ρ` of `Γ`. Its fixed
vectors `𝔤^ρ` form the Lie algebra of the centralizer of `ρ(Γ)` in `G`. The **regular locus**
(`TauCeti.Lie.homRegularLocus`) is the set of the `ρ` for which every vector fixed by `Ad ∘ ρ` is
central, that is, `𝔤^ρ ≤ 𝔷`.

If `G` is connected then `𝔷 ≤ 𝔤^ρ` for every `ρ`, so the locus is given by the equation `𝔤^ρ = 𝔷`
(`TauCeti.Lie.mem_homRegularLocus_iff_invariants_eq`), or `dim 𝔤^ρ ≤ dim 𝔷`
(`TauCeti.Lie.mem_homRegularLocus_iff_finrank_le`). If `G` is compact, possibly disconnected, then
`𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`, and the locus is given by `𝔤^ρ ∩ [𝔤, 𝔤] = 0`
(`TauCeti.Lie.mem_homRegularLocus_iff_inf_derivedSeries_eq_bot`). For the holonomy representation of
a flat connection `A` this is the condition `H⁰_A([𝔤, 𝔤]) = 0`. If `𝔤` is abelian every
homomorphism is in the locus (`TauCeti.Lie.homRegularLocus_eq_univ`).

The locus is invariant under conjugation by `G`
(`TauCeti.Lie.conjAct_smul_mem_homRegularLocus_iff`), so `G` acts on it
(`TauCeti.Lie.instMulActionConjActHomRegularLocus`). It depends only on the image of `ρ`
(`TauCeti.Lie.comp_mem_homRegularLocus_iff`).

## Main definitions

* `TauCeti.Lie.homRegularLocus`: the homomorphisms `ρ : Γ →* G` such that every vector fixed by
  `Ad ∘ ρ` is central.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.3 (the representations with centralizer of minimal dimension).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open LieAlgebra Module
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Γ Γ' : Type*} [Group Γ] [Group Γ'] {ρ : Γ →* G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (I G Γ) in
/-- The **regular locus** of the representations of `Γ` in a Lie group `G`: the homomorphisms
`ρ : Γ →* G` such that every vector of the Lie algebra fixed by `Ad ∘ ρ` is central. -/
def homRegularLocus : Set (Γ →* G) :=
  {ρ | Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ≤
    (center ℝ (GroupLieAlgebra I G)).toSubmodule}

theorem mem_homRegularLocus_iff :
    ρ ∈ homRegularLocus I G Γ ↔
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ≤
        (center ℝ (GroupLieAlgebra I G)).toSubmodule :=
  Iff.rfl

/-- **The regular locus depends only on the image**: precomposition with a surjective homomorphism
preserves and reflects membership. -/
@[simp]
theorem comp_mem_homRegularLocus_iff {α : Γ' →* Γ} (hα : Function.Surjective α) :
    ρ.comp α ∈ homRegularLocus I G Γ' ↔ ρ ∈ homRegularLocus I G Γ := by
  rw [mem_homRegularLocus_iff, mem_homRegularLocus_iff, ← MonoidHom.comp_assoc,
    Representation.invariants_comp_of_surjective _ _ hα]

/-- **The regular locus is invariant under conjugation.** -/
@[simp]
theorem conjAct_smul_mem_homRegularLocus_iff (k : ConjAct G) :
    k • ρ ∈ homRegularLocus I G Γ ↔ ρ ∈ homRegularLocus I G Γ := by
  suffices h : ∀ (k : ConjAct G) (ρ : Γ →* G),
      ρ ∈ homRegularLocus I G Γ → k • ρ ∈ homRegularLocus I G Γ from
    ⟨fun hρ ↦ by simpa using h k⁻¹ _ hρ, h k ρ⟩
  intro k ρ hρ X hX
  -- With `c` the element of `G` given by `k`, `Ad(c⁻¹) X` is fixed by `Ad ∘ ρ`, so it is central,
  -- and so is `X`.
  have hY : adjointContinuousLinearMap (I := I) (ConjAct.ofConjAct k)⁻¹ X ∈
      center ℝ (GroupLieAlgebra I G) := by
    refine hρ fun γ ↦ ?_
    have h := hX γ
    rw [MonoidHom.comp_apply, adjointRepresentation_apply, MonoidHom.conjAct_smul_def,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      adjointContinuousLinearMap_mul, adjointContinuousLinearMap_mul] at h
    rw [MonoidHom.comp_apply, adjointRepresentation_apply]
    simpa only [ContinuousLinearMap.comp_apply,
      adjointContinuousLinearMap_inv_adjointContinuousLinearMap] using
      congrArg (adjointContinuousLinearMap (I := I) (ConjAct.ofConjAct k)⁻¹) h
  rw [← tangentAd_apply] at hY
  exact (LieEquiv.apply_mem_center_iff _).1 hY

/-- `G` acts on the regular locus by conjugation. -/
instance instMulActionConjActHomRegularLocus :
    MulAction (ConjAct G) (homRegularLocus I G Γ) where
  smul k ρ := ⟨k • ρ.val, (conjAct_smul_mem_homRegularLocus_iff k).2 ρ.property⟩
  one_smul ρ := Subtype.ext (one_smul _ ρ.val)
  mul_smul k l ρ := Subtype.ext (mul_smul k l ρ.val)

@[simp]
theorem coe_conjAct_smul_homRegularLocus (k : ConjAct G) (ρ : homRegularLocus I G Γ) :
    ((k • ρ : homRegularLocus I G Γ) : Γ →* G) = k • (ρ : Γ →* G) :=
  (rfl)

/-- The stabilizer of a point of the regular locus is its stabilizer in `Hom(Γ, G)`. -/
@[simp]
theorem stabilizer_conjAct_homRegularLocus (ρ : homRegularLocus I G Γ) :
    MulAction.stabilizer (ConjAct G) ρ = MulAction.stabilizer (ConjAct G) (ρ : Γ →* G) := by
  ext k
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff,
    coe_conjAct_smul_homRegularLocus]

/-- **If the Lie algebra is abelian, every homomorphism is in the regular locus.** -/
theorem homRegularLocus_eq_univ [IsLieAbelian (GroupLieAlgebra I G)] :
    homRegularLocus I G Γ = Set.univ :=
  Set.eq_univ_of_forall fun _ X _ ↦
    (LieModule.mem_maxTrivSubmodule _ _ _ X).2 fun Y ↦ trivial_lie_zero _ _ Y X

section Connected

variable [PreconnectedSpace G]

/-- **For a connected group the regular locus is given by `𝔤^ρ = 𝔷`**, since `𝔷 ≤ 𝔤^ρ` always. -/
theorem mem_homRegularLocus_iff_invariants_eq :
    ρ ∈ homRegularLocus I G Γ ↔
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) =
        (center ℝ (GroupLieAlgebra I G)).toSubmodule := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  exact ⟨fun h ↦ h.antisymm (center_le_invariants_adjointRepresentation_comp ρ), fun h ↦ h.le⟩

/-- **For a connected group the regular locus is given by `dim 𝔤^ρ ≤ dim 𝔷`.** -/
theorem mem_homRegularLocus_iff_finrank_le :
    ρ ∈ homRegularLocus I G Γ ↔
      finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ)) ≤
        finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [mem_homRegularLocus_iff_invariants_eq]
  exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ (Submodule.eq_of_le_of_finrank_le
    (center_le_invariants_adjointRepresentation_comp ρ) h).symm⟩

end Connected

/-- **For a compact group the regular locus is given by `𝔤^ρ ∩ [𝔤, 𝔤] = 0`**: the projection of a
fixed vector onto the centre along the derived algebra is fixed. The group may be disconnected. -/
theorem mem_homRegularLocus_iff_inf_derivedSeries_eq_bot [CompactSpace G] :
    ρ ∈ homRegularLocus I G Γ ↔
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
        (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥ := by
  have hdisj := (isCompl_center_derivedSeries_one_groupLieAlgebra I G).disjoint
  rw [← LieSubmodule.disjoint_toSubmodule] at hdisj
  refine ⟨fun h ↦ (hdisj.mono_left h).eq_bot, fun h ↦ ?_⟩
  rw [mem_homRegularLocus_iff, invariants_adjointRepresentation_comp_eq_sup, h, sup_bot_eq]
  exact inf_le_right

end TauCeti.Lie
