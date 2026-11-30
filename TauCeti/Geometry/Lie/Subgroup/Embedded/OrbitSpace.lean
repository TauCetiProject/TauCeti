/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
import TauCeti.Data.Setoid.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Orbit spaces of a Lie subgroup over the orbit space of the group

Let a finite-dimensional real Lie group `G` act smoothly on a boundaryless manifold `M`, and let `K`
be a subgroup of `G` with an embedded Lie subgroup structure `d`
(`TauCeti.Lie.EmbeddedLieSubgroupData`), for instance that of the closed-subgroup theorem. When `G`
and `K` act freely and properly, both orbit spaces are manifolds by the quotient manifold theorem
(`ProperSMul.orbitRelQuotientChartedSpace`). Every `K`-orbit lies in a `G`-orbit, so there is a
projection

`σ : M ⧸ K → M ⧸ G`, `[x]_K ↦ [x]_G`,

the map `Setoid.map_of_le` of the inequality of orbit relations `MulAction.orbitRel_subgroup_le`,
with `σ ∘ ρ_K = ρ_G` for the two orbit projections. It is a smooth surjective submersion
(`TauCeti.Lie.EmbeddedLieSubgroupData.contMDiff_orbitRel_map_of_le`,
`TauCeti.Lie.EmbeddedLieSubgroupData.isSubmersion_orbitRel_map_of_le`), because `ρ_K` is a
surjective submersion and `σ ∘ ρ_K = ρ_G` is a submersion.

The second part of the file descends exterior derivatives along `ρ_K`. Let `α` be a one-form on `M`
which is invariant under `K` and pairs every fundamental vector field of `G` with a constant,
`α(ξ_M) = c(ξ)` for a fixed `c ∈ 𝔤*`; it need not be invariant under `G`. Then `dα` is the pullback
`ρ_K^* β` of a unique two-form `β` on `M ⧸ K`
(`TauCeti.Lie.EmbeddedLieSubgroupData.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`),
which is closed (`ProperSMul.isClosed_of_mpullback_quotientMk_eq_mextDerivₗ`). Indeed the
fundamental vector fields of `K` are those of `G` along the differential of the inclusion
(`MonoidHom.fundamentalVectorField_groupLieAlgebraMap`), so `α` pairs them with constants as well,
and the descent theorem for free proper actions
(`ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`) applies to `K`. If `α'` is a
second such one-form, with the same `c`, then `α' - α` is the pullback of a one-form `γ` on
`M ⧸ K`, and the descended two-forms differ by the exact form `dγ`
(`TauCeti.Lie.EmbeddedLieSubgroupData.exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ`).

The motivating case is cotangent bundle reduction at a value `c` that is not fixed by the coadjoint
action: `K` is the coadjoint stabilizer `G_c`, and `α = ⟨c, A⟩` for a principal connection `A` of
`M → M ⧸ G` with `A(ξ_M) = -ξ`, which pairs `ξ_M` with `-c(ξ)` and is invariant only under `G_c`.
The reduced space is then the fibre product of `T*(M ⧸ G)` with `M ⧸ G_c` over `M ⧸ G`, through the
cotangent projection and `σ`, and the descended two-form `β` on `M ⧸ G_c` is the magnetic term of
its symplectic form; changing the connection changes `β` by an exact form.

## Main results

* `TauCeti.Lie.EmbeddedLieSubgroupData.isSubmersion_orbitRel_map_of_le`: the projection
  `M ⧸ K → M ⧸ G` is a smooth submersion.
* `TauCeti.Lie.EmbeddedLieSubgroupData.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`: the
  exterior derivative of a `K`-invariant one-form pairing the fundamental vector fields of `G` with
  constants descends to a unique two-form on `M ⧸ K`.
* `TauCeti.Lie.EmbeddedLieSubgroupData.exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ`:
  two such one-forms with the same constants give descended two-forms differing by an exact form.

## References

* Juan-Pablo Ortega and Tudor S. Ratiu, *Cotangent bundle reduction*, in *Encyclopedia of
  Mathematical Physics*, Elsevier, 2006 (the fibration version of cotangent bundle reduction).
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  *Hamiltonian Reduction by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, §2.3.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.EmbeddedLieSubgroupData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {K : Subgroup G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul K M]
  (d : EmbeddedLieSubgroupData I K F)

/-! ### Smoothness of the projection -/

section Smooth

variable [LieGroup I ∞ G] [ProperSMul G M] [IsCancelSMul G M]

/-- The projection `M ⧸ K → M ⧸ G` is smooth, for the charts of the quotient manifold theorem on
both orbit spaces, those of `M ⧸ K` built from the embedded Lie subgroup structure `d` of `K`. -/
theorem contMDiff_orbitRel_map_of_le :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    letI := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace F E') 𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (Setoid.map_of_le (MulAction.orbitRel_subgroup_le (α := M) K)) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G I' M
  refine ((ProperSMul.isSubmersion_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I')
    (M := M)).contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 ?_
  rw [Setoid.map_of_le_comp_mk]
  exact ProperSMul.contMDiff_quotientMk

/-- **The projection `M ⧸ K → M ⧸ G` is a submersion.** Its composite with the orbit projection
`M → M ⧸ K` is the orbit projection `M → M ⧸ G`, which is a submersion. -/
theorem isSubmersion_orbitRel_map_of_le :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    letI := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    IsSubmersion 𝓘(ℝ, ProperSMul.QuotientModelSpace F E')
      𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (Setoid.map_of_le (MulAction.orbitRel_subgroup_le (α := M) K)) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G I' M
  refine IsSubmersion.of_comp ?_ ProperSMul.contMDiff_quotientMk Quotient.mk_surjective
    (d.contMDiff_orbitRel_map_of_le) (by simp)
  rw [Setoid.map_of_le_comp_mk]
  exact ProperSMul.isSubmersion_quotientMk

end Smooth

/-! ### Descent of exterior derivatives to `M ⧸ K` -/

section Descent

variable [IsCancelSMul K M] {α α' : SmoothForm I' M ℝ 1} {c : Module.Dual ℝ (GroupLieAlgebra I G)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I'.Boundaryless] [ProperSMul K M]
  [IsCancelSMul K M] in
/-- A one-form pairing every fundamental vector field of `G` with `c` pairs the fundamental vector
field of `ξ ∈ Lie(K)` with `c` of the image of `ξ` in `𝔤`. -/
private theorem apply_fundamentalVectorField_subgroup
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) (x : M) :
    letI := d.chartedSpace
    ∀ ξ : GroupLieAlgebra 𝓘(ℝ, F) K,
      α.val x ![fundamentalVectorField I' ξ x] =
        c.comp (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap ξ := by
  let _ := d.chartedSpace
  intro ξ
  rw [← K.subtype.fundamentalVectorField_groupLieAlgebraMap (I := I)
    (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun k y ↦ Subgroup.smul_def k y) ξ]
  exact hα x _

/-- **Descent of the exterior derivative to the orbit space of a subgroup.** Let `G` act smoothly
on `M`, and let an embedded Lie subgroup `K` act freely and properly. Let `α` be a one-form on `M`,
invariant under every element of `K`, that pairs every fundamental vector field of `G` with a
constant: `α(ξ_M) = c(ξ)` for all `ξ ∈ 𝔤`. Then `dα` is the pullback along the orbit projection
`M → M ⧸ K` of a unique two-form on `M ⧸ K`. -/
theorem existsUnique_mpullback_quotientMk_eq_mextDerivₗ
    (hαinv : ∀ k : K, SmoothForm.mpullback (fun x : M ↦ k • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (k : G)) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    letI := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
    ∃! β : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F E')
        (MulAction.orbitRel.Quotient K M) ℝ 2,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
        (ProperSMul.contMDiff_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I') (M := M)) β =
          mextDerivₗ I' 1 α := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I') (M := M)
  exact ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ hαinv
    (d.apply_fundamentalVectorField_subgroup hα)

/-- **Changing the one-form changes the descended two-form by an exact form.** Let `α` and `α'` be
`K`-invariant one-forms on `M` that both pair every fundamental vector field of `G` with the same
constant `c`, and let `β`, `β'` be the two-forms on `M ⧸ K` with `ρ^* β = dα` and `ρ^* β' = dα'`
for the orbit projection `ρ : M → M ⧸ K`. Then `α' - α = ρ^* γ` for a one-form `γ` on `M ⧸ K`, and
`β' = β + dγ`. -/
theorem exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ
    (hαinv : ∀ k : K, SmoothForm.mpullback (fun x : M ↦ k • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (k : G)) α = α)
    (hα'inv : ∀ k : K, SmoothForm.mpullback (fun x : M ↦ k • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (k : G)) α' = α')
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ)
    (hα' : ∀ x ξ, α'.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    letI := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
    ∀ {β β' : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F E')
        (MulAction.orbitRel.Quotient K M) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (ProperSMul.contMDiff_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I') (M := M)) β =
        mextDerivₗ I' 1 α →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (ProperSMul.contMDiff_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I') (M := M)) β' =
        mextDerivₗ I' 1 α' →
      ∃ γ : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F E')
          (MulAction.orbitRel.Quotient K M) ℝ 1,
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
            (ProperSMul.contMDiff_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I') (M := M)) γ =
          α' - α ∧ β' = β + mextDerivₗ _ 1 γ := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
  have hπ := ProperSMul.isSubmersion_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I') (M := M)
  intro β β' hβ hβ'
  -- The difference `α' - α` is `K`-invariant and annihilates the `K`-orbit directions.
  obtain ⟨γ, hγ, -⟩ := ProperSMul.existsUnique_mpullback_quotientMk_eq (I := 𝓘(ℝ, F)) (G := K)
    (α := α' - α) (fun k ↦ by rw [map_sub, hα'inv, hαinv]) fun x v j hj ↦ by
      obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hj
      rw [InfinitesimalAction.fundamental_apply] at hξ
      obtain rfl : j = 0 := Subsingleton.elim j 0
      have hv : v = ![fundamentalVectorField I' ξ x] := by
        ext i
        rw [Subsingleton.elim i 0, ← hξ]
        rfl
      simp [hv, d.apply_fundamentalVectorField_subgroup hα,
        d.apply_fundamentalVectorField_subgroup hα']
  refine ⟨γ, hγ, SmoothForm.mpullback_injective_of_surjective hπ.contMDiff Quotient.mk_surjective
    (fun x ↦ hπ.surjective_mfderiv (by simp) x) ?_⟩
  -- Both sides pull back to `dα'`, since `d` commutes with pullback.
  rw [hβ', map_add, hβ, ← SmoothForm.mextDerivₗ_mpullback, hγ, map_sub, add_sub_cancel]

end Descent

end TauCeti.Lie.EmbeddedLieSubgroupData
