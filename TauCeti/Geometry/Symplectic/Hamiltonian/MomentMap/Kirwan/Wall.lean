/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Subgroup

/-!
# The cross-section at a wall: `G ×_{G_p} Y_p⁺ ≅ μ₊⁻¹(star p)`

Let `T` be a maximal torus of a compact connected Lie group `G`, let `B` be an `Ad`-invariant form
with trivial left radical on `𝔤`, and let `𝔤 = t + Σ F_i` be a root-plane decomposition over the
image `t` of the Lie algebra of `T`, with roots `α_i`. Fix `X ∈ t` at which no root vanishes, with
closed Weyl chamber `C`. Let `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ`
and a coadjoint-equivariant moment map `μ`, with chamber map `μ₊ : M → C`
(`TauCeti.IsRootPlaneDecomposition.chamberMap`).

Fix a point `p ∈ t`, for instance on a wall of `C`. Its **open star** is the set of `q ∈ t` with
`α_i(q) ≠ 0` whenever `α_i(p) ≠ 0`. Its trace on `C` is the union of the open faces of `C` whose
vanishing roots all vanish at `p`: for `p ∈ C` these are the open faces of `C` whose closure
contains `p`, and for regular `p` the trace is the open chamber `C°`. Let `G_p` be the coadjoint
stabilizer of `B p`, and `Y_p = {x ∈ kirillovOpens 𝔪_p | μ(x) ∈ 𝔪_p°}` the symplectic
cross-section along the image `𝔪_p = ⁅p, 𝔤⁆` of `ad p`, on which `G_p` acts and for which
`G ×_{G_p} Y_p → M`, `[g, y] ↦ g • y`, is a local diffeomorphism
(`isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
This file proves the symplectic cross-section theorem of Guillemin–Sternberg at `p`: on the part

`Y_p⁺ = {y ∈ Y_p | μ(k • y) = B q for some k ∈ G_p and some q ∈ C in the open star of p}`

of `Y_p`, the action map is a `G`-equivariant diffeomorphism onto the open set `μ₊⁻¹(star p)`.
For regular `p`, where `G_p = T`, this is the analogue of the principal cross-section
`G ×_T Y₊ ≅ μ₊⁻¹(C°)` of `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.BalancedProduct`.

* **Injectivity.** If `g • y = g' • y'` for `y, y' ∈ Y_p⁺`, then `g'⁻¹ g ∈ G_p`
  (`TauCeti.IsRootPlaneDecomposition.inv_mul_mem_stabilizer_of_smul_eq_smul`), so the action
  map is injective on the classes `[g, y]` with `y ∈ Y_p⁺`
  (`injOn_liftRightTranslation_crossSection_range_ad`).
* **The image.** The translates of `Y_p⁺` are exactly the points over the open star of `p`
  (`setOf_exists_smul_crossSection_range_ad_eq`), an open set
  (`isOpen_setOf_forall_apply_chamberMap_ne_zero`, in
  `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection`).
* **Openness of `Y_p⁺`.** A point `y ∈ Y_p` with `μ(y) = B q` need not lie in `Y_p⁺`, since `q`
  may lie in another Weyl chamber, so `Y_p⁺` is not cut out of `Y_p` by a condition on `μ` alone.
  It is open nonetheless: since `G` is compact, elements `g` with `μ(g • y) = B μ₊(y)` accumulate,
  as `y` tends to `y₀ ∈ Y_p⁺`, only at points of `G_p`, and the local injectivity of the action map
  at `[1, y₀]` then puts them in `G_p` (`isOpen_setOf_exists_mem_stabilizer_apply_smul_eq`).
* **The identification.** Hence the action map is a `G`-equivariant diffeomorphism from
  `G ×_{G_p} Y_p⁺` onto `μ₊⁻¹(star p)`
  (`exists_partialDiffeomorph_liftRightTranslation_crossSection_range_ad`).

Every point of `M` lies over the open star of its own chamber value, so every point has a
`G`-invariant neighbourhood of the form `G ×_{G_p} W`, with `W` an open subset of a Hamiltonian
`G_p`-space (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isEquivariantMomentMap_crossSection`).
This is the local model in which Kirwan's convexity theorem is studied at the walls of the
chamber.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `injOn_liftRightTranslation_crossSection_range_ad`: the action map is injective on
  `G ×_{G_p} Y_p⁺`.
* `setOf_exists_smul_crossSection_range_ad_eq`: `G • Y_p⁺ = μ₊⁻¹(star p)`.
* `isOpen_setOf_exists_mem_stabilizer_apply_smul_eq`: `Y_p⁺` is open in `Y_p` when the action map
  `G ×_{G_p} Y_p → M` is locally injective.
* `eventually_exists_mem_stabilizer_apply_smul_eq`: for nondegenerate `σ`, the points of `Y_p`
  near a point with value `B p`, for `p` in the closed chamber, lie in `Y_p⁺`.
* `exists_partialDiffeomorph_liftRightTranslation_crossSection_range_ad`: the `G`-equivariant
  diffeomorphism `G ×_{G_p} Y_p⁺ ≅ μ₊⁻¹(star p)`.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015) (cross-sections over the faces of
  the chamber).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Set Filter Topology
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

open Lie BalancedProduct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0) (p : t)

/-! ### The cross-section at `p` -/

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (h : σ.IsEquivariantMomentMap μ)

include hD hT hB hsep hF ht hX in
omit [FiniteDimensional ℝ E'] in
/-- **The action map is injective on `G ×_{G_p} Y_p⁺`.** Let `Y_p` be the symplectic cross-section
along the image of `ad p`, on which the coadjoint stabilizer `G_p` of `B p` acts. On the classes
`[g, y]` of `G ×_{G_p} Y_p` with `μ(k • y) = B q` for some `k ∈ G_p` and some point `q` of the
closed Weyl chamber in the open star of `p`, the action map `[g, y] ↦ g • y` is injective. -/
theorem injOn_liftRightTranslation_crossSection_range_ad :
    letI := h.crossSectionMulAction (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      (h.kirillovOpens _)
      (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
    InjOn (liftRightTranslation (h.crossSectionSubtypeVal
        (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p) (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))))
      {y | ∃ g, ∃ z ∈ {z : {x : M //
            x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
              μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator} |
            ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p), ∃ q ∈ closedChamber α X,
              (∀ i, α i p ≠ 0 → α i q ≠ 0) ∧ μ (k • (z : M)) = B q},
          y = BalancedProduct.mk ((coadjointRepresentation ℝ I G).stabilizer (B p))
            (((coadjointRepresentation ℝ I G).stabilizer (B p)).toRightTranslation g) z} := by
  have hK := forall_adjointContinuousLinearMap_mem_range_ad hB hsep p
  let _ := h.crossSectionMulAction hK (h.kirillovOpens _) (h.smul_mem_kirillovOpens hK)
  rintro _ ⟨g, z, ⟨k, hk, q, hq, hpq, hz⟩, rfl⟩ _ ⟨g', z', ⟨k', hk', q', hq', -, hz'⟩, rfl⟩ heq
  rw [liftRightTranslation_mk, liftRightTranslation_mk,
    SmoothTwoForm.IsEquivariantMomentMap.coe_crossSectionSubtypeVal] at heq
  -- Compare `k • z` and `k' • z'`, which lie over the chamber: `k' g'⁻¹ g k⁻¹ ∈ G_p`.
  have hgg := hD.inv_mul_mem_stabilizer_of_smul_eq_smul hT hB hsep hF ht hX h.apply_smul hpq hq
    hq' hz hz' (show (g * k⁻¹) • k • (z : M) = (g' * k'⁻¹) • k' • (z' : M) by
      simp [mul_smul, heq])
  have hmem : g'⁻¹ * g ∈ (coadjointRepresentation ℝ I G).stabilizer (B p) := by
    simpa [mul_assoc] using Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hk') hgg) hk
  rw [mk_toRightTranslation_eq_mk_toRightTranslation_iff]
  refine ⟨⟨g'⁻¹ * g, hmem⟩⁻¹, by simp, Subtype.ext ?_⟩
  rw [SmoothTwoForm.IsEquivariantMomentMap.coe_smul_crossSection]
  simp [mul_smul, ← heq]

include hD hT hB hsep hF ht hX in
omit [FiniteDimensional ℝ E'] in
/-- **The image of `Y_p⁺` is the part of `M` over the open star of `p`.** The translates `g • y`
of the points `y` of the cross-section `Y_p` along the image of `ad p` with `μ(k • y) = B q` for
some `k ∈ G_p` and some point `q` of the closed Weyl chamber in the open star of `p` are exactly
the points `x` with `α_i(μ₊ x) ≠ 0` whenever `α_i(p) ≠ 0`. -/
theorem setOf_exists_smul_crossSection_range_ad_eq :
    {x | ∃ g : G, ∃ z ∈ {z : {x : M //
          x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
            μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator} |
          ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p), ∃ q ∈ closedChamber α X,
            (∀ i, α i p ≠ 0 → α i q ≠ 0) ∧ μ (k • (z : M)) = B q}, x = g • (z : M)} =
      {x | ∀ i, α i p ≠ 0 →
        α i ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ≠ 0} := by
  ext x
  constructor
  · rintro ⟨g, z, ⟨k, -, q, hq, hpq, hz⟩, rfl⟩
    rw [mem_ofPred_eq, show g • (z : M) = (g * k⁻¹) • k • (z : M) by simp [mul_smul],
      hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul,
      hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hq hz]
    exact hpq
  · intro hx
    -- `B (μ₊ x) = μ (g • x)` for some `g`, and `g • x` lies in `Y_p⁺`.
    obtain ⟨g, hgx⟩ := hD.exists_apply_smul_eq_chamberMap hT hB hsep hF ht hX h.apply_smul x
    exact ⟨g⁻¹, ⟨g • x,
      h.toIsMomentMap.mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq hD
        (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hx hgx⟩,
      ⟨1, Subgroup.one_mem _, _, (hD.chamberMap hT hB hsep hF ht hX μ x).property, hx,
        by simpa using hgx⟩, (inv_smul_smul g x).symm⟩

include hD hB in
omit [I.Boundaryless] [T2Space G] [CompactSpace G] [ConnectedSpace G] [IsMulCommutative T]
  [FiniteDimensional ℝ E'] in
/-- Let `c : M → G` and `μp : M → t` satisfy `μ(c x • x) = B (μp x)` for every `x`. For every
point `z` of the cross-section `Y_p` along the image of `ad p` there is a point `y` of `Y_p` with
`y = c z • z` whenever `μp z` lies in the open star of `p`. -/
private theorem exists_coe_eq_smul_crossSection_range_ad {μp : M → t} {c : M → G}
    (hc : ∀ x, μ (c x • x) = B (μp x))
    (z : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}) :
    ∃ y : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator},
      (∀ i, α i p ≠ 0 → α i (μp z) ≠ 0) → (y : M) = c z • (z : M) := by
  by_cases hz : ∀ i, α i p ≠ 0 → α i (μp z) ≠ 0
  · exact ⟨⟨c z • (z : M),
      h.toIsMomentMap.mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq hD
        (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hz (hc z)⟩, fun _ ↦ rfl⟩
  · exact ⟨z, fun hz' ↦ absurd hz' hz⟩

include hD hT hB hsep hF ht hX in
omit [FiniteDimensional ℝ E'] in
/-- **The local injectivity step for the openness of `Y_p⁺`.** Suppose the action map
`G ×_{G_p} Y_p → M` is locally injective. Let `c : M → G` carry each `μ x` to the covector of its
chamber value, `μ(c x • x) = B (μ₊ x)`, let `z₀ ∈ Y_p` lie over the open star of `p`, and let `U`
be an ultrafilter on `Y_p` converging to `z₀` along which `c` converges to a point `g₀` of `G_p`.
Then eventually along `U`, `c z ∈ G_p` and `z` lies over the open star of `p`. -/
private theorem eventually_mem_stabilizer_of_tendsto
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))]
    (hinj :
      letI := h.crossSectionMulAction (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
        (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
      IsLocallyInjective (liftRightTranslation (h.crossSectionSubtypeVal
        (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p) (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)))))
    {c : M → G} (hc : ∀ x, μ (c x • x) = B (hD.chamberMap hT hB hsep hF ht hX μ x : t))
    {z₀ : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}}
    (hz₀ : ∀ i, α i p ≠ 0 →
      α i ((hD.chamberMap hT hB hsep hF ht hX μ z₀ : closedChamber α X) : t) ≠ 0)
    {U : Ultrafilter {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}}
    (hU : (U : Filter _) ≤ 𝓝 z₀) {g₀ : G}
    (hg₀ : g₀ ∈ (coadjointRepresentation ℝ I G).stabilizer (B p))
    (hcg : Tendsto (fun z ↦ c (Subtype.val z)) U.toFilter (𝓝 g₀)) :
    ∀ᶠ z in U.toFilter, c (Subtype.val z) ∈ (coadjointRepresentation ℝ I G).stabilizer (B p) ∧
      ∀ i, α i p ≠ 0 →
        α i ((hD.chamberMap hT hB hsep hF ht hX μ z : closedChamber α X) : t) ≠ 0 := by
  have hK := forall_adjointContinuousLinearMap_mem_range_ad hB hsep p
  let _ := h.crossSectionMulAction hK (h.kirillovOpens _) (h.smul_mem_kirillovOpens hK)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have := h.continuousConstSMul_crossSection hK _ (h.smul_mem_kirillovOpens hK)
  -- Over the open star, `c z • z` lies in `Y_p`; `d z` is this point of `Y_p`.
  have hO : Subtype.val ⁻¹' {x | ∀ i, α i p ≠ 0 →
      α i ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ≠ 0} ∈ 𝓝 z₀ :=
    ((hD.isOpen_setOf_forall_apply_chamberMap_ne_zero hT hB hsep hF ht hX p
      h.continuous).preimage continuous_subtypeVal).mem_nhds hz₀
  choose d hd_eq using hD.exists_coe_eq_smul_crossSection_range_ad hB p h hc
  have hdt : Tendsto d U
      (𝓝 ((⟨g₀, hg₀⟩ : (coadjointRepresentation ℝ I G).stabilizer (B p)) • z₀)) := by
    rw [tendsto_subtype_rng, SmoothTwoForm.IsEquivariantMomentMap.coe_smul_crossSection]
    refine (hcg.smul ((continuous_subtypeVal.tendsto z₀).mono_left hU)).congr' ?_
    filter_upwards [hU hO] with z hz
    exact (hd_eq z hz).symm
  -- `[(c z)⁻¹, d z]` and `[1, z]` tend to `[1, z₀]`, where the action map is injective.
  obtain ⟨N, hNo, hN₀, hNinj⟩ := hinj (BalancedProduct.mk _ (Subgroup.toRightTranslation _ 1) z₀)
  have hmk := (isOpenQuotientMap_mk_toRightTranslation
    (K := (coadjointRepresentation ℝ I G).stabilizer (B p)) (Z := {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}))
    |>.continuous
  -- The limit `[g₀⁻¹, g₀ • z₀]` of `[(c z)⁻¹, d z]` is `[1, z₀]` by the balancing relation.
  have hlim : Tendsto (fun z ↦ BalancedProduct.mk ((coadjointRepresentation ℝ I G).stabilizer (B p))
        (((coadjointRepresentation ℝ I G).stabilizer (B p)).toRightTranslation (c z.val)⁻¹) (d z))
      U.toFilter (𝓝 (BalancedProduct.mk ((coadjointRepresentation ℝ I G).stabilizer (B p))
        (((coadjointRepresentation ℝ I G).stabilizer (B p)).toRightTranslation 1) z₀)) := by
    have := (hmk.tendsto _).comp (hcg.inv.prodMk_nhds hdt)
    rwa [← mk_toRightTranslation_mul, inv_mul_cancel] at this
  have h₁ := hlim (hNo.mem_nhds hN₀)
  have h₂ : ∀ᶠ z in U.toFilter, BalancedProduct.mk _ (Subgroup.toRightTranslation _ 1) z ∈ N :=
    ((hmk.comp (continuous_const.prodMk continuous_id)).tendsto z₀).mono_left hU
      (hNo.mem_nhds hN₀)
  filter_upwards [h₁, h₂, hU hO] with z h₁z h₂z hOz
  obtain ⟨k, hk, -⟩ := mk_toRightTranslation_eq_mk_toRightTranslation_iff.mp
    (hNinj h₁z h₂z (by
      simp [liftRightTranslation_mk,
        SmoothTwoForm.IsEquivariantMomentMap.coe_crossSectionSubtypeVal, hd_eq z hOz]))
  have hck : (k : G) = c z := by simpa using hk
  exact ⟨hck ▸ k.property, hOz⟩

include hD hT hB hsep hF ht hX in
omit [FiniteDimensional ℝ E'] in
/-- **`Y_p⁺` is open in `Y_p`.** If the action map `G ×_{G_p} Y_p → M` is locally injective, as it
is when it is a local diffeomorphism, the points `y` of the cross-section `Y_p` along the image of
`ad p` with `μ(k • y) = B q` for some `k ∈ G_p` and some point `q` of the closed Weyl chamber in the
open star of `p` form an open subset of `Y_p`. -/
theorem isOpen_setOf_exists_mem_stabilizer_apply_smul_eq
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))]
    (hinj :
      letI := h.crossSectionMulAction (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
        (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
      IsLocallyInjective (liftRightTranslation (h.crossSectionSubtypeVal
        (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p) (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))))) :
    IsOpen {z : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator} |
      ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p), ∃ q ∈ closedChamber α X,
        (∀ i, α i p ≠ 0 → α i q ≠ 0) ∧ μ (k • (z : M)) = B q} := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  -- `c x` carries `μ x` to the covector of its chamber value.
  choose c hc using hD.exists_apply_smul_eq_chamberMap hT hB hsep hF ht hX h.apply_smul
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨k₀, hk₀, q₀, hq₀, hpq₀, hz₀⟩
  by_contra hV
  have hq₀' : (hD.chamberMap hT hB hsep hF ht hX μ z₀ : t) = q₀ := by
    rw [← hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul k₀,
      hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hq₀ hz₀]
  -- An ultrafilter `U` near `z₀` and off the set, along which `c` converges to some `g₀`.
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ _ (notMem_iff_inf_principal_compl.mp hV)
  obtain ⟨g₀, -, hg₀⟩ :=
    isCompact_univ.ultrafilter_le_nhds (U.map fun z ↦ c (Subtype.val z)) (by simp)
  rw [Ultrafilter.coe_map] at hg₀
  have hcg : Tendsto (fun z ↦ c (Subtype.val z)) U.toFilter (𝓝 g₀) := tendsto_map.mono_right hg₀
  -- The limit `g₀ • z₀` of the points `c z • z` lies over the chamber, so `g₀ ∈ G_p`.
  have hg₀z₀ : μ (g₀ • (z₀ : M)) = B q₀ := by
    have := (hD.isClosed_setOf_apply_eq_chamberMap hT hB hsep hF ht hX h.continuous).mem_of_tendsto
      (hcg.smul ((continuous_subtypeVal.tendsto z₀).mono_left (hU.trans inf_le_left)))
      (Eventually.of_forall fun z ↦ by
        rw [mem_ofPred_eq, hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul]
        exact hc z)
    rwa [mem_ofPred_eq, hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul, hq₀'] at this
  have hg₀K : g₀ ∈ (coadjointRepresentation ℝ I G).stabilizer (B p) := by
    simpa using Subgroup.mul_mem _ (hD.mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero hT
      hB hsep hF ht hX h.apply_smul hpq₀ hq₀ hq₀ hz₀ (g := g₀ * k₀⁻¹)
      (by rw [mul_smul, inv_smul_smul, hg₀z₀])) hk₀
  -- Eventually `c z ∈ G_p`, so `z` lies in the set, while `U` lives off the set.
  obtain ⟨z, ⟨hcz, hOz⟩, hzV⟩ := ((hD.eventually_mem_stabilizer_of_tendsto hT hB hsep hF ht hX p h
    hinj hc (fun i hi ↦ hq₀' ▸ hpq₀ i hi) (hU.trans inf_le_left) hg₀K hcg).and
      (eventually_mem_set.2 (le_principal_iff.mp (hU.trans inf_le_right)))).exists
  exact hzV ⟨c z, hcz, _, (hD.chamberMap hT hB hsep hF ht hX μ z).property, hOz, hc z⟩

include hD hT hB hsep hF ht hX in
/-- **Near a point over `p`, the cross-section lies in `Y_p⁺`.** Let `σ` be nondegenerate, let `p`
be a point of the closed Weyl chamber and `z` a point of the symplectic cross-section `Y_p` along
the image of `ad p` with `μ z = B p`. For `y` in `Y_p` near `z`, some `k` in the coadjoint
stabilizer `G_p` of `B p` moves `y` to a point with value `B q`, for a point `q` of the closed Weyl
chamber in the open star of `p`. -/
theorem eventually_exists_mem_stabilizer_apply_smul_eq [T2Space M] [I'.Boundaryless]
    (hσ : σ.IsNondegenerate) (hp : p ∈ closedChamber α X)
    (z : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator})
    (hz : μ z = B p) :
    ∀ᶠ y : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator} in 𝓝 z,
      ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p), ∃ q ∈ closedChamber α X,
        (∀ i, α i p ≠ 0 → α i q ≠ 0) ∧ μ (k • (y : M)) = B q := by
  let : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  have hopen := hD.isOpen_setOf_exists_mem_stabilizer_apply_smul_eq hT hB hsep hF ht hX p h (by
    -- The charts of the balanced product `G ×_{G_p} Y_p` and of `G_p` are not instances: the local
    -- diffeomorphism supplies them, as in `isOpenMap_liftRightTranslation_crossSection_range_ad`.
    apply +allowSynthFailures IsLocalHomeomorph.isLocallyInjective
    apply +allowSynthFailures IsLocalDiffeomorph.isLocalHomeomorph
    exact h.isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad hσ hB hsep p
      (EmbeddedLieSubgroupData.ofIsClosed (I := I)
        (isClosed_stabilizer_coadjointRepresentation I (B p))) rfl)
  exact hopen.mem_nhds ⟨1, one_mem _, p, hp, fun _ hi ↦ hi, by rwa [one_smul]⟩

include hD hT hB hsep hF ht hX in
/-- **The symplectic cross-section at `p`: `G ×_{G_p} Y_p⁺ ≅ μ₊⁻¹(star p)`.** Let `G_p` be the
coadjoint stabilizer of `B p`, with an embedded Lie subgroup structure `d`, such as its
closed-subgroup structure `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`, and let
`Y_p = {x ∈ kirillovOpens 𝔪_p | μ(x) ∈ 𝔪_p°}` be the symplectic cross-section along the image `𝔪_p`
of `ad p`, nonempty, with its action of `G_p`. Let `Y_p⁺` be the set of points `y ∈ Y_p` with
`μ(k • y) = B q` for some `k ∈ G_p` and some point `q` of the closed Weyl chamber in the open star
of `p`. Then there is a partial diffeomorphism `Φ` of `G ×_{G_p} Y_p` into `M` such that

* `Φ` is the action map `[g, y] ↦ g • y`;
* its source is the open subset `G ×_{G_p} Y_p⁺` of the classes `[g, y]` with `y ∈ Y_p⁺`;
* its target is the open set `μ₊⁻¹(star p)` of the points `x` with `α_i(μ₊ x) ≠ 0` whenever
  `α_i(p) ≠ 0`;
* its inverse is `G`-equivariant.

The cross-section must be nonempty because a partial diffeomorphism has an inverse defined on all
of `M`. -/
theorem exists_partialDiffeomorph_liftRightTranslation_crossSection_range_ad
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] [T2Space M] [I'.Boundaryless]
    (hσ : σ.IsNondegenerate) {FK : Type*} [NormedAddCommGroup FK] [NormedSpace ℝ FK]
    (d : EmbeddedLieSubgroupData I ((coadjointRepresentation ℝ I G).stabilizer (B p)) FK)
    {n : ℕ} (hn : finrank ℝ E' -
      finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) = n)
    [Nonempty {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}] :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I) (M := G)
    haveI := isClosed_stabilizer_coadjointRepresentation I (B p)
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    haveI := h.isManifold_crossSection
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    letI := h.crossSectionMulAction (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      (h.kirillovOpens _)
      (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
    haveI := h.contMDiffSMul_crossSection (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      (h.kirillovOpens _)
      (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, FK)) (n := ∞) _)
    letI := rightTranslationChartedSpace ((coadjointRepresentation ℝ I G).stabilizer (B p))
      {x : M // x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}
      I 𝓘(ℝ, Fin n → ℝ) FK
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace FK (E × (Fin n → ℝ))) I'
        (BalancedProduct ((coadjointRepresentation ℝ I G).stabilizer (B p))
          ((coadjointRepresentation ℝ I G).stabilizer (B p)).RightTranslation
          {x : M //
            x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
              μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator})
        M ∞,
      ⇑Φ = liftRightTranslation (h.crossSectionSubtypeVal
        (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p) (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))) ∧
      Φ.source = {y | ∃ g, ∃ z ∈ {z : {x : M //
            x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
              μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator} |
            ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p), ∃ q ∈ closedChamber α X,
              (∀ i, α i p ≠ 0 → α i q ≠ 0) ∧ μ (k • (z : M)) = B q},
          y = BalancedProduct.mk ((coadjointRepresentation ℝ I G).stabilizer (B p))
            (((coadjointRepresentation ℝ I G).stabilizer (B p)).toRightTranslation g) z} ∧
      Φ.target = {x | ∀ i, α i p ≠ 0 →
        α i ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ≠ 0} ∧
      ∀ g : G, ∀ x ∈ Φ.target, Φ.symm (g • x) = g • Φ.symm x := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have := isClosed_stabilizer_coadjointRepresentation I (B p)
  have hK := forall_adjointContinuousLinearMap_mem_range_ad hB hsep p
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens
    (S := LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) hσ
  let _ := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let _ := h.crossSectionMulAction hK (h.kirillovOpens _) (h.smul_mem_kirillovOpens hK)
  have := h.contMDiffSMul_crossSection hK _ (h.smul_mem_kirillovOpens hK) hreg hn
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, FK)) (n := ∞) _)
  let _ := rightTranslationChartedSpace ((coadjointRepresentation ℝ I G).stabilizer (B p))
    {x : M // x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
      μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}
    I 𝓘(ℝ, Fin n → ℝ) FK
  have : Nonempty (BalancedProduct ((coadjointRepresentation ℝ I G).stabilizer (B p))
      ((coadjointRepresentation ℝ I G).stabilizer (B p)).RightTranslation
      {x : M // x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}) :=
    ⟨BalancedProduct.mk _ (Subgroup.toRightTranslation _ 1) (Classical.arbitrary _)⟩
  have hloc := h.isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad hσ hB hsep p d hn
  obtain ⟨Φ, hΦ, hsource, htarget, hsymm⟩ := exists_partialDiffeomorph_liftRightTranslation_of_injOn
    (hD.isOpen_setOf_exists_mem_stabilizer_apply_smul_eq hT hB hsep hF ht hX p h
      hloc.isLocalHomeomorph.isLocallyInjective)
    (hD.injOn_liftRightTranslation_crossSection_range_ad hT hB hsep hF ht hX p h)
    (hloc.isLocalDiffeomorphOn _)
  refine ⟨Φ, hΦ, hsource, ?_, hsymm⟩
  rw [htarget, ← hD.setOf_exists_smul_crossSection_range_ad_eq hT hB hsep hF ht hX p h]
  simp only [SmoothTwoForm.IsEquivariantMomentMap.coe_crossSectionSubtypeVal]

end TauCeti.IsRootPlaneDecomposition
