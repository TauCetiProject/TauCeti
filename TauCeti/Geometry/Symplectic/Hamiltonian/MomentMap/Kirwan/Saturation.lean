/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.TorusAction
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Theorem
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# The saturation of the principal cross-section is `G ×_T Y`

Let `T` be a maximal torus of a compact connected Lie group `G`, let `B` be an `Ad`-invariant form
with trivial left radical on `𝔤`, and let `𝔤 = t + Σ F_i` be a root-plane decomposition over the
image `t` of the Lie algebra of `T`, with roots `α_i` and `𝔪 = ⨆ i, F_i`. Fix `X ∈ t` at which no
root vanishes, with open Weyl chamber `C°`, and let `G` act smoothly on a manifold `M` with a
nondegenerate two-form `σ` and a coadjoint-equivariant moment map `μ : M → 𝔤*`, with chamber map
`μ₊ : M → C` (`TauCeti.IsRootPlaneDecomposition.chamberMap`).

The **principal cross-section** is `Y = μ⁻¹(B(C°)) = {y ∈ M | μ y = B p for some p ∈ C°}`. This
file shows that the action map identifies the balanced product `G ×_T Y` with the open set
`μ₊⁻¹(C°)`, the saturation `G · Y`:

`G ×_T Y ≅ μ₊⁻¹(C°)`, `[g, y] ↦ g • y`.

This is the step of Kirwan's convexity theorem that reduces the action of `G` over the open chamber
to the action of `T` on `Y` (Lerman–Meinrenken–Tolman–Woodward, Section 3).

* **`Y` as a submanifold.** The principal cross-section is the cross-section
  `{x ∈ U | μ x ∈ 𝔪°}` of a suitable `T`-invariant open set `U`
  (`TauCeti.IsRootPlaneDecomposition.exists_opens_forall_mem_crossSection_iff`): the covectors
  `B p`, `p ∈ t`, are exactly those vanishing on `𝔪`, and a covector is `B p` with `p ∈ C°` exactly
  when it vanishes on `𝔪` and its restriction to `t` is that of some `B p` with `p ∈ C°`, an open
  condition. On such a `U` the cross-section is regular
  (`forall_surjective_dualRestrict_comp_differential_of_mem_openChamber`, in the same namespace),
  so it is an embedded submanifold of dimension `dim M - dim 𝔪` on which `T` acts smoothly
  (`TauCeti.IsRootPlaneDecomposition.contMDiffSMul_crossSection`).
* **Local diffeomorphism.** At `y ∈ Y` the tangent space of `Y` is the `σ`-orthogonal of the orbit
  directions `𝔪 · y`, which form a symplectic subspace, so the orbit directions `𝔤 · y` and the
  tangent space of `Y` span `T_y M`
  (`TauCeti.IsRootPlaneDecomposition.surjective_mfderiv_smul_coe_crossSection`). The sum
  `𝔤 = t ⊕ 𝔪` is direct (`TauCeti.IsRootPlaneDecomposition.isCompl_iSup`), so
  `dim G + dim Y = dim M + dim T`, and the action map is a local diffeomorphism
  (`TauCeti.IsRootPlaneDecomposition.isLocalDiffeomorph_liftRightTranslation_crossSectionSubtype`).
* **Injectivity.** If `g • y = h • y'` for `y, y' ∈ Y`, then `h⁻¹ g ∈ T`
  (`TauCeti.IsRootPlaneDecomposition.inv_mul_mem_torus_of_smul_eq_smul`), so `[g, y] = [h, y']`
  (`TauCeti.IsRootPlaneDecomposition.injective_liftRightTranslation_crossSectionSubtype`).
* **The image.** The image of the action map is `μ₊⁻¹(C°)`
  (`TauCeti.IsRootPlaneDecomposition.range_liftRightTranslation_crossSectionSubtype`), by the
  description of the saturation of the principal cross-section
  (`TauCeti.IsRootPlaneDecomposition.chamberMap_mem_openChamber_iff`).

Together: `[g, y] ↦ g • y` is a diffeomorphism from `G ×_T Y` onto the open set `μ₊⁻¹(C°)`
(`TauCeti.IsRootPlaneDecomposition.exists_diffeomorph_crossSection`).

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `exists_opens_forall_mem_crossSection_iff`: the principal cross-section is the cross-section of a
  `T`-invariant open set.
* `forall_surjective_dualRestrict_comp_differential_of_mem_openChamber`: the principal
  cross-section is regular.
* `surjective_mfderiv_smul_coe_crossSection`: the orbit directions and the tangent space of the
  principal cross-section span the tangent space of `M`.
* `isLocalDiffeomorph_liftRightTranslation_crossSectionSubtype`,
  `injective_liftRightTranslation_crossSectionSubtype`,
  `range_liftRightTranslation_crossSectionSubtype`: the action map `G ×_T Y → M` is an injective
  local diffeomorphism with image `μ₊⁻¹(C°)`.
* `exists_diffeomorph_crossSection`: the diffeomorphism `G ×_T Y ≅ μ₊⁻¹(C°)`.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Set
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}

open Lie

/-! ### The principal cross-section as a cross-section -/

/-- **The principal cross-section is a cross-section of an open set.** Let `μ : M → 𝔤*` be
coadjoint-equivariant with continuous components. There is a `T`-invariant open set `U ⊆ M` whose
cross-section `{x ∈ U | μ x ∈ 𝔪°}` is the principal cross-section: `x ∈ U` and `μ x` vanishes on the
root planes exactly when `μ x = B p` for a point `p` of the open Weyl chamber of `X`. -/
theorem exists_opens_forall_mem_crossSection_iff (hD : IsRootPlaneDecomposition B t α F J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) {M : Type*} [TopologicalSpace M] [MulAction G M]
    {μ : M → Dual ℝ (GroupLieAlgebra I G)}
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
    (hμc : ∀ ξ, Continuous fun x ↦ μ x ξ) :
    ∃ U : TopologicalSpace.Opens M, (∀ g ∈ T, ∀ x ∈ U, g • x ∈ U) ∧
      ∀ x, (x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator) ↔ ∃ p ∈ openChamber α X, μ x = B p := by
  have hα := ne_zero_of_forall_apply_ne_zero hX
  have hB' := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  -- `p ↦ (B p)|_t` is a linear isomorphism `t ≃ t*`, since `B` stays separating on `t`.
  let β : t →ₗ[ℝ] Dual ℝ t := t.dualRestrict ∘ₗ B ∘ₗ t.subtype
  have hβ : Injective β := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro p hp
    by_contra hp0
    obtain ⟨H, hH, hne⟩ := hD.exists_mem_apply_ne_zero hB' hsep hα p.property
      (by simpa using hp0)
    exact hne congr($hp ⟨H, hH⟩)
  let e : t ≃ₗ[ℝ] Dual ℝ t := LinearEquiv.ofBijective β
    ⟨hβ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hβ⟩
  -- The torus component `τ ν ∈ t` of a covector, with `(B (τ ν))|_t = ν|_t`.
  let τ : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] t := e.symm.toLinearMap ∘ₗ t.dualRestrict
  have hτ (p : t) : τ (B p) = p := e.symm_apply_apply p
  -- The torus fixes `t` under the adjoint action, so `τ` is `T`-invariant.
  have hBinj : Injective B :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hsep)
  have hAd {g : G} (hg : g ∈ T) (p : t) : adjointContinuousLinearMap (I := I) g p = p := by
    have h₁ := le_stabilizer_coadjointRepresentation_apply hB ht p hg
    rw [Representation.mem_stabilizer, coadjointRepresentation_apply_bilinForm hB] at h₁
    exact hBinj h₁
  have hτT {g : G} (hg : g ∈ T) (ν : Dual ℝ (GroupLieAlgebra I G)) :
      τ (coadjointRepresentation ℝ I G g ν) = τ ν := by
    have : t.dualRestrict (coadjointRepresentation ℝ I G g ν) = t.dualRestrict ν := by
      ext p
      simp [hAd (T.inv_mem hg) p]
    simp only [τ, LinearMap.comp_apply, this]
  refine ⟨⟨(fun x ↦ τ (μ x)) ⁻¹' openChamber α X, ?_⟩, fun g hg x hx ↦ ?_, fun x ↦ ?_⟩
  · -- Each `α i ∘ τ` is evaluation at a vector of `𝔤`, so it is continuous along `μ`.
    have hc (i : ι) : Continuous fun x ↦ α i (τ (μ x)) := by
      exact (hμc ((Module.evalEquiv ℝ (GroupLieAlgebra I G)).symm ((α i).comp τ))).congr
        fun x ↦ by simp
    simp only [Set.preimage, mem_openChamber, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ((hc i).mul continuous_const)
  · simpa [hμ, hτT hg] using hx
  · simp only [TopologicalSpace.Opens.mem_mk, mem_preimage]
    refine ⟨fun ⟨hxU, hx𝔪⟩ ↦ ?_, fun ⟨p, hp, hx⟩ ↦ ⟨by rwa [hx, hτ], ?_⟩⟩
    · obtain ⟨p, hp⟩ := hD.exists_eq_of_mem_dualAnnihilator hB' hsep hα hx𝔪
      exact ⟨p, by rwa [hp, hτ] at hxU, hp⟩
    · exact hx ▸ hD.apply_mem_dualAnnihilator hB' hα p

/-! ### Regularity of the principal cross-section -/

section Regular

variable [CompleteSpace E] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

omit [I.Boundaryless] [T2Space G] in
/-- **The principal cross-section is regular.** If `σ` is nondegenerate and every point of the
cross-section `{x ∈ U | μ x ∈ 𝔪°}` has `μ x = B p` for a point `p` of the open Weyl chamber of `X`,
then `v ↦ dμ_x(v)|_𝔪` is surjective at every point of the cross-section, so that it carries the
submanifold structure `TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. This is
`forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero`, in the same namespace,
since no root vanishes on the open Weyl chamber. -/
theorem forall_surjective_dualRestrict_comp_differential_of_mem_openChamber
    (h : σ.IsEquivariantMomentMap μ) (hD : IsRootPlaneDecomposition B t α F J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hσn : σ.IsNondegenerate) {X : t} (U : TopologicalSpace.Opens M)
    (hUY : ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator → ∃ p ∈ openChamber α X, μ x = B p) :
    ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator →
      Surjective ((⨆ i, F i).dualRestrict ∘ₗ h.differential x) :=
  hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn U
    fun x hx hxμ ↦ (hUY x hx hxμ).imp fun _ hp ↦ ⟨hp.2, apply_ne_zero_of_mem_openChamber hp.1⟩

variable [I'.Boundaryless] (h : σ.IsEquivariantMomentMap μ)
  (hD : IsRootPlaneDecomposition B t α F J)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hσn : σ.IsNondegenerate) (U : TopologicalSpace.Opens M)
  (hp : ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator → ∃ p : t, μ x = B p ∧ ∀ i, α i p ≠ 0) {n : ℕ}
  (hn : finrank ℝ E' - finrank ℝ (⨆ i, F i : Submodule ℝ (GroupLieAlgebra I G)) = n)

omit [I.Boundaryless] [T2Space G] in
include hσn hp in
/-- **The orbit directions and the cross-section span the tangent space.** Let every point `x` of
the cross-section `Y = {x ∈ U | μ x ∈ 𝔪°}` have `μ x = B p` for a regular point `p ∈ t`, as on the
principal cross-section. At a point `y` of `Y`, every tangent vector of `M` is `ξ_M(y) + v` for
some `ξ ∈ 𝔤` and a tangent vector `v` of `Y`: the differential of `(g, y) ↦ g • y` at `(1, y)` is
onto. Indeed `T_y Y` is the `σ`-orthogonal of the orbit directions `𝔪 · y`, which form a
symplectic subspace. -/
theorem surjective_mfderiv_smul_coe_crossSection
    (y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) :
    letI := h.crossSectionChartedSpace
      (hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn U hp) hn
    Surjective (mfderiv (I.prod 𝓘(ℝ, Fin n → ℝ)) I'
      (fun p : G × {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} ↦ p.1 • (p.2 : M))
      (1, y)) := by
  set hreg := hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn
    U hp
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  have hS := hD.forall_eq_zero_of_forall_apply_lie_eq_zero
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hp
  -- `T_y M = 𝔪 · y ⊕ (𝔪 · y)^σ`, and `(𝔪 · y)^σ` is the tangent space of `Y`.
  have hcompl := hσn.isCompl_map_eval (h.momentCocycle_eq_zero (y : M))
    (hS y y.property.1 y.property.2)
  intro (w : TangentSpace I' (y : M))
  have hw : w ∈ (⨆ i, F i).map ((InfinitesimalAction.fundamental I G I' M).eval y) ⊔
      (hσn.symplecticFormAt y).orthogonal
        ((⨆ i, F i).map ((InfinitesimalAction.fundamental I G I' M).eval y)) := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨_, ⟨Z, -, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
  rw [← h.range_mfderiv_coe_crossSection_eq_orthogonal hreg hn hσn y] at hv
  obtain ⟨v, rfl⟩ := hv
  exact ⟨(Z, v), by
    rw [mfderiv_smul_slice_apply ((h.contMDiff_coe_crossSection hreg hn).mdifferentiableAt
      (by simp)), InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply,
      ContinuousLinearMap.coe_coe]⟩

end Regular

/-! ### The saturation of the principal cross-section -/

section Saturation

variable [CompactSpace G] [ConnectedSpace G] (hD : IsRootPlaneDecomposition B t α F J)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)

section Action

variable {M : Type*} [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
  (U : Set M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)
  (hUY : ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator → ∃ p ∈ openChamber α X, μ x = B p)

open BalancedProduct

include hT hF hUY in
/-- **The action map of `G ×_T Y` is injective.** If `[g, y] ↦ g • y` takes the same value at
`[g, y]` and `[g', y']` for points `y`, `y'` of the principal cross-section, then `g'⁻¹ g ∈ T`,
so the two classes agree. -/
theorem injective_liftRightTranslation_crossSectionSubtype :
    letI := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
    Injective (liftRightTranslation
      (hD.crossSectionSubtype hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU)) := by
  let := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
  intro q q' hq
  induction q using induction_on_toRightTranslation with | h g y => ?_
  induction q' using induction_on_toRightTranslation with | h g' y' => ?_
  simp only [liftRightTranslation_mk, coe_crossSectionSubtype] at hq
  obtain ⟨p, hp, hpy⟩ := hUY y y.property.1 y.property.2
  obtain ⟨p', hp', hpy'⟩ := hUY y' y'.property.1 y'.property.2
  have hk := hD.inv_mul_mem_torus_of_smul_eq_smul hT hB hsep hF ht hX hμ hp hp' hpy hpy' hq
  rw [mk_toRightTranslation_eq_mk_toRightTranslation_iff]
  refine ⟨⟨g⁻¹ * g', by simpa using T.inv_mem hk⟩, by simp, Subtype.ext ?_⟩
  rw [coe_smul_crossSection, mul_smul, ← hq, inv_smul_smul]

include hT hF hUY in
/-- **The image of the action map of `G ×_T Y`.** If the cross-section `{x ∈ U | μ x ∈ 𝔪°}` is the
principal cross-section `μ⁻¹(B(C°))`, then the image of `[g, y] ↦ g • y` is the set `μ₊⁻¹(C°)` of
points whose chamber map lies in the open Weyl chamber. -/
theorem range_liftRightTranslation_crossSectionSubtype
    (hUc : ∀ x, ∀ p ∈ openChamber α X, μ x = B p → x ∈ U) :
    letI := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
    range (liftRightTranslation
        (hD.crossSectionSubtype hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU)) =
      {x | ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈
        openChamber α X} := by
  let := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨q, rfl⟩
    induction q using induction_on_toRightTranslation with | h g y => ?_
    obtain ⟨p, hp, hpy⟩ := hUY y y.property.1 y.property.2
    exact (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX hμ).2
      ⟨g⁻¹, p, hp, by simpa using hpy⟩
  · obtain ⟨g, q, hq, hgx⟩ := (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX hμ).1 hx
    refine ⟨BalancedProduct.mk T (T.toRightTranslation g⁻¹) ⟨g • x, hUc _ q hq hgx, hgx ▸
      hD.apply_mem_dualAnnihilator (lieInvariant_of_isInvariantForm_adjointRepresentation hB)
        (ne_zero_of_forall_apply_ne_zero hX) q⟩, ?_⟩
    simp

end Action

end Saturation

/-! ### The action map of `G ×_T Y` is a local diffeomorphism -/

section LocalDiffeomorph

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ) (hD : IsRootPlaneDecomposition B t α F J)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  (hα : ∀ i, α i ≠ 0) (hσn : σ.IsNondegenerate) (U : TopologicalSpace.Opens M)
  (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)
  (hp : ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator → ∃ p : t, μ x = B p ∧ ∀ i, α i p ≠ 0) {n : ℕ}
  (hn : finrank ℝ E' - finrank ℝ (⨆ i, F i : Submodule ℝ (GroupLieAlgebra I G)) = n)
  {FT : Type*} [NormedAddCommGroup FT] [NormedSpace ℝ FT] [FiniteDimensional ℝ FT]
  [ChartedSpace FT T] [LieGroup 𝓘(ℝ, FT) ∞ T] [ContMDiffSMul 𝓘(ℝ, FT) I ∞ T G]
  [IsClosed (T : Set G)]

open BalancedProduct

include hσn hp in
/-- **The action map of `G ×_T Y` is a local diffeomorphism.** Let `Y` be the cross-section
`{x ∈ U | μ x ∈ 𝔪°}` of a `T`-invariant open set `U`, every point of which has `μ y = B p` for a
regular point `p ∈ t`, as on the principal cross-section, with its submanifold structure and the
action of `T`.
Give `T` a Lie group structure modelled on `FT`, of dimension `dim T`, for which it acts smoothly
on `G`, such as its closed-subgroup structure. Then `[g, y] ↦ g • y` is a local diffeomorphism
from `G ×_T Y` to `M`. -/
theorem isLocalDiffeomorph_liftRightTranslation_crossSectionSubtype
    (hFT : finrank ℝ FT = finrank ℝ (lieSubalgebraOfSubgroup (I := I) T)) :
    letI := h.crossSectionChartedSpace
      (hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn U hp) hn
    letI := h.isManifold_crossSection
      (hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn U hp) hn
    letI := hD.crossSectionMulAction hB hsep ht hα h.apply_smul U hU
    letI := hD.contMDiffSMul_crossSection h hB hsep ht hα U hU
      (hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn U hp) hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I' := 𝓘(ℝ, FT)) (I := I) T)
    letI := rightTranslationChartedSpace T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}
      I 𝓘(ℝ, Fin n → ℝ) FT
    IsLocalDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace FT (E × (Fin n → ℝ))) I' ∞
      (liftRightTranslation (hD.crossSectionSubtype (M := M) (μ := μ) hB hsep ht hα
        (SmoothTwoForm.IsEquivariantMomentMap.apply_smul h) U hU)) := by
  set hreg := hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn
    U hp
  have hB' := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := hD.crossSectionMulAction hB hsep ht hα h.apply_smul U hU
  have := hD.contMDiffSMul_crossSection h hB hsep ht hα U hU hreg hn
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I' := 𝓘(ℝ, FT)) (I := I) T)
  have hι := hD.coe_crossSectionSubtype hB hsep ht hα h.apply_smul U hU
  intro q
  induction q using induction_on_toRightTranslation with | h g y => ?_
  refine isLocalDiffeomorphAt_liftRightTranslation_of_surjective_one
    (hι ▸ h.contMDiff_coe_crossSection hreg hn) (by
      rw [hι]
      exact hD.surjective_mfderiv_smul_coe_crossSection h hB hσn U hp hn y) ?_ g
  -- `dim Y = dim M - dim 𝔪`, `dim G = dim T + dim 𝔪` and `dim FT = dim T`.
  have h₁ := hσn.finrank_orthogonal_map_eval_add_finrank (h.momentCocycle_eq_zero (y : M))
    (hD.forall_eq_zero_of_forall_apply_lie_eq_zero hB' hp y y.property.1 y.property.2)
  have h₂ := Submodule.finrank_add_eq_of_isCompl (hD.isCompl_iSup hB' hα)
  have h₃ : finrank ℝ t = finrank ℝ (lieSubalgebraOfSubgroup (I := I) T) := by
    subst ht
    exact LinearEquiv.finrank_map_eq _ _
  -- `GroupLieAlgebra I G` is by definition the tangent space at `1`, which is the model space `E`.
  have h₄ : finrank ℝ (GroupLieAlgebra I G) = finrank ℝ E := rfl
  rw [Module.finrank_fin_fun]
  omega

include hσn in
/-- **The saturation of the principal cross-section is `G ×_T Y`.** Let `T` be a maximal torus of
the compact connected Lie group `G`, and let `Y` be the cross-section `{x ∈ U | μ x ∈ 𝔪°}` of a
`T`-invariant open set `U` which is exactly the principal cross-section: its points are those `x`
with `μ x = B p` for a point `p` of the open Weyl chamber `C°` of `X`. With the submanifold
structure of `Y` and a Lie group structure on `T` modelled on `FT`, of dimension `dim T`, for which
`T` acts smoothly on `G`, the action map `[g, y] ↦ g • y` is a diffeomorphism from `G ×_T Y` onto
the open set `μ₊⁻¹(C°)` of points whose chamber map lies in `C°`. Such a `U` exists by
`TauCeti.IsRootPlaneDecomposition.exists_opens_forall_mem_crossSection_iff`. -/
theorem exists_diffeomorph_crossSection [CompactSpace G] [ConnectedSpace G]
    (hT : IsMaximalTorus T) (hF : ∀ i, finrank ℝ (F i) = 2) {X : t} (hX : ∀ i, α i X ≠ 0)
    (hUY : ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator → ∃ p ∈ openChamber α X, μ x = B p)
    (hUc : ∀ x, ∀ p ∈ openChamber α X, μ x = B p → x ∈ U)
    (hFT : finrank ℝ FT = finrank ℝ (lieSubalgebraOfSubgroup (I := I) T)) :
    letI := h.crossSectionChartedSpace
      (hD.forall_surjective_dualRestrict_comp_differential_of_mem_openChamber h hB hσn U hUY) hn
    letI := h.isManifold_crossSection
      (hD.forall_surjective_dualRestrict_comp_differential_of_mem_openChamber h hB hσn U hUY) hn
    letI := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) h.apply_smul
      U hU
    letI := hD.contMDiffSMul_crossSection h hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) U hU
      (hD.forall_surjective_dualRestrict_comp_differential_of_mem_openChamber h hB hσn U hUY) hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I' := 𝓘(ℝ, FT)) (I := I) T)
    letI := rightTranslationChartedSpace T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}
      I 𝓘(ℝ, Fin n → ℝ) FT
    ∃ (V : TopologicalSpace.Opens M)
      (Φ : BalancedProduct T T.RightTranslation
          {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} ≃ₘ⟮
        𝓘(ℝ, ProperSMul.QuotientModelSpace FT (E × (Fin n → ℝ))), I'⟯ V),
      (V : Set M) = {x | ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈
          openChamber α X} ∧
        ∀ (g : G) (y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}),
          (Φ (BalancedProduct.mk T (T.toRightTranslation g) y) : M) = g • (y : M) := by
  set hreg := hD.forall_surjective_dualRestrict_comp_differential_of_mem_openChamber h hB hσn U hUY
  have hα := ne_zero_of_forall_apply_ne_zero hX
  have hp (x) (hx : x ∈ U) (hxμ : μ x ∈ (⨆ i, F i).dualAnnihilator) :
      ∃ p : t, μ x = B p ∧ ∀ i, α i p ≠ 0 :=
    (hUY x hx hxμ).imp fun _ hp ↦ ⟨hp.2, apply_ne_zero_of_mem_openChamber hp.1⟩
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := hD.crossSectionMulAction hB hsep ht hα h.apply_smul U hU
  have := hD.contMDiffSMul_crossSection h hB hsep ht hα U hU hreg hn
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I' := 𝓘(ℝ, FT)) (I := I) T)
  let := rightTranslationChartedSpace T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}
    I 𝓘(ℝ, Fin n → ℝ) FT
  have hf := hD.isLocalDiffeomorph_liftRightTranslation_crossSectionSubtype h hB hsep ht hα hσn U
    hU hp hn hFT
  have hinj := hD.injective_liftRightTranslation_crossSectionSubtype hT hB hsep hF ht hX
    h.apply_smul U hU hUY
  refine ⟨hf.image, hf.diffeomorphOfInjective hinj, ?_, fun g y ↦ ?_⟩
  · rw [← hD.range_liftRightTranslation_crossSectionSubtype hT hB hsep hF ht hX h.apply_smul U hU
      hUY hUc]
    exact hf.image_coe
  · rw [IsLocalDiffeomorph.coe_diffeomorphOfInjective_apply, liftRightTranslation_mk,
      coe_crossSectionSubtype]

end LocalDiffeomorph

end TauCeti.IsRootPlaneDecomposition
