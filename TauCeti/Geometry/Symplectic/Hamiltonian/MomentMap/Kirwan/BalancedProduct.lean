/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.TorusAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Theorem
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.GroupAction.Slice.Tube
import TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice

/-!
# The principal cross-section: `G ×_T Y ≅ μ₊⁻¹(C°)`

Let `T` be a maximal torus of a compact connected Lie group `G`, let `B` be an `Ad`-invariant form
with trivial left radical on `𝔤`, and let `𝔤 = t + Σ F_i` be a root-plane decomposition over the
image `t` of the Lie algebra of `T`, with roots `α_i` and `𝔪 = ⨆ i, F_i`. Fix `X ∈ t` at which no
root vanishes, with open Weyl chamber `C°`. Let `G` act smoothly on a manifold `M` with a
nondegenerate two-form `σ` and a coadjoint-equivariant moment map `μ`, and let `μ₊` be the chamber
map (`TauCeti.IsRootPlaneDecomposition.chamberMap`).

For a `T`-invariant open set `U` on which `μ₊` takes values in `C°`, the cross-section
`Y = {x ∈ U | μ(x) ∈ 𝔪°}` is a manifold on which `T` acts smoothly
(`TauCeti.IsRootPlaneDecomposition.contMDiffSMul_crossSection`). This file compares the balanced
product `G ×_T Y` with `M` through the action map `[g, y] ↦ g • y`
(`TauCeti.BalancedProduct.liftRightTranslation`).

* **The action map is a local diffeomorphism**
  (`TauCeti.IsRootPlaneDecomposition.isLocalDiffeomorph_liftRightTranslation_crossSection`). Its
  differential at `[1, y]` is `(ξ, v) ↦ ξ_M(y) + v` on `𝔤 × T_y Y`. The orbit directions
  `𝔪 · y` form a symplectic subspace whose `σ`-orthogonal is `T_y Y`, so the differential is onto;
  and `dim 𝔤 = dim t + dim 𝔪` (`TauCeti.IsRootPlaneDecomposition.isCompl_iSup`) makes the
  dimensions of `G ×_T Y` and `M` agree.
* **On the principal part it is injective.** Every point of `Y` has `μ(y) = B p` with `p` regular,
  but `p` need not lie in `C°` itself: it lies in some open Weyl chamber, and the Weyl group moves
  it to `C°`. The points with `p ∈ C°` form an open subset `Y₊` of `Y`
  (`TauCeti.IsRootPlaneDecomposition.isOpen_setOf_exists_mem_openChamber_apply_eq`), the principal
  cross-section `Y₊ = μ⁻¹(B(C°)) ∩ U`. On `G ×_T Y₊` the action map is injective
  (`TauCeti.IsRootPlaneDecomposition.injOn_liftRightTranslation_crossSection`), because an element
  of `G` carrying a point of `Y₊` to a point of `Y₊` lies in `T`
  (`TauCeti.IsRootPlaneDecomposition.inv_mul_mem_torus_of_smul_eq_smul`).
* **The identification.** The action map is therefore a `G`-equivariant diffeomorphism from
  `G ×_T Y₊` onto the saturation `G • Y₊`
  (`TauCeti.IsRootPlaneDecomposition.exists_partialDiffeomorph_liftRightTranslation_crossSection`).
  For `U = μ₊⁻¹(C°)`, which is open since `μ` is continuous
  (`TauCeti.SmoothTwoForm.IsMomentMap.continuous`,
  `TauCeti.IsRootPlaneDecomposition.isOpen_setOf_chamberMap_mem_openChamber`), the saturation
  `G • Y₊` is `μ₊⁻¹(C°)` itself
  (`TauCeti.IsRootPlaneDecomposition.setOf_exists_smul_crossSection_eq`).

So every point of `M` over the open chamber has a `G`-invariant neighbourhood diffeomorphic to
`G ×_T W` for an open subset `W` of the principal cross-section, on which the torus action is
Hamiltonian when `T` preserves `σ`
(`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`). This is how Kirwan's
convexity theorem over the open chamber is reduced to the torus action on the principal
cross-section.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `isLocalDiffeomorph_liftRightTranslation_crossSection`: `[g, y] ↦ g • y` is a local
  diffeomorphism `G ×_T Y → M`.
* `isOpen_setOf_exists_mem_openChamber_apply_eq`: the principal part `Y₊` of `Y` is open.
* `injOn_liftRightTranslation_crossSection`: the action map is injective on `G ×_T Y₊`.
* `exists_partialDiffeomorph_liftRightTranslation_crossSection`: the `G`-equivariant
  diffeomorphism `G ×_T Y₊ ≅ G • Y₊`.
* `setOf_exists_smul_crossSection_eq`: for `U ⊇ μ₊⁻¹(C°)`, `G • Y₊ = μ₊⁻¹(C°)`.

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

open Lie BalancedProduct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}

/-! ### The inclusion of the cross-section -/

section Inclusion

variable {M : Type*} [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (hD : IsRootPlaneDecomposition B t α F J)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) (hsep : B.SeparatingLeft)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  (hα : ∀ i, α i ≠ 0)
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
  (U : Set M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)

/-- **The inclusion of a cross-section**, as a `T`-equivariant map from the cross-section
`{x ∈ U | μ(x) ∈ 𝔪°}` of a `T`-invariant set `U`, with the action of
`TauCeti.IsRootPlaneDecomposition.crossSectionMulAction`, into `M`. -/
def crossSectionSubtypeVal :
    letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
    {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} →ₑ[((↑) : T → G)] M :=
  letI := hD.crossSectionMulAction hB hsep ht hα hμ U hU
  { toFun := Subtype.val
    map_smul' := hD.coe_smul_crossSection hB hsep ht hα hμ U hU }

/-- The inclusion of a cross-section is `Subtype.val`. -/
@[simp]
theorem coe_crossSectionSubtypeVal :
    ⇑(hD.crossSectionSubtypeVal hB hsep ht hα hμ U hU) = Subtype.val :=
  (rfl)

end Inclusion

/-! ### The principal part of the cross-section -/

section Principal

variable [CompactSpace G] [ConnectedSpace G] {M : Type*} [MulAction G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (hD : IsRootPlaneDecomposition B t α F J)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
  (U : Set M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)

include hT hF hX in
/-- **The action map is injective on the principal part.** On the classes `[g, y]` of the
balanced product `G ×_T Y` of the cross-section `Y = {x ∈ U | μ(x) ∈ 𝔪°}` with `μ(y) = B p` for a
point `p` of the open Weyl chamber, the action map `[g, y] ↦ g • y` is injective: if
`g • y = g' • y'`, then `g'⁻¹ g ∈ T`
(`TauCeti.IsRootPlaneDecomposition.inv_mul_mem_torus_of_smul_eq_smul`), so `[g, y] = [g', y']`. -/
theorem injOn_liftRightTranslation_crossSection :
    letI := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
    InjOn (liftRightTranslation (hD.crossSectionSubtypeVal hB hsep ht
        (ne_zero_of_forall_apply_ne_zero hX) hμ U hU))
      {q | ∃ g, ∃ z ∈ {z : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} |
        ∃ p ∈ openChamber α X, μ z = B p},
          q = BalancedProduct.mk T (T.toRightTranslation g) z} := by
  let _ := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
  rintro _ ⟨g, z, ⟨p, hp, hz⟩, rfl⟩ _ ⟨g', z', ⟨p', hp', hz'⟩, rfl⟩ heq
  simp only [liftRightTranslation_mk, coe_crossSectionSubtypeVal] at heq
  have hk := hD.inv_mul_mem_torus_of_smul_eq_smul hT hB hsep hF ht hX hμ hp hp' hz hz' heq
  rw [mk_toRightTranslation_eq_mk_toRightTranslation_iff]
  refine ⟨⟨g'⁻¹ * g, hk⟩⁻¹, by simp, Subtype.ext ?_⟩
  rw [coe_smul_crossSection]
  simp [mul_smul, ← heq]

include hT hF hX hμ in
/-- **The image of the principal part is the saturation.** If `U` contains every point whose
chamber map lies in the open Weyl chamber, then the translates `g • y` of the points `y` of the
cross-section `{x ∈ U | μ(x) ∈ 𝔪°}` with `μ(y) = B p` for some `p` in the open chamber are
exactly the points of `μ₊⁻¹(C°)`. -/
theorem setOf_exists_smul_crossSection_eq
    (hUsup : ∀ x, ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈
      openChamber α X → x ∈ U) :
    {x | ∃ g : G, ∃ z ∈ {z : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} |
        ∃ p ∈ openChamber α X, μ z = B p}, x = g • (z : M)} =
      {x | ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈
        openChamber α X} := by
  ext x
  constructor
  · rintro ⟨g, z, ⟨p, hp, hz⟩, rfl⟩
    rw [mem_ofPred_eq, hD.chamberMap_smul hT hB hsep hF ht hX hμ,
      hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX (openChamber_subset_closedChamber hp) hz]
    exact hp
  · intro hx
    obtain ⟨g, q, hq, hgx⟩ := (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX hμ).mp hx
    have hgxU : g • x ∈ U := hUsup _ <| by
      rw [hD.chamberMap_smul hT hB hsep hF ht hX hμ]
      exact hx
    refine ⟨g⁻¹, ⟨g • x, hgxU, hgx ▸ hD.apply_mem_dualAnnihilator
      (lieInvariant_of_isInvariantForm_adjointRepresentation hB)
      (ne_zero_of_forall_apply_ne_zero hX) q⟩, ⟨q, hq, hgx⟩, (inv_smul_smul g x).symm⟩

end Principal

/-! ### The principal part of the cross-section is open -/

section Open

variable {M : Type*} [TopologicalSpace M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))]

omit [I.Boundaryless] [T2Space G] in
/-- **The principal part of a cross-section is open.** For a continuous `μ`, the points `y` of the
cross-section `{x ∈ U | μ(x) ∈ 𝔪°}` with `μ(y) = B p` for some `p` in the open Weyl chamber form
an open subset of the cross-section: since `B` is injective, `p` is a continuous function of
`μ(y)`. -/
theorem isOpen_setOf_exists_mem_openChamber_apply_eq (hD : IsRootPlaneDecomposition B t α F J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) {X : t} (hX : ∀ i, α i X ≠ 0) (hμc : Continuous μ) (U : Set M) :
    IsOpen {z : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} |
      ∃ p ∈ openChamber α X, μ z = B p} := by
  have hBl := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  have hα := ne_zero_of_forall_apply_ne_zero hX
  -- A left inverse `L` of `B` recovers `p` from `μ(y) = B p`.
  obtain ⟨L, hL⟩ := B.exists_leftInverse_of_injective
    (LinearMap.separatingLeft_iff_ker_eq_bot.mp hsep)
  have hLB (p : t) : L (B p) = p := by
    rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
  have hmem (z : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) : L (μ z) ∈ t := by
    obtain ⟨p, hp⟩ := hD.exists_eq_of_mem_dualAnnihilator hBl hsep hα z.property.2
    rw [hp, hLB]
    exact p.property
  have hcont : Continuous fun z : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} ↦
      (⟨L (μ z), hmem z⟩ : t) :=
    ((IsModuleTopology.continuous_of_linearMap L).comp
      (hμc.comp continuous_subtypeVal)).subtype_mk _
  convert (isOpen_openChamber (x₀ := X)
    fun i ↦ LinearMap.continuous_of_finiteDimensional (α i)).preimage hcont using 1
  ext z
  have key (p : t) (hp : μ z = B p) : (⟨L (μ z), hmem z⟩ : t) = p :=
    Subtype.ext ((congrArg L hp).trans (hLB p))
  constructor
  · rintro ⟨p, hp, hz⟩
    rw [mem_preimage, key p hz]
    exact hp
  · intro hz
    obtain ⟨p, hp⟩ := hD.exists_eq_of_mem_dualAnnihilator hBl hsep hα z.property.2
    rw [mem_preimage, key p hp] at hz
    exact ⟨p, hz, hp⟩

end Open

/-! ### The action map of the balanced product -/

section ActionMap

variable [CompleteSpace E] [CompactSpace G] [ConnectedSpace G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {ET : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [ChartedSpace ET T] [LieGroup 𝓘(ℝ, ET) ∞ T] [ContMDiffSMul 𝓘(ℝ, ET) I ∞ T G]
  (h : σ.IsEquivariantMomentMap μ) (hD : IsRootPlaneDecomposition B t α F J)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0) (hσn : σ.IsNondegenerate) (U : TopologicalSpace.Opens M)
  (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)
  (hUc : ∀ x ∈ U,
    ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X)
  {n : ℕ} (hn : finrank ℝ E' - finrank ℝ (⨆ i, F i : Submodule ℝ (GroupLieAlgebra I G)) = n)

include hσn in
/-- **The action map `G ×_T Y → M` is a local diffeomorphism.** Let `U` be a `T`-invariant open
set on which the chamber map takes values in the open Weyl chamber, let `Y = {x ∈ U | μ(x) ∈ 𝔪°}`
be its cross-section, with the manifold structure of
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace` and the action of `T`, and give `T` a
Lie group structure acting smoothly on `G` whose model has dimension `dim t`, such as its
closed-subgroup structure. Then the action map `[g, y] ↦ g • y` of the balanced product `G ×_T Y`
is a local diffeomorphism into `M`. -/
theorem isLocalDiffeomorph_liftRightTranslation_crossSection
    (hTF : finrank ℝ ET = finrank ℝ t) :
    letI := h.crossSectionChartedSpace
      (hD.forall_surjective_dualRestrict_comp_differential_of_chamberMap h hT hB hsep hF ht hX hσn
        U hUc) hn
    haveI := h.isManifold_crossSection
      (hD.forall_surjective_dualRestrict_comp_differential_of_chamberMap h hT hB hsep hF ht hX hσn
        U hUc) hn
    letI := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) h.apply_smul
      U hU
    haveI := hD.contMDiffSMul_crossSection h hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) U hU
      (hD.forall_surjective_dualRestrict_comp_differential_of_chamberMap h hT hB hsep hF ht hX hσn
        U hUc) hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, ET)) (n := ∞) T)
    haveI : IsClosed (T : Set G) := hT.isTorus.isClosed
    letI := rightTranslationChartedSpace T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}
      I 𝓘(ℝ, Fin n → ℝ) ET
    IsLocalDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace ET (E × (Fin n → ℝ))) I' ∞
      (liftRightTranslation (hD.crossSectionSubtypeVal hB hsep ht
        (ne_zero_of_forall_apply_ne_zero hX) h.apply_smul U hU)) := by
  have hα := ne_zero_of_forall_apply_ne_zero hX
  have hreg := hD.forall_surjective_dualRestrict_comp_differential_of_chamberMap h hT hB hsep hF
    ht hX hσn U hUc
  let _ := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let _ := hD.crossSectionMulAction hB hsep ht hα h.apply_smul U hU
  have := hD.contMDiffSMul_crossSection h hB hsep ht hα U hU hreg hn
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, ET)) (n := ∞) T)
  have : IsClosed (T : Set G) := hT.isTorus.isClosed
  let _ := rightTranslationChartedSpace T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}
    I 𝓘(ℝ, Fin n → ℝ) ET
  set ι := hD.crossSectionSubtypeVal hB hsep ht hα h.apply_smul U hU
  have hι : ContMDiff 𝓘(ℝ, Fin n → ℝ) I' ∞ ι := by
    rw [coe_crossSectionSubtypeVal]
    exact h.contMDiff_coe_crossSection hreg hn
  intro q
  induction q using induction_on_toRightTranslation with
  | h g z => ?_
  have hc := h.momentCocycle_eq_zero z
  -- At `z`, `μ z = B p` with `p` regular, so the Kirillov form of `μ z` is nondegenerate on `𝔪`.
  have hS := hD.forall_eq_zero_of_forall_apply_lie_eq_zero
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) (q := (· ∈ U))
    (fun x hx hxμ ↦ hD.exists_eq_and_forall_apply_ne_zero_of_chamberMap hT hB hsep hF ht hX
      (hUc x hx) hxμ) z z.property.1 z.property.2
  -- The dimensions: `dim 𝔤 = dim t + dim 𝔪`, and `dim Y = dim M - dim 𝔪` with `dim 𝔪 ≤ dim M`.
  have hdim : finrank ℝ E + finrank ℝ (Fin n → ℝ) = finrank ℝ E' + finrank ℝ ET := by
    have hg := Submodule.finrank_add_eq_of_isCompl
      (hD.isCompl_iSup (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep hX)
    have hK := hσn.finrank_orthogonal_map_eval_add_finrank hc hS
    have hE : finrank ℝ (GroupLieAlgebra I G) = finrank ℝ E := rfl
    rw [Module.finrank_fin_fun]
    omega
  -- The differential at `(1, z)` is `(ξ, v) ↦ ξ_M(z) + v`, and `T_z M = 𝔪 · z ⊕ T_z Y`.
  have hsurj : Surjective (mfderiv (I.prod 𝓘(ℝ, Fin n → ℝ)) I'
      (fun p : G × {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} ↦ p.1 • ι p.2) (1, z)) := by
    intro (w : TangentSpace I' (z : M))
    have hw : w ∈
        (⨆ i, F i).map ((InfinitesimalAction.fundamental I G I' M).eval z) ⊔
          (hσn.symplecticFormAt z).orthogonal
            ((⨆ i, F i).map ((InfinitesimalAction.fundamental I G I' M).eval z)) := by
      rw [(hσn.isCompl_map_eval hc hS).sup_eq_top]
      trivial
    obtain ⟨_, ⟨ξ, -, rfl⟩, _, hv, hw⟩ := Submodule.mem_sup.mp hw
    rw [← h.range_mfderiv_coe_crossSection_eq_orthogonal hreg hn hσn z] at hv
    obtain ⟨v, rfl⟩ := hv
    refine ⟨(ξ, v), (mfderiv_smul_slice_apply (hι.mdifferentiableAt (by simp)) ξ v).trans ?_⟩
    rw [← hw, InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply]
    -- `ι` is `Subtype.val`, so its differential is that of the inclusion of the cross-section.
    rfl
  exact isLocalDiffeomorphAt_liftRightTranslation_of_surjective_one hι hsurj hdim g

include hσn in
/-- **The principal cross-section: `G ×_T Y₊ ≅ G • Y₊`.** Let `U` be a `T`-invariant open set on
which the chamber map takes values in the open Weyl chamber, with nonempty cross-section
`Y = {x ∈ U | μ(x) ∈ 𝔪°}`, and give `T` a Lie group structure acting smoothly on `G` whose model
has dimension `dim t`, such as its closed-subgroup structure. Let `Y₊` be the open `T`-invariant
set of points `y ∈ Y` with `μ(y) = B p` for some `p` in the open Weyl chamber. Then there is a
partial diffeomorphism `Φ` of `G ×_T Y` into `M` such that

* `Φ` is the action map `[g, y] ↦ g • y`;
* its source is the open subset `G ×_T Y₊` of the classes `[g, y]` with `y ∈ Y₊`;
* its target is the saturation `G • Y₊`;
* its inverse is `G`-equivariant.

When `U` contains every point whose chamber map lies in the open chamber, as `U = μ₊⁻¹(C°)` does,
`G • Y₊` is `μ₊⁻¹(C°)`
(`TauCeti.IsRootPlaneDecomposition.setOf_exists_smul_crossSection_eq`), so that
`[g, y] ↦ g • y` is a `G`-equivariant diffeomorphism `G ×_T Y₊ ≅ μ₊⁻¹(C°)`. The cross-section must
be nonempty because a partial diffeomorphism has an inverse defined on all of `M`. -/
theorem exists_partialDiffeomorph_liftRightTranslation_crossSection
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))]
    [Nonempty {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}]
    (hTF : finrank ℝ ET = finrank ℝ t) :
    letI := h.crossSectionChartedSpace
      (hD.forall_surjective_dualRestrict_comp_differential_of_chamberMap h hT hB hsep hF ht hX hσn
        U hUc) hn
    haveI := h.isManifold_crossSection
      (hD.forall_surjective_dualRestrict_comp_differential_of_chamberMap h hT hB hsep hF ht hX hσn
        U hUc) hn
    letI := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) h.apply_smul
      U hU
    haveI := hD.contMDiffSMul_crossSection h hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) U hU
      (hD.forall_surjective_dualRestrict_comp_differential_of_chamberMap h hT hB hsep hF ht hX hσn
        U hUc) hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, ET)) (n := ∞) T)
    haveI : IsClosed (T : Set G) := hT.isTorus.isClosed
    letI := rightTranslationChartedSpace T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}
      I 𝓘(ℝ, Fin n → ℝ) ET
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace ET (E × (Fin n → ℝ))) I'
        (BalancedProduct T T.RightTranslation
          {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) M ∞,
      ⇑Φ = liftRightTranslation (hD.crossSectionSubtypeVal hB hsep ht
        (ne_zero_of_forall_apply_ne_zero hX) h.apply_smul U hU) ∧
      Φ.source = {q | ∃ g, ∃ z ∈ {z : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} |
        ∃ p ∈ openChamber α X, μ z = B p},
          q = BalancedProduct.mk T (T.toRightTranslation g) z} ∧
      Φ.target = {x | ∃ g : G, ∃ z ∈ {z : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} |
        ∃ p ∈ openChamber α X, μ z = B p}, x = g • (z : M)} ∧
      ∀ g : G, ∀ x ∈ Φ.target, Φ.symm (g • x) = g • Φ.symm x := by
  have hα := ne_zero_of_forall_apply_ne_zero hX
  have hreg := hD.forall_surjective_dualRestrict_comp_differential_of_chamberMap h hT hB hsep hF
    ht hX hσn U hUc
  let _ := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let _ := hD.crossSectionMulAction hB hsep ht hα h.apply_smul U hU
  have := hD.contMDiffSMul_crossSection h hB hsep ht hα U hU hreg hn
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, ET)) (n := ∞) T)
  have : IsClosed (T : Set G) := hT.isTorus.isClosed
  let _ := rightTranslationChartedSpace T {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}
    I 𝓘(ℝ, Fin n → ℝ) ET
  have : Nonempty (BalancedProduct T T.RightTranslation
      {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) :=
    ⟨BalancedProduct.mk T (T.toRightTranslation 1) (Classical.arbitrary _)⟩
  have hV := isOpen_setOf_exists_mem_openChamber_apply_eq hD hB hsep hX h.continuous U
  exact exists_partialDiffeomorph_liftRightTranslation_of_injOn hV
    (hD.injOn_liftRightTranslation_crossSection hT hB hsep hF ht hX h.apply_smul U hU)
    ((hD.isLocalDiffeomorph_liftRightTranslation_crossSection h hT hB hsep hF ht hX hσn U hU hUc
      hn hTF).isLocalDiffeomorphOn _)

end ActionMap

end TauCeti.IsRootPlaneDecomposition
