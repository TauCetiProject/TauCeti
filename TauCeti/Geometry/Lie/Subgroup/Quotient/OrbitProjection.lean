/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.GroupAction.ExtDeriv
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
public import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Orbit spaces of a closed subgroup over those of the ambient group

Let a finite-dimensional Lie group `G` act smoothly, freely and properly on a boundaryless
manifold `M`, and let `K` be a closed subgroup of `G`. Then `K` acts freely and properly too, and
the orbit spaces `M ⧸ K` and `M ⧸ G` are smooth manifolds
(`Subgroup.orbitRelQuotientChartedSpaceOfIsClosed`, `ProperSMul.orbitRelQuotientChartedSpace`).
This file relates them.

* **The projection.** The map `M ⧸ K → M ⧸ G`, `[x] ↦ [x]` (`Subgroup.orbitRelQuotientProj`),
  is a submersion (`Subgroup.isSubmersion_orbitRelQuotientProj`), since composed with the
  submersion `ρ_K : M → M ⧸ K` it is the orbit projection of `G`. Its fibres are the images of the
  `G`-orbits, and its vertical tangent vectors at `ρ_K x` are the images under `dρ_K` of the orbit
  directions `ξ_M(x)` of `G`
  (`Subgroup.ker_mfderiv_orbitRelQuotientProj`).
* **Descending exterior derivatives.** A one-form `α` on `M` that is invariant under `K` and pairs
  every fundamental vector field of `G` with a constant, `α(ξ_M) = a(ξ)`, has `dα = ρ_K^* β` for a
  unique two-form `β` on `M ⧸ K`, which is closed
  (`Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`,
  `Subgroup.isClosed_of_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`). Only the `K`-invariance is
  used: `dα` vanishes on the orbit directions of `K`, while along the orbits of `G` it is
  `dα(ξ_M, η_M) = a ⁅ξ, η⁆`
  (`TauCeti.mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField`), so it need not
  descend to `M ⧸ G`. Accordingly, on the images `dρ_K(ξ_M)` of the fundamental vector fields,
  which span the tangent spaces of the fibres of `M ⧸ K → M ⧸ G`, the descended form is
  `β(dρ_K(ξ_M), dρ_K(η_M)) = a ⁅ξ, η⁆`
  (`Subgroup.eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField`).

For the cotangent moment map of a free proper action on `M = Q` and the coadjoint stabilizer
`K = G_c` of a value `c`, the space `Q ⧸ G_c` is the orbit bundle of cotangent reduction, fibred
over `Q ⧸ G` by copies of the coadjoint orbit of `c`.

## Main definitions

* `Subgroup.orbitRelQuotientProj G M K`: the projection `M ⧸ K → M ⧸ G`.

## Main results

* `Subgroup.isSubmersion_orbitRelQuotientProj`, `Subgroup.ker_mfderiv_orbitRelQuotientProj`: the
  projection `M ⧸ K → M ⧸ G` is a submersion whose vertical vectors are the images of the orbit
  directions of `G`.
* `Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`,
  `Subgroup.isClosed_of_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`: descent of `dα` to `M ⧸ K`.
* `Subgroup.eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField`: along the fibres of
  `M ⧸ K → M ⧸ G`, the descended form is `a ⁅ξ, η⁆` on the images of `ξ_M` and `η_M`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Theorem 21.10 (the quotient manifold theorem) and Theorem 4.29
  (smooth maps out of the target of a surjective submersion).
-/

public section

noncomputable section

open Function Manifold TauCeti
open scoped ContDiff Manifold

namespace Subgroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]
  {K : Subgroup G} [hK : IsClosed (K : Set G)]

/-! ### The projection `M ⧸ K → M ⧸ G` -/

variable (G M K) in
/-- **The projection** `M ⧸ K → M ⧸ G`, `[x] ↦ [x]`, from the orbits of a subgroup `K` to those
of `G`. Its fibres are the images of the `G`-orbits. -/
def orbitRelQuotientProj : MulAction.orbitRel.Quotient K M → MulAction.orbitRel.Quotient G M :=
  TauCeti.MulAction.orbitRelQuotientLift (Quotient.mk (MulAction.orbitRel G M)) fun g x ↦
    Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit x (g : G)))

omit [TopologicalSpace G] [LieGroup I ∞ G] [TopologicalSpace M] [IsManifold I' ∞ M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M] hK in
/-- The projection `M ⧸ K → M ⧸ G` sends the `K`-orbit of `x` to its `G`-orbit. -/
@[simp]
theorem orbitRelQuotientProj_mk (x : M) :
    orbitRelQuotientProj G M K (Quotient.mk _ x) = Quotient.mk _ x :=
  TauCeti.MulAction.orbitRelQuotientLift_mk x

omit [TopologicalSpace G] [LieGroup I ∞ G] [TopologicalSpace M] [IsManifold I' ∞ M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M] hK in
/-- The projection `M ⧸ K → M ⧸ G` composed with the orbit projection of `K` is the orbit
projection of `G`. -/
@[simp]
theorem orbitRelQuotientProj_comp_mk :
    orbitRelQuotientProj G M K ∘ Quotient.mk (MulAction.orbitRel K M) =
      Quotient.mk (MulAction.orbitRel G M) :=
  TauCeti.MulAction.orbitRelQuotientLift_comp_mk

/-- **The projection `M ⧸ K → M ⧸ G` is a submersion**: composed with the orbit projection of `K`
it is the orbit projection of `G`, which is a submersion. -/
theorem isSubmersion_orbitRelQuotientProj :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    IsSubmersion
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
      𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞ (orbitRelQuotientProj G M K) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
  have hρK := isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK
  -- Composed with the submersion `ρ_K`, the projection is the orbit projection of `G`.
  have hρ : IsSubmersion I' 𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (orbitRelQuotientProj G M K ∘ Quotient.mk _) := by
    rw [orbitRelQuotientProj_comp_mk]
    exact ProperSMul.isSubmersion_quotientMk
  exact IsSubmersion.of_comp hρ hρK.contMDiff Quotient.mk_surjective
    ((hρK.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 hρ.contMDiff) (by simp)

/-- **The vertical vectors of `M ⧸ K → M ⧸ G` are the images of the orbit directions.** At
`ρ_K x`, the kernel of the differential of the projection is the image under `dρ_K` of the orbit
tangent space `𝔤 · x` of `G`. -/
theorem ker_mfderiv_orbitRelQuotientProj (x : M) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    (mfderiv
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        𝓘(ℝ, ProperSMul.QuotientModelSpace E E') (orbitRelQuotientProj G M K)
        (Quotient.mk _ x)).ker =
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x).map
        (mfderiv I' 𝓘(ℝ,
          ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
          (Quotient.mk (MulAction.orbitRel K M)) x :
          TangentSpace I' x →ₗ[ℝ] TangentSpace 𝓘(ℝ,
            ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
            (Quotient.mk _ x)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have hρK := isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK
  have hσ := (isSubmersion_orbitRelQuotientProj (I := I) (I' := I') (M := M) (K := K)).contMDiff
  -- By the chain rule `dρ = dσ ∘ dρ_K`; the kernel of `dρ` is the orbit tangent space of `G`, and
  -- `dρ_K` is onto.
  have hcomp (v : TangentSpace I' x) :
      mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace E E') (Quotient.mk (MulAction.orbitRel G M)) x
          v =
        mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace
            (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
          𝓘(ℝ, ProperSMul.QuotientModelSpace E E') (orbitRelQuotientProj G M K) (Quotient.mk _ x)
          (mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace
            (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
            (Quotient.mk (MulAction.orbitRel K M)) x v) := by
    rw [← orbitRelQuotientProj_comp_mk (K := K)]
    exact mfderiv_comp_apply x (hσ.mdifferentiableAt (by simp))
      (hρK.contMDiff.mdifferentiableAt (by simp)) v
  have hker (v : TangentSpace I' x) :
      v ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x ↔
        mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace E E') (Quotient.mk (MulAction.orbitRel G M))
          x v = 0 := by
    rw [← ProperSMul.ker_mfderiv_quotientMk (I := I) (G := G) (I' := I') (M := M) x]
    exact LinearMap.mem_ker
  ext w
  rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hw
    obtain ⟨v, rfl⟩ := hρK.surjective_mfderiv (by simp) x w
    exact ⟨v, (hker v).2 ((hcomp v).trans hw), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (hcomp v).symm.trans ((hker v).1 hv)

/-! ### Descending exterior derivatives to `M ⧸ K` -/

/-- **`dα` vanishes on the vertical vectors of `ρ_K`.** For a one-form `α` invariant under the
closed subgroup `K` and pairing every fundamental vector field of `G` with a constant,
`dα_x(v₀, v₁) = 0` as soon as one `v_j` is killed by the differential of `ρ_K : M → M ⧸ K`: such a
`v_j` is an orbit direction of `K`, on which `dα` vanishes by Cartan's formula. -/
private theorem mextDerivₗ_apply_eq_zero_of_mfderiv_orbitRelQuotientMk_eq_zero
    {α : SmoothForm I' M ℝ 1} {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g ∈ K, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = a ξ) (x : M)
    (v : Fin 2 → TangentSpace I' x) (j : Fin 2) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    mfderiv I' 𝓘(ℝ,
        ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        (Quotient.mk (MulAction.orbitRel K M)) x (v j) = 0 →
      (mextDerivₗ I' 1 α).val x v = 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  intro hj
  -- The fundamental vector fields of `K` are those of `G`, along the differential of `K → G`, so
  -- `α` pairs them with the restriction of `a`.
  have hαK (y : M) (ζ : GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
      K) :
      α.val y ![fundamentalVectorField I' ζ y] = a.comp (K.subtype.groupLieAlgebraMap
        𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I).toLinearMap ζ := by
    rw [← MonoidHom.fundamentalVectorField_groupLieAlgebraMap (I := I) K.subtype
      (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun k x ↦ Subgroup.smul_def k x) ζ, hα]
    simp
  have hαinvK (g : K) : SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul
        (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)) g) α = α :=
    hαinv g g.property
  -- The vertical vector `v j` is an orbit direction `ζ_M(x)` of `K`.
  have hj' : v j ∈ (InfinitesimalAction.fundamental
      𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) K I' M).orbitTangent x := by
    rw [← ker_mfderiv_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK x]
    exact hj
  obtain ⟨ζ, hζ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hj'
  rw [InfinitesimalAction.fundamental_apply] at hζ
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, ← SmoothBundleForm.eval₂_apply]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [← hζ, SmoothBundleForm.eval₂_apply]
    exact mextDerivₗ_apply_fundamentalVectorField_eq_zero hαinvK hαK ζ x (v 1)
  · rw [SmoothBundleForm.eval₂_swap, ← hζ, SmoothBundleForm.eval₂_apply,
      mextDerivₗ_apply_fundamentalVectorField_eq_zero hαinvK hαK ζ x (v 0), neg_zero]

/-- **Descent of the exterior derivative to the orbit space of a closed subgroup.** Let `α` be a
one-form on `M` invariant under the closed subgroup `K` and pairing every fundamental vector field
of `G` with a constant, `α(ξ_M) = a(ξ)`. Then `dα` is the pullback along the orbit projection
`ρ_K : M → M ⧸ K` of a unique two-form on `M ⧸ K`. -/
theorem existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ {α : SmoothForm I' M ℝ 1}
    {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g ∈ K, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = a ξ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    haveI := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
    ∃! β : SmoothForm 𝓘(ℝ,
        ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        (MulAction.orbitRel.Quotient K M) ℝ 2,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
          β =
        mextDerivₗ I' 1 α := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
  have hπ := isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK
  -- `dα` is invariant under `K`, and vanishes on the vertical vectors of `ρ_K`.
  have hbasic : RoughForm.IsBasic (V := ℝ)
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
      (Quotient.mk (MulAction.orbitRel K M)) (mextDerivₗ I' 1 α).val := by
    refine RoughForm.isBasic_of_mpullback_eq (σ := fun g : K ↦ ((g : G) • ·))
      (hπ.contMDiff.mdifferentiable (by simp))
      (fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (n := ∞)
        (g : G)).mdifferentiable (by simp))
      (fun g ↦ funext fun x ↦ Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit _ g)))
      (fun x y hxy ↦ .inr
        (MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hxy.symm))))
      (mextDerivₗ_apply_eq_zero_of_mfderiv_orbitRelQuotientMk_eq_zero hαinv hα) fun g ↦ ?_
    have h : SmoothForm.mpullback (fun x : M ↦ (g : G) • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) (g : G)) (mextDerivₗ I' 1 α) =
          mextDerivₗ I' 1 α := by
      rw [← SmoothForm.mextDerivₗ_mpullback, hαinv g g.property]
    simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val h
  exact ⟨SmoothForm.descendedForm hπ Quotient.mk_surjective _ hbasic,
    SmoothForm.mpullback_descendedForm, fun β hβ ↦ SmoothForm.eq_descendedForm_iff.2 hβ⟩

/-- **The descended exterior derivative is closed.** A two-form on `M ⧸ K` whose pullback along the
orbit projection is the exact form `dα` is closed. -/
theorem isClosed_of_mpullback_orbitRelQuotientMk_eq_mextDerivₗ {α : SmoothForm I' M ℝ 1} :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    haveI := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
    ∀ {β : SmoothForm 𝓘(ℝ,
        ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        (MulAction.orbitRel.Quotient K M) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
          β =
        mextDerivₗ I' 1 α →
      β.IsClosed := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
  intro β hβ
  rw [← (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M)
    hK).isClosed_mpullback_iff Quotient.mk_surjective, hβ]
  exact SmoothForm.isClosed_mextDerivₗ α

/-- **The descended exterior derivative along the fibres of `M ⧸ K → M ⧸ G`.** Let `α` pair every
fundamental vector field of `G` with a constant, `α(ζ_M) = a(ζ)`, and let `β` be a two-form on
`M ⧸ K` with `ρ_K^* β = dα`. At `ρ_K x`, on the images of the fundamental vector fields, which span
the tangent spaces of the fibres of `M ⧸ K → M ⧸ G`,
`β(dρ_K(ξ_M), dρ_K(η_M)) = a ⁅ξ, η⁆`. -/
theorem eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField {α : SmoothForm I' M ℝ 1}
    {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = a ξ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    haveI := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
    ∀ {β : SmoothForm 𝓘(ℝ,
        ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        (MulAction.orbitRel.Quotient K M) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
          β =
        mextDerivₗ I' 1 α →
      ∀ (x : M) (ξ η : GroupLieAlgebra I G),
        β.eval₂ (Quotient.mk _ x)
            (mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace
              (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E') (Quotient.mk _) x
              (fundamentalVectorField I' ξ x))
            (mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace
              (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E') (Quotient.mk _) x
              (fundamentalVectorField I' η x)) =
          a ⁅ξ, η⁆ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
  intro β hβ x ξ η
  rw [← SmoothForm.eval₂_mpullback _
    (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff, hβ,
    SmoothBundleForm.eval₂_apply]
  exact mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField hα ξ η x

end Subgroup
