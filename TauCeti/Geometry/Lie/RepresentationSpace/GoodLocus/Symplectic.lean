/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RepresentationSpace.GoldmanForm
public import TauCeti.Geometry.Lie.RepresentationSpace.GoodLocus.Quotient
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The moduli space of good representations of a surface group is symplectic

Let `Γ` be the fundamental group of the closed orientable surface of genus `g`, let `G` be a compact
connected Lie group with Lie algebra `𝔤`, and let `B` be a nondegenerate symmetric `Ad`-invariant
bilinear form on `𝔤`. The moduli space `Hom(Γ, G)^good / G` of good representations
(`TauCeti.Lie.homGoodModuli`) is a smooth manifold with tangent spaces `H¹(Γ; 𝔤_Ad ρ)`. This file
constructs Goldman's two-form on it (`TauCeti.Lie.homGoodModuliForm`), the form which pairs two
cohomology classes by the cup product and `B`, and proves that it is a symplectic form
(`TauCeti.Lie.isSymplectic_homGoodModuliForm`).

The evaluations `ρ ↦ ρ γ` are smooth on the good locus `Hom(Γ, G)^good`, so this manifold carries
the closed two-form `TauCeti.Lie.goldmanForm` of the tautological family
(`TauCeti.Lie.homGoodLocusForm`). At `ρ` its value on two tangent vectors is the cup product pairing
of the corresponding one-cocycles (`TauCeti.Lie.homGoodLocusForm_apply`). By Poincaré duality for
the cocycles of `Γ` (`Representation.forall_orientableCocyclesPairing_eq_zero_iff`) its null space
at `ρ` is the space of coboundaries, which is the tangent space of the orbit of `ρ` under
conjugation (`TauCeti.Lie.ker_bilinFormAt_homGoodLocusForm`). The form is also invariant under
conjugation. So it is the pullback of a unique two-form on the quotient, and this form is closed and
nondegenerate.

The group `Γ` is given with an isomorphism `e : SurfaceGroup.Orientable g 0 ≃* Γ`, which enters the
form through the orientation of the surface.

## Main definitions

* `TauCeti.Lie.homGoodLocusForm`: Goldman's two-form on the good locus of `Hom(Γ, G)`.
* `TauCeti.Lie.homGoodModuliForm`: Goldman's two-form on the moduli space of good representations.

## Main results

* `TauCeti.Lie.ker_bilinFormAt_homGoodLocusForm`: the null spaces of the form on the good locus are
  the tangent spaces of the orbits.
* `TauCeti.Lie.isSymplectic_homGoodModuliForm`: **the moduli space of good representations is a
  symplectic manifold**.
* `TauCeti.Lie.homGoodModuliForm_apply_homGoodModuliTangentEquiv_symm`: the form pairs cohomology
  classes by the cup product.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225.
* Y. Karshon, *An algebraic proof for the symplectic structure of moduli space*, Proceedings of the
  American Mathematical Society 116 (1992), 591–605.
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Mathematical
  Journal 80 (1995), 737–756.
-/

public section

noncomputable section

open Function Manifold TauCeti.SurfaceGroup
open groupCohomology (cocycles₁ H1π)
open scoped ContDiff Manifold TauCeti.PointwiseTopology

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

-- The cup product pairing is defined for a group and coefficients in `Type`.
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {g : ℕ} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} [I.Boundaryless]
  [PreconnectedSpace G] [CompactSpace G]
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hB' : B.Nondegenerate) {Γ : Type} [Group Γ] (e : SurfaceGroup.Orientable g 0 ≃* Γ)

local notation "𝓚" => 𝓘(ℝ, Fin (homRegularLocusDim I G g) → ℝ)

/-! ### The two-form on the good locus -/

/-- **Goldman's two-form on the good locus** of `Hom(Γ, G)`: the two-form
`TauCeti.Lie.goldmanForm` of the tautological family of representations. -/
def homGoodLocusForm :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    SmoothForm 𝓚 (homGoodLocus G Γ) ℝ 2 :=
  letI := homGoodLocusChartedSpace hB hB' e
  haveI := isManifold_homGoodLocus hB hB' e
  goldmanForm B (f := fun σ : homGoodLocus G Γ ↦ σ.val.comp (e : SurfaceGroup.Orientable g 0 →* Γ))
    fun γ ↦ contMDiff_eval_homGoodLocus hB hB' e (e γ)

/-- Goldman's two-form on the good locus is the two-form of the family `σ ↦ σ ∘ e` of
representations of `S⁺(g, 0)`. -/
theorem homGoodLocusForm_def :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    homGoodLocusForm hB hB' e = goldmanForm B
      (f := fun σ : homGoodLocus G Γ ↦ σ.val.comp (e : SurfaceGroup.Orientable g 0 →* Γ))
      fun γ ↦ contMDiff_eval_homGoodLocus hB hB' e (e γ) :=
  (rfl)

/-- Goldman's two-form on the good locus is closed. -/
theorem isClosed_homGoodLocusForm (hBs : B.IsSymm) :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    (homGoodLocusForm hB hB' e).IsClosed :=
  letI := homGoodLocusChartedSpace hB hB' e
  haveI := isManifold_homGoodLocus hB hB' e
  isClosed_goldmanForm hB hBs _

/-- Goldman's two-form on the good locus pairs two tangent vectors by the cup product of their
one-cocycles, transported to `S⁺(g, 0)` along `e`. -/
theorem homGoodLocusForm_apply (hBs : B.IsSymm) (ρ : homGoodLocus G Γ) :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    ∀ v w : TangentSpace 𝓚 ρ, (homGoodLocusForm hB hB' e).val ρ ![v, w] =
      _root_.Representation.orientableCocyclesPairing
        (((adjointRepresentation ℝ I G).comp ρ.val).comp (e : SurfaceGroup.Orientable g 0 →* Γ)) B
        (groupCohomology.cocycles₁CompEquiv _ e (homGoodLocusTangentEquiv hB hB' e ρ v))
        (groupCohomology.cocycles₁CompEquiv _ e (homGoodLocusTangentEquiv hB hB' e ρ w)) := by
  let := homGoodLocusChartedSpace hB hB' e
  have := isManifold_homGoodLocus hB hB' e
  intro v w
  refine goldmanForm_apply hB hBs _ ρ v w _ _ (fun γ ↦ ?_) fun γ ↦ ?_
  · exact (groupCohomology.cocycles₁CompEquiv_apply _ e _ γ).trans
      (homGoodLocusTangentEquiv_apply hB hB' e ρ (e γ) v)
  · exact (groupCohomology.cocycles₁CompEquiv_apply _ e _ γ).trans
      (homGoodLocusTangentEquiv_apply hB hB' e ρ (e γ) w)

/-- **The null space of Goldman's two-form at `ρ` is the tangent space of the orbit of `ρ`** under
conjugation: a cocycle pairing to zero with every cocycle is a coboundary, by Poincaré duality. -/
theorem ker_bilinFormAt_homGoodLocusForm (hBs : B.IsSymm) (ρ : homGoodLocus G Γ) :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    haveI := contMDiffSMul_conjAct_homGoodLocus hB hB' e
    LinearMap.ker ((homGoodLocusForm hB hB' e).bilinFormAt ρ) =
      (InfinitesimalAction.fundamental I (ConjAct G) 𝓚 (homGoodLocus G Γ)).orbitTangent ρ := by
  let := homGoodLocusChartedSpace hB hB' e
  have := isManifold_homGoodLocus hB hB' e
  have := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  let c := groupCohomology.cocycles₁CompEquiv ((adjointRepresentation ℝ I G).comp ρ.val) e
  ext v
  rw [← coe_homGoodLocusTangentEquiv_mem_coboundaries₁_iff hB hB' e ρ v,
    ← groupCohomology.cocycles₁CompEquiv_mem_coboundaries₁_iff _ e,
    ← _root_.Representation.forall_orientableCocyclesPairing_eq_zero_iff
      ((hB.comp ρ.val).comp (e : SurfaceGroup.Orientable g 0 →* Γ)) hB']
  rw [LinearMap.mem_ker, LinearMap.ext_iff,
    ((homGoodLocusTangentEquiv hB hB' e ρ).trans c).surjective.forall]
  refine forall_congr' fun w ↦ ?_
  rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
    homGoodLocusForm_apply hB hB' e hBs]
  -- The composite equivalence applies its two factors in turn, and the zero map is zero.
  rfl

/-- Goldman's two-form on the good locus is invariant under conjugation. -/
theorem mpullback_smul_homGoodLocusForm (k : ConjAct G) :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    haveI := contMDiffSMul_conjAct_homGoodLocus hB hB' e
    SmoothForm.mpullback (k • · : homGoodLocus G Γ → homGoodLocus G Γ)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) (homGoodLocusForm hB hB' e) =
        homGoodLocusForm hB hB' e := by
  let := homGoodLocusChartedSpace hB hB' e
  have := isManifold_homGoodLocus hB hB' e
  have := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  -- Restricting `k • σ` along `e` is by definition conjugating the restriction of `σ` by `k`.
  exact (mpullback_goldmanForm _ _).trans (goldmanForm_conjAct_smul
    (f := fun σ : homGoodLocus G Γ ↦ σ.val.comp (e : SurfaceGroup.Orientable g 0 →* Γ)) hB _ k _)

/-- Goldman's two-form on the good locus is basic for the projection to the moduli space: it is
invariant under conjugation, and it kills the directions of the orbits. -/
theorem isBasic_homGoodLocusForm (hBs : B.IsSymm) :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    letI := homGoodModuliChartedSpace hB hB' e
    RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, homGoodModuliModelSpace I G Γ g)
      (Quotient.mk _ : homGoodLocus G Γ → homGoodModuli G Γ) (homGoodLocusForm hB hB' e).val := by
  let := homGoodLocusChartedSpace hB hB' e
  have := isManifold_homGoodLocus hB hB' e
  have := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  let := homGoodModuliChartedSpace hB hB' e
  have hs := isSubmersion_homGoodModuli_mk hB hB' e
  refine RoughForm.isBasic_of_mpullback_eq (σ := fun (k : ConjAct G) (σ : homGoodLocus G Γ) ↦ k • σ)
    (hs.contMDiff.mdifferentiable (by simp))
    (fun k ↦ (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) k).mdifferentiable (by simp))
    (fun k ↦ funext fun σ ↦ Quotient.sound ⟨k, rfl⟩) (fun σ τ h ↦ ?_) (fun ρ v j hj ↦ ?_)
    fun k ↦ ?_
  · obtain ⟨k, hk⟩ := Quotient.exact h.symm
    exact .inr ⟨k, hk⟩
  · have hker : v j ∈ LinearMap.ker ((homGoodLocusForm hB hB' e).bilinFormAt ρ) := by
      rw [ker_bilinFormAt_homGoodLocusForm hB hB' e hBs, ← ker_mfderiv_homGoodModuli_mk hB hB' e]
      exact hj
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    have h (w : TangentSpace 𝓚 ρ) : (homGoodLocusForm hB hB' e).bilinFormAt ρ (v j) w = 0 := by
      rw [LinearMap.mem_ker.1 hker, LinearMap.zero_apply]
    rw [hv, ← SmoothBundleForm.eval₂_apply, ← SmoothForm.bilinFormAt_apply]
    fin_cases j
    · exact h _
    · exact (SmoothForm.isAlt_bilinFormAt _ ρ).isRefl _ _ (h _)
  · exact (SmoothForm.coe_mpullback _ _ _).symm.trans
      (congrArg Subtype.val (mpullback_smul_homGoodLocusForm hB hB' e k))

/-! ### The symplectic form on the moduli space -/

/-- **Goldman's two-form on the moduli space of good representations** of a closed surface group in
a compact connected Lie group: the two-form whose pullback to the good locus is
`TauCeti.Lie.homGoodLocusForm` (`TauCeti.Lie.mpullback_homGoodModuliForm`). At the class of `ρ` it
is the cup product pairing on `H¹(Γ; 𝔤_Ad ρ)`
(`TauCeti.Lie.homGoodModuliForm_apply_homGoodModuliTangentEquiv_symm`). -/
def homGoodModuliForm (hBs : B.IsSymm) :
    letI := homGoodModuliChartedSpace hB hB' e
    haveI := isManifold_homGoodModuli hB hB' e
    SmoothForm 𝓘(ℝ, homGoodModuliModelSpace I G Γ g) (homGoodModuli G Γ) ℝ 2 :=
  letI := homGoodLocusChartedSpace hB hB' e
  haveI := isManifold_homGoodLocus hB hB' e
  letI := homGoodModuliChartedSpace hB hB' e
  haveI := isManifold_homGoodModuli hB hB' e
  SmoothForm.descendedForm (isSubmersion_homGoodModuli_mk hB hB' e) Quotient.mk_surjective
    (homGoodLocusForm hB hB' e) (isBasic_homGoodLocusForm hB hB' e hBs)

/-- The pullback of Goldman's two-form to the good locus. -/
@[simp]
theorem mpullback_homGoodModuliForm (hBs : B.IsSymm) :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    letI := homGoodModuliChartedSpace hB hB' e
    haveI := isManifold_homGoodModuli hB hB' e
    SmoothForm.mpullback (Quotient.mk _ : homGoodLocus G Γ → homGoodModuli G Γ)
      (isSubmersion_homGoodModuli_mk hB hB' e).contMDiff (homGoodModuliForm hB hB' e hBs) =
        homGoodLocusForm hB hB' e :=
  letI := homGoodLocusChartedSpace hB hB' e
  haveI := isManifold_homGoodLocus hB hB' e
  letI := homGoodModuliChartedSpace hB hB' e
  haveI := isManifold_homGoodModuli hB hB' e
  SmoothForm.mpullback_descendedForm

/-- **The moduli space of good representations is a symplectic manifold.** For a nondegenerate
symmetric `Ad`-invariant form on the Lie algebra, Goldman's two-form on the moduli space of good
representations of a closed surface group in a compact connected Lie group is closed and
nondegenerate. -/
theorem isSymplectic_homGoodModuliForm (hBs : B.IsSymm) :
    letI := homGoodModuliChartedSpace hB hB' e
    haveI := isManifold_homGoodModuli hB hB' e
    SmoothTwoForm.IsSymplectic (homGoodModuliForm hB hB' e hBs) := by
  let := homGoodLocusChartedSpace hB hB' e
  have := isManifold_homGoodLocus hB hB' e
  have := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  let := homGoodModuliChartedSpace hB hB' e
  have := isManifold_homGoodModuli hB hB' e
  have hs := isSubmersion_homGoodModuli_mk hB hB' e
  refine (SmoothTwoForm.isSymplectic_iff_of_mpullback_eq hs.contMDiff Quotient.mk_surjective
    (hs.surjective_mfderiv (by simp)) (mpullback_homGoodModuliForm hB hB' e hBs)).2
      ⟨isClosed_homGoodLocusForm hB hB' e hBs, fun ρ ↦ ?_⟩
  rw [ker_bilinFormAt_homGoodLocusForm hB hB' e hBs, ker_mfderiv_homGoodModuli_mk hB hB' e]

/-- **Goldman's two-form is the cup product pairing on cohomology.** At the class of `ρ`, whose
tangent space is `H¹(Γ; 𝔤_Ad ρ)`, the form pairs the classes of two one-cocycles by their cup
product, paired through `B` and evaluated on the fundamental class of the surface. The right-hand
side is the value of `Representation.orientableH1Pairing` on the classes of the transported
cocycles, by `Representation.orientableH1Pairing_H1π`. -/
theorem homGoodModuliForm_apply_homGoodModuliTangentEquiv_symm (hBs : B.IsSymm)
    (ρ : homGoodLocus G Γ)
    (c c' : cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ.val))) :
    letI := homGoodModuliChartedSpace hB hB' e
    haveI := isManifold_homGoodModuli hB hB' e
    (homGoodModuliForm hB hB' e hBs).val (Quotient.mk _ ρ)
        ![(homGoodModuliTangentEquiv hB hB' e ρ).symm (H1π _ c),
          (homGoodModuliTangentEquiv hB hB' e ρ).symm (H1π _ c')] =
      _root_.Representation.orientableCocyclesPairing
        (((adjointRepresentation ℝ I G).comp ρ.val).comp (e : SurfaceGroup.Orientable g 0 →* Γ)) B
        (groupCohomology.cocycles₁CompEquiv _ e c) (groupCohomology.cocycles₁CompEquiv _ e c') := by
  let := homGoodLocusChartedSpace hB hB' e
  have := isManifold_homGoodLocus hB hB' e
  let := homGoodModuliChartedSpace hB hB' e
  have := isManifold_homGoodModuli hB hB' e
  obtain ⟨v, rfl⟩ := (homGoodLocusTangentEquiv hB hB' e ρ).surjective c
  obtain ⟨w, rfl⟩ := (homGoodLocusTangentEquiv hB hB' e ρ).surjective c'
  rw [← homGoodLocusForm_apply hB hB' e hBs, ← homGoodModuliTangentEquiv_mfderiv_mk,
    ← homGoodModuliTangentEquiv_mfderiv_mk, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, ← mpullback_homGoodModuliForm hB hB' e hBs,
    SmoothForm.coe_mpullback, mpullback_apply_pair]

end TauCeti.Lie
