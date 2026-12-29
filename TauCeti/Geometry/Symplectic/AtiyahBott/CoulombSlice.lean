/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.AdPairing
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.OneFormHodgeStar
public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# The Atiyah–Bott form in the Coulomb slice

Let `P` be a principal `G`-bundle over a closed oriented Riemannian surface `Σ` and `Θ` a connection
form on `P`. The Coulomb slice at `Θ` consists of the connections `Θ + b` with `d_Θ^* b = 0`. This
file studies the Atiyah–Bott form `Ω(a, b) = ∫_Σ κ(a ∧ b)` on it, through the Hodge star of
tensorial one-forms (`TauCeti.PrincipalBundle.adOneFormHodgeStar`), which satisfies
`Ω(★ a, ★ b) = Ω(a, b)`, and `Ω(a, ★ b) = ⟪a, b⟫` if `κ` is an inner product on the Lie algebra.

The star exchanges the Coulomb condition `d_Θ^* b = 0` with the condition `d_Θ (★ b) = 0`
(`TauCeti.PrincipalBundle.adCovariantExtDeriv_adOneFormHodgeStar_eq_zero_iff`), and it sends a
coexact one-form `d_Θ^* ζ` to an exact one `d_Θ ξ`
(`exists_adCovariantDeriv_eq_adOneFormHodgeStar_of_eq_smoothExteriorCodifferential`,
in the namespace `TauCeti.PrincipalBundle`).
As exact one-forms are `Ω`-orthogonal to the closed ones, by Stokes' theorem, it follows that
coexact one-forms are `Ω`-orthogonal to the Coulomb slice, for every connection `Θ` and every
symmetric invariant `κ`. If the curvature of `Θ` is central, exact one-forms are closed, so the
coexact one-forms are also `Ω`-orthogonal to each other.

## Main results

* `TauCeti.PrincipalBundle.atiyahBottForm_adOneFormHodgeStar_adOneFormHodgeStar`:
  `Ω(★ a, ★ b) = Ω(a, b)`.
* `TauCeti.PrincipalBundle.atiyahBottForm_innerSL_adOneFormHodgeStar`: `Ω(a, ★ b)` is the `L²` inner
  product of `a` and `b`, if `κ` is an inner product on the Lie algebra.
* `TauCeti.PrincipalBundle.atiyahBottForm_eq_zero_of_eq_smoothExteriorCodifferential`:
  `Ω(d_Θ^* ζ, b) = 0` whenever `d_Θ^* b = 0`.
* `TauCeti.PrincipalBundle.atiyahBottForm_add_add_of_eq_smoothExteriorCodifferential`:
  `Ω(a + r, b + r') = Ω(a, b)` for coclosed `a`, `b` and coexact `r`, `r'`, if the curvature of `Θ`
  is central.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§4, 9 (the star operator on connections and the
  symplectic form).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti
open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.PrincipalBundle

open AssociatedBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {HG : Type*} [TopologicalSpace HG]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  (o : Manifold.Orientation IB M (Fin 2))

section Pairing

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

omit [T2Space M] [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)] in
/-- At a point, `κ(a ∧ b) = (κ (α u, β v) - κ (α v, β u)) vol` for tangent vectors `u`, `v` spanning
unit volume, where `α` and `β` are the `ad(P)`-valued one-forms of `a` and `b`. -/
private theorem adPairing_val_eq_smul_riemannianVolumeForm {x : M} {u v : TangentSpace IB x}
    (huv : riemannianVolumeForm o x ![u, v] = 1) (a b : adTensorialForms G P IB IG 1) :
    (adPairing κ hκ a b).val x =
      (adPairingSection IB P κ hκ x (adTensorialOneFormsEquivSection a x u)
          (adTensorialOneFormsEquivSection b x v) -
        adPairingSection IB P κ hκ x (adTensorialOneFormsEquivSection a x v)
          (adTensorialOneFormsEquivSection b x u)) • riemannianVolumeForm o x :=
  ContinuousAlternatingMap.ext fun w ↦ by
    rw [apply_eq_smul_riemannianVolumeForm_of_apply_eq_one o _ huv w,
      adPairing_apply_one_one hκ a b x u v, smul_apply, smul_eq_mul,
      smul_eq_mul, mul_comm]

end Pairing

section Inner

variable {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG] [IsIsometricSMul G (AdjointModule IG G)] [CompactSpace M]

/-- For the inner product of the Lie algebra, `Ω(a, ★ b)` is the `L²` inner product of the
`ad(P)`-valued one-forms of `a` and `b`. -/
theorem atiyahBottForm_innerSL_adOneFormHodgeStar [MeasurableSpace M] [BorelSpace M]
    (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm
        (AdjointModule.innerSL_adjointContinuousLinearMap_adjointContinuousLinearMap G IG) o a
        (adOneFormHodgeStar o b) =
      ∫ x, (adTensorialOneFormsEquivSection a x).hilbertSchmidtInner
        (adTensorialOneFormsEquivSection b x) ∂riemannianVolume IB M := by
  have hc : Continuous fun x ↦ (adTensorialOneFormsEquivSection a x).hilbertSchmidtInner
      (adTensorialOneFormsEquivSection b x) :=
    ((adTensorialOneFormsEquivSection a).contMDiff.hilbertSchmidtInner_bundle
      (adTensorialOneFormsEquivSection b).contMDiff).continuous
  rw [← integralTopForm_smul_riemannianVolumeForm o hc (.of_compactSpace _), atiyahBottForm_apply]
  refine congrArg _ (funext fun x ↦ ?_)
  obtain ⟨e, he, hstar⟩ := o.exists_orthonormalBasis_oneFormHodgeStar (F := AdjointModule IG G)
    (V := AdjointBundle IG G P) x
  refine (adPairing_val_eq_smul_riemannianVolumeForm o _ he a _).trans
    (congrArg (· • riemannianVolumeForm o x) ?_)
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ e, Fin.sum_univ_two,
    adTensorialOneFormsEquivSection_adOneFormHodgeStar, (hstar _).1, (hstar _).2, map_neg,
    adPairingSection_innerSL, adPairingSection_innerSL, sub_neg_eq_add]

end Inner

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG]

variable [CompactSpace M] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

/-- The Hodge star preserves the Atiyah–Bott form: `Ω(★ a, ★ b) = Ω(a, b)`. -/
@[simp]
theorem atiyahBottForm_adOneFormHodgeStar_adOneFormHodgeStar (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm hκ o (adOneFormHodgeStar o a) (adOneFormHodgeStar o b) =
      atiyahBottForm hκ o a b := by
  rw [atiyahBottForm_apply, atiyahBottForm_apply]
  refine congrArg _ (funext fun x ↦ ?_)
  obtain ⟨e, he, hstar⟩ := o.exists_orthonormalBasis_oneFormHodgeStar (F := AdjointModule IG G)
    (V := AdjointBundle IG G P) x
  rw [adPairing_val_eq_smul_riemannianVolumeForm o hκ he,
    adPairing_val_eq_smul_riemannianVolumeForm o hκ he]
  refine congrArg (· • riemannianVolumeForm o x) ?_
  simp only [adTensorialOneFormsEquivSection_adOneFormHodgeStar, (hstar _).1, (hstar _).2, map_neg,
    neg_apply]
  ring

/-- **Coexact one-forms are `Ω`-orthogonal to the Coulomb slice**: `Ω(d_Θ^* ζ, b) = 0` if
`d_Θ^* b = 0`, for a connection form `Θ` over a closed oriented Riemannian surface and any symmetric
invariant bilinear form `κ` on the Lie algebra. -/
theorem atiyahBottForm_eq_zero_of_eq_smoothExteriorCodifferential
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
    (hκs : ∀ u v, κ u v = κ v u)
    {r b : adTensorialForms G P IB IG 1}
    {ζ : Cₛ^∞⟮IB; EB [⋀^Fin 2]→L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace IB x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x⟯}
    (hr : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      adTensorialOneFormsEquivSection r = (covariantDerivative (F := AdjointModule IG G)
        Θ).smoothExteriorCodifferential (leviCivitaConnection IB M) ζ)
    (hb : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection IB M) (adTensorialOneFormsEquivSection b) = 0) :
    atiyahBottForm hκ o r b = 0 := by
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  obtain ⟨ξ, hξ⟩ :=
    exists_adCovariantDeriv_eq_adOneFormHodgeStar_of_eq_smoothExteriorCodifferential o hβ hΘ hr
  rw [← atiyahBottForm_adOneFormHodgeStar_adOneFormHodgeStar o hκ, ← hξ]
  exact atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker hκ o hβ hκs hΘ
    ((adCovariantExtDeriv_adOneFormHodgeStar_eq_zero_iff o hβ hΘ).2 hb) ξ

/-- **Moving coclosed one-forms by coexact ones does not change the Atiyah–Bott form**:
`Ω(a + r, b + r') = Ω(a, b)` if `d_Θ^* a = d_Θ^* b = 0` and `r = d_Θ^* ζ`, `r' = d_Θ^* ζ'`, for a
connection form `Θ` with central curvature over a closed oriented Riemannian surface and any
symmetric invariant bilinear form `κ` on the Lie algebra. -/
theorem atiyahBottForm_add_add_of_eq_smoothExteriorCodifferential
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
    (hκs : ∀ u v, κ u v = κ v u) {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hcentral : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    {a b r r' : adTensorialForms G P IB IG 1}
    {ζ ζ' : Cₛ^∞⟮IB; EB [⋀^Fin 2]→L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace IB x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x⟯}
    (ha : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection IB M) (adTensorialOneFormsEquivSection a) = 0)
    (hb : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection IB M) (adTensorialOneFormsEquivSection b) = 0)
    (hr : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      adTensorialOneFormsEquivSection r = (covariantDerivative (F := AdjointModule IG G)
        Θ).smoothExteriorCodifferential (leviCivitaConnection IB M) ζ)
    (hr' : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      adTensorialOneFormsEquivSection r' = (covariantDerivative (F := AdjointModule IG G)
        Θ).smoothExteriorCodifferential (leviCivitaConnection IB M) ζ') :
    atiyahBottForm hκ o (a + r) (b + r') = atiyahBottForm hκ o a b := by
  -- `Ω(r, r') = Ω(★ r, ★ r') = Ω(d_Θ ξ, d_Θ ξ')`, and `d_Θ ξ'` is closed as the curvature is
  -- central.
  obtain ⟨ξ, hξ⟩ :=
    exists_adCovariantDeriv_eq_adOneFormHodgeStar_of_eq_smoothExteriorCodifferential o hβ hΘ hr
  obtain ⟨ξ', hξ'⟩ :=
    exists_adCovariantDeriv_eq_adOneFormHodgeStar_of_eq_smoothExteriorCodifferential o hβ hΘ hr'
  have hrr' : atiyahBottForm hκ o r r' = 0 := by
    rw [← atiyahBottForm_adOneFormHodgeStar_adOneFormHodgeStar o hκ, ← hξ, ← hξ']
    exact atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker hκ o hβ hκs hΘ
      (adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hΘ hcentral ξ') ξ
  rw [LinearMap.map_add₂, map_add, map_add, hrr',
    atiyahBottForm_eq_zero_of_eq_smoothExteriorCodifferential o hκ hΘ hκs hr hb,
    atiyahBottForm_swap hκ o hκs r' a,
    atiyahBottForm_eq_zero_of_eq_smoothExteriorCodifferential o hκ hΘ hκs hr' ha,
    neg_zero, add_zero, add_zero, add_zero]

end TauCeti.PrincipalBundle
