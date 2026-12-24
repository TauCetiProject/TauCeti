/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.Analysis.Calculus.DifferentialForm.AlexanderWhitney

/-!
# The de Rham homomorphism is multiplicative

Let `M` be a Hausdorff `σ`-compact smooth manifold modelled on a finite-dimensional real model with
corners. The de Rham homomorphism `TauCeti.deRhamHom I M k : H^k_dR(M) → Hᵏ(M; ℝ)` integrates closed
forms over smooth singular simplices. This file proves that it carries the wedge product of de Rham
classes to the cup product of singular classes: for `a ∈ H^p_dR(M)` and `b ∈ H^q_dR(M)`,

`deRhamHom (a ∧ b) = deRhamHom a ⌣ deRhamHom b`   in `Hᵖ⁺𐞥(M; ℝ)`,

with no sign. Here `⌣` is `TopCat.singularCup` for the multiplication of `ℝ`, whose value on a
simplex is the product of the values on its front and back faces, and `∧` is
`TauCeti.deRhamCohomology.wedge`, normalized so that the wedge of two one-forms is their two-term
determinant.

On cochains the two sides differ: for closed forms `φ` and `ψ` the integral of `φ ∧ ψ` over a smooth
simplex is not the product of the integral of `φ` over the front face and of `ψ` over the back face.
The difference is the coboundary of the smooth singular cochain `σ ↦ R (σ^*φ, σ^*ψ)`, where `R` is
the functional of `TauCeti.exists_setIntegral_wedge_sub_mul_eq_sum`. The cup product of singular
cocycles is computed on smooth simplices by choosing singular cocycles that represent the images of
`[φ]` and `[ψ]` and restrict exactly to the integration cochains of `φ` and `ψ`.

## Main results

* `TauCeti.deRhamHom_wedge`: the de Rham homomorphism carries wedge products to cup products.
* `TauCeti.deRhamEquiv_symm_singularCup`: the inverse of the de Rham isomorphism carries cup
  products to wedge products.
* `TauCeti.singularKronecker_singularCup_deRhamHom_mk_apply`: the cup product of the classes of two
  closed forms `φ` and `ψ` evaluates on the class of a smooth singular cycle `z` to `∫_z φ ∧ ψ`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 18.
* Raoul Bott and Loring W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, Theorem 14.28.
-/

public section

noncomputable section

open Bundle CategoryTheory MeasureTheory MonoidalCategory Set Simplicial
open scoped Manifold ContDiff

namespace TauCeti

section Simplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k p : ℕ}

namespace SmoothSimplex

/-- The pullback `σ^*φ` of a form to `Δⁿ`, read as a form on `ℝⁿ`. -/
private def pullback (σ : SmoothSimplex I M n) (φ : RoughForm I M ℝ k) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
  mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I σ.extension (fullSimplex n) φ

/-- Pullback to `Δⁿ` preserves wedge products. -/
private theorem pullback_wedge (σ : SmoothSimplex I M n) (φ : RoughForm I M ℝ p)
    (ψ : RoughForm I M ℝ k) (x : EuclideanSpace ℝ (Fin n)) :
    σ.pullback (φ.wedge ψ) x = (σ.pullback φ x).wedge (σ.pullback ψ x) := by
  have hp {l : ℕ} (χ : RoughForm I M ℝ l) : σ.pullback χ x =
      bundleMpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I σ.extension (fullSimplex n) χ x := by
    ext v
    exact (mpullbackWithin_apply _ _ _ _ _).trans (bundleMpullbackWithin_apply _ _ _ _ _).symm
  rw [hp, hp, hp, bundleMpullbackWithin_roughFormWedge, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply']
  exact (ContinuousAlternatingMap.wedge_def (E := EuclideanSpace ℝ (Fin n)) _ _).symm

/-- The pullback along a face of `σ` is the restriction to that face of the pullback along `σ`. -/
private theorem pullback_δ (σ : SmoothSimplex I M (n + 1)) (i : Fin (n + 2))
    (φ : RoughForm I M ℝ k) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ fullSimplex n) :
    pullback ((smoothSingularSubcomplex I M : SSet).δ i σ) φ x =
      (σ.pullback φ (simplexMapAmbient i.succAbove x)).compContinuousLinearMap
        (simplexMapAmbient i.succAbove).contLinear := by
  let L := simplexMapAmbient i.succAbove
  have hL := mapsTo_simplexMapAmbient i.succAbove
  refine (mpullbackWithin_congr (g := σ.extension ∘ L) (fun y hy ↦ ?_) hx φ).trans
    (mpullbackWithin_comp_simplexMapAmbient i.succAbove hx
      ((σ.contMDiffOn_extension (L x) (hL hx)).mdifferentiableWithinAt (by simp)) φ)
  rw [extension_coe _ ⟨y, hy⟩, Function.comp_apply, σ.extension_coe ⟨L y, hL hy⟩]
  exact σ.toContinuousMap_map_apply (SimplexCategory.δ i) ⟨y, hy⟩

/-- The integral over a face of a simplex, in terms of the pullback to the simplex. -/
private theorem integral_map_eq {l : ℕ} (σ : SmoothSimplex I M n) (f : ⦋l⦌ ⟶ ⦋n⦌)
    {g : Fin (l + 1) → Fin (n + 1)} (hg : ∀ i, f.toOrderHom i = g i) (φ : RoughForm I M ℝ l) :
    integral ((smoothSingularSubcomplex I M : SSet).map f.op σ) φ =
      ∫ x in fullSimplex l, σ.pullback φ (simplexMapAmbient g x)
        fun i ↦ (simplexMapAmbient g).contLinear (EuclideanSpace.single i 1) := by
  obtain rfl : ⇑f.toOrderHom = g := funext hg
  exact σ.integral_map f φ

variable [IsManifold I 2 M]

private theorem contDiffOn_pullback (σ : SmoothSimplex I M n) (φ : SmoothForm I M ℝ k) :
    ContDiffOn ℝ ∞ (σ.pullback φ.val) (fullSimplex n) :=
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  σ.contDiffOn_mpullbackWithin (n := ⊤) φ.isSmoothForm σ.extension_coe

private theorem extDerivWithin_pullback_eq_zero (σ : SmoothSimplex I M n)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ fullSimplex n) : extDerivWithin (σ.pullback φ.val) (fullSimplex n) x = 0 := by
  refine (extDerivWithin_mpullbackWithin ((σ.contMDiffOn_extension x hx).of_le (by simp))
    (uniqueDiffOn_fullSimplex n) (by rw [closure_interior_fullSimplex]; exact hx) hx
    (((isSmoothForm_def _ _).mp φ.isSmoothForm (σ.extension x)).mdifferentiableAt
      (by simp))).trans ?_
  rw [(mem_closedForms I φ).mp hφ, map_zero]
  rfl

/-- The integral over a smooth `p`-simplex of the wedge of a `p`-form with a closed `0`-form is the
product of the integrals over the front and back faces. -/
private theorem integral_wedge_eq_mul {φ : SmoothForm I M ℝ p} {ψ : SmoothForm I M ℝ 0}
    (hψ : ψ ∈ closedForms I M 0) (σ : SmoothSimplex I M (p + 0)) :
    σ.integral (SmoothForm.wedge φ ψ).val =
      integral ((smoothSingularSubcomplex I M : SSet).map
          (SimplexCategory.subinterval 0 p (by omega)).op σ) φ.val *
        integral ((smoothSingularSubcomplex I M : SSet).map
          (SimplexCategory.subinterval p 0 (by omega)).op σ) ψ.val := by
  rw [integral_map_eq σ _ (g := Fin.castLE (by omega)) (fun _ ↦ rfl),
    integral_map_eq σ _ (g := Fin.natAdd p) (fun i ↦ Fin.ext (add_comm _ _)),
    ← setIntegral_wedge_eq_mul_of_degree_zero p (σ.pullback φ.val)
      ((σ.contDiffOn_pullback ψ).differentiableOn (by simp))
      (fun _ ↦ σ.extDerivWithin_pullback_eq_zero hψ)]
  simp only [← pullback_wedge, SmoothForm.coe_wedge]
  exact σ.integral_def _

/-- For closed forms `φ` and `ψ`, the difference between the integral of `φ ∧ ψ` over a smooth
simplex and the product of the integrals of `φ` over its front face and of `ψ` over its back face is
the coboundary of a function on smooth simplices. -/
private theorem exists_integral_wedge_sub_mul_eq_sum {φ : SmoothForm I M ℝ p}
    {ψ : SmoothForm I M ℝ (k + 1)} (hφ : φ ∈ closedForms I M p)
    (hψ : ψ ∈ closedForms I M (k + 1)) :
    ∃ h : SmoothSimplex I M (p + k) → ℝ, ∀ σ : SmoothSimplex I M (p + (k + 1)),
      σ.integral (SmoothForm.wedge φ ψ).val -
        integral ((smoothSingularSubcomplex I M : SSet).map
            (SimplexCategory.subinterval 0 p (by omega)).op σ) φ.val *
          integral ((smoothSingularSubcomplex I M : SSet).map
            (SimplexCategory.subinterval p (k + 1) (by omega)).op σ) ψ.val =
      ∑ i : Fin (p + k + 2), (-1 : ℝ) ^ (i : ℕ) *
        h ((smoothSingularSubcomplex I M : SSet).δ i σ) := by
  obtain ⟨R, hR, h⟩ := exists_setIntegral_wedge_sub_mul_eq_sum p k
  refine ⟨fun τ ↦ R (τ.pullback φ.val) (τ.pullback ψ.val), fun σ ↦ ?_⟩
  have hσ := h (σ.contDiffOn_pullback φ) (σ.contDiffOn_pullback ψ)
    (fun _ ↦ σ.extDerivWithin_pullback_eq_zero hφ) fun _ ↦ σ.extDerivWithin_pullback_eq_zero hψ
  rw [integral_map_eq σ _ (g := Fin.castLE (by omega)) (fun _ ↦ rfl),
    integral_map_eq σ _ (g := Fin.natAdd p) (fun i ↦ Fin.ext (add_comm _ _))]
  refine Eq.trans ?_ (hσ.trans (Finset.sum_congr rfl fun i _ ↦ congrArg _
    (hR (fun x hx ↦ (pullback_δ (n := p + k) σ i φ.val hx).symm)
      fun x hx ↦ (pullback_δ (n := p + k) σ i ψ.val hx).symm)))
  simp only [← pullback_wedge, SmoothForm.coe_wedge]
  exact congrArg (· - _) (σ.integral_def _)

end SmoothSimplex

end Simplex

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Every smooth singular cochain is the restriction of a singular cochain. -/
private theorem surjective_cochainComplexMap_smoothSingularSubcomplex_ι (n : ℕ) :
    Function.Surjective ((SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
      (M := ModuleCat.of ℝ ℝ) (smoothSingularSubcomplex I M).ι).f n) := by
  intro y
  let i : SmoothSimplex I M n → (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ :=
    (smoothSingularSubcomplex I M).ι.app _
  have hi : Function.Injective i := Subtype.val_injective
  refine ⟨(cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj (TopCat.of M)) n).symm
    (Function.extend i (cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) _ n y) 0),
    (cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) (smoothSingularSubcomplex I M : SSet) n).injective
      (funext fun σ ↦ ?_)⟩
  refine (cochainValuesEquiv_chainComplexMap ℝ (ModuleCat.of ℝ ℝ) _
    (smoothSingularSubcomplex I M).ι n _ σ).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  exact hi.extend_apply _ _ σ

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- The de Rham homomorphism sends the class of a closed form to the class of a singular cocycle
whose value on every smooth simplex is the integral of the form. -/
private theorem exists_cocycle_deRhamHom_mk (k : ℕ) (φ : closedForms I M k) :
    ∃ a : ((TopCat.of M).singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).cycles k,
      ((TopCat.of M).singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).homologyπ k a =
        deRhamHom I M k (deRhamCohomology.mk I k φ) ∧
      ∀ σ : SmoothSimplex I M k,
        cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj (TopCat.of M)) k
          (((TopCat.of M).singularCochainComplex
            (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).iCycles k a)
          ((smoothSingularSubcomplex I M).ι.app _ σ) = σ.integral φ.val.val := by
  let A := (TopCat.of M).singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
  let B := ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
    ℝ (ModuleCat.of ℝ ℝ)
  let r : A ⟶ B := SSet.cochainComplexMap (smoothSingularSubcomplex I M).ι
  obtain ⟨a, ha⟩ := A.moduleCat_homologyπ_surjective k (deRhamHom I M k (deRhamCohomology.mk I k φ))
  -- The restriction of `a` to smooth chains is cohomologous to the integration cocycle.
  have h : B.homologyπ k (HomologicalComplex.cyclesMap r k a) =
      B.homologyπ k (integrationCocycle I M k φ) := by
    rw [← deRhamCohomology.integration_mk, ← homologyMap_cochainComplexMap_deRhamHom, ← ha]
    exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality r k) a).symm
  obtain ⟨y, hy⟩ := (B.moduleCat_homologyπ_eq_iff rfl _ _).mp h
  -- Correct `a` by the coboundary of an extension of the cochain relating the two.
  obtain ⟨z, rfl⟩ := surjective_cochainComplexMap_smoothSingularSubcomplex_ι _ y
  refine ⟨a - A.toCycles _ k z, ?_, fun σ ↦ ?_⟩
  · rw [map_sub, ← ha, (A.moduleCat_homologyπ_eq_zero_iff rfl _).mpr ⟨z, rfl⟩, sub_zero]
  · have hr : r.f k (A.iCycles k (a - A.toCycles _ k z)) = integrationCochain φ.val.val := by
      have hz := (HomologicalComplex.Hom.comm_apply r _ k z).symm.trans hy
      rw [map_sub, map_sub, A.moduleCat_iCycles_toCycles_apply, hz,
        A.moduleCat_iCycles_cyclesMap_apply, sub_sub_cancel, iCycles_integrationCocycle]
    rw [← cochainValuesEquiv_integrationCochain, ← hr]
    exact (cochainValuesEquiv_chainComplexMap ℝ (ModuleCat.of ℝ ℝ) _
      (smoothSingularSubcomplex I M).ι k _ σ).symm

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The restriction to smooth chains of the cup product of two singular cocycles that integrate the
forms `φ` and `ψ` over smooth simplices sends `σ` to the product of the integral of `φ` over the
front face of `σ` and the integral of `ψ` over its back face. -/
private theorem cochainValuesEquiv_cyclesMap_cupCycles {p q : ℕ} {φ : RoughForm I M ℝ p}
    {ψ : RoughForm I M ℝ q}
    {a : ((TopCat.of M).singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).cycles p}
    {b : ((TopCat.of M).singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).cycles q}
    (ha : ∀ σ : SmoothSimplex I M p,
      cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj (TopCat.of M)) p
        (((TopCat.of M).singularCochainComplex
          (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).iCycles p a)
        ((smoothSingularSubcomplex I M).ι.app _ σ) = σ.integral φ)
    (hb : ∀ σ : SmoothSimplex I M q,
      cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj (TopCat.of M)) q
        (((TopCat.of M).singularCochainComplex
          (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).iCycles q b)
        ((smoothSingularSubcomplex I M).ι.app _ σ) = σ.integral ψ)
    (σ : SmoothSimplex I M (p + q)) :
    cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) (smoothSingularSubcomplex I M : SSet) (p + q)
        ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
          ℝ (ModuleCat.of ℝ ℝ)).iCycles (p + q)
            (HomologicalComplex.cyclesMap (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
              (M := ModuleCat.of ℝ ℝ) (smoothSingularSubcomplex I M).ι) (p + q)
              (ChainComplex.cupCycles ℝ ((TopCat.of M).alexanderWhitneyDiagonal
                (λ_ (𝟙_ (ModuleCat ℝ))).inv) (λ_ (𝟙_ (ModuleCat ℝ))).hom p q (p + q) rfl a b))) σ =
      SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).map
          (SimplexCategory.subinterval 0 p (by omega)).op σ) φ *
        SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).map
          (SimplexCategory.subinterval p q (by omega)).op σ) ψ := by
  refine (congrArg (cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) _ (p + q) · σ)
    (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ (p + q) _ _)).trans ?_
  refine (cochainValuesEquiv_chainComplexMap ℝ (ModuleCat.of ℝ ℝ) _
    (smoothSingularSubcomplex I M).ι (p + q) _ σ).trans ?_
  rw [ChainComplex.iCycles_cupCycles]
  refine (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal _ ℝ p q (p + q) rfl
    _ _ _).trans ?_
  exact congrArg₂ (· * ·)
    (ha ((smoothSingularSubcomplex I M : SSet).map
      (SimplexCategory.subinterval 0 p (by omega)).op σ))
    (hb ((smoothSingularSubcomplex I M : SSet).map
      (SimplexCategory.subinterval p q (by omega)).op σ))

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The integration cocycle of `φ ∧ ψ` is cohomologous to every smooth singular cocycle whose value
on `σ` is the product of the integral of `φ` over the front face of `σ` and the integral of `ψ`
over its back face. -/
private theorem homologyπ_integrationCocycle_wedge {p q : ℕ} (φ : closedForms I M p)
    (ψ : closedForms I M q)
    (c : (((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).cycles (p + q))
    (hc : ∀ σ : SmoothSimplex I M (p + q),
      cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) (smoothSingularSubcomplex I M : SSet) (p + q)
        ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
          ℝ (ModuleCat.of ℝ ℝ)).iCycles (p + q) c) σ =
        SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).map
            (SimplexCategory.subinterval 0 p (by omega)).op σ) φ.val.val *
          SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).map
            (SimplexCategory.subinterval p q (by omega)).op σ) ψ.val.val) :
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
      ℝ (ModuleCat.of ℝ ℝ)).homologyπ (p + q) (integrationCocycle I M (p + q)
        ⟨_, SmoothForm.wedge_mem_closedForms φ.property ψ.property⟩) =
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
      ℝ (ModuleCat.of ℝ ℝ)).homologyπ (p + q) c := by
  let K : SSet := smoothSingularSubcomplex I M
  let B := (K.chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)
  let V (n : ℕ) := cochainValuesEquiv ℝ (ModuleCat.of ℝ ℝ) K n
  have hω (σ : SmoothSimplex I M (p + q)) : V (p + q) (B.iCycles (p + q)
      (integrationCocycle I M (p + q)
        ⟨_, SmoothForm.wedge_mem_closedForms φ.property ψ.property⟩)) σ =
        σ.integral (SmoothForm.wedge φ.val ψ.val).val := by
    rw [iCycles_integrationCocycle]
    exact cochainValuesEquiv_integrationCochain _ σ
  cases q with
  | zero =>
    congr 1
    refine B.moduleCat_iCycles_injective _ ((V (p + 0)).injective (funext fun σ ↦ ?_))
    rw [hω]
    exact (SmoothSimplex.integral_wedge_eq_mul ψ.property σ).trans (hc σ).symm
  | succ q =>
    obtain ⟨h, hh⟩ := SmoothSimplex.exists_integral_wedge_sub_mul_eq_sum φ.property ψ.property
    refine B.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d (m := p + q) ((V (p + q)).symm h)
      ((V (p + (q + 1))).injective (funext fun σ ↦ ?_))
    have hd := cochainValuesEquiv_d ℝ (ModuleCat.of ℝ ℝ) K (p + q) ((V (p + q)).symm h) σ
    rw [map_sub, Pi.sub_apply, hω]
    refine (congrArg (_ - ·) (hc σ)).trans ((hh σ).trans (Eq.trans ?_ hd.symm))
    rw [LinearEquiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul]
    push_cast
    rfl

/-- **The de Rham homomorphism is multiplicative**: it carries the wedge product of de Rham classes
to the cup product of singular cohomology classes with real coefficients. -/
theorem deRhamHom_wedge (p q : ℕ) (a : deRhamCohomology I M p) (b : deRhamCohomology I M q) :
    deRhamHom I M (p + q) (deRhamCohomology.wedge I M p q a b) =
      (TopCat.of M).singularCup ℝ (λ_ (𝟙_ (ModuleCat ℝ))).inv (λ_ (𝟙_ (ModuleCat ℝ))).hom
        p q (p + q) rfl (deRhamHom I M p a) (deRhamHom I M q b) := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I p a
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I q b
  obtain ⟨a, ha, haσ⟩ := exists_cocycle_deRhamHom_mk p φ
  obtain ⟨b, hb, hbσ⟩ := exists_cocycle_deRhamHom_mk q ψ
  -- Singular classes are determined by their restrictions to smooth simplices.
  refine (ConcreteCategory.bijective_of_isIso (smoothSingularCohomologyIso I M (ModuleCat.of ℝ ℝ) ℝ
    (ModuleCat.of ℝ ℝ) (p + q)).hom).1 ?_
  rw [smoothSingularCohomologyIso_hom, homologyMap_cochainComplexMap_deRhamHom,
    deRhamCohomology.wedge_mk, deRhamCohomology.integration_mk, ← ha, ← hb]
  refine (homologyπ_integrationCocycle_wedge φ ψ _
    (cochainValuesEquiv_cyclesMap_cupCycles haσ hbσ)).trans (Eq.trans ?_
      (congrArg (HomologicalComplex.homologyMap (SSet.cochainComplexMap
        (smoothSingularSubcomplex I M).ι) (p + q))
          (TopCat.singularCup_homologyπ _ ℝ _ _ p q (p + q) rfl a b).symm))
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
      (smoothSingularSubcomplex I M).ι) (p + q)) _).symm

/-- The inverse of the de Rham isomorphism carries the cup product of singular cohomology classes
with real coefficients to the wedge product of de Rham classes. -/
theorem deRhamEquiv_symm_singularCup (p q : ℕ)
    (x : (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) p)
    (y : (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) q) :
    (deRhamEquiv I M (p + q)).symm
        ((TopCat.of M).singularCup ℝ (λ_ (𝟙_ (ModuleCat ℝ))).inv (λ_ (𝟙_ (ModuleCat ℝ))).hom
          p q (p + q) rfl x y) =
      deRhamCohomology.wedge I M p q ((deRhamEquiv I M p).symm x)
        ((deRhamEquiv I M q).symm y) := by
  rw [LinearEquiv.symm_apply_eq, deRhamEquiv_apply, deRhamHom_wedge,
    deRhamHom_deRhamEquiv_symm_apply, deRhamHom_deRhamEquiv_symm_apply]

/-- **Cup products of closed forms are integrals of wedge products**: the cup product of the
singular classes of two closed forms `φ` and `ψ` evaluates, under the Kronecker map, on the singular
homology class of a smooth singular cycle `z` to the integral `∫_z φ ∧ ψ`. -/
theorem singularKronecker_singularCup_deRhamHom_mk_apply {p q : ℕ} (φ : closedForms I M p)
    (ψ : closedForms I M q)
    (z : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).cycles (p + q)) :
    ((TopCat.of M).singularKronecker ℝ (p + q)
        ((TopCat.of M).singularCup ℝ (λ_ (𝟙_ (ModuleCat ℝ))).inv (λ_ (𝟙_ (ModuleCat ℝ))).hom
          p q (p + q) rfl (deRhamHom I M p (deRhamCohomology.mk I p φ))
            (deRhamHom I M q (deRhamCohomology.mk I q ψ)))).hom
        ((smoothSingularHomologyIso I M (ModuleCat.of ℝ ℝ) (p + q)).hom
          ((((smoothSingularSubcomplex I M : SSet).chainComplex
            (ModuleCat.of ℝ ℝ)).homologyπ (p + q) z))) =
      (integrationCochain (SmoothForm.wedge φ.val ψ.val).val).hom
        (((smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℝ ℝ)).iCycles (p + q) z) := by
  rw [← deRhamHom_wedge, deRhamCohomology.wedge_mk]
  exact singularKronecker_deRhamHom_mk_apply I M (p + q) _ z

end TauCeti
