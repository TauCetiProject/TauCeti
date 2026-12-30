/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.TwoSlotInner
public import TauCeti.Analysis.PDE.YangMills.Rough.Curvature
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# The covariant derivative of a variation of a connection potential

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, and let `A` be a `𝔤`-valued
one-form on a real inner product space `E`. The covariant derivative of a second `𝔤`-valued
one-form `B` is the bilinear form

`(D_A B)_{vw} = ∂ᵥB_w + [A_v, B_w]`.

It is written here as a function of the values of `A` and `B` and of the derivative of `B` at a
point (`TauCeti.CompactMatrixStructureGroup.covariantDerivOfFDeriv`), so that it applies to weak
derivatives. Its antisymmetrization `d_A B` is the first variation of the curvature,

`F[A + B] = F[A] + d_A B + [B, B]`

(`TauCeti.CompactMatrixStructureGroup.curvatureOfFDeriv_add`), so `D_A B` enters the first variation
of the energy through its pairing with `F[A]`.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `curvatureOfFDeriv_add`: the expansion of the curvature.
* `bilinearHilbertSchmidtInner_covariantDerivOfFDeriv`: the pairing of a bilinear form `F` with
  `D_A B` in an orthonormal basis, with the bracket moved to `F`.
* `setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_eq_sum`: its integrated form.
* `locallyIntegrableOn_sum_lie`: the field `∑_l [A(v l), F(v l, w)]` is locally integrable for
  `A ∈ Lᵖ_loc` and `F ∈ L^q_loc`, if `1/p + 1/q ≤ 1`.
* `memLp_covariantDerivOfFDeriv_testFunction`: for a test one-form `φ`, `D_A φ` is as integrable as
  `A` is locally.
* `integrable_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_testFunction`: the pairing of
  `F ∈ L^q_loc` with `D_A φ` is integrable for `A ∈ Lᵖ_loc`, if `1/p + 1/q ≤ 1`.
* `HasCurvatureOn.add`: the curvature `F + d_A B + [B, B]` of `A + B`, for a one-form `B` with a
  weak derivative.
* `HasCurvatureOn.add_testFunction`: the case `B = φ` of a test one-form. This curvature is in `Lᵖ`
  if `F` is and `A` is locally `Lᵖ`, by `memLp_curvature_add_testFunction`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The covariant derivative at a point -/

/-- The **covariant derivative** `(D_A B)_{vw} = ∂ᵥB_w + [A_v, B_w]` of a `𝔤`-valued one-form `B`,
as a function of the values `a` of `A` and `b` of `B` and of the derivative `D` of `B` at a
point. -/
def covariantDerivOfFDeriv (a b : E →L[ℝ] S.NormedLieAlgebra)
    (D : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra :=
  D + (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp a b

variable {a a' b b' : E →L[ℝ] S.NormedLieAlgebra} {D D' : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

@[simp]
theorem covariantDerivOfFDeriv_apply (v w : E) :
    S.covariantDerivOfFDeriv a b D v w = D v w + ⁅a v, b w⁆ := by
  simp [covariantDerivOfFDeriv]

@[simp]
theorem covariantDerivOfFDeriv_zero : S.covariantDerivOfFDeriv a 0 0 = 0 := by
  ext1 v; ext1 w
  simp

/-- The covariant derivative is additive in the one-form it is applied to. -/
theorem covariantDerivOfFDeriv_add :
    S.covariantDerivOfFDeriv a (b + b') (D + D') =
      S.covariantDerivOfFDeriv a b D + S.covariantDerivOfFDeriv a b' D' := by
  ext1 v; ext1 w
  simp only [covariantDerivOfFDeriv_apply, _root_.add_apply, lie_add]
  abel

/-- The covariant derivative is homogeneous in the one-form it is applied to. -/
theorem covariantDerivOfFDeriv_smul (c : ℝ) :
    S.covariantDerivOfFDeriv a (c • b) (c • D) = c • S.covariantDerivOfFDeriv a b D := by
  ext1 v; ext1 w
  simp

/-- **The expansion of the curvature** `F[A + B] = F[A] + d_A B + [B, B]`, where
`(d_A B)_{vw} = (D_A B)_{vw} - (D_A B)_{wv}` and `[B, B]_{vw} = [B_v, B_w]`. -/
theorem curvatureOfFDeriv_add :
    S.curvatureOfFDeriv (a + b) (D + D') = S.curvatureOfFDeriv a D +
      (S.covariantDerivOfFDeriv a b D' - (S.covariantDerivOfFDeriv a b D').flip) +
      (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp b b := by
  ext1 v; ext1 w
  simp only [curvatureOfFDeriv_apply, covariantDerivOfFDeriv_apply, _root_.add_apply,
    _root_.sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply,
    lieL_apply, add_lie, lie_add]
  rw [← lie_skew (b v) (a w)]
  abel

/-- **The pairing of `F` with `D_A B`** in an orthonormal basis `e`. As the inner product of `𝔤` is
invariant, the bracket may be moved to `F`:
`∑_{l,k} ⟪F_{lk}, (D_A B)_{lk}⟫ = ∑_k (∑_l ⟪∂_l B_k, F_{lk}⟫ - ⟪B_k, ∑_l [A_l, F_{lk}]⟫)`. -/
theorem bilinearHilbertSchmidtInner_covariantDerivOfFDeriv [FiniteDimensional ℝ E] {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι ℝ E) (F : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
    (a b : E →L[ℝ] S.NormedLieAlgebra) (D : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
    F.bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv a b D) =
      ∑ k, (∑ l, ⟪D (e l) (e k), F (e l) (e k)⟫_ℝ -
        ⟪b (e k), ∑ l, ⁅a (e l), F (e l) (e k)⁆⟫_ℝ) := by
  rw [ContinuousLinearMap.bilinearHilbertSchmidtInner_comm,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_eq_sum e e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := S.inner_ad_left (a (e l)) (b (e k)) (F (e l) (e k))
  simp only [LieAlgebra.ad_apply] at h
  rw [covariantDerivOfFDeriv_apply, inner_add_left, h, sub_eq_add_neg]

/-! ### Integrated pairings -/

section IntegratedPairings

variable {S} {Ω : Opens E} {A : E → E →L[ℝ] S.NormedLieAlgebra}
  {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} [MeasurableSpace E] {μ : Measure E}

/-- **The integrated pairing of `F` with `D_A B` in an orthonormal basis.** -/
theorem setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_eq_sum
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {B : E → E →L[ℝ] S.NormedLieAlgebra}
    {D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (h₁ : ∀ k l, IntegrableOn (fun x => ⟪D x (e l) (e k), F x (e l) (e k)⟫_ℝ) Ω μ)
    (h₂ : ∀ k, IntegrableOn (fun x => ⟪B x (e k), ∑ l, ⁅A x (e l), F x (e l) (e k)⁆⟫_ℝ) Ω μ) :
    ∫ x in Ω, (F x).bilinearHilbertSchmidtInner
        (S.covariantDerivOfFDeriv (A x) (B x) (D x)) ∂μ =
      ∑ k, (∑ l, ∫ x in Ω, ⟪D x (e l) (e k), F x (e l) (e k)⟫_ℝ ∂μ -
        ∫ x in Ω, ⟪B x (e k), ∑ l, ⁅A x (e l), F x (e l) (e k)⁆⟫_ℝ ∂μ) := by
  simp only [S.bilinearHilbertSchmidtInner_covariantDerivOfFDeriv e]
  have h₃ (k : ι) : IntegrableOn (fun x => ∑ l, ⟪D x (e l) (e k), F x (e l) (e k)⟫_ℝ) Ω μ :=
    integrable_finsetSum _ fun l _ => h₁ k l
  have h₄ (k : ι) : IntegrableOn (fun x => ∑ l, ⟪D x (e l) (e k), F x (e l) (e k)⟫_ℝ -
      ⟪B x (e k), ∑ l, ⁅A x (e l), F x (e l) (e k)⁆⟫_ℝ) Ω μ := (h₃ k).sub (h₂ k)
  rw [integral_finsetSum _ fun k _ => h₄ k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_sub (h₃ k) (h₂ k),
    integral_finsetSum _ fun l _ => h₁ k l]

/-- For `A` in `Lᵖ_loc` and `F` in `L^q_loc` with `1/p + 1/q ≤ 1`, and finitely many vectors `v l`,
the field `∑_l [A(v l), F(v l, w)]` is locally integrable. If the `v l` form an orthonormal basis,
it is the nonlinear term of the Yang–Mills equation. -/
theorem locallyIntegrableOn_sum_lie [LocallyCompactSpace E] [IsFiniteMeasureOnCompacts μ]
    {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} (v : ι → E) (hA : MemLpLoc p Ω A μ)
    (hF : MemLpLoc q Ω F μ) (hpq : p⁻¹ + q⁻¹ ≤ 1) (w : E) :
    LocallyIntegrableOn (fun x => ∑ l, ⁅A x (v l), F x (v l) w⁆) Ω μ := by
  rw [← memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed]
  refine memLpLoc_iff.2 fun K hKΩ hK => memLp_finsetSum _ fun l _ => ?_
  simpa using memLpLoc_iff.1 (((hA.clm_comp (ContinuousLinearMap.apply ℝ S.NormedLieAlgebra
    (v l))).clm_comp (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)).memLpLoc_one_clm_apply
      ((hF.clm_comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] S.NormedLieAlgebra) (v l))).clm_comp
        (ContinuousLinearMap.apply ℝ S.NormedLieAlgebra w)) hpq) K hKΩ hK

end IntegratedPairings

/-! ### The covariant derivative of a test one-form -/

variable {S} {Ω : Opens E} {A : E → E →L[ℝ] S.NormedLieAlgebra}
  {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

/-- The covariant derivative of a test one-form vanishes off its support. -/
theorem covariantDerivOfFDeriv_testFunction_eq_zero (a : E →L[ℝ] S.NormedLieAlgebra)
    (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) {x : E}
    (hx : x ∉ tsupport (φ : E → E →L[ℝ] S.NormedLieAlgebra)) :
    S.covariantDerivOfFDeriv a (φ x) (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x) = 0 := by
  rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx,
    covariantDerivOfFDeriv_zero]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [BorelSpace E] in
/-- Pairings with the covariant derivative of a test one-form on `Ω` may be integrated over the
whole space. -/
theorem setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_testFunction_eq_integral
    [FiniteDimensional ℝ E] (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) :
    ∫ x in Ω, (F x).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (A x) (φ x)
        (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)) ∂μ =
      ∫ x, (F x).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (A x) (φ x)
        (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)) ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [covariantDerivOfFDeriv_testFunction_eq_zero _ φ fun h => hx (φ.tsupport_subset h),
      ContinuousLinearMap.bilinearHilbertSchmidtInner_zero_right]

variable [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ]

omit [FiniteDimensional ℝ E] in
/-- For a potential `A` that is locally `Lᵖ` on `Ω` and a test one-form `φ` on `Ω`, the covariant
derivative `D_A φ` lies in `Lᵖ`. -/
theorem memLp_covariantDerivOfFDeriv_testFunction {p : ℝ≥0∞} (hA : MemLpLoc p Ω A μ)
    (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) :
    MemLp (fun x => S.covariantDerivOfFDeriv (A x) (φ x)
      (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)) p μ := by
  have hD : MemLpLoc p Ω (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra)) μ :=
    (φ.contDiff.continuous_fderiv (by simp)).memLpLoc
  have hφ : MemLpLoc ∞ Ω (φ : E → E →L[ℝ] S.NormedLieAlgebra) μ := φ.continuous.memLpLoc
  -- The type arguments are explicit because unifying them through the norms on spaces of
  -- continuous linear maps is slow.
  have hbracket : MemLpLoc p Ω (fun x => S.bracketL (A x) (φ x)) μ := memLpLoc_iff.2 fun K hKΩ hK =>
    ContinuousLinearMap.memLp_of_bilin (𝕜 := ℝ) (E := E →L[ℝ] S.NormedLieAlgebra)
      (F := E →L[ℝ] S.NormedLieAlgebra) (G := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) p S.bracketL
      (memLpLoc_iff.1 hA K hKΩ hK) (memLpLoc_iff.1 hφ K hKΩ hK)
  simp only [bracketL_apply] at hbracket
  exact MemLpLoc.memLp_of_forall_notMem_eq_zero (hD.add hbracket) φ.hasCompactSupport
    φ.tsupport_subset fun x hx => covariantDerivOfFDeriv_testFunction_eq_zero _ φ hx

/-- For `A` locally `Lᵖ` and `F` locally `L^q` on `Ω`, with `1/p + 1/q ≤ 1`, the pairing of
`F` with the covariant derivative `D_A φ` of a test one-form is integrable. -/
theorem integrable_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_testFunction
    {p q : ℝ≥0∞} (hA : MemLpLoc p Ω A μ) (hF : MemLpLoc q Ω F μ) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) :
    Integrable (fun x => (F x).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (A x) (φ x)
      (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x))) μ := by
  have : ENNReal.HolderConjugate p p.conjExponent :=
    .conjExponent (ENNReal.one_le_left_of_inv_add_inv_le_one hpq)
  have : ENNReal.HolderConjugate p.conjExponent p := .symm
  have hF' := hF.mono_exponent (ENNReal.conjExponent_le_of_inv_add_inv_le_one hpq)
  have hK := (memLpLoc_iff.1 hF' _ φ.tsupport_subset
    φ.hasCompactSupport).integrable_bilinearHilbertSchmidtInner
      ((memLp_covariantDerivOfFDeriv_testFunction hA φ).restrict _)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hK
  by_contra hxK
  exact hx (by simp only [covariantDerivOfFDeriv_testFunction_eq_zero _ φ hxK,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_zero_right])

omit [FiniteDimensional ℝ E] in
/-- The antisymmetrized covariant derivative `d_A φ` of a test one-form lies in `Lᵖ` if the
potential is locally `Lᵖ`. -/
theorem memLp_covariantDerivOfFDeriv_testFunction_sub_flip {p : ℝ≥0∞} (hA : MemLpLoc p Ω A μ)
    (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) :
    MemLp (fun x => S.covariantDerivOfFDeriv (A x) (φ x)
        (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x) -
      (S.covariantDerivOfFDeriv (A x) (φ x)
        (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)).flip) p μ := by
  have h := memLp_covariantDerivOfFDeriv_testFunction hA φ
  -- The type arguments are explicit because unifying them through the norms on spaces of
  -- continuous linear maps is slow.
  have hflip := ContinuousLinearMap.comp_memLp' (E := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
    (F := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ)
    ((ContinuousLinearMap.flipₗᵢ ℝ E E S.NormedLieAlgebra).toContinuousLinearEquiv
      |>.toContinuousLinearMap) h
  simp only [ContinuousLinearMap.coe_flipₗᵢ, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_def] at hflip
  exact h.sub hflip

omit [FiniteDimensional ℝ E] in
/-- The bracket `[φ, φ]` of a test one-form lies in every `Lᵖ`. -/
theorem memLp_lie_testFunction (p : ℝ≥0∞) (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) :
    MemLp (fun x => (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (φ x) (φ x))
      p μ := by
  have hc : Continuous fun x =>
      (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (φ x) (φ x) := by
    have h := ContinuousLinearMap.continuous_bilinearComp.comp
      ((continuous_const (y := lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)).prodMk
        (φ.continuous.prodMk φ.continuous))
    simpa only [Function.comp_def] using h
  refine Continuous.memLp_of_hasCompactSupport (E := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) hc
    (.intro φ.hasCompactSupport fun x hx => ?_)
  rw [image_eq_zero_of_notMem_tsupport hx]
  ext1 v; ext1 w
  simp

/-! ### The curvature of a perturbed potential -/

omit [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ] in
/-- **The curvature of `A + B`** is `F + d_A B + [B, B]`, for a potential `A` with curvature `F` and
a one-form `B` with a weak derivative. -/
theorem HasCurvatureOn.add {B : E → E →L[ℝ] S.NormedLieAlgebra}
    {DB : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hF : S.HasCurvatureOn Ω A F μ)
    (hB : HasWeakFDerivOn μ Ω B DB) :
    S.HasCurvatureOn Ω (fun x => A x + B x) (fun x => F x +
      (S.covariantDerivOfFDeriv (A x) (B x) (DB x) -
        (S.covariantDerivOfFDeriv (A x) (B x) (DB x)).flip) +
      (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (B x) (B x)) μ := by
  obtain ⟨D, hD, hFD⟩ := hasCurvatureOn_iff.1 hF
  refine hasCurvatureOn_iff.2 ⟨_, hD.add hB, ?_⟩
  filter_upwards [hFD] with x hx
  rw [hx]
  exact S.curvatureOfFDeriv_add.symm

omit [IsFiniteMeasureOnCompacts μ] in
/-- **The curvature of `A + φ`** for a test one-form `φ` is `F + d_A φ + [φ, φ]`. -/
theorem HasCurvatureOn.add_testFunction [μ.IsAddHaarMeasure] (hF : S.HasCurvatureOn Ω A F μ)
    (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) :
    S.HasCurvatureOn Ω (fun x => A x + φ x) (fun x => F x +
      (S.covariantDerivOfFDeriv (A x) (φ x) (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x) -
        (S.covariantDerivOfFDeriv (A x) (φ x)
          (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)).flip) +
      (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (φ x) (φ x)) μ :=
  hF.add (φ.contDiff.of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv

omit [FiniteDimensional ℝ E] in
/-- The curvature of `A + φ` is as integrable as that of `A`, for a test one-form `φ` and a
potential `A` that is locally `Lᵖ`. -/
theorem memLp_curvature_add_testFunction {p : ℝ≥0∞} (hA : MemLpLoc p Ω A μ)
    (hF : MemLp F p (μ.restrict Ω)) (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) :
    MemLp (fun x => F x +
      (S.covariantDerivOfFDeriv (A x) (φ x) (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x) -
        (S.covariantDerivOfFDeriv (A x) (φ x)
          (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)).flip) +
      (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (φ x) (φ x)) p
      (μ.restrict Ω) := by
  -- `MemLp.add` needs `ESeminormedAddMonoid (E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)`. Instance search
  -- fails to find it through the two levels of operator norms, although it finds the seminormed
  -- group from which it is derived, so that group is made available as a local instance.
  let _ : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) := inferInstance
  exact (hF.add ((memLp_covariantDerivOfFDeriv_testFunction_sub_flip hA φ).restrict _)).add
    ((memLp_lie_testFunction p φ).restrict _)

end TauCeti.CompactMatrixStructureGroup
