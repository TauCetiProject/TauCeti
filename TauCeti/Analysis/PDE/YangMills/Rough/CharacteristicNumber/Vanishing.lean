/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.DimensionFour
public import TauCeti.Analysis.Sobolev.VectorD1p.Membership
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Perturbation
import TauCeti.Analysis.Sobolev.VectorD1p.Embedding
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Vanishing of the characteristic number for potentials in `\dot H¹(ℝ⁴)`

Let `S` be a compact matrix structure group and let `A` be a global potential on a four-dimensional
space `E`. If `A` lies in `\dot H¹(E)`, that is, if `A ∈ L⁴` has a weak derivative in `L²`
(`TauCeti.MemD1p`), then its curvature is square integrable and its characteristic number
`χ(A) = -∫ ⟨F ∧ F⟩` is `0`
(`TauCeti.CompactMatrixStructureGroup.characteristicNumber_negInner_eq_zero_of_memD1p`). So a
connection with `χ ≠ 0` has no global potential in `\dot H¹`.

For a compactly supported potential of class `C²` the density of `χ` is a divergence. In an
orthonormal frame, with `A_i = A(eᵢ)`, the transgression formula reads

`2 (⟨F₀₁, F₂₃⟩ - ⟨F₀₂, F₁₃⟩ + ⟨F₀₃, F₁₂⟩) = ∂₀ K₁₂₃ - ∂₁ K₀₂₃ + ∂₂ K₀₁₃ - ∂₃ K₀₁₂`,

`K_{yzw} = ⟨A_y, ∂_z A_w - ∂_w A_z⟩ + ⟨A_z, ∂_w A_y - ∂_y A_w⟩ + ⟨A_w, ∂_y A_z - ∂_z A_y⟩
  + 2 ⟨A_y, [A_z, A_w]⟩`,

where `K` is the Chern–Simons three-form of `A`. The terms of fourth order in `A` cancel by the
Jacobi identity, and the terms with two derivatives by the symmetry of second derivatives. The
general case follows by density of the test functions in `\dot H¹`, because the curvature depends
continuously in `L²` on `A ∈ L⁴` and its derivative in `L²`.

## Main results

* `TauCeti.CompactMatrixStructureGroup.characteristicNumber_negInner_eq_zero_of_hasCompactSupport`:
  the characteristic number of a compactly supported `C²` potential vanishes.
* `TauCeti.CompactMatrixStructureGroup.characteristicNumber_negInner_eq_zero_of_memD1p`: the
  characteristic number vanishes on `\dot H¹`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 6.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The invariant inner product and the bracket -/

/-- The terms of fourth order in the transgression formula cancel by the Jacobi identity. -/
private theorem inner_lie_lie_cancel (a₀ a₁ a₂ a₃ : S.NormedLieAlgebra) :
    ⟪⁅a₀, a₁⁆, ⁅a₂, a₃⁆⟫ - ⟪⁅a₀, a₂⁆, ⁅a₁, a₃⁆⟫ + ⟪⁅a₀, a₃⁆, ⁅a₁, a₂⁆⟫ = 0 := by
  have hJ : ⁅a₁, ⁅a₂, a₃⁆⁆ - ⁅a₂, ⁅a₁, a₃⁆⁆ + ⁅a₃, ⁅a₁, a₂⁆⁆ = 0 := by
    rw [leibniz_lie a₁ a₂ a₃, ← lie_skew a₃ ⁅a₁, a₂⁆]
    abel
  rw [S.inner_lie_left, S.inner_lie_left, S.inner_lie_left, ← inner_sub_right,
    ← inner_add_right, hJ, inner_zero_right]

/-! ### The transgression formula -/

/-- The derivative in the direction `u` of the coefficient `K_{yzw}` of the Chern–Simons form, in
terms of the values `a` of the potential and `p`, `s` of its first and second derivatives. -/
private def transgressionDeriv {ι : Type*} (a : ι → S.NormedLieAlgebra)
    (p : ι → ι → S.NormedLieAlgebra) (s : ι → ι → ι → S.NormedLieAlgebra) (u y z w : ι) : ℝ :=
  ⟪p u y, p z w - p w z⟫ + ⟪a y, s u z w - s u w z⟫ +
    (⟪p u z, p w y - p y w⟫ + ⟪a z, s u w y - s u y w⟫) +
    (⟪p u w, p y z - p z y⟫ + ⟪a w, s u y z - s u z y⟫) +
    2 * (⟪p u y, ⁅a z, a w⁆⟫ - ⟪p u z, ⁅a y, a w⁆⟫ + ⟪p u w, ⁅a y, a z⁆⟫)

/-- The algebraic identity behind the transgression formula. -/
private theorem transgression_identity (a : Fin 4 → S.NormedLieAlgebra)
    (p : Fin 4 → Fin 4 → S.NormedLieAlgebra) (s : Fin 4 → Fin 4 → Fin 4 → S.NormedLieAlgebra)
    (hs : ∀ i j k, s i j k = s j i k) :
    2 * (⟪p 0 1 - p 1 0 + ⁅a 0, a 1⁆, p 2 3 - p 3 2 + ⁅a 2, a 3⁆⟫ -
        ⟪p 0 2 - p 2 0 + ⁅a 0, a 2⁆, p 1 3 - p 3 1 + ⁅a 1, a 3⁆⟫ +
        ⟪p 0 3 - p 3 0 + ⁅a 0, a 3⁆, p 1 2 - p 2 1 + ⁅a 1, a 2⁆⟫) =
      transgressionDeriv a p s 0 1 2 3 - transgressionDeriv a p s 1 0 2 3 +
        transgressionDeriv a p s 2 0 1 3 - transgressionDeriv a p s 3 0 1 2 := by
  have hJ := inner_lie_lie_cancel (a 0) (a 1) (a 2) (a 3)
  unfold transgressionDeriv
  rw [hs 1 0 2, hs 1 0 3, hs 2 0 1, hs 2 0 3, hs 3 0 1, hs 3 0 2, hs 2 1 0, hs 2 1 3, hs 3 1 0,
    hs 3 1 2, hs 3 2 0, hs 3 2 1]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  linear_combination 2 * hJ
    + 2 * real_inner_comm (p 2 3) ⁅a 0, a 1⁆ - 2 * real_inner_comm (p 3 2) ⁅a 0, a 1⁆
    - 2 * real_inner_comm (p 1 3) ⁅a 0, a 2⁆ + 2 * real_inner_comm (p 3 1) ⁅a 0, a 2⁆
    + 2 * real_inner_comm (p 1 2) ⁅a 0, a 3⁆ - 2 * real_inner_comm (p 2 1) ⁅a 0, a 3⁆
    - real_inner_comm (p 0 3) (p 1 2) + real_inner_comm (p 3 0) (p 1 2)
    + real_inner_comm (p 0 2) (p 1 3) - real_inner_comm (p 2 0) (p 1 3)
    + real_inner_comm (p 0 3) (p 2 1) - real_inner_comm (p 3 0) (p 2 1)
    - real_inner_comm (p 0 1) (p 2 3) + real_inner_comm (p 1 0) (p 2 3)
    - real_inner_comm (p 0 2) (p 3 1) + real_inner_comm (p 2 0) (p 3 1)
    + real_inner_comm (p 0 1) (p 3 2) - real_inner_comm (p 1 0) (p 3 2)

/-- The coefficient `K_{yzw}` of the Chern–Simons three-form of a potential. -/
private def chernSimonsCoeff (A : E → E →L[ℝ] S.NormedLieAlgebra) (y z w x : E) : ℝ :=
  ⟪A x y, fderiv ℝ A x z w - fderiv ℝ A x w z⟫ + ⟪A x z, fderiv ℝ A x w y - fderiv ℝ A x y w⟫ +
    ⟪A x w, fderiv ℝ A x y z - fderiv ℝ A x z y⟫ +
    2 * ⟪A x y, lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra (A x z) (A x w)⟫

variable {A : E → E →L[ℝ] S.NormedLieAlgebra}

private theorem contDiff_chernSimonsCoeff (hA : ContDiff ℝ 2 A) (y z w : E) :
    ContDiff ℝ 1 (chernSimonsCoeff A y z w) := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le one_le_two
  have hD : ContDiff ℝ 1 (fderiv ℝ A) := hA.fderiv_right (by norm_num)
  have ha (v : E) : ContDiff ℝ 1 fun x => A x v := hA1.clm_apply contDiff_const
  have hd (v v' : E) : ContDiff ℝ 1 fun x => fderiv ℝ A x v v' :=
    (hD.clm_apply contDiff_const).clm_apply contDiff_const
  have hb : ContDiff ℝ 1 fun x =>
      lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra (A x z) (A x w) :=
    ((lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).contDiff.comp (ha z)).clm_apply (ha w)
  exact ((((ha y).inner ℝ ((hd z w).sub (hd w z))).add
    ((ha z).inner ℝ ((hd w y).sub (hd y w)))).add
    ((ha w).inner ℝ ((hd y z).sub (hd z y)))).add (contDiff_const.mul ((ha y).inner ℝ hb))

private theorem hasCompactSupport_chernSimonsCoeff (hc : HasCompactSupport A) (y z w : E) :
    HasCompactSupport (chernSimonsCoeff A y z w) :=
  hc.mono fun x hx hAx => hx (by simp [chernSimonsCoeff, hAx])

private theorem fderiv_chernSimonsCoeff_apply (hA : ContDiff ℝ 2 A) (x u y z w : E) :
    fderiv ℝ (chernSimonsCoeff A y z w) x u =
      transgressionDeriv (A x) (fun i j => fderiv ℝ A x i j)
        (fun i j k => fderiv ℝ (fderiv ℝ A) x i j k) u y z w := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le one_le_two
  have hD : ContDiff ℝ 1 (fderiv ℝ A) := hA.fderiv_right (by norm_num)
  have hA' : HasDerivAt (fun t : ℝ => A (x + t • u)) (fderiv ℝ A x u) 0 :=
    (hA1.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt u
  have hD' : HasDerivAt (fun t : ℝ => fderiv ℝ A (x + t • u)) (fderiv ℝ (fderiv ℝ A) x u) 0 :=
    (hD.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt u
  have ha (v : E) : HasDerivAt (fun t : ℝ => A (x + t • u) v) (fderiv ℝ A x u v) 0 := by
    simpa using hA'.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hd (v v' : E) : HasDerivAt (fun t : ℝ => fderiv ℝ A (x + t • u) v v')
      (fderiv ℝ (fderiv ℝ A) x u v v') 0 := by
    simpa using (hD'.clm_apply (hasDerivAt_const (0 : ℝ) v)).clm_apply
      (hasDerivAt_const (0 : ℝ) v')
  have hb : HasDerivAt (fun t : ℝ => lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra
      (A (x + t • u) z) (A (x + t • u) w))
      (⁅A x z, fderiv ℝ A x u w⁆ + ⁅fderiv ℝ A x u z, A x w⁆) 0 := by
    simpa using (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).hasDerivAt_of_bilinear
      (fun _ => ha z) fun _ => ha w
  have hK : HasDerivAt (fun t : ℝ => chernSimonsCoeff A y z w (x + t • u)) _ 0 :=
    ((((ha y).inner ℝ ((hd z w).sub (hd w z))).add
      ((ha z).inner ℝ ((hd w y).sub (hd y w)))).add
      ((ha w).inner ℝ ((hd y z).sub (hd z y)))).add (((ha y).inner ℝ hb).const_mul 2)
  have hK' : HasDerivAt (fun t : ℝ => chernSimonsCoeff A y z w (x + t • u))
      (fderiv ℝ (chernSimonsCoeff A y z w) x u) 0 :=
    ((contDiff_chernSimonsCoeff hA y z w).differentiable one_ne_zero x).hasFDerivAt
      |>.hasLineDerivAt u
  rw [hK'.unique hK]
  have h₁ : ⟪A x y, ⁅A x z, fderiv ℝ A x u w⁆⟫ = ⟪fderiv ℝ A x u w, ⁅A x y, A x z⁆⟫ := by
    rw [← S.inner_lie_left, real_inner_comm]
  have h₂ : ⟪A x y, ⁅fderiv ℝ A x u z, A x w⁆⟫ = -⟪fderiv ℝ A x u z, ⁅A x y, A x w⁆⟫ := by
    rw [← S.inner_lie_left, ← lie_skew, inner_neg_left, S.inner_lie_left]
  simp only [transgressionDeriv, lieL_apply, Pi.sub_apply, zero_smul, add_zero, inner_add_right,
    h₁, h₂]
  ring

/-- **The transgression formula in dimension four**: the density of `⟨F ∧ F⟩` is a divergence. -/
private theorem inner_curvature_eq_fderiv_chernSimonsCoeff (hA : ContDiff ℝ 2 A) (b : Fin 4 → E)
    (x : E) :
    2 * (⟪S.curvatureOfFDeriv (A x) (fderiv ℝ A x) (b 0) (b 1),
          S.curvatureOfFDeriv (A x) (fderiv ℝ A x) (b 2) (b 3)⟫ -
        ⟪S.curvatureOfFDeriv (A x) (fderiv ℝ A x) (b 0) (b 2),
          S.curvatureOfFDeriv (A x) (fderiv ℝ A x) (b 1) (b 3)⟫ +
        ⟪S.curvatureOfFDeriv (A x) (fderiv ℝ A x) (b 0) (b 3),
          S.curvatureOfFDeriv (A x) (fderiv ℝ A x) (b 1) (b 2)⟫) =
      fderiv ℝ (chernSimonsCoeff A (b 1) (b 2) (b 3)) x (b 0) -
        fderiv ℝ (chernSimonsCoeff A (b 0) (b 2) (b 3)) x (b 1) +
        fderiv ℝ (chernSimonsCoeff A (b 0) (b 1) (b 3)) x (b 2) -
        fderiv ℝ (chernSimonsCoeff A (b 0) (b 1) (b 2)) x (b 3) := by
  have hsymm : IsSymmSndFDerivAt ℝ A x := hA.contDiffAt.isSymmSndFDerivAt (by simp)
  simp only [curvatureOfFDeriv_apply, fderiv_chernSimonsCoeff_apply hA]
  simpa only [transgressionDeriv] using transgression_identity (fun i => A x (b i))
    (fun i j => fderiv ℝ A x (b i) (b j))
    (fun i j k => fderiv ℝ (fderiv ℝ A) x (b i) (b j) (b k))
    fun i j k => congrArg (· (b k)) (hsymm.eq (b i) (b j))

/-! ### Compactly supported potentials -/

private theorem integral_sub_add_sub_eq_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f₀ f₁ f₂ f₃ : α → ℝ} (h₀ : Integrable f₀ ν) (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν)
    (h₃ : Integrable f₃ ν) (h₀' : ∫ x, f₀ x ∂ν = 0) (h₁' : ∫ x, f₁ x ∂ν = 0)
    (h₂' : ∫ x, f₂ x ∂ν = 0) (h₃' : ∫ x, f₃ x ∂ν = 0) :
    ∫ x, (f₀ x - f₁ x + f₂ x - f₃ x) ∂ν = 0 := by
  have h₀₁ : Integrable (fun x => f₀ x - f₁ x) ν := h₀.sub h₁
  have h₀₁₂ : Integrable (fun x => f₀ x - f₁ x + f₂ x) ν := h₀₁.add h₂
  rw [integral_sub h₀₁₂ h₃, integral_add h₀₁ h₂, integral_sub h₀ h₁, h₀', h₁', h₂', h₃']
  simp

variable [MeasurableSpace E] {μ : Measure E} [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] {e : OrthonormalBasis (Fin 4) ℝ E}

/-- **Compactly supported potentials have characteristic number `0`**: the density of
`χ(A) = -∫ ⟨F ∧ F⟩` is the exterior derivative of the Chern–Simons form of `A`. -/
theorem characteristicNumber_negInner_eq_zero_of_hasCompactSupport (hA : ContDiff ℝ 2 A)
    (hc : HasCompactSupport A) :
    S.characteristicNumber (k := 2) ⊤ e S.negInner A μ = 0 := by
  have hK := contDiff_chernSimonsCoeff hA
  have hKc := hasCompactSupport_chernSimonsCoeff hc
  have hi (u y z w : E) : Integrable (fun x => fderiv ℝ (chernSimonsCoeff A y z w) x u) μ :=
    integrable_fderiv_apply_of_hasCompactSupport (hK y z w) (hKc y z w) u
  have h0 (u y z w : E) : ∫ x, fderiv ℝ (chernSimonsCoeff A y z w) x u ∂μ = 0 :=
    integral_fderiv_apply_eq_zero_of_hasCompactSupport (hK y z w) (hKc y z w) u
  have hcurv : S.HasCurvatureOn ⊤ A (fun x => S.curvatureOfFDeriv (A x) (fderiv ℝ A x)) μ :=
    ContDiffOn.hasCurvatureOn (hA.of_le one_le_two).contDiffOn
  rw [hcurv.characteristicNumber_negInner_eq, Measure.restrict_coe_opens_top, neg_eq_zero]
  refine (integral_congr_ae (.of_forall fun x =>
    inner_curvature_eq_fderiv_chernSimonsCoeff hA e x)).trans ?_
  exact integral_sub_add_sub_eq_zero (hi _ _ _ _) (hi _ _ _ _) (hi _ _ _ _) (hi _ _ _ _)
    (h0 _ _ _ _) (h0 _ _ _ _) (h0 _ _ _ _) (h0 _ _ _ _)

/-! ### Potentials in `\dot H¹` -/

/-- **The characteristic number vanishes on `\dot H¹(ℝ⁴)`**: a global potential `A ∈ L⁴` with a weak
derivative in `L²` has `χ(A) = -∫ ⟨F ∧ F⟩ = 0`. -/
theorem characteristicNumber_negInner_eq_zero_of_memD1p (hA : MemD1p 4 2 ⊤ A μ) :
    S.characteristicNumber (k := 2) ⊤ e S.negInner A μ = 0 := by
  have hE : finrank ℝ E = 4 := by simp [finrank_eq_card_basis e.toBasis]
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hexp : (4 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹ := by
    rw [hE, Nat.cast_ofNat]
    exact ENNReal.HolderTriple.inv_add_inv_eq_inv 4 4 2
  obtain ⟨u, hu⟩ := exists_valueL_ae_eq_iff_memD1p.2 hA
  rw [← VectorD1p.coeFn_valueTopL] at hu
  rw [← characteristicNumber_congr_ae hu]
  set a := VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 u
  set D := VectorD1p.weakFDerivTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2 u
  -- Approximate `u` by test functions `φ j`.
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1
    (VectorD1p.denseRange_ofTestFunctionₗ (μ := μ) (V := E →L[ℝ] S.NormedLieAlgebra) (pstar := 4)
      (p := 2) ENNReal.ofNat_ne_top hexp u)
  choose φ hφ using hv
  have hφ2 (j : ℕ) : ContDiff ℝ 2 (φ j) := (φ j).contDiff.of_le (by simp)
  have hφ1 (j : ℕ) : ContDiff ℝ 1 (φ j) := (hφ2 j).of_le one_le_two
  have hlim4 : Tendsto (fun j => eLpNorm (⇑(φ j) - ⇑a) 4 μ) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      (((VectorD1p.valueTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2).continuous.tendsto u).comp
        hlim)).congr fun j => eLpNorm_congr_ae ?_
    rw [Function.comp_apply, ← hφ j, VectorD1p.valueTopL_ofTestFunctionₗ]
    exact (TestFunction.coeFn_ambientToLp (φ j)).sub .rfl
  have hlim2 : Tendsto (fun j => eLpNorm (fderiv ℝ (φ j) - ⇑D) 2 μ) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      (((VectorD1p.weakFDerivTopL μ (E →L[ℝ] S.NormedLieAlgebra) 4 2).continuous.tendsto u).comp
        hlim)).congr fun j => eLpNorm_congr_ae ?_
    rw [Function.comp_apply, ← hφ j, VectorD1p.weakFDerivTopL_ofTestFunctionₗ]
    exact (TestFunction.coeFn_ambientToLp_fderivCLM (k := ⊤) le_top (φ j)).sub .rfl
  -- The curvatures converge in `L²`.
  set C : ℝ≥0∞ := ((‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ : ℝ≥0) : ℝ≥0∞)
  have hC : C ≠ ∞ := ENNReal.coe_ne_top
  have ha4 : eLpNorm a 4 μ ≠ ∞ := (Lp.memLp a).eLpNorm_ne_top
  have hφ4 (j : ℕ) : eLpNorm (φ j) 4 μ ≤ eLpNorm (⇑(φ j) - ⇑a) 4 μ + eLpNorm a 4 μ := by
    simpa only [sub_add_cancel] using
      eLpNorm_add_le (f := ⇑(φ j) - ⇑a) (g := a) (p := 4) (μ := μ) Fact.out
  have hbound : Tendsto (fun j => 2 * eLpNorm (fderiv ℝ (φ j) - ⇑D) 2 μ +
      C * (eLpNorm (⇑(φ j) - ⇑a) 4 μ * (eLpNorm (⇑(φ j) - ⇑a) 4 μ + eLpNorm a 4 μ)) +
      C * (eLpNorm a 4 μ * eLpNorm (⇑(φ j) - ⇑a) 4 μ)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun j => eLpNorm (⇑(φ j) - ⇑a) 4 μ + eLpNorm a 4 μ) atTop
        (𝓝 (eLpNorm a 4 μ)) := by
      simpa only [zero_add] using hlim4.add_const (eLpNorm a 4 μ)
    have t₁ : Tendsto (fun j => 2 * eLpNorm (fderiv ℝ (φ j) - ⇑D) 2 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim2 (.inr ENNReal.ofNat_ne_top)
    have t₂ : Tendsto (fun j => eLpNorm (⇑(φ j) - ⇑a) 4 μ *
        (eLpNorm (⇑(φ j) - ⇑a) 4 μ + eLpNorm a 4 μ)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul hlim4 (.inr ha4) hsum (.inr ENNReal.zero_ne_top)
    have t₃ : Tendsto (fun j => eLpNorm a 4 μ * eLpNorm (⇑(φ j) - ⇑a) 4 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim4 (.inr ha4)
    simpa only [mul_zero, add_zero] using (t₁.add (ENNReal.Tendsto.const_mul t₂ (.inr hC))).add
      (ENNReal.Tendsto.const_mul t₃ (.inr hC))
  have hF : S.HasCurvatureOn ⊤ a (fun x => S.curvatureOfFDeriv (a x) (D x)) μ :=
    (VectorD1p.hasWeakFDerivOn_top u).hasCurvatureOn
  have hG (j : ℕ) : S.HasCurvatureOn ⊤ (φ j)
      (fun x => S.curvatureOfFDeriv (φ j x) (fderiv ℝ (φ j) x)) μ :=
    ContDiffOn.hasCurvatureOn (hφ1 j).contDiffOn
  have hlimF : Tendsto (fun j => eLpNorm
      ((fun x => S.curvatureOfFDeriv (φ j x) (fderiv ℝ (φ j) x)) -
        fun x => S.curvatureOfFDeriv (a x) (D x)) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ => bot_le) fun j => ?_
    refine (eLpNorm_curvatureOfFDeriv_sub_le (p := 4) one_le_two
      (hφ1 j).continuous.aestronglyMeasurable (Lp.aestronglyMeasurable a)
      ((hφ1 j).continuous_fderiv one_ne_zero).aestronglyMeasurable
      (Lp.aestronglyMeasurable D)).trans ?_
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hφ4 j)))) le_rfl
  have hF2 : MemLp (fun x => S.curvatureOfFDeriv (a x) (D x)) 2 μ :=
    memLp_curvatureOfFDeriv (Lp.memLp a) (Lp.memLp D)
  have hχ := hF.tendsto_characteristicNumber (k := 2) (e := e) (f := S.negInner)
    (l := atTop) (a := fun j => φ j)
    (G := fun j x => S.curvatureOfFDeriv (φ j x) (fderiv ℝ (φ j) x)) (.of_forall hG)
    (by rwa [Measure.restrict_coe_opens_top, Nat.cast_ofNat])
    (by simpa only [Measure.restrict_coe_opens_top, Nat.cast_ofNat] using hlimF)
  refine tendsto_nhds_unique hχ (tendsto_const_nhds.congr fun j => ?_)
  exact (characteristicNumber_negInner_eq_zero_of_hasCompactSupport (hφ2 j)
    (φ j).hasCompactSupport).symm

end CompactMatrixStructureGroup

end TauCeti
