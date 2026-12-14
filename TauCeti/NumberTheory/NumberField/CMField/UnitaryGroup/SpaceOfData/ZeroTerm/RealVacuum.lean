/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted
import TauCeti.Analysis.HeisenbergModel.Transport
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport

/-!
# The real vacuum in a mixed model

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, let `g` be
adapted to `t ∈ GL_p(𝔸)`, and let `T_ξ : 𝒮(V) → 𝒮(V₀)`, `ξ ∈ 𝔸^p`, be a family of bounded maps
with the mixed law of `D`, for instance the slices. The real projection `pr_∞` integrates the
Heisenberg translates `ϱ(y) f` against the Gaussian `e` over the real vectors `y`. Since `g` is
adapted, the real frames of `D` seen from `g` are unitary, so this integral can be taken in the
frame coordinates `(c, b, w)`. Under the mixed law, the `b`-integral is a Gaussian Fourier integral
and the `w`-integral is the real projection of `V₀`, so the real vacuum becomes a Gaussian in the
mixed model:
`T_{(t⁻¹)* a}(ω(g) pr_∞ f) = e(a)² pr_∞(T_0(ω(g) pr_∞ f))` for real vectors `a`.

## Main results

* `TauCeti.Fock.integral_heisenbergDatum_one_mul_gaussian`: `∫ β₁(y, b) e(b) dμ(b) = 2^N e(y)`.
* `TauCeti.CMType.measurePreserving_realMatrix_mulVec`: a unitary matrix over `E_∞` preserves the
  Fock measure of the real coordinates.
* `TauCeti.IsotropicSplitting.IsAdapted.map_projReal_eq_integral`: the real projection in the
  coordinates of the adapted frames.
* `TauCeti.IsotropicSplitting.IsAdapted.map_apply_dataWeilRep_projReal_eq_integral`:
  `M(T_{(t⁻¹)* x}(ω(g) pr_∞ f)) = e(x)² ∫ 2^N e(c)² M(pr_∞ T_{(t⁻¹)* c}(ω(g) f)) dc`.
* `TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_projReal_of_isMixedLaw`: the real vacuum
  is a Gaussian in the mixed model.

## References

Ported from `New.Space.Splitting.integral_beta_mul_realVac`,
`New.Space.Splitting.IsAdapted.map_projReal_eq_integral_frameAt`,
`New.Space.Splitting.IsAdapted.map_apply_omega_projReal_eq_integral` and
`New.Space.Splitting.IsAdapted.omega_projReal_of_isMixedLaw` in
`src/Lib/Weil/MixedModel/RealTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace Fock

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

omit [DecidableEq ι] in
@[simp]
theorem gaussian_zero : gaussian ι 0 = 1 := by
  simp [gaussian_apply]

omit [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- A Gaussian integral of a bounded continuous function splits along a splitting
`e : ι₁ ⊕ ι₂ ≃ ι` of the coordinates into iterated Gaussian integrals:
`∫ e(y) G(y) dμ(y) = ∫ ∫ e(y₁) e(y₂) G(y₁, y₂) dμ(y₂) dμ(y₁)`. -/
theorem integral_gaussian_smul_eq_integral_integral (e : ι₁ ⊕ ι₂ ≃ ι) {G : (ι → ℂ) → Y}
    (hG : Continuous G) {C : ℝ} (hC : ∀ y, ‖G y‖ ≤ C) :
    ∫ y, gaussian ι y • G y ∂measure ι =
      ∫ y₁, ∫ y₂, (gaussian ι₁ y₁ * gaussian ι₂ y₂) • G (coordSumEquiv ι₁ ι₂ e (y₁, y₂))
        ∂measure ι₂ ∂measure ι₁ := by
  classical
  have he : (1 : ι → ℤˣ) ∘ e = Sum.elim (1 : ι₁ → ℤˣ) (1 : ι₂ → ℤˣ) := by
    ext (j | j) <;> simp
  rw [(coordSum he).integral_eq_integral_prod (μ₁ := measure ι₁) (μ₂ := measure ι₂),
    integral_prod]
  · simp only [coordSum_equiv, gaussian_coordSumEquiv]
  · have h_int : Integrable (fun x : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ gaussian ι₁ x.1 * gaussian ι₂ x.2)
        ((measure ι₁).prod (measure ι₂)) :=
      integrable_gaussian.mul_prod integrable_gaussian
    refine (h_int.smul_bdd C (hG.comp (coordSum he).equiv.continuous).aestronglyMeasurable
      (.of_forall fun x ↦ hC _)).congr (.of_forall fun x ↦ ?_)
    simp [Pi.smul_apply', gaussian_coordSumEquiv]

/-- The **Gaussian Fourier integral**: `∫ β₁(y, b) e(b) dμ(b) = 2^|ι| e(y)` for the bicharacter
`β₁` of the positive definite form. -/
theorem integral_heisenbergDatum_one_mul_gaussian (y : ι → ℂ) :
    ∫ b, heisenbergDatum 1 y b * gaussian ι b ∂measure ι = 2 ^ Fintype.card ι * gaussian ι y := by
  have h_eq (b : ι → ℂ) : heisenbergDatum 1 y b * gaussian ι b =
      Complex.exp (-∑ i, (1 / 2 : ℂ) * (‖b i‖ : ℂ) ^ 2 + ∑ i, (-conj (y i) / 2) * b i +
        ∑ i, (y i / 2) * conj (b i)) := by
    simp only [heisenbergDatum_apply, gaussian_apply, signMatrix_one, one_mulVec, ← Complex.exp_add]
    congr 1
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [h_eq]
  rw [measure_def, integral_smul_measure,
    integral_cexp_neg_sum_mul_norm_sq_add (fun _ ↦ by norm_num), gaussian_apply,
    ENNReal.toReal_ofReal (by positivity), Finset.prod_const, Finset.card_univ, Complex.real_smul]
  have h_exp : ∑ i, -conj (y i) / 2 * (y i / 2) / (1 / 2) = (-∑ i, (‖y i‖ : ℂ) ^ 2) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.conj_mul']
    ring
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h_exp, ← mul_assoc, Complex.ofReal_pow, ← mul_pow]
  congr 2
  push_cast
  field_simp

omit [DecidableEq ι] in
/-- The parallelogram law for the Gaussian: `e(c) e(2x + c) = e(x)² e(x + c)²`. -/
theorem gaussian_mul_gaussian_add_add (x c : ι → ℂ) :
    gaussian ι c * gaussian ι (x + (x + c)) = gaussian ι x ^ 2 * gaussian ι (x + c) ^ 2 := by
  simp only [gaussian_apply, ← Complex.exp_add, ← Complex.exp_natCast_mul, Nat.cast_ofNat]
  congr 1
  simp only [Pi.add_apply, ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.ofReal_sum]
  have h (i : ι) : Complex.normSq (c i) + Complex.normSq (x i + (x i + c i)) =
      2 * Complex.normSq (x i) + 2 * Complex.normSq (x i + c i) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have hs : ∑ i, Complex.normSq (c i) + ∑ i, Complex.normSq (x i + (x i + c i)) =
      2 * ∑ i, Complex.normSq (x i) + 2 * ∑ i, Complex.normSq (x i + c i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ h i
  have hs' := congrArg ((↑) : ℝ → ℂ) hs
  push_cast at hs' ⊢
  linear_combination (-1 / 2 : ℂ) * hs'

omit [Fintype ι] [DecidableEq ι] in
variable (S : Type*) in
@[simp]
theorem blockSign_one : blockSign S (1 : ι → ℤˣ) = 1 :=
  (rfl)

end Fock

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)
  [DecidableEq (InfinitePlace E)] {n m : Type*} [Fintype m]

/-- The **real matrix** of an adelic matrix `M` over `E_∞`: the block diagonal complex matrix on
`ℂ^{Φ × m} → ℂ^{Φ × n}` whose block at the infinite place `w` is `Φ_w(M_w)`. -/
def realMatrix (M : Matrix n m (InfiniteAdeleRing E)) :
    Matrix (InfinitePlace E × n) (InfinitePlace E × m) ℂ :=
  fun x y ↦ if x.1 = y.1 then Φ.infiniteAdeleToComplex x.1 (M x.2 y.2) else 0

omit [NumberField E] [IsCMField E] [Fintype m] in
theorem realMatrix_apply (M : Matrix n m (InfiniteAdeleRing E)) (x : InfinitePlace E × n)
    (y : InfinitePlace E × m) :
    Φ.realMatrix M x y = if x.1 = y.1 then Φ.infiniteAdeleToComplex x.1 (M x.2 y.2) else 0 :=
  (rfl)

omit [IsCMField E] in
/-- The real matrix of `M` acts at the place `w` as `Φ_w(M_w)`. -/
theorem realMatrix_mulVec_apply (M : Matrix n m (InfiniteAdeleRing E))
    (y : InfinitePlace E × m → ℂ) (w : InfinitePlace E) (i : n) :
    (Φ.realMatrix M *ᵥ y) (w, i) = ∑ j, Φ.infiniteAdeleToComplex w (M i j) * y (w, j) := by
  simp only [mulVec, dotProduct, realMatrix_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single w (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
  simp

omit [Fintype m] in
/-- The real matrix of `Mᴴ N` is `realMatrix(M)ᴴ realMatrix(N)`. -/
theorem conjTranspose_realMatrix_mul_realMatrix [Fintype n] {k : Type*}
    (M : Matrix n m (InfiniteAdeleRing E)) (N : Matrix n k (InfiniteAdeleRing E)) :
    (Φ.realMatrix M)ᴴ * Φ.realMatrix N = Φ.realMatrix (Mᴴ * N) := by
  ext ⟨w, i⟩ ⟨w', j⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, realMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w (fun v _ hv ↦ by simp [hv]) (by simp)]
  by_cases hw : w = w'
  · subst hw
    simp [map_sum, CMType.infiniteAdeleToComplex_star, -CMType.infiniteAdeleToComplex_apply]
  · simp [hw]

omit [NumberField E] [IsCMField E] [Fintype m] in
/-- The real matrix of the identity is the identity. -/
@[simp]
theorem realMatrix_one [DecidableEq n] :
    Φ.realMatrix (1 : Matrix n n (InfiniteAdeleRing E)) = 1 := by
  ext ⟨w, i⟩ ⟨w', j⟩
  rw [realMatrix_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hw : w = w' <;> by_cases hij : i = j <;>
    simp [hw, hij, -CMType.infiniteAdeleToComplex_apply]

variable [Fintype n] [DecidableEq m]

/-- A real matrix with orthonormal columns keeps the Gaussian of the Fock model. -/
theorem gaussian_realMatrix_mulVec {M : Matrix n m (InfiniteAdeleRing E)} (hM : Mᴴ * M = 1)
    (y : InfinitePlace E × m → ℂ) :
    Fock.gaussian (InfinitePlace E × n) (Φ.realMatrix M *ᵥ y) =
      Fock.gaussian (InfinitePlace E × m) y := by
  have h_sq (x : InfinitePlace E × n → ℂ) : ∑ i, (‖x i‖ : ℂ) ^ 2 = star x ⬝ᵥ x := by
    simp [dotProduct, RCLike.conj_mul]
  have h_sq' (x : InfinitePlace E × m → ℂ) : ∑ i, (‖x i‖ : ℂ) ^ 2 = star x ⬝ᵥ x := by
    simp [dotProduct, RCLike.conj_mul]
  rw [Fock.gaussian_apply, Fock.gaussian_apply, h_sq, h_sq',
    ← star_dotProduct_conjTranspose_mul_mulVec, conjTranspose_realMatrix_mul_realMatrix, hM,
    realMatrix_one, one_mulVec]

/-- A real matrix with orthonormal columns between index sets of the same size carries the Fock
measure to the Fock measure. -/
theorem measurePreserving_realMatrix_mulVec {M : Matrix n m (InfiniteAdeleRing E)}
    (hM : Mᴴ * M = 1) (h_card : Fintype.card n = Fintype.card m) :
    MeasurePreserving (Φ.realMatrix M *ᵥ ·) (Fock.measure (InfinitePlace E × m))
      (Fock.measure (InfinitePlace E × n)) := by
  classical
  have h_left : (Φ.realMatrix M)ᴴ * Φ.realMatrix M = 1 := by
    rw [conjTranspose_realMatrix_mul_realMatrix, hM, realMatrix_one]
  have h_right : Φ.realMatrix M * (Φ.realMatrix M)ᴴ = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp [h_card])).1 h_left
  let φ : (InfinitePlace E × m → ℂ) ≃ₜ+ (InfinitePlace E × n → ℂ) :=
    { toFun := (Φ.realMatrix M *ᵥ ·)
      invFun := ((Φ.realMatrix M)ᴴ *ᵥ ·)
      left_inv y := by simp only [mulVec_mulVec, h_left, one_mulVec]
      right_inv y := by simp only [mulVec_mulVec, h_right, one_mulVec]
      map_add' := mulVec_add _
      continuous_toFun := continuous_const.matrix_mulVec continuous_id
      continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  exact ReproducingModel.measurePreserving_of_vacuum (φ := φ)
    (β := Fock.heisenbergDatum (1 : InfinitePlace E × n → ℤˣ))
    (β' := Fock.heisenbergDatum (1 : InfinitePlace E × m → ℤˣ)) _ _
    (gaussian_realMatrix_mulVec Φ hM)

end CMType

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)] {n m : Type*} [Fintype m]

/-- The real coordinates carry the real matrix of `M` to `M`:
`κ(realMatrix(M) y) = M κ(y)`. -/
theorem realCoord_realMatrix_mulVec (M : Matrix n m (InfiniteAdeleRing E))
    (y : InfinitePlace E × m → ℂ) :
    W.realCoord (Φ.realMatrix M *ᵥ y) = M *ᵥ W.realCoord y := by
  ext i : 1
  refine funext fun w ↦ (Φ.completionRingEquiv w).injective ?_
  rw [CMType.completionRingEquiv_apply, CMType.completionRingEquiv_apply,
    completionEmbedding_realCoord_apply, CMType.realMatrix_mulVec_apply,
    ← CMType.infiniteAdeleToComplex_apply, mulVec, dotProduct, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, CMType.infiniteAdeleToComplex_apply (a := W.realCoord y j),
    completionEmbedding_realCoord_apply]
  ring

/-- The real vector of `realMatrix(M) y` is the adelic matrix pair `(M, M_f)` applied to the
real vector of `y`, for any finite part `M_f`. -/
theorem realVec_realMatrix_mulVec
    (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]) (y : InfinitePlace E × m → ℂ) :
    W.realVec (Φ.realMatrix M.1 *ᵥ y) = M.adelicMulVec (W.realVec y) := by
  rw [realVec_apply, realVec_apply, realCoord_realMatrix_mulVec, Prod.adelicMulVec_apply,
    mulVec_zero]

omit [DecidableEq (InfinitePlace E)] in
/-- The real projection is idempotent. -/
@[simp]
theorem projReal_projReal [Fintype n] [DecidableEq n] (s : n → ℤˣ) (f : W.spaceOfData s) :
    W.projReal s (W.projReal s f) = W.projReal s f := by
  refine ReproducingModel.ext fun x ↦ ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [projReal_apply_coordEquiv, projReal_apply_coordEquiv, finVec_eq_coordEquiv,
    projReal_apply_coordEquiv, Fock.gaussian_zero, one_mul, finVec_eq_coordEquiv]

end WeilData

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **The real projection in the adapted frames.** Let `g` be adapted to `t` and `F` the frames
of `D` seen from `g` and scaled by `t`. For a bounded map `S` on the space of data,
`S(pr_∞ f) = ∫∫∫ e(c) e(b) e(w) S(ϱ(F(realVec c, realVec b, realVec w)) f) dw db dc`, for the
Gaussian `e` and the measures of the Fock models of the real coordinates. -/
theorem IsAdapted.map_projReal_eq_integral (hg : D.IsAdapted g t)
    (S : W.spaceOfData s →L[ℂ] Y) (f : W.spaceOfData s) :
    S (W.projReal s f) = ∫ c, ∫ b, ∫ w,
      (Fock.gaussian (InfinitePlace E × p) c * Fock.gaussian (InfinitePlace E × p) b *
          Fock.gaussian (InfinitePlace E × n₀) w) •
        S (W.dataHeisenbergRep s ((D.adelicFramesAt g t).adelicMulVec
          (Sum.elim (Sum.elim (W.realVec c).1 (W.realVec b).1) (W.realVec w).1,
            Sum.elim (Sum.elim (W.realVec c).2 (W.realVec b).2) (W.realVec w).2)) f)
        ∂Fock.measure (InfinitePlace E × n₀) ∂Fock.measure (InfinitePlace E × p)
        ∂Fock.measure (InfinitePlace E × p) := by
  classical
  set F := D.adelicFramesAt g t
  have hF : F.1ᴴ * F.1 = 1 := (isAdapted_iff.1 hg).conjTranspose_mul_self
  have h_card : Fintype.card n = Fintype.card ((p ⊕ p) ⊕ n₀) := by
    rw [Fintype.card_sum, Fintype.card_sum, D.card_eq]
    ring
  set G : (InfinitePlace E × ((p ⊕ p) ⊕ n₀) → ℂ) → Y :=
    fun y ↦ S (W.dataHeisenbergRep s (F.adelicMulVec (W.realVec y)) f)
  have hG : Continuous G := by fun_prop
  have hC (y) : ‖G y‖ ≤ ‖S‖ * ‖f‖ :=
    (S.le_opNorm _).trans_eq (by rw [HeisenbergDatum.Representation.norm_apply])
  set e₁ := Fock.blockSplitEquiv (InfinitePlace E) (Equiv.sumAssoc p p n₀).symm
  set e₂ := Fock.blockSplitEquiv (InfinitePlace E) (Equiv.refl (p ⊕ n₀))
  have h_split (c b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
      W.realVec (Fock.coordSumEquiv _ _ e₁ (c, Fock.coordSumEquiv _ _ e₂ (b, w))) =
        (Sum.elim (Sum.elim (W.realVec c).1 (W.realVec b).1) (W.realVec w).1,
          Sum.elim (Sum.elim (W.realVec c).2 (W.realVec b).2) (W.realVec w).2) := by
    rw [← adelicSplitEquiv_realVec, ← adelicSplitEquiv_realVec, adelicSplitEquiv_apply,
      adelicSplitEquiv_apply]
    ext ((i | i) | i) : 2 <;> simp
  have hmp := Φ.measurePreserving_realMatrix_mulVec hF h_card
  rw [projReal_apply, map_realIntegrated_eq_integral_realVec]
  simp_rw [ReproducingModel.vacuum_apply]
  rw [← hmp.map_eq, integral_map hmp.aemeasurable (by fun_prop)]
  simp_rw [Φ.gaussian_realMatrix_mulVec hF, realVec_realMatrix_mulVec]
  rw [Fock.integral_gaussian_smul_eq_integral_integral e₁ hG hC]
  refine integral_congr_ae (.of_forall fun c ↦ ?_)
  simp_rw [mul_comm (Fock.gaussian _ c), mul_smul]
  rw [Fock.integral_gaussian_smul_eq_integral_integral e₂ (by fun_prop)
    (C := ‖Fock.gaussian _ c‖ * (‖S‖ * ‖f‖)) fun y ↦ (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))]
  refine integral_congr_ae (.of_forall fun b ↦ integral_congr_ae (.of_forall fun w ↦ ?_))
  simp only [G, h_split, smul_smul]
  congr 1
  ring

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

/-- **The real projection under a mixed law.** Let `T` obey the law of a mixed model for `D`,
let `g` be adapted to `t`, and let `M` be a bounded map on the space of data of `V₀`. Then
`M(T_{t⁻* x}(ω(g) pr_∞ f)) = e(x)² ∫ 2^N e(c)² M(pr_∞ T_{t⁻* c}(ω(g) f)) dc` for real vectors
`x` and `c`, the Gaussian `e` and `N` the number of real coordinates of `c`. -/
theorem IsAdapted.map_apply_dataWeilRep_projReal_eq_integral (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (x : InfinitePlace E × p → ℂ) (M : W.spaceOfData s₀ →L[ℂ] Y)
    (f : W.spaceOfData s) :
    M (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
        (W.realVec x)) (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) =
      Fock.gaussian _ x ^ 2 • ∫ c, (2 ^ Fintype.card (InfinitePlace E × p) *
        Fock.gaussian _ c ^ 2) • M (W.projReal s₀
          (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
            (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec (W.realVec c))
              (W.dataWeilRep s h₄ h₇ g f))) ∂Fock.measure (InfinitePlace E × p) := by
  classical
  set tInv := ((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ)
  have h_proj (u : W.spaceOfData s₀) :
      ∫ w, Fock.gaussian _ w • M (W.dataHeisenbergRep s₀ (W.realVec w) u)
        ∂Fock.measure (InfinitePlace E × n₀) = M (W.projReal s₀ u) := by
    rw [projReal_apply, map_realIntegrated_eq_integral_realVec]
    simp_rw [ReproducingModel.vacuum_apply]
  have h_inner (c b : InfinitePlace E × p → ℂ) :
      ∫ w, (Fock.gaussian _ c * Fock.gaussian _ b * Fock.gaussian _ w) •
        M (T (tInv.adelicMulVec (W.realVec x)) (W.dataWeilRep s h₄ h₇ g
          (W.dataHeisenbergRep s ((D.adelicFramesAt g t).adelicMulVec
            (Sum.elim (Sum.elim (W.realVec c).1 (W.realVec b).1) (W.realVec w).1,
              Sum.elim (Sum.elim (W.realVec c).2 (W.realVec b).2) (W.realVec w).2)) f)))
          ∂Fock.measure (InfinitePlace E × n₀) =
        (Fock.heisenbergDatum 1 (x + (x + c)) b * (Fock.gaussian _ c * Fock.gaussian _ b)) •
          M (W.projReal s₀ (T (tInv.adelicMulVec (W.realVec (x + c)))
            (W.dataWeilRep s h₄ h₇ g f))) := by
    rw [← h_proj, ← integral_smul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [hT.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt, ← W.realVec_add, ← W.realVec_add,
      adelicHeisenbergDatum_realVec, Fock.blockSign_one, M.map_smul, smul_smul, smul_smul]
    congr 1
    ring
  have h_step (c : InfinitePlace E × p → ℂ) :
      ∫ b, ∫ w, (Fock.gaussian _ c * Fock.gaussian _ b * Fock.gaussian _ w) •
        M (T (tInv.adelicMulVec (W.realVec x)) (W.dataWeilRep s h₄ h₇ g
          (W.dataHeisenbergRep s ((D.adelicFramesAt g t).adelicMulVec
            (Sum.elim (Sum.elim (W.realVec c).1 (W.realVec b).1) (W.realVec w).1,
              Sum.elim (Sum.elim (W.realVec c).2 (W.realVec b).2) (W.realVec w).2)) f)))
          ∂Fock.measure (InfinitePlace E × n₀) ∂Fock.measure (InfinitePlace E × p) =
        Fock.gaussian _ x ^ 2 • (2 ^ Fintype.card (InfinitePlace E × p) *
          Fock.gaussian _ (x + c) ^ 2) • M (W.projReal s₀ (T (tInv.adelicMulVec
            (W.realVec (x + c))) (W.dataWeilRep s h₄ h₇ g f))) := by
    simp_rw [h_inner, mul_left_comm _ (Fock.gaussian _ c)]
    rw [integral_smul_const, integral_const_mul, Fock.integral_heisenbergDatum_one_mul_gaussian,
      smul_smul]
    congr 1
    linear_combination (2 ^ Fintype.card (InfinitePlace E × p) : ℂ) *
      Fock.gaussian_mul_gaussian_add_add x c
  have h_frame := hg.map_projReal_eq_integral W
    (M ∘L T (tInv.adelicMulVec (W.realVec x)) ∘L W.dataWeilRep s h₄ h₇ g) f
  simp only [ContinuousLinearMap.comp_apply] at h_frame
  rw [h_frame]
  simp_rw [h_step]
  rw [integral_smul]
  exact congrArg _ (integral_add_left_eq_self (fun c ↦
    (2 ^ Fintype.card (InfinitePlace E × p) * Fock.gaussian _ c ^ 2) •
      M (W.projReal s₀ (T (tInv.adelicMulVec (W.realVec c)) (W.dataWeilRep s h₄ h₇ g f)))) x)

/-- **The real vacuum is Gaussian in a mixed model.** Let `T` obey the law of a mixed model for
`D` and let `g` be adapted to `t`. Then `T_{t⁻* a}(ω(g) pr_∞ f) = e(a)² pr_∞(T_0(ω(g) pr_∞ f))`
for real vectors `a` and the Gaussian `e`. -/
theorem IsAdapted.apply_dataWeilRep_projReal_of_isMixedLaw (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (a : InfinitePlace E × p → ℂ) (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
        (W.realVec a)) (W.dataWeilRep s h₄ h₇ g (W.projReal s f)) =
      Fock.gaussian _ a ^ 2 • W.projReal s₀ (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  have h_zero := hg.map_apply_dataWeilRep_projReal_eq_integral W h₄ h₇ hT 0 (W.projReal s₀) f
  simp only [realVec_zero, Prod.adelicMulVec_apply, Prod.fst_zero, Prod.snd_zero, mulVec_zero,
    Prod.mk_zero_zero, projReal_projReal, Fock.gaussian_zero, one_pow, one_smul] at h_zero
  rw [h_zero]
  simpa only [ContinuousLinearMap.id_apply, Prod.adelicMulVec_apply] using
    hg.map_apply_dataWeilRep_projReal_eq_integral W h₄ h₇ hT a (.id ℂ _) f

end IsotropicSplitting

end TauCeti
