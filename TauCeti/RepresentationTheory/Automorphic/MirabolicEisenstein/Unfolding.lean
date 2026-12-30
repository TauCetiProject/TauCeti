/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Unfolding
public import TauCeti.RepresentationTheory.Automorphic.MirabolicEisenstein.Basic
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.CharEigendistribution
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant

/-!
# The mirabolic Eisenstein series as a sum over `P(K) \ GL_n(K)`

Let `K` be a number field with adeles `𝔸`, let `ι` be a finite type with `n` elements and let
`i : ι`. For a function `Φ` on `𝔸^ι`, a Hecke character `η` and a Haar measure `μ` on the ideles,
put

`f(g, s) = |det g| ^ s ∫_{𝔸^×} Φ (a eᵢ g) |a| ^ (n s) η (a) d^×a`

(`mirabolicSection`), where `eᵢ g` is the `i`th row of `g`. If the `i`th row of `p ∈ GL_ι(𝔸)` is
`t eᵢ`, then `f(p g, s) = |det p| ^ s |t| ^ (-n s) η (t)⁻¹ f(g, s)`
(`mirabolicSection_mul_of_row_eq`): this is a section of a representation induced from the maximal
parabolic subgroup `P` of matrices whose `i`th row vanishes off the diagonal, of type `(n - 1, 1)`
when `i` is the last index. By the product formula `f` is left invariant under `P(K)`
(`mirabolicSection_map_mul`), and the mirabolic Eisenstein series is

`E(g, s) = ∑_{γ ∈ P(K) \ GL_ι(K)} f(γ g, s)`

for `Φ ∈ S(𝔸^ι)`, with absolute convergence for `Re s > 1` when `η` is unitary
(`hasSum_mirabolicSection`). Indeed a nonzero vector of `K^ι` is `u eᵢ γ` for a unique coset
`P(K) γ` and, for a fixed representative `γ`, a unique `u ∈ K^×`
(`hyperplaneStabilizerQuotientProdUnitsEquiv`); the sum over `u` unfolds the integral over
`K^× \ 𝔸^×` to an integral over `𝔸^×` as in Tate's thesis.

For `n = 1` the sum has one term, and `E(1, s)` is Tate's zeta integral `∫ Φ (a) |a| ^ s η (a) d^×a`
(`mirabolicEisenstein_one_eq_integral`).

The measure on `K^× \ 𝔸^×` is the one induced by `μ`: the image of `μ` restricted to a fundamental
domain `D` for the principal ideles, which exists for every `μ`
(`Subgroup.exists_isFundamentalDomain_mul_left`) and gives a Haar measure
(`isHaarMeasure_map_mk_restrict`).

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicSection μ η Φ s i g`: the section `f(g, s)`.

## Main results

* `TauCeti.GlobalNumberFields.integrable_mirabolicSection_integrand`: absolute convergence of the
  section.
* `TauCeti.GlobalNumberFields.mirabolicSection_mul`: translating `g` on the right by `h` replaces
  `Φ` by `x ↦ Φ (x h)` and multiplies by `|det h| ^ s`.
* `TauCeti.GlobalNumberFields.mirabolicSection_mul_of_row_eq`,
  `TauCeti.GlobalNumberFields.mirabolicSection_map_mul`: equivariance under `P(𝔸)` and invariance
  under `P(K)`.
* `TauCeti.GlobalNumberFields.hasSum_mirabolicSection`: the unfolding of the series.
* `TauCeti.GlobalNumberFields.mirabolicEisenstein_eq_mirabolicSection`,
  `TauCeti.GlobalNumberFields.mirabolicEisenstein_one_eq_integral`: the case `n = 1`.

## References

* J. W. Cogdell, *Lectures on `L`-functions, converse theorems, and functoriality for `GL_n`*,
  in *Lectures on Automorphic `L`-functions*, Fields Institute Monographs 20 (2004).
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing NNReal MatrixGroups

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (IdeleGroup (𝓞 K) K)]

/-- **The section of the mirabolic Eisenstein series**: with `n = #ι`,
`f(g, s) = |det g| ^ s ∫ Φ (a eᵢ g) |a| ^ (n s) η (a) dμ(a)`, an integral over the ideles, where
`eᵢ g` is the `i`th row of `g`. -/
def mirabolicSection (μ : Measure (IdeleGroup (𝓞 K) K)) (η : HeckeCharacter K)
    (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (i : ι) (g : GL ι 𝔸[K]) : ℂ :=
  (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
    ∫ a : IdeleGroup (𝓞 K) K,
      ((η * HeckeCharacter.normPow K (Fintype.card ι * s)) (a : IdeleClassGroup (𝓞 K) K) : ℂ) *
        Φ ((a : 𝔸[K]) • (g : Matrix ι ι 𝔸[K]).row i) ∂μ

theorem mirabolicSection_def (μ : Measure (IdeleGroup (𝓞 K) K)) (η : HeckeCharacter K)
    (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (i : ι) (g : GL ι 𝔸[K]) :
    mirabolicSection μ η Φ s i g =
      (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
        ∫ a : IdeleGroup (𝓞 K) K,
          ((η * HeckeCharacter.normPow K (Fintype.card ι * s))
            (a : IdeleClassGroup (𝓞 K) K) : ℂ) *
              Φ ((a : 𝔸[K]) • (g : Matrix ι ι 𝔸[K]).row i) ∂μ :=
  (rfl)

/-! ### Convergence and dependence on `Φ` -/

section Convergence

variable [BorelSpace (IdeleGroup (𝓞 K) K)] (μ : Measure (IdeleGroup (𝓞 K) K)) [μ.IsHaarMeasure]
  {η : HeckeCharacter K} {Φ : (ι → 𝔸[K]) → ℂ} {s : ℂ}

/-- **Absolute convergence of the section.** For `Φ ∈ S(𝔸^ι)`, `n = #ι` and a Hecke character `η`
with `|η (a)| = |a| ^ σ`, the integral defining `f(g, s)` converges absolutely when
`1 < σ + n Re s`. -/
theorem integrable_mirabolicSection_integrand (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hs : 1 < η.shift + Fintype.card ι * s.re) (i : ι) (g : GL ι 𝔸[K]) :
    Integrable (fun a : IdeleGroup (𝓞 K) K ↦
      ((η * HeckeCharacter.normPow K (Fintype.card ι * s)) (a : IdeleClassGroup (𝓞 K) K) : ℂ) *
        Φ ((a : 𝔸[K]) • (g : Matrix ι ι 𝔸[K]).row i)) μ :=
  integrable_mul_of_mem_adeleSchwartzBruhat μ (comp_smul_row_mem_adeleSchwartzBruhat g i hΦ)
    (by simpa using hs)

/-- The section is additive in `Φ ∈ S(𝔸^ι)`, in the range of absolute convergence. -/
theorem mirabolicSection_add {Φ' : (ι → 𝔸[K]) → ℂ} (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hΦ' : Φ' ∈ adelePiSchwartzBruhat K ι) (hs : 1 < η.shift + Fintype.card ι * s.re) (i : ι)
    (g : GL ι 𝔸[K]) :
    mirabolicSection μ η (Φ + Φ') s i g =
      mirabolicSection μ η Φ s i g + mirabolicSection μ η Φ' s i g := by
  simp only [mirabolicSection_def, ← mul_add, Pi.add_apply]
  rw [← integral_add (integrable_mirabolicSection_integrand μ hΦ hs i g)
    (integrable_mirabolicSection_integrand μ hΦ' hs i g)]
  simp only [mul_add]

end Convergence

section Dependence

variable (μ : Measure (IdeleGroup (𝓞 K) K)) (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ)
  (i : ι)

/-- The section of `Φ = 0` is `0`. -/
@[simp]
theorem mirabolicSection_zero : mirabolicSection μ η (0 : (ι → 𝔸[K]) → ℂ) s i = 0 := by
  ext g
  simp [mirabolicSection_def]

/-- The section is homogeneous in `Φ`. -/
theorem mirabolicSection_const_mul (r : ℂ) (g : GL ι 𝔸[K]) :
    mirabolicSection μ η (fun x ↦ r * Φ x) s i g = r * mirabolicSection μ η Φ s i g := by
  simp only [mirabolicSection_def, mul_left_comm _ r, integral_const_mul]

/-- **Right translation of the section**: `f(g h, s)` for `Φ` is `|det h| ^ s f(g, s)` for
`x ↦ Φ (x h)`. -/
theorem mirabolicSection_mul (g h : GL ι 𝔸[K]) :
    mirabolicSection μ η Φ s i (g * h) =
      (((ideleNorm (GeneralLinearGroup.det h) : ℝ≥0) : ℝ) : ℂ) ^ s *
        mirabolicSection μ η (fun x ↦ Φ (x ᵥ* (h : Matrix ι ι 𝔸[K]))) s i g := by
  simp only [mirabolicSection_def, GeneralLinearGroup.ideleNorm_det_mul_cpow, Units.val_mul,
    row_mul_eq_vecMul_row, smul_vecMul]
  ring

end Dependence

/-! ### Equivariance of the section -/

section Equivariance

variable [MeasurableMul (IdeleGroup (𝓞 K) K)] (μ : Measure (IdeleGroup (𝓞 K) K))
  [μ.IsMulLeftInvariant] (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) {i : ι}

/-- **Equivariance of the section under the maximal parabolic subgroup.** If the `i`th row of
`p ∈ GL_ι(𝔸)` is `t eᵢ`, then `f(p g, s) = |det p| ^ s (η (t) |t| ^ (n s))⁻¹ f(g, s)`. -/
theorem mirabolicSection_mul_of_row_eq {p : GL ι 𝔸[K]} {t : IdeleGroup (𝓞 K) K}
    (hp : (p : Matrix ι ι 𝔸[K]).row i = Pi.single i (t : 𝔸[K])) (g : GL ι 𝔸[K]) :
    mirabolicSection μ η Φ s i (p * g) =
      (((ideleNorm (GeneralLinearGroup.det p) : ℝ≥0) : ℝ) : ℂ) ^ s *
        ((η * HeckeCharacter.normPow K (Fintype.card ι * s))
          (t : IdeleClassGroup (𝓞 K) K) : ℂ)⁻¹ * mirabolicSection μ η Φ s i g := by
  have hrow : ((p * g : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]).row i =
      (t : 𝔸[K]) • (g : Matrix ι ι 𝔸[K]).row i := by
    rw [Units.val_mul, row_mul_eq_vecMul_row, hp, single_vecMul]
  rw [mirabolicSection_def, mirabolicSection_def, GeneralLinearGroup.ideleNorm_det_mul_cpow, hrow]
  set χ := η * HeckeCharacter.normPow K (Fintype.card ι * s)
  have hint : ∫ a : IdeleGroup (𝓞 K) K, (χ (a : IdeleClassGroup (𝓞 K) K) : ℂ) *
        Φ ((a : 𝔸[K]) • (t : 𝔸[K]) • (g : Matrix ι ι 𝔸[K]).row i) ∂μ =
      (χ (t : IdeleClassGroup (𝓞 K) K) : ℂ)⁻¹ *
        ∫ a : IdeleGroup (𝓞 K) K, (χ (a : IdeleClassGroup (𝓞 K) K) : ℂ) *
          Φ ((a : 𝔸[K]) • (g : Matrix ι ι 𝔸[K]).row i) ∂μ := by
    simpa only [smul_eq_mul, MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.coe_ofClass,
      Units.val_mul, mul_smul, smul_comm (t : 𝔸[K])] using
      integral_char_smul_comp_mul_left (ν := μ)
        ((χ : IdeleClassGroup (𝓞 K) K →* ℂˣ).comp (QuotientGroup.mk' _))
        (fun a ↦ Φ ((a : 𝔸[K]) • (g : Matrix ι ι 𝔸[K]).row i)) t
  rw [hint]
  ring

/-- **The section is left invariant under `P(K)`**, the stabilizer in `GL_ι(K)` of the hyperplane
`{v | v i = 0}`. So `f(γ g, s)`, for `γ ∈ GL_ι(K)`, depends only on the coset `P(K) γ`. -/
theorem mirabolicSection_map_mul {γ : GL ι K} (hγ : γ ∈ hyperplaneStabilizer K i)
    (g : GL ι 𝔸[K]) :
    mirabolicSection μ η Φ s i (γ.map (algebraMap K 𝔸[K]) * g) = mirabolicSection μ η Φ s i g := by
  let t : Kˣ := Units.mk0 _ (apply_self_ne_zero_of_mem_hyperplaneStabilizer hγ)
  have hrow : (γ.map (algebraMap K 𝔸[K]) : Matrix ι ι 𝔸[K]).row i =
      Pi.single i (IdeleGroup.unitEmbedding (𝓞 K) K t : 𝔸[K]) := by
    ext j
    rw [row_apply, GeneralLinearGroup.map_apply]
    obtain rfl | hj := eq_or_ne j i
    · simp [t, IdeleGroup.val_unitEmbedding_apply]
    · rw [mem_hyperplaneStabilizer_iff.1 hγ j hj, map_zero, Pi.single_eq_of_ne hj]
  have ht : ((IdeleGroup.unitEmbedding (𝓞 K) K t : IdeleGroup (𝓞 K) K) :
      IdeleClassGroup (𝓞 K) K) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨t, rfl⟩
  rw [mirabolicSection_mul_of_row_eq μ η Φ s hrow, ht, map_one,
    GeneralLinearGroup.ideleNorm_det_map]
  simp

end Equivariance

/-! ### Unfolding -/

section Unfolding

variable {i : ι}

omit [MeasurableSpace (IdeleGroup (𝓞 K) K)] in
/-- The theta function of `F` on `𝔸^ι` is the sum over `γ ∈ P(K) \ GL_ι(K)` of the theta functions
on `𝔸` of the restrictions `x ↦ F (x eᵢ γ)` of `F` to the lines through the `i`th rows, wherever the
series defining it converges absolutely. -/
private theorem hasSum_adelicTheta_smul_row {F : (ι → 𝔸[K]) → ℂ} {a : IdeleGroup (𝓞 K) K}
    (hF : Summable fun ξ : {ξ : ι → K // ξ ≠ 0} ↦ F (a • fun j ↦ algebraMap K 𝔸[K] (ξ.val j))) :
    HasSum (fun q : Quotient (QuotientGroup.rightRel (hyperplaneStabilizer K i)) ↦
        adelicTheta K (fun x ↦ F (x • fun j ↦ algebraMap K 𝔸[K] ((q.out : Matrix ι ι K) i j))) a)
      (adelePiTheta K F a) := by
  let e := hyperplaneStabilizerQuotientProdUnitsEquiv (K := K) i
  have h := e.hasSum_iff.2 hF.hasSum
  rw [adelePiTheta_mk]
  refine h.prod_fiberwise fun q ↦ ?_
  have hq (u : Kˣ) : F (((a : 𝔸[K]) * algebraMap K 𝔸[K] u) •
      fun j ↦ algebraMap K 𝔸[K] ((q.out : Matrix ι ι K) i j)) =
        F (a • fun j ↦ algebraMap K 𝔸[K] ((e (q, u)).val j)) :=
    congrArg F (funext fun j ↦ by simp [e, Units.smul_def, mul_assoc])
  simp only [adelicTheta_mk, hq]
  exact (h.summable.prod_factor q).hasSum

omit [MeasurableSpace (IdeleGroup (𝓞 K) K)] in
/-- The Mellin transform of the theta function of `Ψ ∈ S(𝔸^ι)` is the sum over `P(K) \ GL_ι(K)` of
those of the theta functions of the restrictions of `Ψ` to lines, with absolute convergence. -/
private theorem hasSum_integral_mul_adelicTheta_smul_row
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {χ : HeckeCharacter K}
    (hχ : Fintype.card ι < χ.shift) {Ψ : (ι → 𝔸[K]) → ℂ} (hΨ : Ψ ∈ adelePiSchwartzBruhat K ι)
    (hline : ∀ q : Quotient (QuotientGroup.rightRel (hyperplaneStabilizer K i)),
      (fun x ↦ Ψ (x • fun j ↦ algebraMap K 𝔸[K] ((q.out : Matrix ι ι K) i j))) ∈
        adeleSchwartzBruhat K) :
    HasSum (fun q : Quotient (QuotientGroup.rightRel (hyperplaneStabilizer K i)) ↦
        ∫ c, (χ c : ℂ) * adelicTheta K
          (fun x ↦ Ψ (x • fun j ↦ algebraMap K 𝔸[K] ((q.out : Matrix ι ι K) i j))) c ∂ν)
      (∫ c, (χ c : ℂ) * adelePiTheta K Ψ c ∂ν) := by
  have hχc : Continuous fun c ↦ (χ c : ℂ) := Units.continuous_val.comp χ.continuous
  have hΨn : Continuous fun x ↦ (‖Ψ x‖ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_of_mem_adelePiSchwartzBruhat hΨ).norm
  -- the sum over the lines of the theta functions of `|Ψ|` is the theta function `θ` of `|Ψ|`
  set θ := adelePiTheta K fun x ↦ (‖Ψ x‖ : ℂ)
  have hθ (c) : HasSum (fun q : Quotient (QuotientGroup.rightRel (hyperplaneStabilizer K i)) ↦
      ‖(χ c : ℂ)‖ * (adelicTheta K
        (fun x ↦ (‖Ψ (x • fun j ↦ algebraMap K 𝔸[K] ((q.out : Matrix ι ι K) i j))‖ : ℂ)) c).re)
      (‖(χ c : ℂ)‖ * (θ c).re) := by
    induction c using QuotientGroup.induction_on with
    | H a => exact (Complex.hasSum_re (hasSum_adelicTheta_smul_row (F := fun x ↦ (‖Ψ x‖ : ℂ))
        (Complex.summable_ofReal.2 (summable_comp_smul_algebraMap hΨ a).norm))).mul_left _
  refine hasSum_integral_of_dominated_convergence
    (fun q c ↦ ‖(χ c : ℂ)‖ * (adelicTheta K
      (fun x ↦ (‖Ψ (x • fun j ↦ algebraMap K 𝔸[K] ((q.out : Matrix ι ι K) i j))‖ : ℂ)) c).re)
    (fun q ↦ (hχc.mul (continuous_adelicTheta (hline q))).aestronglyMeasurable)
    (fun q ↦ .of_forall fun c ↦ ?_) (.of_forall fun c ↦ (hθ c).summable) ?_
    (.of_forall fun c ↦ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_adelicTheta_le _ c) (norm_nonneg _)
  · simp only [(hθ _).tsum_eq]
    have hint := integrable_mul_adelePiTheta_of_norm_le hΨn hΨ (fun x ↦ by simp) ν hχ
    refine hint.mono (hχc.norm.mul (Complex.continuous_re.comp
      (continuous_adelePiTheta_of_norm_le hΨn hΨ fun x ↦ by simp))).aestronglyMeasurable
      (.of_forall fun c ↦ ?_)
    rw [norm_mul, norm_mul, norm_norm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)
  · induction c using QuotientGroup.induction_on with
    | H a => exact (hasSum_adelicTheta_smul_row (summable_comp_smul_algebraMap hΨ a)).mul_left _

/-- **Unfolding of the mirabolic Eisenstein series.** Let `μ` be a Haar measure on the ideles, `D`
a fundamental domain for the principal ideles and `ν` the induced measure on the idele class group.
For `Φ ∈ S(𝔸^ι)`, `n = #ι` and a Hecke character `η` with `|η (a)| = |a| ^ σ`, if `n < σ + n Re s`,
then `E(g, s) = ∑_{γ ∈ P(K) \ GL_ι(K)} f(γ g, s)`, with absolute convergence, where `P` is the
stabilizer of the hyperplane `{v | v i = 0}`. By `mirabolicSection_map_mul` the terms do not depend
on the representatives of the cosets. -/
theorem hasSum_mirabolicSection [BorelSpace (IdeleGroup (𝓞 K) K)]
    {μ : Measure (IdeleGroup (𝓞 K) K)} [μ.IsHaarMeasure] {D : Set (IdeleGroup (𝓞 K) K)}
    (hD : IsFundamentalDomain (IdeleGroup.principalSubgroup (𝓞 K) K) D μ) {η : HeckeCharacter K}
    {Φ : (ι → 𝔸[K]) → ℂ} (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) {s : ℂ}
    (hs : Fintype.card ι < η.shift + Fintype.card ι * s.re) (g : GL ι 𝔸[K]) :
    HasSum (fun q : Quotient (QuotientGroup.rightRel (hyperplaneStabilizer K i)) ↦
        mirabolicSection μ η Φ s i (q.out.map (algebraMap K 𝔸[K]) * g))
      (mirabolicEisenstein ((μ.restrict D).map QuotientGroup.mk) η Φ s g) := by
  have := isHaarMeasure_map_mk_restrict hD
  set ν : Measure (IdeleClassGroup (𝓞 K) K) := (μ.restrict D).map QuotientGroup.mk
  set χ := η * HeckeCharacter.normPow K (Fintype.card ι * s) with hχ
  have hχs : Fintype.card ι < χ.shift := by simpa [hχ] using hs
  let Ψ : (ι → 𝔸[K]) → ℂ := fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))
  have hΨ : Ψ ∈ adelePiSchwartzBruhat K ι := comp_vecMul_mem_adelePiSchwartzBruhat g hΦ
  -- the restriction of `Ψ` to the line through the `i`th row of the representative of `q`
  let v (q : Quotient (QuotientGroup.rightRel (hyperplaneStabilizer K i))) (x : 𝔸[K]) : ι → 𝔸[K] :=
    x • fun j ↦ algebraMap K 𝔸[K] ((q.out : Matrix ι ι K) i j)
  have hv (q) (x : 𝔸[K]) : Ψ (v q x) =
      Φ (x • ((q.out.map (algebraMap K 𝔸[K]) * g : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]).row i) := by
    have hrow : (fun j ↦ algebraMap K 𝔸[K] ((q.out : Matrix ι ι K) i j)) =
        (q.out.map (algebraMap K 𝔸[K]) : Matrix ι ι 𝔸[K]).row i := by
      ext j
      rw [row_apply, GeneralLinearGroup.val_map_apply, Matrix.map_apply]
    simp only [Ψ, v, hrow]
    rw [smul_vecMul, Units.val_mul, row_mul_eq_vecMul_row]
  have hf (q) : (fun x ↦ Ψ (v q x)) ∈ adeleSchwartzBruhat K := by
    simpa only [hv] using comp_smul_row_mem_adeleSchwartzBruhat _ i hΦ
  have hint (q) : Integrable (fun a : IdeleGroup (𝓞 K) K ↦
      (χ (a : IdeleClassGroup (𝓞 K) K) : ℂ) * Ψ (v q a)) μ := by
    simp only [hv]
    exact integrable_mirabolicSection_integrand μ hΦ
      (hs.trans_le' (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨i⟩))) i _
  -- each line contributes an integral over the ideles
  have hline (q) : ∫ c, (χ c : ℂ) * adelicTheta K (fun x ↦ Ψ (v q x)) c ∂ν =
      ∫ a : IdeleGroup (𝓞 K) K, (χ (a : IdeleClassGroup (𝓞 K) K) : ℂ) * Ψ (v q a) ∂μ :=
    (integral_mul_adelicTheta hD
      ((continuous_of_mem_adeleSchwartzBruhat (hf q)).comp Units.continuous_val).measurable
      (Units.continuous_val.comp χ.continuous).measurable
      (hint q)).2
  convert (hasSum_integral_mul_adelicTheta_smul_row ν hχs hΨ hf).mul_left
    ((((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s) using 1
  · ext q
    rw [mirabolicSection_def, hline, GeneralLinearGroup.ideleNorm_det_mul_cpow,
      GeneralLinearGroup.ideleNorm_det_map]
    simp only [hv, ← hχ, Units.val_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow,
      one_mul]
  · exact mirabolicEisenstein_def ..

/-! ### The case `n = 1` -/

/-- For `n = 1` the mirabolic Eisenstein series is its section: `P(K) \ GL₁(K)` is a point. -/
theorem mirabolicEisenstein_eq_mirabolicSection [Unique ι] [BorelSpace (IdeleGroup (𝓞 K) K)]
    {μ : Measure (IdeleGroup (𝓞 K) K)} [μ.IsHaarMeasure] {D : Set (IdeleGroup (𝓞 K) K)}
    (hD : IsFundamentalDomain (IdeleGroup.principalSubgroup (𝓞 K) K) D μ) {η : HeckeCharacter K}
    {Φ : (ι → 𝔸[K]) → ℂ} (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) {s : ℂ}
    (hs : 1 < η.shift + s.re) (g : GL ι 𝔸[K]) :
    mirabolicEisenstein ((μ.restrict D).map QuotientGroup.mk) η Φ s g =
      mirabolicSection μ η Φ s default g := by
  have hP (γ : GL ι K) : γ ∈ hyperplaneStabilizer K (default : ι) :=
    mem_hyperplaneStabilizer_iff.2 fun j hj ↦ (hj (Subsingleton.elim j _)).elim
  have : Unique (Quotient (QuotientGroup.rightRel (hyperplaneStabilizer K (default : ι)))) :=
    { default := Quotient.mk'' 1
      uniq := fun q ↦ Quotient.inductionOn q fun _ ↦
        Quotient.sound' (QuotientGroup.rightRel_apply.2 (hP _)) }
  refine ((hasSum_mirabolicSection (i := default) hD hΦ (by simpa using hs) g).unique
    (hasSum_unique _)).trans ?_
  exact mirabolicSection_map_mul μ η Φ s (hP _) g

/-- **For `n = 1` the mirabolic Eisenstein series is Tate's zeta integral**: for `f ∈ S(𝔸)` and
`|η (a)| = |a| ^ σ` with `σ + Re s > 1`, `E(1, s) = ∫ η (a) |a| ^ s f (a) d^×a`. -/
theorem mirabolicEisenstein_one_eq_integral [Unique ι] [BorelSpace (IdeleGroup (𝓞 K) K)]
    {μ : Measure (IdeleGroup (𝓞 K) K)} [μ.IsHaarMeasure] {D : Set (IdeleGroup (𝓞 K) K)}
    (hD : IsFundamentalDomain (IdeleGroup.principalSubgroup (𝓞 K) K) D μ) {η : HeckeCharacter K}
    {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) {s : ℂ} (hs : 1 < η.shift + s.re) :
    mirabolicEisenstein ((μ.restrict D).map QuotientGroup.mk) η
        (fun x : ι → 𝔸[K] ↦ f (x default)) s 1 =
      ∫ a : IdeleGroup (𝓞 K) K, (η (a : IdeleClassGroup (𝓞 K) K) : ℂ) *
        (((ideleNorm a : ℝ≥0) : ℝ) : ℂ) ^ s * f (a : 𝔸[K]) ∂μ := by
  rw [mirabolicEisenstein_eq_mirabolicSection hD (comp_eval_mem_adelePiSchwartzBruhat_iff.2 hf) hs,
    mirabolicSection_def]
  simp

end Unfolding

end TauCeti.GlobalNumberFields
