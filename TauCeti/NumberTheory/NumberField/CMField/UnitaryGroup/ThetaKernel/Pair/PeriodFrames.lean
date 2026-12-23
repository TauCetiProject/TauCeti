/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.WittBump
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec.Uncurry
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.Topology.Algebra.Matrix.Curry
import TauCeti.Analysis.Matrix.UnitaryGroup.WittBump.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary.OrthogonalSum
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Conductor

/-!
# Real points and frames for comparing theta integrals on `U ⊕ X₁` and on `U`

Let `E` be a CM field with a CM type `Φ`, and let `U` and `X₁` be the Hermitian spaces with sign
vectors `u` on `b` and `s₁` on `n₁`, with sign form `J` on `U ⊕ X₁`. This file collects the
computations at the infinite places behind the identity that compares the theta integral of a
vector whose real slices are an exchange section on `U ⊕ X₁` with that of a vector whose real
slices are a bump function times a fixed vector on `U`.

For a Witt bump `(γ, k, σ)` near the frame `X₀ = (1; 0)` of `U` in `U ⊕ X₁`, write
`P(Y) = Matrix.frameProjectorWith γ J Y`; the bump and the unitary `k` are evaluated at the frames
`P(Y) X₀`.

* If `σ(P(h_w⁻¹ X₀) X₀) ≠ 0` at every infinite place `w`, a block diagonal real point `p` makes
  `(p h)_w k(P(h_w⁻¹ X₀) X₀)` trivial at every `w`.
* The real coordinates of a frame `g (M; 0)` at `w` are `g_w (r_w⁻¹ Φ_w(M_w); 0)`, with `r_w` the
  real scale of the Weil data.
* With `Z_w = r_w⁻¹ Φ_w(B_w)` for an invertible matrix `B` over `E_∞`, the conjugate determinants
  `conj(det Z_w)^{2 μ_w}` are expressed through the base change `χ'` of a character `χ` of weight
  `μ` and the idele norm of `det B`, both at the idele with infinite part `det B` and finite
  part `1`.

## Main results

* `TauCeti.exists_fockUnitaryAt_sumHom_mul_mul_eq_one`: block diagonal real points from a Witt bump.
* `TauCeti.fockUnitaryAt_sumHom_mul_inv_mul_fromRows`: `(p h)⁻¹ (Z; 0) = (h⁻¹ X₀) (p₁⁻¹ Z)`.
* `TauCeti.WeilData.curryCLE_realCoord_symm_mul_fromRows`: the real coordinates of a frame.
* `TauCeti.WeilData.prod_star_det_pow_eq_div`: the conjugate determinants of the real coordinates.

## References

Adapted from `New.Exchange.prod_conj_pow_eq_norm_div`, `New.Exchange.exists_unitary_pair_of_frame`,
`New.Exchange.atRealPlace_inv_sum_mul_fromRows` and steps of the proof of
`New.Exchange.isPeriodIdentity` in `src/New/Determinant/Exchange/RealVectors.lean` of the community
Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

section Scalars

/-- For `d ≠ 0` and real `c`,
`c^{2jm} conj(c^m d)^{2μ} = |(c^m d)^{j+μ}|² / ((d / |d|)^{2μ} |d|^{2j})`. -/
private theorem pow_mul_star_pow_eq_div (d : ℂ) (c : ℝ) (hd : d ≠ 0) (μ j m : ℕ) :
    (c : ℂ) ^ (2 * j * m) * star ((c : ℂ) ^ m * d) ^ (2 * μ) =
      ((‖((c : ℂ) ^ m * d) ^ (j + μ)‖ : ℝ) : ℂ) ^ 2 /
        ((d / ‖d‖) ^ (2 * μ) * ((‖d‖ : ℝ) : ℂ) ^ (2 * j)) := by
  have hd' : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd
  have h1 : star d ^ (2 * μ) * (d / ‖d‖) ^ (2 * μ) = (‖d‖ : ℂ) ^ (2 * μ) := by
    rw [← mul_pow, ← mul_div_assoc, Complex.star_def, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ hd']
  have hN : ((‖((c : ℂ) ^ m * d) ^ (j + μ)‖ : ℝ) : ℂ) ^ 2 =
      (((c ^ 2) ^ (m * (j + μ)) * (‖d‖ ^ 2) ^ (j + μ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      ← sq_abs c]
    congr 1
    ring
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ (div_ne_zero hd hd')) (pow_ne_zero _ hd')), hN]
  simp only [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
  push_cast
  rw [← Complex.star_def]
  linear_combination ((c : ℂ) ^ (2 * j * m) * ((c : ℂ) ^ m) ^ (2 * μ) * (‖d‖ : ℂ) ^ (2 * j)) * h1

/-- The product over a finite type of `pow_mul_star_pow_eq_div`, with exponents `μ_w` depending on
the factor: `∏ c_w^{2jm} · ∏ conj(c_w^m d_w)^{2μ_w}` is
`|∏ (c_w^m d_w)^{j+μ_w}|² / (∏ (d_w / |d_w|)^{2μ_w} · (∏ |d_w|)^{2j})`. -/
private theorem prod_pow_mul_prod_star_pow_eq {T : Type*} [Fintype T] (d : T → ℂ) (c : T → ℝ)
    (hd : ∀ w, d w ≠ 0) (μ : T → ℕ) (j m : ℕ) :
    (∏ w, (c w : ℂ) ^ (2 * j * m)) * ∏ w, star ((c w : ℂ) ^ m * d w) ^ (2 * μ w) =
      ((‖∏ w, ((c w : ℂ) ^ m * d w) ^ (j + μ w)‖ ^ 2 : ℝ) : ℂ) /
        ((∏ w, (d w / ‖d w‖) ^ (2 * μ w)) * ((∏ w, ‖d w‖ : ℝ) : ℂ) ^ (2 * j)) := by
  rw [← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun w _ ↦ pow_mul_star_pow_eq_div (d w) (c w) (hd w) (μ w) j m]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, norm_prod,
    Complex.ofReal_prod, Complex.ofReal_pow]

end Scalars

section Frames

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n₁ b : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype b] [DecidableEq b] {s₁ : n₁ → ℤˣ}

/-- If the bump function does not vanish at the frames `P(h_w⁻¹ X₀) X₀`, then a block diagonal
real point `p` makes `(p h)_w k(P(h_w⁻¹ X₀) X₀)` trivial at every infinite place. -/
theorem exists_fockUnitaryAt_sumHom_mul_mul_eq_one {u : b → ℤˣ}
    {γi : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n₁) b ℂ → Fock.unitaryGroup (Sum.elim u s₁)}
    {σ : Matrix (b ⊕ n₁) b ℂ → ℝ}
    (hW : IsWittBump (Fock.signMatrix (Sum.elim u s₁))
      (fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) γi k σ)
    (h : infiniteAdelicUnitaryGroup E (Sum.elim u s₁)) :
    ∃ p : infiniteAdelicUnitaryGroup E u × infiniteAdelicUnitaryGroup E s₁,
      (∀ w, σ (frameProjectorWith γi (Fock.signMatrix (Sum.elim u s₁))
        ((((fockUnitaryAt Φ w (Sum.elim u s₁) h⁻¹ : Fock.unitaryGroup (Sum.elim u s₁)) :
          GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
            fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) *
              fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) ≠ 0) →
      ∀ w, fockUnitaryAt Φ w (Sum.elim u s₁) (infiniteAdelicUnitaryGroup.sumHom E u s₁ p * h) *
        k (frameProjectorWith γi (Fock.signMatrix (Sum.elim u s₁))
          ((((fockUnitaryAt Φ w (Sum.elim u s₁) h⁻¹ : Fock.unitaryGroup (Sum.elim u s₁)) :
            GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
              fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) *
                fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) = 1 := by
  by_cases hσ : ∀ w, σ (frameProjectorWith γi (Fock.signMatrix (Sum.elim u s₁))
      ((((fockUnitaryAt Φ w (Sum.elim u s₁) h⁻¹ : Fock.unitaryGroup (Sum.elim u s₁)) :
        GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
          fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) *
            fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) ≠ 0
  swap
  · exact ⟨1, fun h' ↦ absurd h' hσ⟩
  choose c d hcd using fun w ↦ hW.exists_mul_fromBlocksGL_eq_of_ne_zero
    (Fock.signMatrix_sumElim u s₁) _ (hσ w)
  refine ⟨((fockUnitaryEquiv Φ u).symm c, (fockUnitaryEquiv Φ s₁).symm d), fun _ w ↦ ?_⟩
  have hsum : ((fockUnitaryAt Φ w (Sum.elim u s₁) (infiniteAdelicUnitaryGroup.sumHom E u s₁
      ((fockUnitaryEquiv Φ u).symm c, (fockUnitaryEquiv Φ s₁).symm d)) :
        Fock.unitaryGroup (Sum.elim u s₁)) : GL (b ⊕ n₁) ℂ) =
      fromBlocksGL ((c w : GL b ℂ), (d w : GL n₁ ℂ)) := by
    ext1
    rw [coe_fockUnitaryAt_sumHom, coe_fromBlocksGL, ← fockUnitaryEquiv_apply,
      ← fockUnitaryEquiv_apply, ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]
  have hGL := (hcd w).trans (congrArg (fun g : Fock.unitaryGroup (Sum.elim u s₁) ↦
    (g : GL (b ⊕ n₁) ℂ)) (map_inv (fockUnitaryAt Φ w (Sum.elim u s₁)) h))
  apply Subtype.ext
  rw [map_mul, Subgroup.coe_mul, Subgroup.coe_mul, hsum, eq_inv_mul_of_mul_eq hGL,
    Subgroup.coe_inv, Subgroup.coe_one]
  group

/-- The frame `(p h)⁻¹ (Z; 0)` is `h⁻¹ X₀` times `p₁⁻¹ Z`. -/
theorem fockUnitaryAt_sumHom_mul_inv_mul_fromRows {m : Type*} {u : b → ℤˣ}
    (p : infiniteAdelicUnitaryGroup E u × infiniteAdelicUnitaryGroup E s₁)
    (h : infiniteAdelicUnitaryGroup E (Sum.elim u s₁)) (w : InfinitePlace E) (Z : Matrix b m ℂ) :
    (((fockUnitaryAt Φ w (Sum.elim u s₁) (infiniteAdelicUnitaryGroup.sumHom E u s₁ p * h)⁻¹ :
      Fock.unitaryGroup (Sum.elim u s₁)) : GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
        fromRows Z (0 : Matrix n₁ m ℂ) =
      ((((fockUnitaryAt Φ w (Sum.elim u s₁) h⁻¹ : Fock.unitaryGroup (Sum.elim u s₁)) :
        GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
          fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) *
        ((((fockUnitaryAt Φ w u p.1⁻¹ : Fock.unitaryGroup u) : GL b ℂ) : Matrix b b ℂ) * Z) := by
  rw [_root_.mul_inv_rev, map_mul, Subgroup.coe_mul, Units.val_mul, ← map_inv,
    coe_fockUnitaryAt_sumHom, Matrix.mul_assoc, fromBlocks_mul_fromRows]
  simp only [Matrix.mul_assoc, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, Prod.fst_inv]

namespace WeilData

/-- The real coordinates of the frame `g (M; 0)` are `g_w (r_w⁻¹ Φ_w(M_w); 0)`. -/
theorem curryCLE_realCoord_symm_mul_fromRows {m : Type*} {s : b ⊕ n₁ → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) (M : Matrix b m (InfiniteAdeleRing E))
    (w : InfinitePlace E) :
    curryCLE ℂ (InfinitePlace E) (b ⊕ n₁) m (W.realCoord.symm (adelicUncurry E (b ⊕ n₁) m
      (((g : GL (b ⊕ n₁) (InfiniteAdeleRing E)) : Matrix (b ⊕ n₁) (b ⊕ n₁) (InfiniteAdeleRing E)) *
        fromRows M 0, 0)).1) w =
      (((fockUnitaryAt Φ w s g : Fock.unitaryGroup s) : GL (b ⊕ n₁) ℂ) :
        Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
        fromRows (((W.realScale w : ℂ)⁻¹) • M.map (Φ.infiniteAdeleToComplex w)) 0 := by
  -- The real coordinates of the entries are `r_w⁻¹ Φ_w(g (M; 0))`.
  have h : curryCLE ℂ (InfinitePlace E) (b ⊕ n₁) m (W.realCoord.symm (adelicUncurry E (b ⊕ n₁) m
      (((g : GL (b ⊕ n₁) (InfiniteAdeleRing E)) :
        Matrix (b ⊕ n₁) (b ⊕ n₁) (InfiniteAdeleRing E)) * fromRows M 0, 0)).1) w =
      (W.realScale w : ℂ)⁻¹ • (((g : GL (b ⊕ n₁) (InfiniteAdeleRing E)) :
        Matrix (b ⊕ n₁) (b ⊕ n₁) (InfiniteAdeleRing E)) * fromRows M 0).map
          (Φ.infiniteAdeleToComplex w) := by
    rw [← W.of_realCoord_symm_vec_transpose]
    ext i j
    simp
  rw [h, coe_fockUnitaryAt, CMType.coe_unitaryAt, Matrix.map_mul, fromRows_map,
    Matrix.map_zero _ (map_zero _), ← Matrix.mul_smul]
  congr 1
  ext (i | i) j <;> simp

end WeilData

end Frames

section Determinants

/-! The base change `ofNormOneHom` of a norm-one character needs `E : Type`. -/

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {b : Type*} [Fintype b] [DecidableEq b]

namespace WeilData

/-- The determinants `det Z_w` of the real coordinates `Z_w = r_w⁻¹ Φ_w(B_w)` of an invertible
matrix `B` over `E_∞`, for a character `χ` of weight `μ` with base change `χ'`, satisfy
`∏_w conj(det Z_w)^{2μ_w} = ∏_w r_w^{2j|b|} · |∏_w (det Z_w)^{j+μ_w}|² / (χ'(det B) ‖det B‖^j)`.
Here `det B` is read as the idele with infinite part `det B` and finite part `1`, and
`‖det B‖^j` is `(√‖det B‖)^{2j}` for the idele norm `‖·‖`. -/
theorem prod_star_det_pow_eq_div {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
    {μ : InfinitePlace E → ℕ} (hwt : Φ.HasWeightTamePart (fun w ↦ (μ w : ℤ)) ψ χ) (j : ℕ)
    (B : GL b (InfiniteAdeleRing E)) :
    ∏ w, star (((W.realScale w : ℂ)⁻¹ •
        (B : Matrix b b (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w)).det) ^ (2 * μ w) =
      (∏ w, (W.realScale w : ℂ) ^ (2 * j * Fintype.card b)) *
        ((‖∏ w, ((W.realScale w : ℂ)⁻¹ • (B : Matrix b b (InfiniteAdeleRing E)).map
          (Φ.infiniteAdeleToComplex w)).det ^ (j + μ w)‖ ^ 2 : ℝ) : ℂ) /
        (((ofNormOneHom (circleNormOneAutomorphicCharacter χ hχ))
            (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det B)) : ℂ) *
          ((√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E
            (GeneralLinearGroup.det B)) : ℝ≥0) : ℝ) : ℂ) ^ (2 * j))) := by
  let d (w : InfinitePlace E) : ℂ :=
    Φ.completionEmbedding w
      (((GeneralLinearGroup.det B : (InfiniteAdeleRing E)ˣ) : InfiniteAdeleRing E) w)
  let c (w : InfinitePlace E) : ℝ := (W.realScale w)⁻¹
  have hd (w : InfinitePlace E) : d w ≠ 0 := by
    simp only [d, ne_eq, map_eq_zero_iff _ (Φ.completionEmbedding w).injective]
    exact (Units.isUnit (GeneralLinearGroup.det B)).apply w |>.ne_zero
  have hZdet (w : InfinitePlace E) : ((W.realScale w : ℂ)⁻¹ •
      (B : Matrix b b (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w)).det =
        (c w : ℂ) ^ Fintype.card b * d w := by
    simp only [c, d, Complex.ofReal_inv]
    rw [W.det_inv_realScale_smul_map, CMType.infiniteAdeleToComplex_apply,
      GeneralLinearGroup.val_det_apply]
  have hN : √((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E
      (GeneralLinearGroup.det B)) : ℝ≥0) : ℝ) = ∏ w, ‖d w‖ := by
    rw [coe_ideleNorm_ofInfiniteIdele_of_isTotallyComplex, Finset.prod_pow,
      Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
    simp only [d, CMType.norm_completionEmbedding]
  have hR : (∏ w, (W.realScale w : ℂ) ^ (2 * j * Fintype.card b)) *
      ∏ w, (c w : ℂ) ^ (2 * j * Fintype.card b) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have : (W.realScale w : ℂ) ≠ 0 := by exact_mod_cast (W.realScale_pos w).ne'
    simp only [c, Complex.ofReal_inv, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ this)]
  have hν' : ((ofNormOneHom (circleNormOneAutomorphicCharacter χ hχ))
      (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det B)) : ℂ) =
        ∏ w, (d w / ‖d w‖) ^ (2 * μ w) := by
    rw [hwt.coe_ofNormOneHom_ofInfiniteIdele hχ (GeneralLinearGroup.det B)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← zpow_natCast]
    push_cast
    rfl
  simp only [hZdet]
  rw [hν', hN, ← one_mul (∏ w, star ((c w : ℂ) ^ Fintype.card b * d w) ^ (2 * μ w)), ← hR,
    mul_assoc, prod_pow_mul_prod_star_pow_eq d c hd μ j,
    mul_div_assoc]

end WeilData

end Determinants

end TauCeti
