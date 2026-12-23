/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SplitSeparation
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.ExchangeSection.Projector
public import TauCeti.Analysis.Matrix.UnitaryGroup.WittBump
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# Real points and frames for the identity of periods

This file collects the computations at the infinite places behind the identity of periods of
Determinants 3.5 (b), which compares the theta integral of a vector of `(X', U ⊕ X₁)` whose real
slices are the exchange section with that of a vector of `(X', U)` whose real slices are a bump
function times a fixed vector.

* The character of a weight `e` at an idele with infinite part `a` and finite part `1` is
  `∏_w (Φ_w(a_w) / |Φ_w(a_w)|)^{2 e_w}`, and the idele norm of that idele is `∏_w |a_w|²`.
* The real coordinates of the infinite part of an adelic matrix `M` are `κ_w⁻¹ Φ_w(M_w)`, and those
  of a frame `g (M; 0)` are `g_w (κ_w⁻¹ Φ_w(M_w); 0)`.
* For a Witt bump `(γ, k, σ)` near `X₀ = (1; 0)` for the form of `U ⊕ X₁`, a unitary `g` with
  `σ(P(g X₀) X₀) ≠ 0` is `k(P(g X₀) X₀)` times a block diagonal unitary, so a block diagonal real
  point `p` makes `(p h)_w k(P(h_w⁻¹ X₀) X₀)` trivial at every infinite place.
* The scalar identity of the periods: the conjugate determinants of the real coordinates of `B`
  against the character of weight `μ` and the norm of `det B`.

## Main results

* `TauCeti.CMType.HasWeightTamePart.coe_ofNormOneHom_ofInfiniteIdele`: the character at an
  infinite idele.
* `TauCeti.exists_mul_fromBlocksGL_eq_of_isWittBump` and
  `TauCeti.exists_fockUnitaryAt_sumHom_mul_mul_eq_one`: block diagonal real points from a Witt bump.
* `TauCeti.WeilData.curryCLE_realCoord_symm_mul_fromRows`: the real coordinates of a frame.
* `TauCeti.WeilData.prod_star_det_pow_eq_div`: the scalar identity of the periods.

## References

Adapted from `New.Exchange.prod_conj_pow_eq_norm_div`, `New.Exchange.exists_unitary_pair_of_frame`,
`New.Exchange.atRealPlace_inv_sum_mul_fromRows`, `New.Exchange.gram_signMatrix_fromRows_one_zero`
and steps of the proof of `New.Exchange.isPeriodIdentity` in
`src/New/Determinant/Exchange/RealVectors.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

namespace CMType

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Q : Finset (HeightOneSpectrum (𝓞 E))}
  {Φ : CMType E} {e : InfinitePlace E → ℤ}
  {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}

/-- Division by conjugation, read through the embedding of `Φ` above `w`, squares the
unit-modulus part of the coordinate at `w`. -/
theorem completionEmbedding_ideleInfiniteCoord_ideleDivConj (Φ : CMType E) (w : InfinitePlace E)
    (y : IdeleGroup (𝓞 E) E) :
    Φ.completionEmbedding w (w.ideleInfiniteCoord (ideleDivConj y).val : w.Completion) =
      (Φ.completionEmbedding w (w.ideleInfiniteCoord y : w.Completion) /
        ‖Φ.completionEmbedding w (w.ideleInfiniteCoord y : w.Completion)‖) ^ 2 := by
  classical
  rw [Φ.completionEmbedding_def]
  split_ifs
  · exact w.extensionEmbedding_ideleInfiniteCoord_ideleDivConj y
  · rw [RingHom.comp_apply, RingHom.comp_apply,
      w.extensionEmbedding_ideleInfiniteCoord_ideleDivConj, Complex.norm_conj, map_pow,
      map_div₀, Complex.conj_ofReal]

/-- **The base change of a character with a weight at an infinite idele.** Let `χ` be a character
of the norm-one ideles, trivial on the principal ones, with weight `e`. At the idele with infinite
part `a` and finite part `1`, its base change `y ↦ χ(y / conj y)` is
`∏_w (Φ_w(a_w) / |Φ_w(a_w)|)^{2 e_w}`. -/
theorem HasWeightTamePart.coe_ofNormOneHom_ofInfiniteIdele
    {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
    (h : Φ.HasWeightTamePart e ψ χ) (a : (InfiniteAdeleRing E)ˣ) :
    (ofNormOneHom (circleNormOneAutomorphicCharacter χ hχ)
        (IdeleGroup.ofInfiniteIdele (𝓞 E) E a) : ℂ) =
      ∏ w, (Φ.completionEmbedding w (a.val w) / ‖Φ.completionEmbedding w (a.val w)‖) ^
        (2 * e w) := by
  have hfin : IdeleGroup.toFiniteIdele (𝓞 E) E
      (ideleDivConj (IdeleGroup.ofInfiniteIdele (𝓞 E) E a)).val = 1 := by
    simp
  rw [ofNormOneHom_apply_mk, coe_circleNormOneAutomorphicCharacter_apply,
    h.apply_of_toFiniteIdele_eq_one _ hfin, coe_normOneWeightCharacter_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [completionEmbedding_ideleInfiniteCoord_ideleDivConj, mul_comm, _root_.zpow_mul, zpow_two]
  simp [sq, mul_zpow]

end CMType

section RealPoints

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}

/-- The idele norm of an idele with infinite part `a` and finite part `1` is `∏_w |a_w|²`. -/
theorem coe_ideleNorm_ofInfiniteIdele (a : (InfiniteAdeleRing E)ˣ) :
    ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E a) : ℝ≥0) : ℝ) =
      ∏ w, ‖(a : InfiniteAdeleRing E) w‖ ^ 2 := by
  rw [coe_ideleNorm]
  have h (v : HeightOneSpectrum (𝓞 E)) :
      ‖(v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 E) E a) : v.adicCompletion E)‖ = 1 := by
    simp
  simp only [h, finprod_one, mul_one]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [w.completionNormalizedAbsValue_of_isComplex (IsTotallyComplex.isComplex w)]
  simp

namespace WeilData

variable (W : WeilData Φ)

/-- The real coordinates of the infinite part of an adelic matrix `M`, read as matrices at the
infinite places: `κ_w⁻¹ Φ_w(M_w)`. -/
theorem curryCLE_realCoord_symm_adelicUncurry {k b : Type*}
    (M : Matrix k b (InfiniteAdeleRing E) × Matrix k b 𝔸ᶠ[E]) (w : InfinitePlace E) :
    curryCLE ℂ (InfinitePlace E) k b (W.realCoord.symm (adelicUncurry E k b M).1) w =
      ((W.realScale w : ℂ)⁻¹) • M.1.map (Φ.infiniteAdeleToComplex w) := by
  ext i j
  simp [Matrix.vec]

end WeilData

/-- The components of a block diagonal real point are block diagonal. -/
theorem coe_fockUnitaryAt_sumHom {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {s : ι → ℤˣ} {s' : κ → ℤˣ} (w : InfinitePlace E)
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    (((fockUnitaryAt Φ w (Sum.elim s s') (infiniteAdelicUnitaryGroup.sumHom E s s' p) :
        GL (ι ⊕ κ) ℂ)) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) =
      fromBlocks ((fockUnitaryAt Φ w s p.1 : GL ι ℂ) : Matrix ι ι ℂ) 0 0
        ((fockUnitaryAt Φ w s' p.2 : GL κ ℂ) : Matrix κ κ ℂ) := by
  simp [CMType.coe_unitaryAt, coe_fromBlocksGL, fromBlocks_map]

/-- The Gram matrix of the frame `(1; 0)` of the first summand is the form of the first summand. -/
theorem conjTranspose_fromRows_one_zero_mul_signMatrix_mul {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (s : ι → ℤˣ) (s' : κ → ℤˣ) :
    (fromRows (1 : Matrix ι ι ℂ) (0 : Matrix κ ι ℂ))ᴴ * Fock.signMatrix (Sum.elim s s') *
      fromRows (1 : Matrix ι ι ℂ) (0 : Matrix κ ι ℂ) = Fock.signMatrix s := by
  have h : (fun i ↦ (((Sum.elim s s' i : ℤˣ) : ℤ) : ℂ)) =
      Sum.elim (fun i ↦ ((s i : ℤ) : ℂ)) fun i ↦ ((s' i : ℤ) : ℂ) :=
    funext fun i ↦ by cases i <;> rfl
  rw [Fock.signMatrix_eq_diagonal, Fock.signMatrix_eq_diagonal,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, h, ← fromBlocks_diagonal,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp

/-- The scalar identity of the periods at one place. -/
theorem pow_mul_star_pow_eq_div (d : ℂ) (c : ℝ) (hd : d ≠ 0) (hc : 0 < c) (μ j m : ℕ) :
    (c : ℂ) ^ (2 * j * m) * star ((c : ℂ) ^ m * d) ^ (2 * μ) =
      ((‖((c : ℂ) ^ m * d) ^ (j + μ)‖ : ℝ) : ℂ) ^ 2 /
        ((d / ‖d‖) ^ (2 * μ) * ((‖d‖ : ℝ) : ℂ) ^ (2 * j)) := by
  have hd' : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd
  have h1 : star d ^ (2 * μ) * (d / ‖d‖) ^ (2 * μ) = (‖d‖ : ℂ) ^ (2 * μ) := by
    rw [← mul_pow, ← mul_div_assoc, Complex.star_def, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ hd']
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ (div_ne_zero hd hd')) (pow_ne_zero _ hd'))]
  simp only [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, star_mul',
    star_pow, Complex.star_def, Complex.conj_ofReal]
  push_cast
  rw [← Complex.star_def]
  linear_combination ((c : ℂ) ^ (2 * j * m) * ((c : ℂ) ^ m) ^ (2 * μ) * (‖d‖ : ℂ) ^ (2 * j)) * h1

/-- The scalar identity of the periods. -/
theorem prod_pow_mul_prod_star_pow_eq {T : Type*} [Fintype T] (d : T → ℂ) (c : T → ℝ)
    (hd : ∀ w, d w ≠ 0) (hc : ∀ w, 0 < c w) (μ : T → ℕ) (j m : ℕ) :
    (∏ w, (c w : ℂ) ^ (2 * j * m)) * ∏ w, star ((c w : ℂ) ^ m * d w) ^ (2 * μ w) =
      ((‖∏ w, ((c w : ℂ) ^ m * d w) ^ (j + μ w)‖ ^ 2 : ℝ) : ℂ) /
        ((∏ w, (d w / ‖d w‖) ^ (2 * μ w)) * ((∏ w, ‖d w‖ : ℝ) : ℂ) ^ (2 * j)) := by
  rw [← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun w _ ↦ pow_mul_star_pow_eq_div (d w) (c w) (hd w) (hc w) (μ w) j m]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, norm_prod,
    Complex.ofReal_prod, Complex.ofReal_pow]

end RealPoints

section Frames

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n₁ b : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype b] [DecidableEq b] {s₁ : n₁ → ℤˣ}

/-- A matrix times the frame `(1; 0)` is its first block of columns. -/
theorem _root_.Matrix.mul_fromRows_one_zero {R m n k : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] [Fintype n] (M : Matrix k (m ⊕ n) R) :
    M * fromRows (1 : Matrix m m R) (0 : Matrix n m R) = M.toCols₁ := by
  conv_lhs => rw [← fromCols_toCols M]
  rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]

/-- At a frame where the bump function does not vanish, a unitary `g` is `k(P(g X₀) X₀)` times a
block diagonal unitary. -/
theorem exists_mul_fromBlocksGL_eq_of_isWittBump {u : b → ℤˣ} {γi : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n₁) b ℂ → Fock.unitaryGroup (Sum.elim u s₁)}
    {σ : Matrix (b ⊕ n₁) b ℂ → ℝ}
    (hW : IsWittBump (Fock.signMatrix (Sum.elim u s₁))
      (fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) γi k σ)
    (g : Fock.unitaryGroup (Sum.elim u s₁))
    (hσ : σ (frameProjectorWith γi (Fock.signMatrix (Sum.elim u s₁))
      (((g : GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
        fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) *
          fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) ≠ 0) :
    ∃ (c : Fock.unitaryGroup u) (d : Fock.unitaryGroup s₁),
      ((k (frameProjectorWith γi (Fock.signMatrix (Sum.elim u s₁))
          (((g : GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
            fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) *
              fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) :
          Fock.unitaryGroup (Sum.elim u s₁)) : GL (b ⊕ n₁) ℂ) *
        fromBlocksGL ((c : GL b ℂ), (d : GL n₁ ℂ)) = g := by
  classical
  have hJb : Fock.signMatrix (Sum.elim u s₁) =
      fromBlocks (Fock.signMatrix u) 0 0 (Fock.signMatrix s₁) := by
    have e : (fun i ↦ (((Sum.elim u s₁ i : ℤˣ) : ℤ) : ℂ)) =
        Sum.elim (fun i ↦ ((u i : ℤ) : ℂ)) fun i ↦ ((s₁ i : ℤ) : ℂ) :=
      funext fun i ↦ by cases i <;> rfl
    rw [Fock.signMatrix_eq_diagonal, Fock.signMatrix_eq_diagonal, Fock.signMatrix_eq_diagonal, e,
      fromBlocks_diagonal]
  let toB (g : Fock.unitaryGroup (Sum.elim u s₁)) :
      unitaryGroupOf (fromBlocks (Fock.signMatrix u) 0 0 (Fock.signMatrix s₁)) :=
    ⟨g, hJb ▸ g.property⟩
  have hA : IsLeftRegular (Fock.signMatrix u) := Fock.isUnit_signMatrix.isRegular.left
  obtain ⟨C, hC, -⟩ := hW.exists_eq_mul_mul_of_ne_zero hσ
  set y := frameProjectorWith γi (Fock.signMatrix (Sum.elim u s₁))
    (((g : GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
      fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) *
        fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)
  have hcols : (((toB g : GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ)).toCols₁ =
      (((toB (k y) : GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ)).toCols₁ * C := by
    change ((g : GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ).toCols₁ =
      ((k y : GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ).toCols₁ * C
    rw [← Matrix.mul_fromRows_one_zero, ← Matrix.mul_fromRows_one_zero]
    exact hC
  obtain ⟨c, rfl⟩ := unitaryGroupOf.exists_coe_eq_of_toCols₁_eq_toCols₁_mul hcols
  obtain ⟨d, hd⟩ :=
    (unitaryGroupOf.toCols₁_eq_toCols₁_mul_iff_exists_mul_fromBlocksHom hA _ _ c).1 hcols
  refine ⟨c, d, ?_⟩
  have := congrArg (fun g : unitaryGroupOf
    (fromBlocks (Fock.signMatrix u) 0 0 (Fock.signMatrix s₁)) ↦ (g : GL (b ⊕ n₁) ℂ)) hd
  simpa only [Subgroup.coe_mul, unitaryGroupOf.coe_fromBlocksHom] using this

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
  choose c d hcd using fun w ↦ exists_mul_fromBlocksGL_eq_of_isWittBump hW _ (hσ w)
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
theorem fockUnitaryAt_sumHom_mul_inv_mul_fromRows {u : b → ℤˣ}
    (p : infiniteAdelicUnitaryGroup E u × infiniteAdelicUnitaryGroup E s₁)
    (h : infiniteAdelicUnitaryGroup E (Sum.elim u s₁)) (w : InfinitePlace E) (Z : Matrix b b ℂ) :
    (((fockUnitaryAt Φ w (Sum.elim u s₁) (infiniteAdelicUnitaryGroup.sumHom E u s₁ p * h)⁻¹ :
      Fock.unitaryGroup (Sum.elim u s₁)) : GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
        fromRows Z (0 : Matrix n₁ b ℂ) =
      ((((fockUnitaryAt Φ w (Sum.elim u s₁) h⁻¹ : Fock.unitaryGroup (Sum.elim u s₁)) :
        GL (b ⊕ n₁) ℂ) : Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
          fromRows (1 : Matrix b b ℂ) (0 : Matrix n₁ b ℂ)) *
        ((((fockUnitaryAt Φ w u p.1⁻¹ : Fock.unitaryGroup u) : GL b ℂ) : Matrix b b ℂ) * Z) := by
  rw [_root_.mul_inv_rev, map_mul, Subgroup.coe_mul, Units.val_mul, ← map_inv,
    coe_fockUnitaryAt_sumHom, Matrix.mul_assoc, fromBlocks_mul_fromRows]
  simp only [Matrix.mul_assoc, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, Prod.fst_inv]

namespace WeilData

/-- The real coordinates of the frame `g (M; 0)` are `g_w (κ_w⁻¹ Φ_w(M); 0)`. -/
theorem curryCLE_realCoord_symm_mul_fromRows {s : b ⊕ n₁ → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) (M : Matrix b b (InfiniteAdeleRing E))
    (w : InfinitePlace E) :
    curryCLE ℂ (InfinitePlace E) (b ⊕ n₁) b (W.realCoord.symm (adelicUncurry E (b ⊕ n₁) b
      (((g : GL (b ⊕ n₁) (InfiniteAdeleRing E)) : Matrix (b ⊕ n₁) (b ⊕ n₁) (InfiniteAdeleRing E)) *
        fromRows M 0, 0)).1) w =
      (((fockUnitaryAt Φ w s g : Fock.unitaryGroup s) : GL (b ⊕ n₁) ℂ) :
        Matrix (b ⊕ n₁) (b ⊕ n₁) ℂ) *
        fromRows (((W.realScale w : ℂ)⁻¹) • M.map (Φ.infiniteAdeleToComplex w)) 0 := by
  rw [W.curryCLE_realCoord_symm_adelicUncurry, coe_fockUnitaryAt, CMType.coe_unitaryAt,
    Matrix.map_mul, fromRows_map, Matrix.map_zero _ (map_zero _), ← Matrix.mul_smul]
  congr 1
  ext (i | i) j <;> simp

/-- The real coordinates `κ_w⁻¹ Φ_w(B)` of an invertible adelic matrix are invertible. -/
theorem isUnit_realScale_inv_smul_map (B : GL b (InfiniteAdeleRing E)) (w : InfinitePlace E) :
    IsUnit (((W.realScale w : ℂ)⁻¹) •
      (B : Matrix b b (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w)) := by
  rw [isUnit_iff_isUnit_det, det_smul]
  refine ((isUnit_iff_ne_zero.2 ?_).pow _).mul ?_
  · exact inv_ne_zero (by exact_mod_cast (W.realScale_pos w).ne')
  · rw [show (B : Matrix b b (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w) =
        (Φ.infiniteAdeleToComplex w).mapMatrix B from rfl, ← RingHom.map_det]
    exact (B.isUnit.map (detMonoidHom)).map _

/-- The scalar identity of the periods: the conjugate determinants of the real coordinates of `B`
against the character of weight `μ` and the norm of `det B`. -/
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
    simp only [c, d, det_smul, Complex.ofReal_inv]
    rw [show (B : Matrix b b (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w) =
        (Φ.infiniteAdeleToComplex w).mapMatrix B from rfl, ← RingHom.map_det,
      CMType.infiniteAdeleToComplex_apply, GeneralLinearGroup.val_det_apply]
  have hN : √((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E
      (GeneralLinearGroup.det B)) : ℝ≥0) : ℝ) = ∏ w, ‖d w‖ := by
    rw [coe_ideleNorm_ofInfiniteIdele, Finset.prod_pow,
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
    mul_assoc, prod_pow_mul_prod_star_pow_eq d c hd (fun w ↦ inv_pos.2 (W.realScale_pos w)) μ j,
    mul_div_assoc]

end WeilData

end Frames

end TauCeti
