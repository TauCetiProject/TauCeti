/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier

/-!
# The phase of the multiplier of a hyperbolic Levi element

Let `H_p` be the hyperbolic space with the adelic frame `x_H` of
`TauCeti.FramedHermitianSpace.hyperbolic`, of signs `+1` on the first and `−1` on the second copy
of `p`, and let `m_H(a, 1)` be the adelic Levi element of `a = (a_∞, a_f) ∈ GL_p(E_∞) × GL_p(𝔸_f)`
for the hyperbolic splitting of `H_p` over an empty core, so that
`m_H(a, 1) = x_H⁻¹ diag((a⁻¹)*, a) x_H`. For Weil data with splitting character `υ`, and `c`, `ε`
integral, the product `Δ(m_H(a, 1)) υ(det a)` of the Weil multiplier and the splitting character at
the idele `det a = (det a_∞, det a_f)` is a nonnegative real number.

At an infinite place `w` the lower right block of `x_H⁻¹ diag((A⁻¹)*, A) x_H`, `A = Φ_w(a_∞)`, is
`((A⁻¹)* + A) / 2`, so the Fock multiplier times the phase of `det A` is a positive multiple of
`det(1 + A* A) ≥ 0`. At the finite places `x_H` is integral, so
`Δ_f(m_H(a, 1)) = conj χ_𝔸(det a_f) |Δ_f(a_f)|²` with `χ_𝔸 = υ [·]^{1/2}`, and the phases of
`conj υ(det a_f)` and `υ(det a_f)` cancel.

## Main results

* `Matrix.conj_det_toBlocks₂₂_hyperbolic_mul_det_nonneg`: for `2 r² = 1` and `A ∈ GL_p(ℂ)`, the
  lower right block `B` of `r (1 1; −1 1) diag((A⁻¹)*, A) r (1 −1; 1 1)` has
  `0 ≤ conj (det B) det A`.
* `TauCeti.Fock.det_negBlock_sumElim`: for the signs `(+1, −1)` on `p ⊕ p`, the block on the
  coordinates of sign `−1` is the lower right block.
* `TauCeti.IsotropicSplitting.conj_det_negBlock_adelicLevi_hyperbolic_mul_nonneg`: the factor of
  `Δ(m_H(a, 1)) υ(det a)` at an infinite place is a nonnegative real number.
* `TauCeti.IsotropicSplitting.finMultiplier_adelicLevi_hyperbolic_mul_nonneg`: so is the finite
  factor `Δ_f(m_H(a, 1)) υ_f(det a_f)`.
* `TauCeti.IsotropicSplitting.weilMultiplier_adelicLevi_hyperbolic_mul_upsilon_nonneg`:
  `0 ≤ Δ(m_H(a, 1)) υ(det a)`.
* `TauCeti.WeilData.eq_inv_adelicChar_of_norm_sq_of_phase`: a scalar `c` with `|c|² = |d|` and
  `c J conj m = I > 0` for some `J ≥ 0` and `m` with `m υ(d) ≥ 0` is `χ_𝔸(d)⁻¹`; this is how the
  sign above determines a scalar of modulus `|d|^{1/2}`.

## References

Ported from `New.Space.Splitting.exists_hyperbolic_levi_multiplier_nonneg`,
`New.Space.Splitting.realMultiplier_mul_det_div_norm_nonneg` and
`New.Space.Splitting.eq_inv_chiAdelic_of_norm_sq_of_phase` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the element is any `g₁` with the
matrix `x_H⁻¹ diag((a⁻¹)*, a) x_H`; here it is the Levi element `m_H(a, 1)`.
-/

public section

open Matrix NumberField IsDedekindDomain ComplexOrder
open scoped NumberField.AdeleRing ComplexConjugate

namespace Matrix

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- For `r ∈ ℂ` with `2 r² = 1` and `A ∈ GL_p(ℂ)`, let `B` be the lower right block of
`r (1 1; −1 1) diag((A⁻¹)*, A) r (1 −1; 1 1)`. Then `conj (det B) · det A` is a nonnegative real
number: `B = ((A⁻¹)* + A) / 2`, and `conj (det B) · det A = 2^{-|p|} det(1 + A* A)`. -/
theorem conj_det_toBlocks₂₂_hyperbolic_mul_det_nonneg {r : ℂ} (hr : 2 * r * r = 1)
    (A : GL p ℂ) :
    0 ≤ conj (((r • fromBlocks 1 1 (-1) 1 : Matrix (p ⊕ p) (p ⊕ p) ℂ) *
      fromBlocks (↑A⁻¹ : Matrix p p ℂ)ᴴ 0 0 (A : Matrix p p ℂ) *
        (r • fromBlocks 1 (-1) 1 1)).toBlocks₂₂.det) * (A : Matrix p p ℂ).det := by
  -- The block is `r² ((A⁻¹)* + A)`, with `r² = 1/2`.
  have hblk : ((r • fromBlocks 1 1 (-1) 1 : Matrix (p ⊕ p) (p ⊕ p) ℂ) *
      fromBlocks (↑A⁻¹ : Matrix p p ℂ)ᴴ 0 0 (A : Matrix p p ℂ) *
        (r • fromBlocks 1 (-1) 1 1)).toBlocks₂₂ = (r * r) • ((↑A⁻¹ : Matrix p p ℂ)ᴴ + A) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, fromBlocks_multiply,
      fromBlocks_smul, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg]
    rw [smul_neg, smul_neg, smul_neg, neg_neg, smul_smul, smul_add]
  have hrr : r * r = 2⁻¹ := by
    linear_combination hr / 2
  -- `conj det((A⁻¹)* + A) · det A = det(1 + A* A)`.
  have hdet : conj ((↑A⁻¹ : Matrix p p ℂ)ᴴ + A).det * (A : Matrix p p ℂ).det =
      (1 + (A : Matrix p p ℂ)ᴴ * A).det := by
    rw [← Complex.star_def, ← det_conjTranspose, ← det_mul, conjTranspose_add,
      conjTranspose_conjTranspose, Matrix.add_mul, Units.inv_mul]
  rw [hblk, hrr, det_smul, map_mul, mul_assoc, hdet]
  refine mul_nonneg ?_ (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)).det_nonneg
  simp [map_ofNat, pow_nonneg]

end Matrix

namespace TauCeti.Fock

/-- For the signs `+1` on the first and `-1` on the second copy of `p`, the block `u₋₋` of `u` on
the coordinates of sign `-1` has the determinant of the lower right block of `u`. -/
theorem det_negBlock_sumElim {p : Type*} [Fintype p] [DecidableEq p]
    (u : Matrix (p ⊕ p) (p ⊕ p) ℂ) :
    (negBlock (Sum.elim (1 : p → ℤˣ) (-1)) u).det = u.toBlocks₂₂.det := by
  -- The coordinates of sign `-1` are those of the second copy of `p`.
  obtain ⟨e, he⟩ : ∃ e : p ≃ {i // Sum.elim (1 : p → ℤˣ) (-1) i = -1},
      ∀ i, (e i : p ⊕ p) = Sum.inr i :=
    ⟨((Equiv.subtypeEquivRight fun i ↦ by rcases i with i | i <;> simp).trans
      Equiv.sumIsRight).symm, fun i ↦ by simp⟩
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext i j
  rw [submatrix_apply, negBlock_apply, he, he]
  simp only [toBlocks₂₂, of_apply]

end TauCeti.Fock

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

open GlobalNumberFields in
/-- **A scalar determined by its modulus and phase.** Let `d` be an idele class and `c`, `m`
complex numbers with `|c|² = |d|`, `m υ(d) ≥ 0` and `c J conj m = I` for reals `I > 0` and
`J ≥ 0`. Then `c = χ_𝔸(d)⁻¹`, where `χ_𝔸 = υ |·|^{−1/2}`. -/
theorem eq_inv_adelicChar_of_norm_sq_of_phase {c m : ℂ} {I J : ℝ} (hI : 0 < I) (hJ : 0 ≤ J)
    (d : IdeleClassGroup (𝓞 E) E) (h_abs : ‖c‖ ^ 2 = ((ideleClassNorm d : NNReal) : ℝ))
    (h_phase : c * J * conj m = I) (h_sign : 0 ≤ m * W.υ d) :
    c = (W.adelicChar d : ℂ)⁻¹ := by
  set u : ℂ := (W.υ d : ℂ) with hu_def
  set N : ℝ := ((ideleClassNorm d : NNReal) : ℝ) with hN_def
  have hu_norm : ‖u‖ = 1 := W.isSplitting.norm_apply d
  have hu : conj u * u = 1 := by
    rw [Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
  -- `m u = r` is a nonnegative real, so `conj m = r u`.
  obtain ⟨hre, him⟩ := Complex.le_def.1 h_sign
  set r : ℝ := (m * u).re
  have hr0 : 0 ≤ r := by simpa using hre
  have hr : (r : ℂ) = m * u :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, ← him, Complex.zero_im])
  have hm : conj m = r * u := by
    calc conj m = conj m * (conj u * u) := by rw [hu, mul_one]
      _ = conj (m * u) * u := by rw [map_mul]; ring
      _ = r * u := by rw [← hr, Complex.conj_ofReal]
  -- Hence `c u = s` with `s = I / (J r) > 0`.
  have hJr : 0 < J * r := by
    refine lt_of_le_of_ne (mul_nonneg hJ hr0) fun h ↦ hI.ne ?_
    rw [← Complex.ofReal_inj, ← h_phase, hm, Complex.ofReal_zero]
    have h' : (J : ℂ) * r = 0 := by exact_mod_cast h.symm
    linear_combination -(c * u) * h'
  set s : ℝ := I / (J * r)
  have hs : 0 < s := div_pos hI hJr
  have hcu : c * u = s := by
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hJr.ne'), ← h_phase, hm]
    push_cast
    ring
  -- `|c| = s`, so `s² = N`.
  have hsN : s ^ 2 = N := by
    rw [← h_abs, ← mul_one ‖c‖, ← hu_norm, ← norm_mul, hcu, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  have hN : (N : ℂ) ^ (-(2⁻¹ : ℂ)) = ((s⁻¹ : ℝ) : ℂ) := by
    have h2 : (-(2⁻¹ : ℂ)) = ((-(2⁻¹ : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h2, ← hsN, ← Complex.ofReal_cpow (by positivity), Real.rpow_neg (by positivity),
      show (2⁻¹ : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hs.le two_ne_zero]
  rw [W.adelicChar_apply, ← hu_def, ← hN_def, hN, eq_comm, inv_eq_of_mul_eq_one_left]
  rw [← mul_assoc, hcu, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one]

end TauCeti.WeilData

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {p : Type*} [Fintype p]
  [DecidableEq p] {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) {m₀ : Type*}
  [Fintype m₀] [DecidableEq m₀] [IsEmpty m₀] {t₀ : m₀ → ℤˣ} (U₀ : FramedHermitianSpace E t₀)

/-- **The factor at an infinite place.** Let `m_H(a, 1)` be the adelic Levi element of
`a = (a_∞, a_f)` for the hyperbolic splitting of `H_p` over an empty core `U₀`, and `w` an infinite
place. Its Fock multiplier at `w` read through `Φ_w`, `conj (det m_H(a, 1)₋₋)`, times the phase
`Φ_w(det a_∞) / |det a_∞|_w` of `det a_∞` at `w` is a nonnegative real number. -/
theorem conj_det_negBlock_adelicLevi_hyperbolic_mul_nonneg (Φ : CMType E) (w : InfinitePlace E)
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    0 ≤ conj (Fock.negBlock (Sum.elim (1 : p → ℤˣ) (-1))
      ((Φ.unitaryAt w _ (adelicUnitaryGroup.infinitePart E _
        (((IsotropicSplitting.hyperbolic p U₀.gram).copy
          (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1))) : GL (p ⊕ p) ℂ) :
            Matrix (p ⊕ p) (p ⊕ p) ℂ)).det *
      (Φ.completionEmbedding w (w.ideleInfiniteCoord
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1))) /
        ‖(w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det a.1)) : w.Completion)‖) := by
  set mH := ((IsotropicSplitting.hyperbolic p U₀.gram).copy
    (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)
  set f := Φ.infiniteAdeleToComplex w with hf
  set X := (FramedHermitianSpace.hyperbolic p hc hε).frame.1
  -- `m_H = x_H⁻¹ diag((a⁻¹)*, a) x_H`.
  have hm : (mH.val.1 : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      (↑X⁻¹ : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) *
        fromBlocks (↑a.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ 0 0
          (a.1 : Matrix p p (InfiniteAdeleRing E)) * X := by
    rw [Matrix.mul_assoc, ← frame_fst_hyperbolic_mul_adelicLevi_fst hc hε U₀ a, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  -- Read through `Φ_w`, `x_H` is `r (1 −1; 1 1)` with `2 r² = 1`, and `a` is `A`.
  set A : GL p ℂ := GeneralLinearGroup.map f a.1 with hA
  have hr : 2 * f (invSqrtTwo E) * f (invSqrtTwo E) = 1 := by
    rw [← map_ofNat f 2, ← map_mul, ← map_mul, mul_assoc, two_mul_invSqrtTwo_mul_self, map_one]
  have hstar : Function.Semiconj f star star := Φ.infiniteAdeleToComplex_star w
  have hM : ((Φ.unitaryAt w _ (adelicUnitaryGroup.infinitePart E _ mH) : GL (p ⊕ p) ℂ) :
      Matrix (p ⊕ p) (p ⊕ p) ℂ) = (f (invSqrtTwo E) • fromBlocks 1 1 (-1) 1) *
        fromBlocks (↑A⁻¹ : Matrix p p ℂ)ᴴ 0 0 (A : Matrix p p ℂ) *
          (f (invSqrtTwo E) • fromBlocks 1 (-1) 1 1) := by
    rw [CMType.coe_unitaryAt, adelicUnitaryGroup.coe_infinitePart, hm, Matrix.map_mul,
      Matrix.map_mul, FramedHermitianSpace.val_inv_frame_fst_hyperbolic,
      FramedHermitianSpace.val_frame_fst_hyperbolic]
    rw [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_smul' _ _ _ (map_mul f), fromBlocks_map,
      fromBlocks_map, fromBlocks_map, Matrix.map_neg _ (map_neg f),
      Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_zero _ (map_zero f),
      conjTranspose_map f hstar, hA,
      ← map_inv, GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply, ← hf]
  -- The phase of `det a` at `w` is that of `det A`.
  have hd : Φ.completionEmbedding w (w.ideleInfiniteCoord
      (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1))) =
        (A : Matrix p p ℂ).det := by
    simp only [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele,
      ← CMType.infiniteAdeleToComplex_apply, GeneralLinearGroup.val_det_apply, RingHom.map_det,
      RingHom.mapMatrix_apply, hA, GeneralLinearGroup.val_map_apply, ← hf]
  rw [← Φ.norm_completionEmbedding, hd, Fock.det_negBlock_sumElim, hM, div_eq_mul_inv,
    ← mul_assoc]
  refine mul_nonneg (Matrix.conj_det_toBlocks₂₂_hyperbolic_mul_det_nonneg hr A) ?_
  rw [← Complex.ofReal_inv]
  exact Complex.zero_le_real.2 (inv_nonneg.2 (norm_nonneg _))

variable {Φ : CMType E} (W : WeilData Φ) (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
  (hεO : ε ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)

include hcO hεO in
/-- **The finite factor.** Let `m_H(a, 1)` be the adelic Levi element of `a = (a_∞, a_f)` for the
hyperbolic splitting over an empty core `U₀` of the hyperbolic space `H_p` built from `c`, `ε`.
If `c` and `ε` are integral, the finite multiplier `Δ_f(m_H(a, 1))` times `υ_f(det a_f)` is a
nonnegative real number. -/
theorem finMultiplier_adelicLevi_hyperbolic_mul_nonneg
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    0 ≤ W.finMultiplier ((((IsotropicSplitting.hyperbolic p U₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)).val.2) *
      (W.υ.finitePart (GeneralLinearGroup.det a.2) : ℂ) := by
  set mH := ((IsotropicSplitting.hyperbolic p U₀.gram).copy
    (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)
  set Y := (FramedHermitianSpace.hyperbolic p hc hε).frame.2
  -- `m_H = y_H⁻¹ diag((a⁻¹)*, a) y_H` with `y_H ∈ GL(Ô)`.
  have hm : mH.val.2 = Y⁻¹ * fromBlocksGL (star a.2⁻¹, a.2) * Y := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, coe_fromBlocksGL, Units.coe_star, star_eq_conjTranspose,
      Matrix.mul_assoc, ← frame_snd_hyperbolic_mul_adelicLevi_snd hc hε U₀ a, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  obtain ⟨k, hk⟩ : Y ∈ (FiniteAdeleRing.integralGL E (p ⊕ p)).range :=
    FiniteAdeleRing.mem_range_integralGL_iff.2
      ⟨(FramedHermitianSpace.isOrthoIntegral_frame_hyperbolic p hc hε hcO hεO).mem_integralAdeles,
        (FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic p hc hε hcO
          hεO).mem_integralAdeles⟩
  -- So `Δ_f(m_H) = Δ_f((a⁻¹)*) Δ_f(a) = conj (χ(det a) Δ_f(a)) Δ_f(a)`, with `χ = υ [·]^{1/2}`.
  rw [hm, ← hk, ← map_inv, W.finMultiplier_integralGL_mul_mul_integralGL,
    W.finMultiplier_fromBlocksGL, W.finMultiplier_star, W.finMultiplier_inv,
    W.finitePart_adelicChar_apply]
  set u := (W.υ.finitePart (GeneralLinearGroup.det a.2) : ℂ)
  set z := W.finMultiplier a.2
  set r : ℝ := (FiniteAdeleRing.genIndex E (GeneralLinearGroup.det a.2 : 𝔸ᶠ[E]) : ℝ) ^ (2⁻¹ : ℝ)
  have h : conj (u * r * z) * z * u = ((‖u‖ ^ 2 * r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul']
    ring
  rw [h]
  exact Complex.zero_le_real.2 (mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (by exact_mod_cast FiniteAdeleRing.genIndex_nonneg _) _)) (by positivity))

include hcO hεO in
/-- **The phase of the multiplier of a hyperbolic Levi element.** Let `m_H(a, 1)` be the adelic
Levi element of `a = (a_∞, a_f) ∈ GL_p(E_∞) × GL_p(𝔸_f)` for the hyperbolic splitting over an empty
core `U₀` of the hyperbolic space `H_p` built from `c`, `ε`. If `c` and `ε` are integral, the Weil
multiplier `Δ(m_H(a, 1))` times the splitting character `υ` at the idele `(det a_∞, det a_f)` is a
nonnegative real number. -/
theorem weilMultiplier_adelicLevi_hyperbolic_mul_upsilon_nonneg
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    0 ≤ W.weilMultiplier (((IsotropicSplitting.hyperbolic p U₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)) *
      (W.υ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.2)) : ℂ) := by
  -- `υ(det a)` is the phase of `det a_∞` times `υ_f(det a_f)`.
  have hυ : (W.υ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1) *
      IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.2)) : ℂ) =
        (∏ w : InfinitePlace E, Φ.completionEmbedding w (w.ideleInfiniteCoord
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1))) /
            ‖(w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 E) E
              (GeneralLinearGroup.det a.1)) : w.Completion)‖) *
          W.υ.finitePart (GeneralLinearGroup.det a.2) := by
    rw [map_mul, Units.val_mul, W.isSplitting.apply_of_mem_integralUnits _
      (by rw [IdeleGroup.toFiniteIdele_ofInfiniteIdele]; exact one_mem _),
      CMType.coe_idelePhase_apply, GlobalNumberFields.HeckeCharacter.finitePart_apply]
  rw [WeilData.weilMultiplier_def, hυ, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
    adelicUnitaryGroup.coe_finitePart]
  exact mul_nonneg (Finset.prod_nonneg fun w _ ↦
    conj_det_negBlock_adelicLevi_hyperbolic_mul_nonneg hc hε U₀ Φ w a)
    (finMultiplier_adelicLevi_hyperbolic_mul_nonneg hc hε U₀ W hcO hεO a)

end TauCeti.IsotropicSplitting
