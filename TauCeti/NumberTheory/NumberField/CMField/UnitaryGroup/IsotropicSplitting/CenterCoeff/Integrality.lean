/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Support
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.SiegelBracket

/-!
# Fourier coefficients along the centre at a set of places, and the Siegel bracket

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames, `D` a rational isotropic
splitting of `V` over `V₀` along `p`, and `f_{D,T}` the Fourier coefficient of a function `f` on
`G(s)` along the centre of the unipotent radical of `D` at `T ∈ M_p(E)`
(`TauCeti.IsotropicSplitting.centerCoeff`). Let `S` be a set of finite places stable under
conjugation, `e_S` its indicator and `cut_S` the cut along `S`
(`TauCeti.adelicUnitaryGroup.cut`).

Let `X` have the same cut along `S` as a point `g` whose finite component acts on the finite
adelic frame `x_f⁻¹ k` of `D` by a matrix `c`. Moving the cut of a central element `z_D(M)`
across `X` conjugates it by `c`, so right translation by it multiplies `f_{D,T}(X)` by a
character. If `f` is right invariant under the points of `K₀` supported on `S`, the integral
central elements act trivially; when `f_{D,T}(X) ≠ 0`, the self-duality of `Ô` for the character
`ψ₀` of Weil data then makes the Siegel bracket `T[c] = t₀⁻¹ c* T c`
(`TauCeti.WeilData.siegelBracket`, `t₀` the idele `TauCeti.WeilData.scaleIdele`) integral at `S`:
the lattice spanned by `c` at `S` lies in its dual for `t₀⁻¹ T`.

## Main results

* `TauCeti.IsotropicSplitting.centerCoeff_mul_cut_adelicCenter`:
  `f_{D,T}(X · cut_S(z_D(M))) = ψ_f(-e_S tr(T c M_f c*)) f_{D,T}(X)`.
* `TauCeti.IsotropicSplitting.siegelBracket_mem_matrix_sIntegralAdeles_of_centerCoeff_ne_zero`:
  if `f_{D,T}(X) ≠ 0`, then `T[c]` is integral at the places of `S`.
* `TauCeti.IsotropicSplitting.siegelBracket_mem_matrix_sIntegralAdeles_of_shiftedMean_ne_zero`:
  if `X` has the cut along `S` of a point acting on the frame by `c`, and the shifted mean
  `a ↦ φ⁺_X(a) = f⁺(n_v(a) X)` is not identically zero, then `T[c]` is integral at `S`: some
  `φ⁺_X(a)`, a mean over `b` of `f_{D,T}(n_u(b) n_v(a) X)`, has a nonzero term, and the line
  shifts fix the frame.
* `TauCeti.IsotropicSplitting.inv_siegelBracket_mem_matrix_sIntegralAdeles`: if a shifted mean
  `φ⁺_g` does not vanish, and `φ⁺_g` and `φ⁻_g` are supported on the lattice of `γ` up to scalars
  `t`, `t'` with `conj t' · t = 1`, then `T[γ]⁻¹` is integral at `S`: the lattice of `γ` contains
  its dual. The dual lattice gives periods of `φ⁺_g`
  (`TauCeti.IsotropicSplitting.shiftedMean_add_eq_of_forall`).

## Attribution

Adapted from `New.Exchange.centreCoeff_mul_radicalCentre`,
`New.Exchange.isIntMatrix_siegelBracket`,
`New.Exchange.StraightPoint.exists_centreCoeff_ne_zero`,
`New.Exchange.StraightPoint.isIntMatrix_siegelBracket` and
`New.Exchange.StraightPoint.isIntMatrix_inv_siegelBracket` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `X` agrees with `g` on `S ∪ conj S`,
the character is taken at an inverse different idele `δ`, and the frame of `D` is integral
because `D` is composed of base-adapted splittings; here `S` is stable under conjugation and the
integrality of the finite frame is the hypothesis. The inverse is stated there for straight
points; here for any point and any `γ`, `t`, `t'` on whose lattice the shifted means live.
Likewise the nonzero shifted mean is taken there at a straight point; here at any point with the
cut along `S` of a point acting on the frame.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  {f : adelicUnitaryGroup E s → ℂ} {S : Set (HeightOneSpectrum (𝓞 E))}
  (hS : conjPlace ⁻¹' S = S)

/-- **The centre at the places of `S`.** Let `f` be left invariant under the rational points, let
`X` have the same components at the places of `S` as a point `g` whose finite component acts on
the finite adelic frame of `D` by `c`, and let `e_S` be the indicator of `S`. Then right
translation of `X` by the cut along `S` of `z_D(M)` multiplies the Fourier coefficient at `T` by
`ψ_f(-e_S tr(T c M_f c*))`. -/
theorem centerCoeff_mul_cut_adelicCenter (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (T : Matrix p p E) {X g : adelicUnitaryGroup E s}
    (hX : adelicUnitaryGroup.cut E s S hS X = adelicUnitaryGroup.cut E s S hS g)
    {c : Matrix p p 𝔸ᶠ[E]}
    (hg : ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * c)
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.centerCoeff T f (X * adelicUnitaryGroup.cut E s S hS (D.adelicCenter M)) =
      finiteAdeleAddChar E (-(indicatorOne (K := E) S *
        (T.map (algebraMap E 𝔸ᶠ[E]) * (c * M.2 * cᴴ)).trace)) * D.centerCoeff T f X := by
  have h := adelicUnitaryGroup.mul_cut_eq_cut_mul_of_cut_eq hS hX
    (D.mul_adelicCenter_zero_of_mul_k hg M.2)
  simp only [cut_adelicCenter] at h
  rw [cut_adelicCenter, h, D.centerCoeff_adelicCenter_mul hΓ]
  simp [adeleAddChar_apply, Matrix.map_neg, trace_smul, smul_eq_mul]

omit [DecidableEq p] in
/-- `tr(T γ Z γ*) = t₀ tr(T[γ] Z)`, by the cyclicity of the trace. -/
private theorem trace_mul_mul_conjTranspose {Φ : CMType E} (W : WeilData Φ) (T : Matrix p p E)
    (γ Z : Matrix p p 𝔸ᶠ[E]) :
    (T.map (algebraMap E 𝔸ᶠ[E]) * (γ * Z * γᴴ)).trace =
      (W.scaleIdele : 𝔸ᶠ[E]) * (W.siegelBracket T γ * Z).trace := by
  calc _ = (T.map (algebraMap E 𝔸ᶠ[E]) * γ * Z * γᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (γᴴ * T.map (algebraMap E 𝔸ᶠ[E]) * γ * Z).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← W.scaleIdele_smul_siegelBracket, Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- **The Siegel bracket of a point with a nonzero coefficient is integral at `S`.** Let `f` be
left invariant under the rational points and right invariant under the points of `K₀` supported
on `S`, let the finite adelic frame of `D` be integral, and let `X` have the same components at
the places of `S` as a point `g` whose finite component acts on that frame by `c`. If the Fourier
coefficient of `f` at `T` does not vanish at `X`, then the Siegel bracket `T[c] = t₀⁻¹ c* T c` is
integral at the places of `S`. -/
theorem siegelBracket_mem_matrix_sIntegralAdeles_of_centerCoeff_ne_zero {Φ : CMType E}
    (W : WeilData Φ) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hk : ∀ i j, D.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E) {T : Matrix p p E}
    {X g : adelicUnitaryGroup E s}
    (hX : adelicUnitaryGroup.cut E s S hS X = adelicUnitaryGroup.cut E s S hS g)
    {c : Matrix p p 𝔸ᶠ[E]}
    (hg : ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * c)
    (h_ne : D.centerCoeff T f X ≠ 0) :
    W.siegelBracket T c ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix := by
  rw [Subalgebra.mem_matrix]
  intro i j
  -- `ψ₀(e_S T[c]_{ij} a) = 1` for every integral `a`, since the cut along `S` of the central
  -- element `z_D(0, N)`, `N` the matrix unit with entry `-a`, lies in `K₀` and fixes `f`.
  have h_char : ∀ a ∈ integralAdeles (𝓞 E) E,
      W.selfDualAddChar (indicatorOne S * W.siegelBracket T c i j * a) = 1 := by
    intro a ha
    set N : Matrix p p 𝔸ᶠ[E] := single j i (-a) with hN_def
    have hN : ∀ i' j', N i' j' ∈ integralAdeles (𝓞 E) E := fun i' j' ↦ by
      rw [hN_def, single_apply]
      split_ifs
      exacts [neg_mem ha, zero_mem _]
    have h_int := D.finitePart_adelicCenter_zero_mem_integralAdelicUnitaryGroup hk hN
    have h_inv : D.centerCoeff T f (X * adelicUnitaryGroup.cut E s S hS (D.adelicCenter (0, N))) =
        D.centerCoeff T f X := by
      rw [adelicUnitaryGroup.cut_apply]
      simp only [centerCoeff_def, ← mul_assoc,
        hK _ ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup hS h_int,
          finiteAdelicUnitaryGroup.cut_mem_supportedOn hS _⟩]
    have h_eq := D.centerCoeff_mul_cut_adelicCenter hS hΓ T hX hg (0, N)
    rw [h_inv] at h_eq
    have h_one : (finiteAdeleAddChar E (-(indicatorOne (K := E) S *
        (T.map (algebraMap E 𝔸ᶠ[E]) * (c * N * cᴴ)).trace)) : ℂ) = 1 :=
      mul_right_cancel₀ h_ne (h_eq.symm.trans (one_mul _).symm)
    have h_tr : -(indicatorOne (K := E) S * (T.map (algebraMap E 𝔸ᶠ[E]) * (c * N * cᴴ)).trace) =
        (W.scaleIdele : 𝔸ᶠ[E]) * (indicatorOne S * W.siegelBracket T c i j * a) := by
      rw [trace_mul_mul_conjTranspose W, hN_def, trace_mul_single]
      simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
    rw [W.selfDualAddChar_apply, ← h_tr]
    exact Circle.coe_eq_one.1 h_one
  exact (indicatorOne_mul_mem_integralAdeles_iff_mem_sIntegralAdeles S _).1
    ((W.forall_selfDualAddChar_mul_eq_one_iff _).1 h_char)

/-- **A nonzero shifted mean bounds the lattice by its dual.** Let `f` be left invariant under the
rational points and right invariant under the points of `K₀` supported on `S`, let the finite
adelic frame of `D` be integral, and let `X` have the same components at the places of `S` as a
point `g` whose finite component acts on that frame by `c`. If the shifted mean `a ↦ φ⁺_X(a)` is not
identically zero, then the Siegel bracket `T[c] = t₀⁻¹ c* T c` is integral at the places of `S`. -/
theorem siegelBracket_mem_matrix_sIntegralAdeles_of_shiftedMean_ne_zero {Φ : CMType E}
    (W : WeilData Φ) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hk : ∀ i j, D.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E) {j : Eˣ}
    (hj : star (j : E) = -j) (u v : Matrix n₀ Unit E) {T : Matrix p p E}
    {X g : adelicUnitaryGroup E s}
    (hX : adelicUnitaryGroup.cut E s S hS X = adelicUnitaryGroup.cut E s S hS g)
    {c : Matrix p p 𝔸ᶠ[E]}
    (hg : ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * c)
    (h_ne : D.shiftedMean hj u v T f X ≠ 0) :
    W.siegelBracket T c ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h_ne
  -- a mean of zeros is zero, so the mean `φ⁺_X(a)` has a nonzero term
  obtain ⟨b, hb⟩ : ∃ b, D.centerCoeff T f
      (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * X)) ≠ 0 := by
    by_contra h
    push Not at h
    refine ha ?_
    simp only [Pi.zero_apply, shiftedMean_def, partialMean_def, h,
      AddSubgroup.quotientMean_const]
  -- the term is at `n_u(b) n_v(a) X`, which has the cut of `n_u(b) n_v(a) g`; the line shifts fix
  -- the frame, so that point acts on it by `c`
  refine D.siegelBracket_mem_matrix_sIntegralAdeles_of_centerCoeff_ne_zero hS W hΓ hK hk
    (g := D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g))
    (by simp only [map_mul, hX]) ?_ hb
  rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, hg, ← Matrix.mul_assoc _ D.finiteSplitting.k,
    D.finitePart_adelicLineShift_mul_k hj v a, ← Matrix.mul_assoc,
    D.finitePart_adelicLineShift_mul_k hj u b]

include hS in
/-- Let `T[γ] x` be the unit column at `k`, `conj t' · t = 1`, and let `γ⁻¹ (t' b_f*)` be integral
at `S` in the entry `k`. Then the character `ψ(tr(-T a* b))` is trivial at the row `a` with
archimedean part `0` and finite part `(e_S t') (γ x)*`. -/
private theorem adeleAddChar_matrixProdTracePairing_eq_one {Φ : CMType E} (W : WeilData Φ)
    {T : Matrix p p E} {γ : Matrix p p 𝔸ᶠ[E]} (hγ : IsUnit γ.det) {t t' : 𝔸ᶠ[E]}
    (htt' : star t' * t = 1) {k : p} {x : Matrix p Unit 𝔸ᶠ[E]}
    (hCx : W.siegelBracket T γ * x = single k () (1 : 𝔸ᶠ[E]))
    (b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (hb : (γ⁻¹ * (t' • b.2ᴴ)) k () ∈ sIntegralAdeles (𝓞 E) E Sᶜ) :
    adeleAddChar E (matrixProdTracePairing (-T)
      ((0 : Matrix Unit p (InfiniteAdeleRing E))ᴴ * b.1,
        ((indicatorOne (K := E) S * t') • (γ * x)ᴴ)ᴴ * b.2)) = 1 := by
  set e := indicatorOne (K := E) S with he_def
  have he : star e = e := by rw [he_def, FiniteAdeleRing.star_indicatorOne, hS]
  have hstar : star t * t' = 1 := by simpa [mul_comm] using congrArg star htt'
  set y := γ⁻¹ * (t' • b.2ᴴ) with hy_def
  have hb2 : b.2 = t • (yᴴ * γᴴ) := by
    have h1 : γ * y = t' • b.2ᴴ := by rw [hy_def, mul_nonsing_inv_cancel_left _ _ hγ]
    have h2 : b.2ᴴ = star t • (γ * y) := by rw [h1, smul_smul, hstar, one_smul]
    simpa [conjTranspose_smul, conjTranspose_mul] using congrArg conjTranspose h2
  have ha2 : ((e * t') • (γ * x)ᴴ)ᴴ = (e * star t') • (γ * x) := by
    rw [conjTranspose_smul, conjTranspose_conjTranspose, star_mul, he, mul_comm]
  -- the finite trace is `t₀ e_S conj(y_k)`, and `ψ₀` is trivial on `Ô`
  have h_core : (T.map (algebraMap E 𝔸ᶠ[E]) * (γ * x * (yᴴ * γᴴ))).trace =
      W.scaleIdele * star (y k ()) := by
    rw [show γ * x * (yᴴ * γᴴ) = γ * (x * yᴴ) * γᴴ by simp only [Matrix.mul_assoc],
      trace_mul_mul_conjTranspose W, ← Matrix.mul_assoc, hCx, trace_single_mul, one_smul,
      conjTranspose_apply]
  have h_tr : (T.map (algebraMap E 𝔸ᶠ[E]) * (((e * t') • (γ * x)ᴴ)ᴴ * b.2)).trace =
      W.scaleIdele * (e * star (y k ())) := by
    rw [ha2, hb2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, h_core]
    linear_combination (e * (W.scaleIdele : 𝔸ᶠ[E]) * star (y k ())) * htt'
  have h_int : e * star (y k ()) ∈ integralAdeles (𝓞 E) E :=
    (indicatorOne_mul_mem_integralAdeles_iff_mem_sIntegralAdeles S _).2
      (star_mem_sIntegralAdeles_iff.2 (by rw [Set.preimage_compl, hS]; exact hb))
  have h_one := W.selfDualAddChar_eq_one_of_mem h_int
  rw [W.selfDualAddChar_apply, ← h_tr] at h_one
  simp only [matrixProdTracePairing_neg, AddChar.map_neg_eq_inv, inv_eq_one]
  rw [adeleAddChar_apply, matrixProdTracePairing_apply]
  simpa using h_one

include hS in
/-- **The inverse Siegel bracket is integral when the shifted means live on the lattice.** Let
`u`, `v` be isotropic columns of the core with `u* J₀ v = 1`, `det T ≠ 0`, `γ` invertible and
`t, t'` finite adeles with `conj t' · t = 1`. If `φ⁺_g ≠ 0`, if `γ⁻¹ (t a*)` is integral at `S`
wherever `φ⁺_g(a) ≠ 0`, and `γ⁻¹ (t' b*)` wherever `φ⁻_g(b) ≠ 0`, then the inverse of the Siegel
bracket `T[γ] = t₀⁻¹ γ* T γ` is integral at the places of `S`: the lattice of `γ` at `S` contains
its dual. -/
theorem inv_siegelBracket_mem_matrix_sIntegralAdeles {j : Eˣ} (hj : star (j : E) = -j)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f)
    {u v : Matrix n₀ Unit E} (hu : uᴴ * V₀.gram * u = 0) (hv : vᴴ * V₀.gram * v = 0)
    (huv : uᴴ * V₀.gram * v = 1) {Φ : CMType E} (W : WeilData Φ) {T : Matrix p p E}
    (hT : T.det ≠ 0) {g : adelicUnitaryGroup E s} {γ : Matrix p p 𝔸ᶠ[E]} (hγ : IsUnit γ.det)
    {t t' : 𝔸ᶠ[E]} (htt' : star t' * t = 1) (h_ne : D.shiftedMean hj u v T f g ≠ 0)
    (h_plus : ∀ a, D.shiftedMean hj u v T f g a ≠ 0 →
      ∀ i, (γ⁻¹ * (t • a.2ᴴ)) i () ∈ sIntegralAdeles (𝓞 E) E Sᶜ)
    (h_minus : ∀ b, D.shiftedMean hj v u T f g b ≠ 0 →
      ∀ i, (γ⁻¹ * (t' • b.2ᴴ)) i () ∈ sIntegralAdeles (𝓞 E) E Sᶜ) :
    (W.siegelBracket T γ)⁻¹ ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix := by
  set C := W.siegelBracket T γ
  have hC : IsUnit C.det := W.isUnit_det_siegelBracket hT hγ
  set e := indicatorOne (K := E) S with he_def
  have he : star e = e := by rw [he_def, FiniteAdeleRing.star_indicatorOne, hS]
  rw [Subalgebra.mem_matrix]
  intro i k
  -- `x` is the column `k` of `C⁻¹`; the row `a` with `a* = e_S conj(t') γ x` is a period of
  -- `φ⁺_g`, and `γ⁻¹ (t a*) = e_S x` is a difference of two points of its support
  set x : Matrix p Unit 𝔸ᶠ[E] := C⁻¹ * single k () (1 : 𝔸ᶠ[E]) with hx_def
  have hCx : C * x = single k () (1 : 𝔸ᶠ[E]) := by rw [hx_def, mul_nonsing_inv_cancel_left _ _ hC]
  set a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E] :=
    (0, (e * t') • (γ * x)ᴴ) with ha_def
  have ha2 : a.2ᴴ = (e * star t') • (γ * x) := by
    rw [ha_def, conjTranspose_smul, conjTranspose_conjTranspose, star_mul, he, mul_comm]
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 h_ne
  have h_period := D.shiftedMean_add_eq_of_forall hj hΓ hf hu hv huv hT (a := a)
    (fun b hb ↦ adeleAddChar_matrixProdTracePairing_eq_one hS W hγ htt' hCx b (h_minus b hb k)) y₀
  have h_diff : γ⁻¹ * (t • (y₀ + a).2ᴴ) - γ⁻¹ * (t • y₀.2ᴴ) = e • x := by
    rw [Prod.snd_add, conjTranspose_add, smul_add, Matrix.mul_add, add_sub_cancel_left, ha2,
      smul_smul, Matrix.mul_smul, nonsing_inv_mul_cancel_left _ _ hγ,
      show t * (e * star t') = e by linear_combination e * htt']
  have h_sub : e * C⁻¹ i k ∈ sIntegralAdeles (𝓞 E) E Sᶜ := by
    have h := sub_mem (h_plus _ (h_period.trans_ne hy₀) i) (h_plus y₀ hy₀ i)
    rwa [← Matrix.sub_apply, h_diff, Matrix.smul_apply, smul_eq_mul, hx_def, mul_single_apply_same,
      mul_one] at h
  -- `e_S` is idempotent, so `e_S (e_S C⁻¹_{ik})` is integral, and hence so is `C⁻¹_{ik}` at `S`
  have h_idem : IsIdempotentElem e := he_def ▸ isIdempotentElem_indicatorOne S
  rw [← indicatorOne_mul_mem_integralAdeles_iff_mem_sIntegralAdeles, ← he_def, ← h_idem.eq,
    mul_assoc]
  exact (indicatorOne_mul_mem_integralAdeles_iff_mem_sIntegralAdeles S _).2 h_sub

end TauCeti.IsotropicSplitting
