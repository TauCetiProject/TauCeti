/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.FrameVector.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix

/-!
# Finite frame vectors and Weil data

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `g` a point
of the adelic unitary group `G(s)`, `t ∈ GL_p(𝔸)`, and `F_f(a, w, b) = g⁻¹ x⁻¹(l (t⁻¹)* a + k t b +
ι x₀ w)` the finite frame vectors (`TauCeti.IsotropicSplitting.finFrameVector`). For Weil data `W`
of `E`, this file computes the finite coordinate insertion `finVec` (`TauCeti.WeilData.finVec`) and
the semicharacter (`TauCeti.WeilData.semichar`) of a finite frame vector in terms of its parts.
These are the two facts through which the finite Heisenberg operators `ϱ_f(F_f(a, w, b))` are
expressed in the frames.

## Main results

* `TauCeti.IsotropicSplitting.finVec_finFrameVector`:
  `finVec(F_f(a, w, b)) = F(finVec a, finVec b, finVec w)` for the adelic frames `F`.
* `TauCeti.IsotropicSplitting.semichar_finFrameVector`: `semi(F_f(a, w, b)) = semi(w)` when
  `a* b + b* a = 0`.
* `TauCeti.IsotropicSplitting.IsAdapted.realVec_eq_adelicMulVec_adelicFramesAt`: for `g` adapted
  to `t`, a real vector `y` is `F` applied to the real vectors of its frame coordinates
  `Φ(F_l)ᴴ y`, `Φ(F_k)ᴴ y`, `Φ(F_ι)ᴴ y`.

## References

Ported from steps of the proofs of `New.Space.Splitting.IsMixedLaw.apply_omega_rho_finFrameVector`
(the finite vector) and `New.Space.Splitting.IsAdapted.omega_projOn_of_isMixedLaw` (the
semicharacter) in `src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The frame coordinates of a real vector are a
step of the proof of `New.Space.Splitting.IsAdapted.exists_apply_zero_omega_integrated_eq` in
`src/Lib/Weil/MixedModel/RealTheta.lean` at the same commit.
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)
  (g : adelicUnitaryGroup E s) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
  {Φ : CMType E} (W : WeilData Φ)

/-- The finite vector of a finite frame vector is the adelic frames applied to the finite vectors
of its parts: `finVec(F_f(a, w, b)) = F(finVec a, finVec b, finVec w)`. -/
@[simp]
theorem finVec_finFrameVector (a : p → 𝔸ᶠ[E]) (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
    W.finVec (D.finFrameVector g t a w b) = (D.adelicFramesAt g t).adelicMulVec
      (Sum.elim (Sum.elim (W.finVec a).1 (W.finVec b).1) (W.finVec w).1,
        Sum.elim (Sum.elim (W.finVec a).2 (W.finVec b).2) (W.finVec w).2) := by
  simp only [finVec_apply, Prod.adelicMulVec_apply, finFrameVector_def, Sum.elim_zero_zero,
    mulVec_zero, Prod.mk.injEq, true_and]
  rw [Units.smul_def, ← mulVec_smul]
  congr 1
  ext ((i | i) | i) <;> simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, Units.smul_def]

variable {D g t} in
/-- The semicharacter of a finite frame vector `F_f(a, w, b)` with `a* b + b* a = 0` is that of its
part `w` along the core. -/
theorem semichar_finFrameVector {a : p → 𝔸ᶠ[E]} (w : n₀ → 𝔸ᶠ[E]) {b : p → 𝔸ᶠ[E]}
    (h : star a ⬝ᵥ b + star b ⬝ᵥ a = 0) :
    W.semichar (D.finFrameVector g t a w b) = W.semichar w := by
  have h_dot := D.star_finFrameVector_dotProduct g t a w b a w b
  rw [h, zero_add] at h_dot
  simp only [dotProduct, Pi.star_apply] at h_dot
  rw [semichar_apply, semichar_apply, h_dot]

variable {D g t} in
/-- **Frame coordinates of a real vector.** For `g` adapted to `t`, let `F` be the frames of `D`
seen from `g` and scaled by `t`, with blocks `F_l`, `F_k`, `F_ι`. A real vector `y` is `F` applied
to the real vectors of its frame coordinates `Φ(F_l)ᴴ y`, `Φ(F_k)ᴴ y` and `Φ(F_ι)ᴴ y`. -/
theorem IsAdapted.realVec_eq_adelicMulVec_adelicFramesAt (hg : D.IsAdapted g t)
    [DecidableEq (InfinitePlace E)] (y : InfinitePlace E × n → ℂ) :
    W.realVec y = (D.adelicFramesAt g t).adelicMulVec
      (Sum.elim (Sum.elim
          (W.realVec (Φ.realMatrix
            ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y)).1
          (W.realVec (Φ.realMatrix
            ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ *ᵥ y)).1)
          (W.realVec (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id Sum.inr)ᴴ *ᵥ y)).1,
        Sum.elim (Sum.elim
          (W.realVec (Φ.realMatrix
            ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y)).2
          (W.realVec (Φ.realMatrix
            ((D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ *ᵥ y)).2)
          (W.realVec (Φ.realMatrix ((D.adelicFramesAt g t).1.submatrix id Sum.inr)ᴴ *ᵥ y)).2) := by
  have h_card : Fintype.card n = Fintype.card ((p ⊕ p) ⊕ n₀) := by
    rw [D.card_eq, Fintype.card_sum, Fintype.card_sum]
    ring
  exact W.realVec_eq_adelicMulVec_of_mul_conjTranspose_eq_one _
    ((mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h_card.symm)).1
      (isAdapted_iff.1 hg).conjTranspose_mul_self) y

end TauCeti.IsotropicSplitting
