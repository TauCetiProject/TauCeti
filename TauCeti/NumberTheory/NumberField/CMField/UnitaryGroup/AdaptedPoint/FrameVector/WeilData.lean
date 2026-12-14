/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.FrameVector.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

/-!
# Finite frame vectors and Weil data

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `g` a point
of the adelic unitary group `G(s)`, `t ∈ GL_p(𝔸)`, and `F_f(a, w, b) = g⁻¹ x⁻¹(l (t⁻¹)* a + k t b +
ι x₀ w)` the finite frame vectors (`TauCeti.IsotropicSplitting.finFrameVector`). For Weil data `W`
of `E`, this file computes the finite coordinate insertion `finVec` (`TauCeti.WeilData.finVec`) and
the semicharacter (`TauCeti.WeilData.semichar`) of a finite frame vector in terms of its parts.
These are the two facts through which the finite Heisenberg operators `ϱ_f(F_f(a, w, b))` are
expressed in the frames. When `E` contains primitive fourth and seventh roots of unity, the Weil
data also supply the constants `c` and `ε` that `TauCeti.IsotropicSplitting.exists_isAdapted`
needs, so adapted points exist.

## Main results

* `TauCeti.IsotropicSplitting.finVec_finFrameVector`:
  `finVec(F_f(a, w, b)) = F(finVec a, finVec b, finVec w)` for the adelic frames `F`.
* `TauCeti.IsotropicSplitting.semichar_finFrameVector`: `semi(F_f(a, w, b)) = semi(w)` when
  `a* b + b* a = 0`.
* `TauCeti.IsotropicSplitting.exists_isAdapted_of_isPrimitiveRoot`: adapted points, with their
  frame data, exist for Weil data with primitive fourth and seventh roots of unity.

## References

Ported from steps of the proofs of `New.Space.Splitting.IsMixedLaw.apply_omega_rho_finFrameVector`
(the finite vector) and `New.Space.Splitting.IsAdapted.omega_projOn_of_isMixedLaw` (the
semicharacter) in `src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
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

include W in
/-- **Adapted points exist** for a CM field with Weil data containing primitive fourth and seventh
roots of unity: for every `t ∈ GL_p(𝔸)` there are `c` and `ε` with `conj c · c = -1` and
`ε + conj ε = 1`, a point `γ ∈ G(s)` adapted to `t` and a bijection `e : (p ⊕ p) ⊕ n₀ ≃ n` such
that `s ∘ e` is the sign vector of `H_p ⊕ V₀` and the matrix of `γ` with columns reordered by `e`
is `(x⁻¹ l (t⁻¹)*, x⁻¹ k t, x⁻¹ ι x₀) · diag(x_H, 1)`, with `x_H` the adelic frame of the
hyperbolic space `H_p` of `c` and `ε`. -/
theorem exists_isAdapted_of_isPrimitiveRoot {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ∃ (c ε : 𝔸ᶠ[E]) (hc : star c * c = -1) (hε : ε + star ε = 1) (γ : adelicUnitaryGroup E s),
      D.IsAdapted γ t ∧
      ∃ e : (p ⊕ p) ⊕ n₀ ≃ n, s ∘ e = Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀ ∧
        (D.adelicFramesAt 1 t).1 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.1 0 0
              (1 : Matrix n₀ n₀ (InfiniteAdeleRing E)) =
          (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e ∧
        (D.adelicFramesAt 1 t).2 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.2 0 0
              (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) =
          (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e := by
  obtain ⟨ν, hν⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  exact ⟨_, _, _, hε, D.exists_isAdapted (IsCMField.coe_star_mul_self_eq_neg_one hν) hε
    (ν : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E).property
    W.algebraMap_traceOne_mem_integralAdeles t⟩

end TauCeti.IsotropicSplitting
