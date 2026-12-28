/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ParabolicAction

/-!
# Real points stabilising the span of the frame of an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`. A real point
`g` of `G(s)` that maps the archimedean frame `x⁻¹ k` to `x⁻¹ k a`, for some `a ∈ GL_p(E_∞)`, is
by the Levi decomposition
(`TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi_of_mul_k`) an adelic unipotent
element times the Levi element `m((a, 1), g₀)`. Its block `g₀` on the core is again a real point:
the core coordinates of `(g, 1) x⁻¹ ι x₀ (0, w)` are `(0, w)`.

## Main results

* `TauCeti.IsotropicSplitting.ofInfinite_smul_kVec_and_exists_smul_coreVec_of_mul_k`: such a `g`
  maps the adelic frame `k` to `k (a, 1)` and acts on the core modulo `k` by a real point of
  `G(s₀)`.

## References

Ported from `New.Exchange.exists_real_block_of_actsOnFrame` in
`grh/src/Lib/Weil/MixedModel/TargetZeroTerm.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for a line.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}

/-- **Real points stabilising the span of `k`.** If a real point `g` of `U(V)` maps the
archimedean frame `x⁻¹ k` of `D` to `x⁻¹ k a` with `a ∈ GL_p(E_∞)`, then `(g, 1)` maps the adelic
frame `k` to `k (a, 1)` and acts on the core modulo `k` by a real point `(h, 1)` of `U(V₀)`. -/
theorem ofInfinite_smul_kVec_and_exists_smul_coreVec_of_mul_k
    (D : IsotropicSplitting V.gram V₀.gram p)
    {g : infiniteAdelicUnitaryGroup E s} {a : GL p (InfiniteAdeleRing E)}
    (hg : ((g : GL n (InfiniteAdeleRing E)) : Matrix n n (InfiniteAdeleRing E)) *
      D.infiniteSplitting.k = D.infiniteSplitting.k * (a : Matrix p p (InfiniteAdeleRing E))) :
    (∀ v, adelicUnitaryGroup.ofInfinite E s g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((a : Matrix p p (InfiniteAdeleRing E)),
        ((1 : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E])) v)) ∧
    ∃ h : infiniteAdelicUnitaryGroup E s₀, ∀ w, ∃ b,
      adelicUnitaryGroup.ofInfinite E s g • D.coreVec w =
        D.coreVec (adelicUnitaryGroup.ofInfinite E s₀ h • w) + D.kVec b := by
  -- The Levi decomposition `(g, 1) = n(c, b) m((a, 1), g₀)`.
  obtain ⟨j, hj⟩ := exists_unit_star_eq_neg (TauCeti.NumberField.IsCMField.exists_star_ne_self E)
  obtain ⟨c, b, g₀, hg₀⟩ := D.exists_eq_adelicUnipotent_mul_adelicLevi_of_mul_k hj
    (a := ((a, 1) : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]))
    (by rw [adelicUnitaryGroup.infinitePart_ofInfinite]; exact hg)
    (by rw [adelicUnitaryGroup.finitePart_ofInfinite, OneMemClass.coe_one, Units.val_one,
      Units.val_one, Matrix.one_mul, Matrix.mul_one])
  have hcore w : ∃ b', adelicUnitaryGroup.ofInfinite E s g • D.coreVec w =
      D.coreVec (g₀ • w) + D.kVec b' :=
    ⟨_, by rw [hg₀, mul_smul, adelicLevi_smul_coreVec, adelicUnipotent_smul_coreVec]⟩
  -- The finite part of `g₀` fixes every `w`, read on the core coordinates of `(g, 1) x⁻¹ ι x₀ w`.
  have hfix (w : n₀ → 𝔸ᶠ[E]) : (((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 :
      Matrix n₀ n₀ 𝔸ᶠ[E])) *ᵥ w = (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) *ᵥ w := by
    obtain ⟨b', hb'⟩ := hcore (0, w)
    have h₀ : adelicUnitaryGroup.ofInfinite E s g • D.coreVec (0, w) = D.coreVec (0, w) := by
      simp [coreVec_apply]
    have h₁ := congrArg (fun y ↦ (D.ιCoordVec y).2) hb'
    simp only [h₀, map_add, ιCoordVec_coreVec, ιCoordVec_kVec, add_zero,
      adelicUnitaryGroup.smul_eq_mulVec] at h₁
    rw [one_mulVec, ← h₁]
  have hf : adelicUnitaryGroup.ofInfinite E s₀ (adelicUnitaryGroup.infinitePart E s₀ g₀) = g₀ := by
    conv_rhs => rw [← adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart g₀]
    rw [show adelicUnitaryGroup.finitePart E s₀ g₀ = 1 from Subtype.ext <| Units.ext <|
      mulVec_injective (funext fun w ↦ by simpa [adelicUnitaryGroup.coe_finitePart] using hfix w),
      map_one, one_mul]
  refine ⟨fun v ↦ by rw [hg₀, mul_smul, adelicLevi_smul_kVec, adelicUnipotent_smul_kVec],
    adelicUnitaryGroup.infinitePart E s₀ g₀, fun w ↦ ?_⟩
  rw [hf]
  exact hcore w

end TauCeti.IsotropicSplitting
