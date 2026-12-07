/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.DeRham.Symbol
public import TauCeti.Analysis.Sobolev.Circle.Green

/-!
# Checks for elliptic complexes and their Green operators

These examples test the conventions behind the Hodge theory of an elliptic complex: the symbol
complex is required to be exact only at nonzero covectors, and the Green operator of a Laplacian
(`LinearPMap.greenOperator`) vanishes on its kernel and inverts it on the orthogonal complement,
so that `Δ G = 1 - Π` with `Π` the projection onto the kernel.

**The de Rham symbol on the circle at `ξ = 0`.** The symbol of `d : Ω⁰ → Ω¹` on the circle is the
homogeneous symbol `TauCeti.HomogeneousSymbol.extDeriv ℝ ℝ 0`, between two complex lines. At every
nonzero covector it is invertible, so the symbol sequence `0 → ℂ → ℂ → 0` is exact there
(`bijective_coefficient_extDeriv_zero_real`). At `ξ = 0` it is the zero map, as every homogeneous
symbol is (`TauCeti.HomogeneousSymbol.zero_covector`), and the sequence is not exact
(`not_injective_coefficient_extDeriv_zero_real_zero`): exactness is asked of the symbol complex
only at nonzero covectors. The middle map at `ξ = 1` is multiplication by `i`
(`TauCeti.EllipticExample.coefficient_extDeriv_zero_real_one`).

**The Green multiplier of the circle Laplacian.** On the circle of length `2π`, the Green
operator of the self-adjoint Laplacian `-∂²` on `H⁰` with domain `H²`
(`TauCeti.CircleSobolev.laplacianRealization`) multiplies `e^{ikx}` by `1 / k²` for `k ≠ 0` and by
`0` for `k = 0` (`TauCeti.CircleSobolev.greenOperator_laplacianRealization_two_pi_single`). At
`k = 1, 2` the multipliers are `1` and `1 / 4`
(`greenOperator_laplacianRealization_two_pi_single_zero_one_two`), and `Δ G` is the identity on
every mode `k ≠ 0` (`laplacianRealization_greenOperator_two_pi_single`). On the constant mode
`Δ G` is `0` (`laplacianRealization_greenOperator_single_zero`), which is `1 - Π` there: the
projection `Π` onto the kernel cannot be dropped from `Δ G = 1 - Π`.

**A zero kernel complement.** If the orthogonal complement of the kernel of a self-adjoint
operator `A` with compact resolvent is `{0}`, its Green operator is the zero map
(`greenOperator_eq_zero_of_orthogonal_ker_eq_bot`), and `A G = 1 - Π` is the zero map as well,
since `Π` is the identity (`apply_greenOperator_eq_zero_of_orthogonal_ker_eq_bot`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  §§6.8–6.10.
-/

public section

noncomputable section

open Complex Real

namespace TauCeti.EllipticComplexExample

/-! ### The de Rham symbol on the circle -/

section DeRham

open HomogeneousSymbol

/-- At every nonzero covector, the symbol of `d : Ω⁰ → Ω¹` on the circle is a bijection between
two complex lines: the symbol sequence `0 → ℂ → ℂ → 0` is exact there. -/
theorem bijective_coefficient_extDeriv_zero_real {x ξ : ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective ((extDeriv ℝ ℝ 0).coefficient (x, ξ)) :=
  isElliptic_iff_bijective.1 (isElliptic_extDeriv_zero_iff.2 (by simp)) x ξ hξ

/-- At `ξ = 0` the symbol of `d : Ω⁰ → Ω¹`, which is the zero map there like every homogeneous
symbol, is not injective, so the symbol sequence `0 → ℂ → ℂ → 0` is not exact there. -/
theorem not_injective_coefficient_extDeriv_zero_real_zero (x : ℝ) :
    ¬Function.Injective ((extDeriv ℝ ℝ 0).coefficient (x, 0)) := by
  have h : Module.finrank ℂ (WithLp 2 (Complexification (⋀[ℝ]^0 ℝ))) = 1 := by
    simp [WithLp.finrank_complexification]
  have := Module.nontrivial_of_finrank_eq_succ h
  rw [(extDeriv ℝ ℝ 0).zero_covector x]
  obtain ⟨v, hv⟩ := exists_ne (0 : WithLp 2 (Complexification (⋀[ℝ]^0 ℝ)))
  exact fun hinj ↦ hv (hinj (by simp))

end DeRham

/-! ### The Green multiplier of the circle Laplacian -/

section Circle

open CircleSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {hA : IsSelfAdjoint (laplacianRealization F (2 * π))}
  {h : (laplacianRealization F (2 * π)).HasCompactResolvent}

/-- On the circle of length `2π`, the Green multipliers of `-∂²` at the modes `k = 0, 1, 2` are
`0`, `1` and `1 / 4`. -/
theorem greenOperator_laplacianRealization_two_pi_single_zero_one_two (x : F) :
    (laplacianRealization F (2 * π)).greenOperator hA h (single 0 x) = 0 ∧
      (laplacianRealization F (2 * π)).greenOperator hA h (single 1 x) = single 1 x ∧
      (laplacianRealization F (2 * π)).greenOperator hA h (single 2 x) =
        (1 / 4 : ℂ) • single 2 x := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [greenOperator_laplacianRealization_two_pi_single] <;> norm_num

/-- On the circle of length `2π`, `Δ G` is the identity on the mode `e^{ikx}` for every `k ≠ 0`,
in particular for `k = 1, 2`. -/
theorem laplacianRealization_greenOperator_two_pi_single {k : ℤ} (hk : k ≠ 0) (x : F) :
    laplacianRealization F (2 * π)
        ⟨(laplacianRealization F (2 * π)).greenOperator hA h (single k x),
          (laplacianRealization F (2 * π)).greenOperator_mem_domain hA h _⟩ =
      single k x := by
  rw [laplacianRealization_greenOperator two_pi_pos.ne', coeff_single, Pi.single_eq_of_ne hk.symm,
    map_zero, sub_zero]

/-- On the constant mode, `Δ G` is `0 = 1 - Π`, not the identity. -/
theorem laplacianRealization_greenOperator_single_zero (x : F) :
    laplacianRealization F (2 * π)
        ⟨(laplacianRealization F (2 * π)).greenOperator hA h (single 0 x),
          (laplacianRealization F (2 * π)).greenOperator_mem_domain hA h _⟩ =
      0 := by
  rw [laplacianRealization_greenOperator two_pi_pos.ne', coeff_single, Pi.single_eq_same,
    sub_self]

end Circle

/-! ### A zero kernel complement -/

section ZeroComplement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)

include hA h in
/-- If the orthogonal complement of the kernel is `{0}`, the Green operator is the zero map. -/
theorem greenOperator_eq_zero_of_orthogonal_ker_eq_bot (hker : A.kerᗮ = ⊥) :
    A.greenOperator hA h = 0 := by
  have := h.hasOrthogonalProjection_ker
  exact (A.greenOperator_eq_zero_iff hA h).2 (Submodule.orthogonal_eq_bot_iff.1 hker)

include hA h in
/-- If the orthogonal complement of the kernel is `{0}`, then `A G f = f - Π f` vanishes: the
projection `Π` onto the kernel is the identity. -/
theorem apply_greenOperator_eq_zero_of_orthogonal_ker_eq_bot [A.ker.HasOrthogonalProjection]
    (hker : A.kerᗮ = ⊥) (f : H) :
    A ⟨A.greenOperator hA h f, A.greenOperator_mem_domain hA h f⟩ = 0 ∧
      f - A.ker.starProjection f = 0 := by
  have hf : A.ker.starProjection f = f :=
    Submodule.starProjection_eq_self_iff.2 (by simp [Submodule.orthogonal_eq_bot_iff.1 hker])
  rw [A.apply_greenOperator hA h, hf, sub_self]
  exact ⟨rfl, rfl⟩

end ZeroComplement

end TauCeti.EllipticComplexExample
