/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Integral

/-!
# Distributions are finitely additive functions on compact open sets

Let `X` be a Hausdorff space, for instance a locally profinite set, and `R` a commutative semiring.
An `R`-valued *distribution* on `X` is an `R`-linear functional on the locally constant functions
`X → R` with compact support, an element of `Module.Dual R C_c^∞(X, R)`. This file identifies the
distributions with the finitely additive `R`-valued functions on the compact open subsets of `X`
(`TauCeti.CompactOpensAddContent R X`): a finitely additive function `μ` gives the distribution
`f ↦ ∫ f dμ`, and a distribution `L` gives the function `K ↦ L(1_K)` on compact open sets `K`
(`TauCeti.CompactOpensAddContent.equivDual`). Under this identification the Dirac function `δ_x`
is the evaluation `f ↦ f(x)` (`TauCeti.CompactOpensAddContent.equivDual_dirac`).

No topology on `R` is involved, so this describes the distributions with values in any coefficient
ring, such as `𝔽_ℓ` or `ℤ[1/p]`. For a locally profinite set `X` over a geometric point, the module
of distributions is the module of global sections of the dualizing complex of the constant diamond
attached to `X` (Hansen–Kaletha–Weinstein, Example 4.2.1, not proved here).

## Main definitions

* `TauCeti.CompactOpensAddContent.equivDual R X`: the `R`-linear equivalence between finitely
  additive functions on compact open sets and distributions, `μ ↦ (f ↦ ∫ f dμ)`.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Example 4.2.1, p. 25.
* B. Mazur, J. Tate and J. Teitelbaum, *On p-adic analogues of the conjectures of Birch and
  Swinnerton-Dyer*, Invent. Math. 84 (1986), §I.3.
-/

public section

open TopologicalSpace LocallyConstant

namespace TauCeti.CompactOpensAddContent

variable (R X : Type*) [CommSemiring R] [TopologicalSpace X] [T2Space X]

/-- **Distributions are finitely additive functions on compact open sets.** On a Hausdorff space
`X`, integration `μ ↦ (f ↦ ∫ f dμ)` is an `R`-linear equivalence between the finitely additive
`R`-valued functions on the compact open subsets of `X` and the `R`-linear functionals on
`C_c^∞(X, R)`. The inverse sends a functional `L` to `K ↦ L(1_K)`. -/
noncomputable def equivDual :
    CompactOpensAddContent R X ≃ₗ[R] Module.Dual R (compactlySupported R X R) where
  toFun μ := μ.integral
  map_add' μ ν := LinearMap.ext (integral_add_measure μ ν)
  map_smul' c μ := LinearMap.ext (integral_smul_measure μ c)
  invFun L :=
    { toFun K := L ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩
      map_bot' := by
        rw [← map_zero L]
        exact congrArg L (Subtype.ext (compactOpenIndicator_bot 1))
      map_sup' K K' h := by
        have hKK' : Disjoint K K' := disjoint_iff.2 <| CompactOpens.ext <| by
          rw [CompactOpens.coe_inf, CompactOpens.coe_bot, ← Set.disjoint_iff_inter_eq_empty]
          exact h
        rw [← map_add]
        exact congrArg L (Subtype.ext (compactOpenIndicator_sup_of_disjoint hKK' 1)) }
  left_inv μ := ext fun K ↦ by simp
  right_inv L := (eq_integral_of_apply_compactOpenIndicator _ L fun K m ↦ by
    have hm : (⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ :
        compactlySupported R X R) =
        m • ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩ :=
      Subtype.ext (by rw [SetLike.val_smul, ← compactOpenIndicator_smul, smul_eq_mul, mul_one])
    rw [hm, map_smul, coe_mk, smul_eq_mul, smul_eq_mul, mul_comm]).symm

variable {R X}

@[simp]
theorem equivDual_apply (μ : CompactOpensAddContent R X) : equivDual R X μ = μ.integral :=
  (rfl)

/-- The finitely additive function of a distribution `L` gives a compact open set `K` the value
`L(1_K)`. -/
@[simp]
theorem equivDual_symm_apply (L : Module.Dual R (compactlySupported R X R)) (K : CompactOpens X) :
    (equivDual R X).symm L K =
      L ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩ :=
  (rfl)

/-- The Dirac function `δ_x` corresponds to the Dirac distribution `f ↦ f(x)`. -/
theorem equivDual_dirac (x : X) :
    equivDual R X (dirac R x) = compactlySupported.evalₗ R R x := by
  simp

end TauCeti.CompactOpensAddContent
