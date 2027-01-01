/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DeBranges.Inclusion

/-!
# Isometric embeddings of de Branges spaces into `L²(μ)`

Let `E` be a Hermite–Biehler function and `μ` a measure on `ℝ` such that `‖F‖_{L²(μ)} = ‖F‖_{B(E)}`
for every `F ∈ B(E)`. Restriction to the real line is then a linear isometry `B(E) → L²(μ)`
(`TauCeti.DeBrangesSpace.toLp`), so that `∫ conj (F) G dμ = ⟪F, G⟫_{B(E)}`
(`TauCeti.DeBrangesSpace.integral_conj_mul_eq_inner`). It is compatible with isometric inclusions
of de Branges spaces (`TauCeti.DeBrangesSpace.toLp_inclusion`).

The measure `dx / |E(x)|²` has this property
(`TauCeti.MemDeBranges.eLpNorm_withDensity_inv_norm_sq`). The spectral measures of a Dirac system
have it for the Hermite–Biehler functions of the system at all positive times.

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968.
-/

public noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.DeBrangesSpace

variable {E : ℂ → ℂ} [Fact (IsHermiteBiehler E)] {μ : Measure ℝ}
  (h : ∀ F, MemDeBranges E F →
    eLpNorm (fun x : ℝ ↦ F x) 2 μ = ENNReal.ofReal (deBrangesNorm E F))

omit [Fact (IsHermiteBiehler E)] in
include h in
/-- The functions of `B(E)` are in `L²(μ)`. -/
private theorem memLp_toFun (F : DeBrangesSpace E) : MemLp (fun x : ℝ ↦ toFun F x) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((h _ (memDeBranges_toFun F)).trans_lt ENNReal.ofReal_lt_top)

/-- **The isometric embedding `B(E) → L²(μ)`** given by restriction to the real line, when the norm
of `L²(μ)` is the norm of `B(E)` on every function of `B(E)`. -/
def toLp : DeBrangesSpace E →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun F := (memLp_toFun h F).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by simp)
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by simp)
  norm_map' F := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, h _ (memDeBranges_toFun F),
      ENNReal.toReal_ofReal (deBrangesNorm_nonneg _ _), norm_eq]

/-- The embedding `B(E) → L²(μ)` sends `F` to its restriction to the real line. -/
theorem toLp_ae_eq (F : DeBrangesSpace E) : toLp h F =ᵐ[μ] fun x : ℝ ↦ toFun F x :=
  (memLp_toFun h F).coeFn_toLp

include h in
/-- The inner product of `B(E)` is the inner product of `L²(μ)`:
`∫ conj (F(x)) G(x) dμ(x) = ⟪F, G⟫`. -/
theorem integral_conj_mul_eq_inner (F G : DeBrangesSpace E) :
    ∫ x : ℝ, conj (toFun F x) * toFun G x ∂μ = ⟪F, G⟫_ℂ := by
  rw [← (toLp h).inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toLp_ae_eq h F, toLp_ae_eq h G] with x hF hG
  rw [hF, hG, RCLike.inner_apply, mul_comm]

/-- The embedding of `B(E')` into `L²(μ)` restricts to that of `B(E)` along an isometric inclusion
`B(E) → B(E')`. -/
@[simp]
theorem toLp_inclusion {E' : ℂ → ℂ} [Fact (IsHermiteBiehler E')]
    (h' : ∀ F, MemDeBranges E' F →
      eLpNorm (fun x : ℝ ↦ F x) 2 μ = ENNReal.ofReal (deBrangesNorm E' F))
    (hi : ∀ F, MemDeBranges E F → MemDeBranges E' F ∧ deBrangesNorm E' F = deBrangesNorm E F)
    (F : DeBrangesSpace E) :
    toLp h' (inclusion hi F) = toLp (fun G hG ↦ (h' G (hi G hG).1).trans
      (congrArg ENNReal.ofReal (hi G hG).2)) F := by
  refine Lp.ext ((toLp_ae_eq h' _).trans ?_)
  rw [toFun_inclusion]
  exact (toLp_ae_eq _ F).symm

end TauCeti.DeBrangesSpace
