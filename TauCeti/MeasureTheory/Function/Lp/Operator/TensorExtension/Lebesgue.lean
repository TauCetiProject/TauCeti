/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange

/-!
# Extensions of operators to subspaces and quotients of Lebesgue spaces

Let `1 ≤ p ≤ r ≤ q < ∞` and let `T : Lᵖ(μ) → L^q(ρ)` be a bounded operator between scalar
Lebesgue spaces. Then `T` has a tensor extension to the Banach space `Lʳ(ν)`, for every measure
`ν`, and the extension has norm at most `‖T‖`, with equality when `Lʳ(ν)` is nonzero:

* `ContinuousLinearMap.hasTensorExtension_Lp`: `T` extends to `Lᵖ(μ; Lʳ(ν)) → L^q(ρ; Lʳ(ν))`;
* `ContinuousLinearMap.norm_tensorExtension_Lp_le`, `ContinuousLinearMap.norm_tensorExtension_Lp`:
  the extension has norm at most `‖T‖`, with equality when `Lʳ(ν)` is nonzero.

The case `p = r = q` says that every bounded operator `Lᵖ(μ) → Lᵖ(ρ)` extends to `Lᵖ(ν)`-valued
functions. The measures `μ`, `ρ` and `ν` are arbitrary.

Extensions pass to quotients by closed subspaces
(`ContinuousLinearMap.HasTensorExtension.quotient`) and to Banach spaces with an antilipschitz
operator into the fibre (`ContinuousLinearMap.HasTensorExtension.of_antilipschitz`). Hence `T`
extends to every Banach space `X` isomorphic to a closed subspace of a quotient of some `Lʳ(ν)`:

* `ContinuousLinearMap.hasTensorExtension_of_antilipschitz_quotient_Lp`: the extension exists when
  some `J : X → Lʳ(ν) ⧸ N` is `L`-antilipschitz;
* `ContinuousLinearMap.norm_tensorExtension_le_of_antilipschitz_quotient_Lp`: it has norm at most
  `L ‖J‖ ‖T‖`, which is `‖J‖ ‖J⁻¹‖ ‖T‖` for an isomorphism `J` onto a closed subspace;
* `ContinuousLinearMap.norm_tensorExtension_of_linearIsometry_quotient_Lp`: it has norm `‖T‖` when
  `X` is nonzero and embeds isometrically into `Lʳ(ν) ⧸ N`.

## Implementation notes

The extension is the composite

`Lᵖ(μ; Lʳ(ν)) → Lʳ(ν; Lᵖ(μ)) → Lʳ(ν; L^q(ρ)) → L^q(ρ; Lʳ(ν))`

of Minkowski's contraction `TauCeti.minkowskiContraction` (interchanging the variables, valid as
`p ≤ r`), of `T` applied to the values, and of Minkowski's contraction again (valid as `r ≤ q`).
Both contractions have norm at most one and exchange the factors of scalar elementary tensors
(`TauCeti.minkowskiContraction_toSpanSingleton_compLp`), so the composite has norm at most `‖T‖`
and satisfies the tensor identity. No σ-finiteness is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1 (extension of operators to subspaces and quotients of Lebesgue
  spaces).
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {S R W : Type*} [MeasurableSpace S] [MeasurableSpace R] [MeasurableSpace W]
  {μ : Measure S} {ρ : Measure R} {ν : Measure W}
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- The extension of `T : Lᵖ(μ) → L^q(ρ)` to `Lʳ(ν)`-valued functions, for `p ≤ r ≤ q < ∞`:
interchange the variables, apply `T` to the values and interchange the variables back. -/
private def lpExtension (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) :
    Lp (Lp 𝕜 r ν) p μ →L[𝕜] Lp (Lp 𝕜 r ν) q ρ :=
  minkowskiContraction 𝕜 𝕜 ν ρ r q ∘L T.compLpL r ν ∘L minkowskiContraction 𝕜 𝕜 μ ν p r

/-- The composite of the two interchanges and `T` satisfies the tensor identity. -/
private theorem lpExtension_toSpanSingleton_compLp (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) (φ : Lp 𝕜 p μ) (x : Lp 𝕜 r ν) :
    lpExtension T ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ) := by
  have hr : r ≠ ∞ := ne_top_of_le_ne_top hq hrq
  simp [lpExtension, minkowskiContraction_toSpanSingleton_compLp hpr hr,
    minkowskiContraction_toSpanSingleton_compLp hrq hq, comp_toSpanSingleton]

/-- The composite of the two interchanges and `T` has norm at most `‖T‖`. -/
private theorem norm_lpExtension_le (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : ‖lpExtension (ν := ν) (r := r) T‖ ≤ ‖T‖ := by
  have hr : r ≠ ∞ := ne_top_of_le_ne_top hq hrq
  calc ‖lpExtension (ν := ν) (r := r) T‖
      ≤ ‖minkowskiContraction 𝕜 𝕜 ν ρ r q‖ * (‖T.compLpL r ν‖ *
          ‖minkowskiContraction 𝕜 𝕜 μ ν p r‖) :=
        (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
    _ ≤ 1 * (‖T‖ * 1) := by
        gcongr
        · exact norm_minkowskiContraction_le hrq hq
        · exact norm_compLpL_le T
        · exact norm_minkowskiContraction_le hpr hr
    _ = ‖T‖ := by ring

variable (ν) in
/-- **Extension to `Lʳ`-valued functions.** For `1 ≤ p ≤ r ≤ q < ∞` and arbitrary measures `μ`,
`ρ` and `ν`, every bounded operator `T : Lᵖ(μ) → L^q(ρ)` has a tensor extension to `Lʳ(ν)`: a
bounded operator `Lᵖ(μ; Lʳ(ν)) → L^q(ρ; Lʳ(ν))` sending the class of `s ↦ φ(s) x` to the class of
`t ↦ (T φ)(t) x`. In particular every bounded operator `Lᵖ(μ) → Lᵖ(ρ)` extends to `Lᵖ(ν)`. -/
theorem hasTensorExtension_Lp (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : T.HasTensorExtension (Lp 𝕜 r ν) :=
  .intro (lpExtension T) (lpExtension_toSpanSingleton_compLp hpr hrq hq T)

/-- For `1 ≤ p ≤ r ≤ q < ∞`, the extension of a bounded operator `T : Lᵖ(μ) → L^q(ρ)` to
`Lʳ(ν)`-valued functions has norm at most `‖T‖`. -/
theorem norm_tensorExtension_Lp_le (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : ‖T.tensorExtension (Lp 𝕜 r ν)‖ ≤ ‖T‖ := by
  rw [← eq_tensorExtension_of_forall (ne_top_of_le_ne_top hq (hpr.trans hrq))
    (lpExtension_toSpanSingleton_compLp hpr hrq hq T)]
  exact norm_lpExtension_le hpr hrq hq T

/-- **The extension to `Lʳ`-valued functions is isometric.** For `1 ≤ p ≤ r ≤ q < ∞` and a
nonzero `Lʳ(ν)`, the extension of a bounded operator `T : Lᵖ(μ) → L^q(ρ)` to `Lʳ(ν)`-valued
functions has norm `‖T‖`. -/
theorem norm_tensorExtension_Lp [Nontrivial (Lp 𝕜 r ν)] (hpr : p ≤ r) (hrq : r ≤ q)
    (hq : q ≠ ∞) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : ‖T.tensorExtension (Lp 𝕜 r ν)‖ = ‖T‖ :=
  le_antisymm (norm_tensorExtension_Lp_le hpr hrq hq T)
    (hasTensorExtension_Lp ν hpr hrq hq T).norm_le_norm_tensorExtension

section Subquotient

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {N : Submodule 𝕜 (Lp 𝕜 r ν)}
  [IsClosed (N : Set (Lp 𝕜 r ν))] {J : X →L[𝕜] Lp 𝕜 r ν ⧸ N} {L : ℝ≥0}

/-- **Extension to subspaces of quotients of `Lʳ`.** For `1 ≤ p ≤ r ≤ q < ∞`, every bounded
operator `T : Lᵖ(μ) → L^q(ρ)` has a tensor extension to every Banach space `X` admitting an
antilipschitz bounded operator `J` into the quotient of some `Lʳ(ν)` by a closed subspace `N`, that
is, to every Banach space isomorphic to a closed subspace of such a quotient. -/
theorem hasTensorExtension_of_antilipschitz_quotient_Lp [CompleteSpace X]
    (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞) (hJ : AntilipschitzWith L J)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : T.HasTensorExtension X :=
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq (hpr.trans hrq)
  ((hasTensorExtension_Lp ν hpr hrq hq T).quotient N hp).of_antilipschitz hp hJ

/-- For `1 ≤ p ≤ r ≤ q < ∞`, if `J : X → Lʳ(ν) ⧸ N` is `L`-antilipschitz, the extension of a
bounded operator `T : Lᵖ(μ) → L^q(ρ)` to `X` has norm at most `L ‖J‖ ‖T‖`. For an isomorphism `J`
onto a closed subspace this is the bound `‖J‖ ‖J⁻¹‖ ‖T‖`, and for a nonzero Banach space `X` the
extension has norm at least `‖T‖`
(`ContinuousLinearMap.HasTensorExtension.norm_le_norm_tensorExtension`). -/
theorem norm_tensorExtension_le_of_antilipschitz_quotient_Lp (hpr : p ≤ r)
    (hrq : r ≤ q) (hq : q ≠ ∞) (hJ : AntilipschitzWith L J) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) :
    ‖T.tensorExtension X‖ ≤ L * ‖J‖ * ‖T‖ := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq (hpr.trans hrq)
  have h := (hasTensorExtension_Lp ν hpr hrq hq T).quotient N hp
  calc ‖T.tensorExtension X‖ ≤ L * ‖J‖ * ‖T.tensorExtension (Lp 𝕜 r ν ⧸ N)‖ :=
        h.norm_tensorExtension_le_of_antilipschitz hp hJ
    _ ≤ L * ‖J‖ * ‖T‖ := by
        gcongr
        exact ((hasTensorExtension_Lp ν hpr hrq hq T).norm_tensorExtension_quotient_le N hp).trans
          (norm_tensorExtension_Lp_le hpr hrq hq T)

/-- For `1 ≤ p ≤ r ≤ q < ∞`, if a nonzero Banach space `X` embeds isometrically into the quotient
of some `Lʳ(ν)` by a closed subspace `N`, the extension of a bounded operator `T : Lᵖ(μ) → L^q(ρ)`
to `X` has norm `‖T‖`. -/
theorem norm_tensorExtension_of_linearIsometry_quotient_Lp [CompleteSpace X] [Nontrivial X]
    (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞) (i : X →ₗᵢ[𝕜] Lp 𝕜 r ν ⧸ N)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : ‖T.tensorExtension X‖ = ‖T‖ := by
  have hi : AntilipschitzWith 1 i.toContinuousLinearMap := by
    simpa only [i.coe_toContinuousLinearMap] using i.antilipschitzWith
  refine le_antisymm ?_
    (hasTensorExtension_of_antilipschitz_quotient_Lp hpr hrq hq hi T).norm_le_norm_tensorExtension
  calc ‖T.tensorExtension X‖ ≤ (1 : ℝ≥0) * ‖i.toContinuousLinearMap‖ * ‖T‖ :=
        norm_tensorExtension_le_of_antilipschitz_quotient_Lp hpr hrq hq hi T
    _ ≤ ‖T‖ := by
        rw [NNReal.coe_one, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg T) i.norm_toContinuousLinearMap_le

end Subquotient

end ContinuousLinearMap
