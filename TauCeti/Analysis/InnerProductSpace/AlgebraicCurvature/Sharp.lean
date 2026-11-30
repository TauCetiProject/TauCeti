/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ExteriorSquare
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Bracket
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.SymmetricProduct
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# The sharp product and the operator form of the curvature reaction

Let `V` be a finite-dimensional real inner product space. Identify `⋀² V` with the orthogonal Lie
algebra `so(V)` as in `TauCeti.bivectorAd`, whose bracket is the linear map
`ad : ⋀² (⋀² V) → ⋀² V`. For two endomorphisms `R, S` of `⋀² V`, Böhm and Wilking define the
*sharp product*

`R # S = ad ∘ (R ∧ S) ∘ ad*`,

where `R ∧ S = exteriorPower.symmMap₂ R S` acts on `⋀² (⋀² V)` by
`(R ∧ S)(X ∧ Y) = ½ (R X ∧ S Y + S X ∧ R Y)`; this is `TauCeti.bivectorSharp R S`, and
`R# = R # R = ad ∘ ⋀² R ∘ ad*`. Through the adjoint formula `ad* (u ∧ v) = ∑ₚ (u ∧ eₚ) ∧ (v ∧ eₚ)`
the sharp product becomes a contraction over an orthonormal basis `(eₚ)`
(`TauCeti.inner_bivectorSharp_self_ιMulti`, polarized in `TauCeti.inner_bivectorSharp_ιMulti`):

`⟪R# (u ∧ v), z ∧ w⟫ = ∑ₚ ∑_q (⟪R (u ∧ eₚ), z ∧ e_q⟫ ⟪R (v ∧ eₚ), w ∧ e_q⟫
  - ⟪R (u ∧ eₚ), w ∧ e_q⟫ ⟪R (v ∧ eₚ), z ∧ e_q⟫)`.

For the bivector operator `R = curvatureEndomorphism r` of a bivector-symmetric four-tensor `r`
(in particular of an algebraic curvature tensor) these are exactly the last two sums of the
reaction tensor `Q(r)` of the Ricci-flow curvature equation, while its first sum is the square of
`R`. This gives the operator form of the reaction term
(`TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionTensor`),

`curvatureEndomorphism (Q(r)) = 2 (R² + R#)`,

and its polarization `curvatureEndomorphism (Q(r, s)) = R S + S R + 2 R # S`. On the identity
curvature operator `I`, the curvature operator of the unit sphere, this pins the normalization
`I# = (n - 2) I` (`TauCeti.bivectorSharp_id_id`).

## Main definitions

* `TauCeti.bivectorSharp`: the sharp product `R # S = ad ∘ (R ∧ S) ∘ ad*`.

## Main results

* `TauCeti.bivectorSharp_rankOne_self` and `TauCeti.bivectorSharp_rankOne`: the sharp product of
  rank-one operators on `⋀² V`.
* `TauCeti.inner_bivectorSharp_ιMulti` and `TauCeti.inner_bivectorSharp_self_ιMulti`: the sharp
  product as a contraction in an orthonormal basis.
* `TauCeti.inner_bivectorSharp_self_of_orthonormalBasis`: spectral expansion of `⟪R# ω, ω⟫` in an
  orthonormal eigenbasis of `R`.
* `TauCeti.FourTensor.IsBivectorSymmetric.inner_curvatureEndomorphism_mul_ιMulti`: the product of
  two bivector operators in coordinates.
* `TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionBilinear` and
  `TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionTensor`:
  `Q(r, s) = R S + S R + 2 R # S` and `Q(r) = 2 (R² + R#)` on the operator side.
* `LinearMap.IsSymmetric.reactionBilinear_ofBivectorEnd` and
  `LinearMap.IsSymmetric.reactionTensor_ofBivectorEnd`: the `ofBivectorEnd` reaction identities.
* `LinearMap.IsSymmetric.inner_bivectorSharp_self_nonneg` and
  `LinearMap.IsSymmetric.inner_bivectorSharp_twoNonneg_add_nonneg`: Hamilton's positivity and
  null-eigenvector inequalities for `R#`.
* `TauCeti.bivectorSharp_id_id`: `I# = (n - 2) I`.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 2.
* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*,
  Ann. of Math. 167 (2008), 1079–1097, Section 2.
-/

public section

open exteriorPower
open scoped RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **sharp product** of Böhm and Wilking, `R # S = ad ∘ (R ∧ S) ∘ ad*`, for endomorphisms
`R, S` of `⋀² V ≅ so(V)`. Here `ad = TauCeti.bivectorAd` is the bracket of `so(V)` and
`R ∧ S = exteriorPower.symmMap₂ R S`. Its diagonal `R # R` is the operator `R#` of the
curvature reaction `Q(R) = 2 (R² + R#)`. -/
def bivectorSharp :
    Module.End ℝ (⋀[ℝ]^2 V) →ₗ[ℝ] Module.End ℝ (⋀[ℝ]^2 V) →ₗ[ℝ] Module.End ℝ (⋀[ℝ]^2 V) :=
  symmMap₂.compr₂ (LinearMap.llcomp ℝ _ _ _ bivectorAd ∘ₗ
    LinearMap.lcomp ℝ _ (LinearMap.adjoint bivectorAd))

/-- `R # S = ad ∘ (R ∧ S) ∘ ad*`. -/
theorem bivectorSharp_apply (R S : Module.End ℝ (⋀[ℝ]^2 V)) :
    bivectorSharp R S = bivectorAd ∘ₗ symmMap₂ R S ∘ₗ LinearMap.adjoint bivectorAd :=
  (rfl)

/-- The sharp product is symmetric. -/
theorem bivectorSharp_comm (R S : Module.End ℝ (⋀[ℝ]^2 V)) :
    bivectorSharp R S = bivectorSharp S R := by
  rw [bivectorSharp_apply, bivectorSharp_apply, symmMap₂_comm]

/-- `R# = ad ∘ ⋀² R ∘ ad*`. -/
theorem bivectorSharp_self (R : Module.End ℝ (⋀[ℝ]^2 V)) :
    bivectorSharp R R = bivectorAd ∘ₗ map 2 R ∘ₗ LinearMap.adjoint bivectorAd := by
  rw [bivectorSharp_apply, symmMap₂_self]

/-- Every rank-one operator `ξ ↦ ⟪β, ξ⟫ • α` on `⋀[ℝ]^2 V` has vanishing `#`-square. -/
@[simp]
theorem bivectorSharp_rankOne_self (α β : ⋀[ℝ]^2 V) :
    bivectorSharp (InnerProductSpace.rankOne ℝ α β).toLinearMap
        (InnerProductSpace.rankOne ℝ α β).toLinearMap = 0 := by
  rw [bivectorSharp_self, InnerProductSpace.toLinearMap_rankOne,
    exteriorPower.map_smulRight (by decide), LinearMap.zero_comp, LinearMap.comp_zero]

/-- **`R#` in an orthonormal basis.** For every orthonormal basis `(eₚ)` of `V`,
`⟪R# (u ∧ v), z ∧ w⟫ = ∑ₚ ∑_q (⟪R (u ∧ eₚ), z ∧ e_q⟫ ⟪R (v ∧ eₚ), w ∧ e_q⟫
  - ⟪R (u ∧ eₚ), w ∧ e_q⟫ ⟪R (v ∧ eₚ), z ∧ e_q⟫)`. -/
theorem inner_bivectorSharp_self_ιMulti {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (R : Module.End ℝ (⋀[ℝ]^2 V)) (u v z w : V) :
    ⟪bivectorSharp R R (ιMulti ℝ 2 ![u, v]), ιMulti ℝ 2 ![z, w]⟫ =
      ∑ p, ∑ q,
        (⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![z, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![w, b q]⟫ -
          ⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![w, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![z, b q]⟫) := by
  rw [bivectorSharp_self, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.adjoint_inner_right, adjoint_bivectorAd_ιMulti b, adjoint_bivectorAd_ιMulti b,
    map_sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_apply_ιMulti_two, inner_ιMulti_two]

/-- **The sharp product in an orthonormal basis.** For every orthonormal basis `(eₚ)` of `V`,
`⟪(R # S)(u ∧ v), z ∧ w⟫` is half the sum over `p, q` of
`⟪R (u ∧ eₚ), z ∧ e_q⟫ ⟪S (v ∧ eₚ), w ∧ e_q⟫ - ⟪R (u ∧ eₚ), w ∧ e_q⟫ ⟪S (v ∧ eₚ), z ∧ e_q⟫` and of
the same expression with `R` and `S` interchanged. -/
theorem inner_bivectorSharp_ιMulti {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (R S : Module.End ℝ (⋀[ℝ]^2 V)) (u v z w : V) :
    ⟪bivectorSharp R S (ιMulti ℝ 2 ![u, v]), ιMulti ℝ 2 ![z, w]⟫ =
      (1 / 2 : ℝ) * ∑ p, ∑ q,
        (⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![z, b q]⟫ *
            ⟪S (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![w, b q]⟫ -
          ⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![w, b q]⟫ *
            ⟪S (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![z, b q]⟫ +
          ⟪S (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![z, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![w, b q]⟫ -
          ⟪S (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![w, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![z, b q]⟫) := by
  -- Polarize the diagonal formula.
  have hpol : bivectorSharp R S = (1 / 2 : ℝ) •
      (bivectorSharp (R + S) (R + S) - bivectorSharp R R - bivectorSharp S S) := by
    simp only [map_add, LinearMap.add_apply, bivectorSharp_comm S R]
    module
  rw [hpol, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, real_inner_smul_left,
    inner_sub_left, inner_sub_left, inner_bivectorSharp_self_ιMulti b,
    inner_bivectorSharp_self_ιMulti b, inner_bivectorSharp_self_ιMulti b, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [LinearMap.add_apply, inner_add_left]
  ring

end TauCeti

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace FourTensor

/-- **The product of two bivector operators in coordinates.** Let `R` and `S` be the bivector
operators of a bivector-symmetric four-tensor `r` and of a four-tensor `s` antisymmetric in each
pair. For every orthonormal basis `(eₚ)` of `V`,
`⟪R (S (u ∧ v)), z ∧ w⟫ = ½ ∑ₚ ∑_q s(u, v, eₚ, e_q) r(z, w, eₚ, e_q)`. -/
theorem IsBivectorSymmetric.inner_curvatureEndomorphism_mul_ιMulti {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {r s : FourTensor V} (hr : IsBivectorSymmetric r)
    (hs₁ : ∀ u v z w, s ![u, v, z, w] = -s ![v, u, z, w])
    (hs₂ : ∀ u v z w, s ![u, v, z, w] = -s ![u, v, w, z]) (u v z w : V) :
    ⟪(curvatureEndomorphism r * curvatureEndomorphism s) (ιMulti ℝ 2 ![u, v]),
        ιMulti ℝ 2 ![z, w]⟫ =
      (1 / 2 : ℝ) * ∑ p, ∑ q, s ![u, v, b p, b q] * r ![z, w, b p, b q] := by
  have h := b.sum_sum_inner_ιMulti_two_mul_inner_ιMulti_two
    (curvatureEndomorphism s (ιMulti ℝ 2 ![u, v])) (curvatureEndomorphism r (ιMulti ℝ 2 ![z, w]))
  simp only [inner_curvatureEndomorphism_ιMulti_of_antisymm hs₁ hs₂,
    hr.inner_curvatureEndomorphism_ιMulti] at h
  rw [mul_apply_eq_comp, hr.isSymmetric_curvatureEndomorphism, h]
  ring

/-- **The polarized reaction tensor on the operator side.** For bivector-symmetric four-tensors
`r` and `s` with bivector operators `R` and `S`, the bivector operator of `Q(r, s)` is
`R S + S R + 2 R # S`. -/
theorem IsBivectorSymmetric.curvatureEndomorphism_reactionBilinear {r s : FourTensor V}
    (hr : IsBivectorSymmetric r) (hs : IsBivectorSymmetric s) :
    curvatureEndomorphism (FourTensor.reactionBilinear V r s) =
      curvatureEndomorphism r * curvatureEndomorphism s +
        curvatureEndomorphism s * curvatureEndomorphism r +
        (2 : ℝ) • bivectorSharp (curvatureEndomorphism r) (curvatureEndomorphism s) := by
  let b := stdOrthonormalBasis ℝ V
  refine linearMap_ext_inner_ιMulti_two fun u v z w ↦ ?_
  rw [(hr.reactionBilinear hs).inner_curvatureEndomorphism_ιMulti,
    reactionBilinear_apply_orthonormalBasis b, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_left, inner_add_left, real_inner_smul_left,
    hr.inner_curvatureEndomorphism_mul_ιMulti b hs.antisymm_first hs.antisymm_last,
    hs.inner_curvatureEndomorphism_mul_ιMulti b hr.antisymm_first hr.antisymm_last,
    inner_bivectorSharp_ιMulti b]
  simp only [hr.inner_curvatureEndomorphism_ιMulti, hs.inner_curvatureEndomorphism_ιMulti,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **The reaction tensor on the operator side**, `Q(R) = 2 (R² + R#)`: for a bivector-symmetric
four-tensor `r`, in particular an algebraic curvature tensor, with bivector operator `R`, the
bivector operator of the reaction tensor `Q(r)` is `2 (R² + R#)`. -/
theorem IsBivectorSymmetric.curvatureEndomorphism_reactionTensor {r : FourTensor V}
    (hr : IsBivectorSymmetric r) :
    curvatureEndomorphism (reactionTensor r) =
      (2 : ℝ) • (curvatureEndomorphism r * curvatureEndomorphism r +
        bivectorSharp (curvatureEndomorphism r) (curvatureEndomorphism r)) := by
  rw [← reactionBilinear_self, hr.curvatureEndomorphism_reactionBilinear hr]
  module

end FourTensor

end TauCeti

namespace LinearMap.IsSymmetric

open TauCeti TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Polarized bivector-operator identity**: for symmetric endomorphisms `R, S` of `⋀[ℝ]^2 V`,
`reactionBilinear V (ofBivectorEnd R) (ofBivectorEnd S)` equals
`ofBivectorEnd (R * S + S * R + 2 • TauCeti.bivectorSharp R S)`. -/
theorem reactionBilinear_ofBivectorEnd {R S : Module.End ℝ (⋀[ℝ]^2 V)}
    (hR : R.IsSymmetric) (hS : S.IsSymmetric) :
    reactionBilinear V (ofBivectorEnd R) (ofBivectorEnd S) =
      ofBivectorEnd (R * S + S * R + (2 : ℝ) • TauCeti.bivectorSharp R S) := by
  have hr : IsBivectorSymmetric (ofBivectorEnd R) :=
    isBivectorSymmetric_ofBivectorEnd_iff.mpr hR
  have hs : IsBivectorSymmetric (ofBivectorEnd S) :=
    isBivectorSymmetric_ofBivectorEnd_iff.mpr hS
  refine (hr.reactionBilinear hs).ofBivectorEnd_curvatureEndomorphism.symm.trans ?_
  rw [hr.curvatureEndomorphism_reactionBilinear hs, curvatureEndomorphism_ofBivectorEnd,
    curvatureEndomorphism_ofBivectorEnd]

/-- **Bivector-operator identity**
`Q(ofBivectorEnd R) = ofBivectorEnd (2 • (R * R + TauCeti.bivectorSharp R R))` for any symmetric
endomorphism `R` of `⋀[ℝ]^2 V`. -/
theorem reactionTensor_ofBivectorEnd {R : Module.End ℝ (⋀[ℝ]^2 V)} (hR : R.IsSymmetric) :
    reactionTensor (ofBivectorEnd R) =
      ofBivectorEnd ((2 : ℝ) • (R * R + TauCeti.bivectorSharp R R)) := by
  rw [← reactionBilinear_self, reactionBilinear_ofBivectorEnd hR hR]
  congr 1
  module

end LinearMap.IsSymmetric

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Ad-invariance of the bivector Lie bracket**: `⟪[X, Y], Z⟫ = ⟪X, [Y, Z]⟫`. -/
theorem inner_bivectorAd_ιMulti_comm (X Y Z : ⋀[ℝ]^2 V) :
    ⟪bivectorAd (ιMulti ℝ 2 ![X, Y]), Z⟫ = ⟪X, bivectorAd (ιMulti ℝ 2 ![Y, Z])⟫ := by
  refine mul_left_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0) ?_
  rw [← trace_twoVectorContraction_mul_twoVectorContraction,
    ← trace_twoVectorContraction_mul_twoVectorContraction,
    twoVectorContraction_bivectorAd_ιMulti, twoVectorContraction_bivectorAd_ιMulti,
    LinearMap.trace_lie_mul_eq]

/-- Every Lie bracket `[X, Y]` in `⋀[ℝ]^2 V` is orthogonal to `X`. -/
@[simp]
theorem inner_bivectorAd_ιMulti_self_left (X Y : ⋀[ℝ]^2 V) :
    ⟪bivectorAd (ιMulti ℝ 2 ![X, Y]), X⟫ = 0 := by
  have h : ⟪bivectorAd (ιMulti ℝ 2 ![X, Y]), X⟫ = -⟪bivectorAd (ιMulti ℝ 2 ![X, Y]), X⟫ := by
    calc ⟪bivectorAd (ιMulti ℝ 2 ![X, Y]), X⟫
        = ⟪X, bivectorAd (ιMulti ℝ 2 ![Y, X])⟫ := inner_bivectorAd_ιMulti_comm X Y X
      _ = ⟪X, -bivectorAd (ιMulti ℝ 2 ![X, Y])⟫ := by
        rw [ιMulti_two_swap X Y, map_neg]
      _ = -⟪bivectorAd (ιMulti ℝ 2 ![X, Y]), X⟫ := by rw [inner_neg_right, real_inner_comm]
  linarith

/-- The sharp product of two rank-one self-adjoint operators `α ⊗ α` and `β ⊗ β` on `⋀[ℝ]^2 V`
is `(1 / 2) • ([α, β] ⊗ [α, β])`. -/
theorem bivectorSharp_rankOne (α β : ⋀[ℝ]^2 V) :
    bivectorSharp (InnerProductSpace.rankOne ℝ α α).toLinearMap
        (InnerProductSpace.rankOne ℝ β β).toLinearMap =
      (1 / 2 : ℝ) •
        (InnerProductSpace.rankOne ℝ (bivectorAd (ιMulti ℝ 2 ![α, β]))
          (bivectorAd (ιMulti ℝ 2 ![α, β]))).toLinearMap := by
  have hsymm :
      symmMap₂ (InnerProductSpace.rankOne ℝ α α).toLinearMap
          (InnerProductSpace.rankOne ℝ β β).toLinearMap =
        (1 / 2 : ℝ) •
          (InnerProductSpace.rankOne ℝ (ιMulti ℝ 2 ![α, β])
            (ιMulti ℝ 2 ![α, β])).toLinearMap := by
    refine linearMap_ext_inner_ιMulti_two fun a b u w ↦ ?_
    simp only [inner_symmMap₂_ιMulti_two, LinearMap.smul_apply, real_inner_smul_left,
      ContinuousLinearMap.coe_coe, InnerProductSpace.inner_left_rankOne_apply,
      inner_ιMulti_two (E := ⋀[ℝ]^2 V)]
    ring
  refine LinearMap.ext fun ω ↦ ext_inner_right ℝ fun ω' ↦ ?_
  rw [bivectorSharp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.adjoint_inner_right, hsymm]
  simp only [LinearMap.smul_apply, real_inner_smul_left, ContinuousLinearMap.coe_coe,
    ← LinearMap.adjoint_inner_right, InnerProductSpace.inner_left_rankOne_apply,
    LinearMap.adjoint_adjoint]

/-- Spectral expansion of `⟪R# ω, ω⟫` in an orthonormal eigenbasis `(bᵢ)` of `R`. -/
theorem inner_bivectorSharp_self_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (⋀[ℝ]^2 V)) (μ : ι → ℝ) {R : Module.End ℝ (⋀[ℝ]^2 V)}
    (hR : ∀ i, R (b i) = μ i • b i) (ω : ⋀[ℝ]^2 V) :
    ⟪bivectorSharp R R ω, ω⟫ =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        μ i * μ j * ⟪bivectorAd (ιMulti ℝ 2 ![b i, b j]), ω⟫ ^ 2 := by
  classical
  have hdecomp : R = ∑ i, μ i • (InnerProductSpace.rankOne ℝ (b i) (b i)).toLinearMap := by
    refine b.toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, hR i, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, b.inner_eq_ite]
    simp [Finset.sum_ite_eq']
  conv_lhs => rw [hdecomp]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, sum_inner,
    real_inner_smul_left, Finset.mul_sum]
  rw [← Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [bivectorSharp_rankOne_self, LinearMap.zero_apply, inner_zero_left, mul_zero,
      ιMulti_two_self, map_zero, inner_zero_left]
    ring
  · rw [bivectorSharp_rankOne, LinearMap.smul_apply, real_inner_smul_left,
      ContinuousLinearMap.coe_coe, InnerProductSpace.inner_left_rankOne_apply,
      real_inner_comm ω]
    ring

/-- **The normalization `I# = (n - 2) I`**: on the identity curvature operator `I` of `⋀² V`, the
curvature operator of the unit sphere, the sharp product is `(n - 2) I` with `n = dim V`. -/
@[simp] theorem bivectorSharp_id_id :
    bivectorSharp (LinearMap.id : Module.End ℝ (⋀[ℝ]^2 V)) LinearMap.id =
      ((Module.finrank ℝ V : ℝ) - 2) • LinearMap.id := by
  have h := (FourTensor.isAlgebraicCurvature_constantCurvature (V := V)).isBivectorSymmetric
    |>.curvatureEndomorphism_reactionTensor
  rw [FourTensor.reactionTensor_constantCurvature, map_smul,
    FourTensor.curvatureEndomorphism_constantCurvature, Module.End.mul_eq_comp,
    LinearMap.id_comp] at h
  linear_combination (norm := module) (-(2 : ℝ)⁻¹) • h

end TauCeti

namespace LinearMap.IsSymmetric

open TauCeti exteriorPower

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Spectral expansion of `⟪R x, x⟫` in an orthonormal eigenbasis `(bᵢ)` of `R`. -/
private theorem inner_apply_self_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (⋀[ℝ]^2 V)) (μ : ι → ℝ) {R : Module.End ℝ (⋀[ℝ]^2 V)}
    (hRb : ∀ i, R (b i) = μ i • b i) (x : ⋀[ℝ]^2 V) :
    ⟪R x, x⟫ = ∑ i, μ i * ⟪b i, x⟫ ^ 2 := by
  conv_lhs => rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, hRb, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [b.orthonormal.2 hji])
    (fun h ↦ (h (Finset.mem_univ i)).elim)]
  have hbb : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  rw [hbb]
  ring

/-- **Hamilton's positivity of `R#`**: if a symmetric endomorphism `R` of `⋀[ℝ]^2 V` is
positive semidefinite, then so is `R#`. -/
theorem inner_bivectorSharp_self_nonneg {R : Module.End ℝ (⋀[ℝ]^2 V)} (hR : R.IsSymmetric)
    (hpos : ∀ ω, 0 ≤ ⟪R ω, ω⟫) (ω : ⋀[ℝ]^2 V) :
    0 ≤ ⟪bivectorSharp R R ω, ω⟫ := by
  let b := hR.eigenvectorBasis rfl
  let μ := hR.eigenvalues rfl
  rw [inner_bivectorSharp_self_of_orthonormalBasis b μ (fun i ↦ hR.apply_eigenvectorBasis rfl i)]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  have hμ (k) : 0 ≤ μ k := by
    have hk := hpos (b k)
    rwa [hR.apply_eigenvectorBasis rfl k, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.orthonormal.1 k, one_pow, mul_one] at hk
  exact mul_nonneg (mul_nonneg (hμ i) (hμ j)) (sq_nonneg _)

/-- Rotation of an orthonormal pair preserves the trace of any endomorphism on its span. -/
private theorem sum_inner_rotate_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Module.End ℝ E) {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (ω₁ ω₂ : E) :
    ⟪T (c₁ • ω₁ + c₂ • ω₂), c₁ • ω₁ + c₂ • ω₂⟫ +
        ⟪T ((-c₂) • ω₁ + c₁ • ω₂), (-c₂) • ω₁ + c₁ • ω₂⟫ =
      ⟪T ω₁, ω₁⟫ + ⟪T ω₂, ω₂⟫ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination (⟪T ω₁, ω₁⟫ + ⟪T ω₂, ω₂⟫) * hc

/-- Rotation of an orthonormal pair by `(c₁, c₂)` with `c₁² + c₂² = 1` is again orthonormal. -/
private theorem orthonormal_rotate_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 = 1) {ω₁ ω₂ : E} (hω : Orthonormal ℝ ![ω₁, ω₂]) :
    Orthonormal ℝ ![c₁ • ω₁ + c₂ • ω₂, (-c₂) • ω₁ + c₁ • ω₂] := by
  have h00 : ⟪ω₁, ω₁⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖ω₁‖ = 1 from hω.1 0, one_pow]
  have h11 : ⟪ω₂, ω₂⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖ω₂‖ = 1 from hω.1 1, one_pow]
  have h01 : ⟪ω₁, ω₂⟫ = 0 := hω.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪ω₂, ω₁⟫ = 0 := hω.2 (by decide : (1 : Fin 2) ≠ 0)
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
  · linear_combination hc
  · ring
  · ring
  · linear_combination hc

/-- Weight identities for a `2`-nonnegative operator `R` on an orthonormal pair with
`⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0`: the projections onto a negative-eigenvalue eigenvector `b i₀`
have squared sum `1`, and `(μ i + μ i₀) * (⟪b i, ω₁⟫² + ⟪b i, ω₂⟫²) = 0` for all `i ≠ i₀`. -/
private theorem weight_sq_of_twoNonneg_add_eq_zero {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (⋀[ℝ]^2 V)) (μ : Fin n → ℝ)
    {R : Module.End ℝ (⋀[ℝ]^2 V)} (hRb : ∀ i, R (b i) = μ i • b i)
    (h2 : ∀ ω₁ ω₂, Orthonormal ℝ ![ω₁, ω₂] → 0 ≤ ⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫)
    {i₀ : Fin n} (hi₀ : μ i₀ < 0) {ω₁ ω₂ : ⋀[ℝ]^2 V} (hω : Orthonormal ℝ ![ω₁, ω₂])
    (hzero : ⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0) :
    ⟪b i₀, ω₁⟫ ^ 2 + ⟪b i₀, ω₂⟫ ^ 2 = 1 ∧
      ∀ i, i ≠ i₀ → (μ i + μ i₀) * (⟪b i, ω₁⟫ ^ 2 + ⟪b i, ω₂⟫ ^ 2) = 0 := by
  have hμge : ∀ j, j ≠ i₀ → -μ i₀ ≤ μ j := fun j hj ↦ by
    have hp : Orthonormal ℝ ![b i₀, b j] := by
      rw [orthonormal_iff_ite]; intro a c
      fin_cases a <;> fin_cases c <;>
        simp [b.orthonormal.1, b.orthonormal.2 hj, b.orthonormal.2 hj.symm]
    have h := h2 _ _ hp
    simp only [hRb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow,
      mul_one] at h
    linarith
  let w : Fin n → ℝ := fun i ↦ ⟪b i, ω₁⟫ ^ 2 + ⟪b i, ω₂⟫ ^ 2
  have hw_sum : ∑ i, w i = 2 := by
    have hsum := b.sum_sq_norm_inner_right ω₁
    have hsum' := b.sum_sq_norm_inner_right ω₂
    have h0 : ‖ω₁‖ = 1 := by simpa using hω.1 0
    have h1 : ‖ω₂‖ = 1 := by simpa using hω.1 1
    simp only [Real.norm_eq_abs, sq_abs] at hsum hsum'
    simp only [w, Finset.sum_add_distrib, hsum, hsum', h0, h1]; norm_num
  have hwi₀_le : w i₀ ≤ 1 := by
    have hbessel := hω.sum_inner_products_le (s := Finset.univ) (b i₀)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, b.orthonormal.1, one_pow] at hbessel
    simpa [w, real_inner_comm] using hbessel
  have hzero_sum : ∑ i, μ i * w i = 0 := by
    have h1 := inner_apply_self_of_orthonormalBasis b μ hRb ω₁
    have h2' := inner_apply_self_of_orthonormalBasis b μ hRb ω₂
    simp only [w, mul_add, Finset.sum_add_distrib]; linarith
  have hsplit : ∑ i ∈ Finset.univ.erase i₀, (μ i + μ i₀) * w i = 2 * μ i₀ * (1 - w i₀) := by
    have hsum1 := (Finset.add_sum_erase Finset.univ (fun i ↦ μ i * w i) (Finset.mem_univ i₀)).symm
    have hsum2 : ∑ i ∈ Finset.univ.erase i₀, w i = 2 - w i₀ := by
      have := (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)).symm; linarith
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum2]; linarith
  have hnonneg : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ (μ j + μ i₀) * w j := fun j hj ↦
    mul_nonneg (by linarith [hμge j (Finset.ne_of_mem_erase hj)]) (by positivity)
  have hwi₀_eq : w i₀ = 1 := by nlinarith [Finset.sum_nonneg hnonneg]
  exact ⟨hwi₀_eq, fun i hi ↦ (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
    (by rw [hsplit, hwi₀_eq]; ring) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)⟩

/-- An orthonormal pair `(ω₁, ω₂)` with `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0` for a `2`-nonnegative `R`
having negative eigenvalue `μ i₀ < 0` has `b i₀ = c₁ ω₁ + c₂ ω₂` and eigenvector `(-c₂) ω₁ + c₁ ω₂`
with eigenvalue `-μ i₀`. -/
private theorem exists_eigenvector_of_twoNonneg_add_eq_zero {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (⋀[ℝ]^2 V)) (μ : Fin n → ℝ)
    {R : Module.End ℝ (⋀[ℝ]^2 V)} (hR : R.IsSymmetric) (hRb : ∀ i, R (b i) = μ i • b i)
    (h2 : ∀ ω₁ ω₂, Orthonormal ℝ ![ω₁, ω₂] → 0 ≤ ⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫)
    {i₀ : Fin n} (hi₀ : μ i₀ < 0) {ω₁ ω₂ : ⋀[ℝ]^2 V} (hω : Orthonormal ℝ ![ω₁, ω₂])
    (hzero : ⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0) :
    ∃ (c₁ c₂ : ℝ), c₁ ^ 2 + c₂ ^ 2 = 1 ∧ c₁ • ω₁ + c₂ • ω₂ = b i₀ ∧
      R ((-c₂) • ω₁ + c₁ • ω₂) = (-μ i₀) • ((-c₂) • ω₁ + c₁ • ω₂) := by
  obtain ⟨hwi₀_eq, hvanish⟩ := weight_sq_of_twoNonneg_add_eq_zero b μ hRb h2 hi₀ hω hzero
  let c₁ := ⟪b i₀, ω₁⟫; let c₂ := ⟪b i₀, ω₂⟫
  refine ⟨c₁, c₂, hwi₀_eq, ?_, ?_⟩
  · have hrot := orthonormal_rotate_pair hwi₀_eq hω
    have hrot0 : ‖c₁ • ω₁ + c₂ • ω₂‖ = 1 := by simpa [c₁, c₂] using hrot.1 0
    have h1 : ⟪ω₁, b i₀⟫ = c₁ := real_inner_comm _ _
    have h2' : ⟪ω₂, b i₀⟫ = c₂ := real_inner_comm _ _
    have hsub : ‖b i₀ - (c₁ • ω₁ + c₂ • ω₂)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1, real_inner_self_eq_norm_sq, hrot0]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h1, h2']
      nlinarith [show c₁ ^ 2 + c₂ ^ 2 = 1 from hwi₀_eq]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsub))).symm
  · have hinner (i : Fin n) :
        ⟪b i, R ((-c₂) • ω₁ + c₁ • ω₂)⟫ = ⟪b i, (-μ i₀) • ((-c₂) • ω₁ + c₁ • ω₂)⟫ := by
      rw [← hR _ _, hRb, real_inner_smul_left, real_inner_smul_right]
      by_cases hi : i = i₀
      · subst hi
        have hperp : ⟪b i, (-c₂) • ω₁ + c₁ • ω₂⟫ = 0 := by
          simp only [inner_add_right, real_inner_smul_right, c₁, c₂]; ring
        rw [hperp, mul_zero, mul_zero]
      · rcases mul_eq_zero.mp (hvanish i hi) with hμ | hw
        · rw [eq_neg_of_add_eq_zero_left hμ]
        · have h1 : ⟪b i, ω₁⟫ = 0 := by nlinarith [sq_nonneg ⟪b i, ω₁⟫, sq_nonneg ⟪b i, ω₂⟫]
          have h2' : ⟪b i, ω₂⟫ = 0 := by nlinarith [sq_nonneg ⟪b i, ω₁⟫, sq_nonneg ⟪b i, ω₂⟫]
          have hzero_i : ⟪b i, (-c₂) • ω₁ + c₁ • ω₂⟫ = 0 := by
            simp only [inner_add_right, real_inner_smul_right, h1, h2', mul_zero, add_zero]
          rw [hzero_i, mul_zero, mul_zero]
    rw [← b.sum_repr' (R ((-c₂) • ω₁ + c₁ • ω₂)), ← b.sum_repr' ((-μ i₀) • ((-c₂) • ω₁ + c₁ • ω₂))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hinner i]

/-- Extends an orthonormal eigenpair `(u₁, u₂)` of a symmetric operator `R` on `⋀[ℝ]^2 V` to an
orthonormal eigenbasis `f` indexed by `Fin 2 ⊕ Fin m` by diagonalizing `R` on `(span {u₁, u₂})ᗮ`. -/
private theorem exists_orthonormalBasis_append_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {R : Module.End ℝ E} (hR : R.IsSymmetric)
    {u₁ u₂ : E} (hu : Orthonormal ℝ ![u₁, u₂]) {μ₁ μ₂ : ℝ} (hu₁ : R u₁ = μ₁ • u₁)
    (hu₂ : R u₂ = μ₂ • u₂) :
    ∃ (m : ℕ) (f : OrthonormalBasis (Fin 2 ⊕ Fin m) ℝ E) (ν : Fin 2 ⊕ Fin m → ℝ),
      f (Sum.inl 0) = u₁ ∧ f (Sum.inl 1) = u₂ ∧
      (∀ k, f (Sum.inr k) ∈ (Submodule.span ℝ (Set.range ![u₁, u₂]))ᗮ) ∧
      (∀ i, R (f i) = ν i • f i) ∧ ν (Sum.inl 0) = μ₁ ∧ ν (Sum.inl 1) = μ₂ := by
  let W := Submodule.span ℝ (Set.range ![u₁, u₂])
  have hRWperp : ∀ x ∈ Wᗮ, R x ∈ Wᗮ := fun x hx y hy ↦ by
    rw [← hR y x]
    refine hx _ (Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact W.add_mem ha hb)
      (fun a _ _ hy' ↦ by rw [map_smul]; exact W.smul_mem a hy') hy)
    rcases hz with ⟨i, rfl⟩
    fin_cases i
    · change R u₁ ∈ W; rw [hu₁]; exact W.smul_mem μ₁ (Submodule.subset_span ⟨0, rfl⟩)
    · change R u₂ ∈ W; rw [hu₂]; exact W.smul_mem μ₂ (Submodule.subset_span ⟨1, rfl⟩)
  let RK : Module.End ℝ Wᗮ := R.restrict hRWperp
  have hRK : RK.IsSymmetric := fun x y ↦ hR x.val y.val
  let bK := hRK.eigenvectorBasis rfl; let νK := hRK.eigenvalues rfl
  let fvec : Fin 2 ⊕ Fin (Module.finrank ℝ Wᗮ) → E :=
    Sum.elim ![u₁, u₂] (fun k ↦ (bK k : E))
  have hfvec : Orthonormal ℝ fvec := by
    rw [orthonormal_iff_ite]; rintro (i | i) (j | j)
    · simpa [fvec] using orthonormal_iff_ite.mp hu i j
    · simp only [fvec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (bK j).property _ (Submodule.subset_span ⟨i, rfl⟩)
    · simp only [fvec, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte, real_inner_comm]
      exact (bK i).property _ (Submodule.subset_span ⟨j, rfl⟩)
    · simpa [fvec] using orthonormal_iff_ite.mp bK.orthonormal i j
  have hcard : Fintype.card (Fin 2 ⊕ Fin (Module.finrank ℝ Wᗮ)) = Module.finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hWdim : Module.finrank ℝ W = 2 := by
      simpa [W] using finrank_span_eq_card hu.linearIndependent
    linarith [W.finrank_add_finrank_orthogonal]
  let f : OrthonormalBasis (Fin 2 ⊕ Fin (Module.finrank ℝ Wᗮ)) ℝ E :=
    (basisOfOrthonormalOfCardEqFinrank hfvec hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hf_apply (i) : f i = fvec i := by
    exact (congrFun (Module.Basis.coe_toOrthonormalBasis _ _) i).trans
      (congrFun (coe_basisOfOrthonormalOfCardEqFinrank hfvec hcard) i)
  let ν : Fin 2 ⊕ Fin (Module.finrank ℝ Wᗮ) → ℝ := Sum.elim ![μ₁, μ₂] νK
  refine ⟨Module.finrank ℝ Wᗮ, f, ν, by simp [hf_apply, fvec], by simp [hf_apply, fvec],
    fun k ↦ by rw [hf_apply]; exact (bK k).property, fun i ↦ ?_, rfl, rfl⟩
  rcases i with i | k
  · fin_cases i <;> simp [hf_apply, fvec, ν, hu₁, hu₂]
  · rw [hf_apply]
    exact congr_arg Subtype.val (hRK.apply_eigenvectorBasis rfl k)

/-- Given a `2`-nonnegative symmetric operator `R` on `⋀[ℝ]^2 V` with an orthonormal pair
`(ω₁, ω₂)` satisfying `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0` and a negative eigenvalue `μ₀ < 0`,
constructs an adapted orthonormal basis `f` indexed by `Fin 2 ⊕ Fin m` whose first two vectors
span the same plane as `(ω₁, ω₂)` and are eigenvectors with eigenvalues `μ₀` and `-μ₀`, and
whose remaining eigenvalues are nonnegative. -/
private theorem exists_adapted_basis_of_twoNonneg {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (⋀[ℝ]^2 V)) (μ : Fin n → ℝ)
    {R : Module.End ℝ (⋀[ℝ]^2 V)} (hR : R.IsSymmetric) (hRb : ∀ i, R (b i) = μ i • b i)
    (h2 : ∀ ω₁ ω₂, Orthonormal ℝ ![ω₁, ω₂] → 0 ≤ ⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫)
    {i₀ : Fin n} (hi₀ : μ i₀ < 0) {ω₁ ω₂ : ⋀[ℝ]^2 V} (hω : Orthonormal ℝ ![ω₁, ω₂])
    (hzero : ⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0) :
    ∃ (m : ℕ) (f : OrthonormalBasis (Fin 2 ⊕ Fin m) ℝ (⋀[ℝ]^2 V)) (ν : Fin 2 ⊕ Fin m → ℝ),
      (∀ i, R (f i) = ν i • f i) ∧ ν (Sum.inl 0) + ν (Sum.inl 1) = 0 ∧
      (∀ i, i ≠ Sum.inl 0 → 0 ≤ ν i) ∧
      ⟪bivectorSharp R R ω₁, ω₁⟫ + ⟪bivectorSharp R R ω₂, ω₂⟫ =
        ⟪bivectorSharp R R (f (Sum.inl 0)), f (Sum.inl 0)⟫ +
          ⟪bivectorSharp R R (f (Sum.inl 1)), f (Sum.inl 1)⟫ := by
  obtain ⟨c₁, c₂, hc, hrot₁, hrot₂⟩ :=
    exists_eigenvector_of_twoNonneg_add_eq_zero b μ hR hRb h2 hi₀ hω hzero
  let u₁ : ⋀[ℝ]^2 V := c₁ • ω₁ + c₂ • ω₂
  let u₂ : ⋀[ℝ]^2 V := (-c₂) • ω₁ + c₁ • ω₂
  have hu : Orthonormal ℝ ![u₁, u₂] := orthonormal_rotate_pair hc hω
  have hRu₁ : R u₁ = μ i₀ • u₁ := by simp only [u₁, hrot₁, hRb]
  obtain ⟨m, f, ν, hf₀, hf₁, hfK, hfR, hν₀, hν₁⟩ :=
    exists_orthonormalBasis_append_orthogonal hR hu hRu₁ hrot₂
  refine ⟨m, f, ν, hfR, by rw [hν₀, hν₁, add_neg_cancel], fun i hi ↦ ?_, ?_⟩
  · rcases i with i | k
    · fin_cases i
      · exact (hi rfl).elim
      · change 0 ≤ ν (Sum.inl 1); rw [hν₁]; linarith
    · have hp : Orthonormal ℝ ![f (Sum.inl 0), f (Sum.inr k)] := by
        rw [orthonormal_iff_ite]; intro a c; fin_cases a <;> fin_cases c
        · simp [f.orthonormal.1]
        · exact hf₀ ▸ (hfK k) u₁ (Submodule.subset_span ⟨0, rfl⟩)
        · rw [real_inner_comm]; exact hf₀ ▸ (hfK k) u₁ (Submodule.subset_span ⟨0, rfl⟩)
        · simp [f.orthonormal.1]
      have h := h2 _ _ hp
      rw [hfR, hfR, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, f.orthonormal.1, f.orthonormal.1, one_pow, mul_one, mul_one,
        hν₀] at h
      linarith
  · rw [hf₀, hf₁]
    exact (sum_inner_rotate_eq (bivectorSharp R R) hc ω₁ ω₂).symm

/-- Cancellation in the adapted basis `(fᵢ)` for `R` with `ν a + ν b = 0` and `ν i ≥ 0`
for `i ≠ a`. -/
private theorem inner_bivectorSharp_self_add_of_adapted_basis {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ (⋀[ℝ]^2 V)) (ν : ι → ℝ)
    {R : Module.End ℝ (⋀[ℝ]^2 V)} (hR : ∀ i, R (f i) = ν i • f i)
    {a b : ι} (hab : a ≠ b) (hνab : ν a + ν b = 0) (hνpos : ∀ i, i ≠ a → 0 ≤ ν i) :
    0 ≤ ⟪bivectorSharp R R (f a), f a⟫ + ⟪bivectorSharp R R (f b), f b⟫ := by
  classical
  rw [inner_bivectorSharp_self_of_orthonormalBasis f ν hR,
    inner_bivectorSharp_self_of_orthonormalBasis f ν hR, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_nonneg (by norm_num) ?_
  let c (i j : ι) : ℝ :=
    ⟪bivectorAd (ιMulti ℝ 2 ![f i, f j]), f a⟫ ^ 2 +
      ⟪bivectorAd (ιMulti ℝ 2 ![f i, f j]), f b⟫ ^ 2
  have hterm (i j : ι) :
      ν i * ν j * ⟪bivectorAd (ιMulti ℝ 2 ![f i, f j]), f a⟫ ^ 2 +
          ν i * ν j * ⟪bivectorAd (ιMulti ℝ 2 ![f i, f j]), f b⟫ ^ 2 =
        ν i * ν j * c i j := by simp only [c, mul_add]
  simp_rw [← Finset.sum_add_distrib, hterm]
  have hsymm_pair (j : ι) : c a j = c b j := by
    simp only [c, inner_bivectorAd_ιMulti_self_left, zero_pow two_ne_zero, zero_add, add_zero]
    have h1 : ⟪bivectorAd (ιMulti ℝ 2 ![f a, f j]), f b⟫ =
        -⟪bivectorAd (ιMulti ℝ 2 ![f a, f b]), f j⟫ := by
      rw [ιMulti_two_swap (f j) (f a), map_neg, inner_neg_left, inner_bivectorAd_ιMulti_comm,
        real_inner_comm]
    have h2' : ⟪bivectorAd (ιMulti ℝ 2 ![f b, f j]), f a⟫ =
        ⟪bivectorAd (ιMulti ℝ 2 ![f a, f b]), f j⟫ := by
      rw [ιMulti_two_swap (f j) (f b), map_neg, inner_neg_left, inner_bivectorAd_ιMulti_comm,
        ιMulti_two_swap (f a) (f b), map_neg, inner_neg_right, neg_neg, real_inner_comm]
    rw [h1, h2', neg_sq]
  have hcol_cancel (j : ι) : ν a * ν j * c a j + ν b * ν j * c b j = 0 := by
    rw [hsymm_pair j]; linear_combination (ν j * c b j) * hνab
  have hrow_cancel (i : ι) : ν i * ν a * c i a + ν i * ν b * c i b = 0 := by
    have hcij : c i a = c a i := by
      simp only [c, ιMulti_two_swap (f i) (f a), map_neg, inner_neg_left, neg_sq]
    have hcij' : c i b = c b i := by
      simp only [c, ιMulti_two_swap (f i) (f b), map_neg, inner_neg_left, neg_sq]
    rw [hcij, hcij', hsymm_pair i]; linear_combination (ν i * c b i) * hνab
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb_mem]
  have hsum_ab : (∑ j, ν a * ν j * c a j) + ∑ j, ν b * ν j * c b j = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ hcol_cancel j
  rw [← add_assoc, hsum_ab, zero_add]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ hb_mem, ← add_assoc, hrow_cancel i, zero_add]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hja : j ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
  exact mul_nonneg (mul_nonneg (hνpos i hia) (hνpos j hja)) (by positivity)

/-- **Hamilton's null-eigenvector inequality for `R#`**: if a symmetric endomorphism `R` of
`⋀[ℝ]^2 V` is `2`-nonnegative (`⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ ≥ 0` for all orthonormal pairs) and
`ω₁, ω₂` is an orthonormal pair with `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0`, then
`⟪R# ω₁, ω₁⟫ + ⟪R# ω₂, ω₂⟫ ≥ 0`. -/
theorem inner_bivectorSharp_twoNonneg_add_nonneg {R : Module.End ℝ (⋀[ℝ]^2 V)}
    (hR : R.IsSymmetric)
    (h2 : ∀ ω₁ ω₂, Orthonormal ℝ ![ω₁, ω₂] → 0 ≤ ⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫)
    {ω₁ ω₂ : ⋀[ℝ]^2 V} (hω : Orthonormal ℝ ![ω₁, ω₂])
    (hzero : ⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0) :
    0 ≤ ⟪bivectorSharp R R ω₁, ω₁⟫ + ⟪bivectorSharp R R ω₂, ω₂⟫ := by
  let b := hR.eigenvectorBasis rfl
  let μ := hR.eigenvalues rfl
  by_cases hneg : ∃ i₀, μ i₀ < 0
  · obtain ⟨i₀, hi₀⟩ := hneg
    obtain ⟨m, f, ν, hf, hνab, hνpos, heq⟩ := exists_adapted_basis_of_twoNonneg b μ hR
      (fun i ↦ hR.apply_eigenvectorBasis rfl i) h2 hi₀ hω hzero
    rw [heq]
    exact inner_bivectorSharp_self_add_of_adapted_basis f ν hf (by simp) hνab hνpos
  · push Not at hneg
    have hpos : ∀ ω, 0 ≤ ⟪R ω, ω⟫ := fun ω ↦ by
      rw [inner_apply_self_of_orthonormalBasis b μ (fun i ↦ hR.apply_eigenvectorBasis rfl i) ω]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hneg i) (sq_nonneg _)
    exact add_nonneg (hR.inner_bivectorSharp_self_nonneg hpos ω₁)
      (hR.inner_bivectorSharp_self_nonneg hpos ω₂)

end LinearMap.IsSymmetric
