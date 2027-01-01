/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Ultrametric
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import TauCeti.Analysis.Matrix.GeneralLinearGroup.UnitBallDilation
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint

/-!
# The gauge of a vector of a product of dual Weyl modules

Let `R` be a normed field with an ultrametric absolute value (for instance `ℂ_p`), `ι : S →+* R`
a ring homomorphism (for instance `ℂ → ℂ_p`), and `π : G →* ∏_τ GL_{N τ}(R)` a homomorphism from a
group `G` (for instance the finite adelic points of a unitary group, read at the primes above `p`
induced by a family of embeddings). For a weight `(μ, e)`, let `ρ = prodSchurRep μ e` be the
determinant-twisted product Schur representation on the coordinates `∏_τ BoundedSSYT (N τ) (μ τ)`.
The **gauge** of a coordinate vector `ξ` over `S` at `g ∈ G` is

`γ_g(ξ) = ‖ρ(π(g⁻¹)) ι(ξ)‖`,

the largest absolute value of a coordinate of `ρ(π(g⁻¹)) ι(ξ)`
(`TauCeti.DualWeylModule.weylGauge`). It is an additive group seminorm on the coordinate vectors,
so that the bounds for delta forms in nonarchimedean point-dependent seminorms apply to it.

## Main results

* `TauCeti.DualWeylModule.weylGauge_le_norm_iff_mem_smul`: the gauge at `g` is at most
  `‖c‖` exactly when the coefficient vector belongs to the `c`-dilation of the unit ball
  transported by `ρ(π(g))`.
* `TauCeti.DualWeylModule.isLeast_weylGauge`: the gauge is the least norm of a
  scalar whose dilation of the transported unit ball contains the coefficient vector.
* `TauCeti.DualWeylModule.weylGauge_mul_apply_of_comp_eq`: `γ_{h g}(ξ') = γ_g(ξ)` when
  `ι(ξ') = ρ(π(h)) ι(ξ)`; for a rational point `h` acting on `ξ` this is invariance under
  rational points.
* `TauCeti.DualWeylModule.weylGauge_mul_of_integral`: `γ_{g k} = γ_g` when `π(k)` has entries
  in the closed unit ball together with its inverse.
* `TauCeti.DualWeylModule.weylGauge_smul`: `γ_g(c • ξ) = ‖ι c‖ γ_g(ξ)`.
* `TauCeti.DualWeylModule.isNonarchimedean_weylGauge`: `γ_g(ξ + ξ') ≤ max (γ_g ξ) (γ_g ξ')`.
* `TauCeti.DualWeylModule.weylGauge_le_one_iff_of_integral`: at an integral point `k`,
  `γ_k(ξ) ≤ 1` exactly when every coordinate of `ι(ξ)` has absolute value at most `1`.
* `TauCeti.DualWeylModule.weylGauge_sum_smul_le_one`: a linear combination `∑ t, a t • V t` of
  vectors of gauge at most `1` at `g` with coefficients `‖ι (a t)‖ ≤ 1` has gauge at most `1`
  at `g`.
* `TauCeti.DualWeylModule.norm_dotProduct_prodGramMatrix_mulVec_le_one`: if `π₁(g⁻¹)` is the
  transpose of `π₂(g)`, then the Gram pairing of a vector of gauge at most `1` for `(ι₁, π₁)` and
  one of gauge at most `1` for `(ι₂, π₂)` has absolute value at most `1`.
* `TauCeti.DualWeylModule.weylGauge_natCast_mul_smul_doubleCosetClassSum_le_one`: if `c • f(x)`
  has gauge at most `1` for every `x` and `A` is a common multiple of the stabiliser orders, then
  `(A c) • S_{Γ,K}(f)` has gauge at most `1`.

## Provenance

Ported from `New.weylGauge` in `src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean` and
`New.weylGauge_embFin`, `New.weylGauge_mul_of_mem_integralAbove`, `New.weylGauge_smul`,
`New.weylGauge_add_le_max`, `New.weylGauge_le_one_iff`, `New.gramForm_mem_embValRing` and
`New.Rows.weylGauge_classSum_le_one` in
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of leanprover-community/riemann-hypothesis at
bc0e48a9c6 (Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the group is
the finite adelic unitary group of the standard definite space and `π` is the extension of the
embeddings `x ↦ ι(Φ_τ(conj x))` of `E` into `ℂ_p` to the finite adeles; here `π` is any homomorphism
and the weight representation is `TauCeti.DualWeylModule.prodSchurRep`.
-/

public section

open Matrix IsUltrametricDist

namespace TauCeti

namespace DualWeylModule

variable {R S : Type*} [NormedField R] [CommRing S]
  {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {G : Type*} [Group G]

section Gauge

variable (ι : S →+* R) (μ : Φ → YoungDiagram) [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
  (e : Φ → ℤ) (π : G →* ∀ τ, GL (Fin (N τ)) R)

/-- The **gauge** at `g` of a coordinate vector `ξ` of the product of dual Weyl modules of
weight `(μ, e)`: the sup norm `‖ρ(π(g⁻¹)) *ᵥ ι(ξ)‖` of the coordinates of `ι(ξ)` translated by
`g⁻¹`, where `ρ = prodSchurRep μ e`. -/
noncomputable def weylGauge (g : G) : AddGroupSeminorm ((∀ τ, BoundedSSYT (N τ) (μ τ)) → S) where
  toFun ξ := ‖(prodSchurRep μ e (π g⁻¹)).val *ᵥ (ι ∘ ξ)‖
  map_zero' := by simp [Function.comp_def, ← Pi.zero_def]
  add_le' ξ η := by
    simp only [Function.comp_def, Pi.add_apply, map_add, ← Pi.add_def, mulVec_add]
    exact norm_add_le _ _
  neg' ξ := by
    simp only [Function.comp_def, Pi.neg_apply, map_neg, ← Pi.neg_def, mulVec_neg, norm_neg]

variable {ι μ e π}

/-- The gauge is the sup norm of `ρ(π(g⁻¹)) *ᵥ ι(ξ)`. -/
theorem weylGauge_apply (g : G) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → S) :
    weylGauge ι μ e π g ξ = ‖(prodSchurRep μ e (π g⁻¹)).val *ᵥ (ι ∘ ξ)‖ :=
  (rfl)

open scoped Pointwise in
/-- The gauge of `ξ` at `g` is at most `‖c‖` exactly when the coefficient vector `ι ∘ ξ` belongs
to the `c`-dilation of the coordinate unit ball transported by the Schur matrix at `π g`. -/
theorem weylGauge_le_norm_iff_mem_smul (g : G) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → S)
    (c : R) : weylGauge ι μ e π g ξ ≤ ‖c‖ ↔
      ι ∘ ξ ∈ c • ((fun v ↦ (prodSchurRep μ e (π g)).val *ᵥ v) '' Metric.closedBall 0 1) := by
  rw [weylGauge_apply, map_inv, map_inv]
  exact (prodSchurRep μ e (π g)).norm_inv_mulVec_le_norm_iff_mem_smul (ι ∘ ξ) c

open scoped Pointwise in
/-- The gauge of `ξ` at `g` is the least norm of a scalar `c` for which the coefficient vector
`ι ∘ ξ` belongs to the `c`-dilation of the coordinate unit ball transported by the Schur matrix
at `π g`. The minimum is attained, including when there are no coordinates. -/
theorem isLeast_weylGauge (g : G) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → S) :
    IsLeast {r : ℝ | ∃ c : R,
      ι ∘ ξ ∈ c • ((fun v ↦ (prodSchurRep μ e (π g)).val *ᵥ v) '' Metric.closedBall 0 1) ∧
      ‖c‖ = r} (weylGauge ι μ e π g ξ) := by
  rw [weylGauge_apply, map_inv, map_inv]
  exact (prodSchurRep μ e (π g)).isLeast_norm_inv_mulVec (ι ∘ ξ)

/-- At `1`, the gauge is the sup norm of `ι(ξ)`. -/
@[simp]
theorem weylGauge_one_apply (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → S) :
    weylGauge ι μ e π 1 ξ = ‖ι ∘ ξ‖ := by
  simp [weylGauge_apply]

/-- **Invariance under rational points.** If `ι(ξ') = ρ(π(h)) ι(ξ)`, then the gauge of `ξ'` at
`h g` is the gauge of `ξ` at `g`. -/
theorem weylGauge_mul_apply_of_comp_eq (h g : G) {ξ ξ' : (∀ τ, BoundedSSYT (N τ) (μ τ)) → S}
    (hξ : ι ∘ ξ' = (prodSchurRep μ e (π h)).val *ᵥ (ι ∘ ξ)) :
    weylGauge ι μ e π (h * g) ξ' = weylGauge ι μ e π g ξ := by
  -- `ρ(π((h g)⁻¹)) ρ(π(h)) = ρ(π(g⁻¹ h⁻¹ h)) = ρ(π(g⁻¹))`.
  simp only [weylGauge_apply, hξ, mulVec_mulVec, ← Units.val_mul, ← map_mul, _root_.mul_inv_rev,
    inv_mul_cancel_right]

/-- **Invariance under integral points.** If `π(k)` is the image of a family of invertible
matrices over the closed unit ball `{x | ‖x‖ ≤ 1}` of `R`, then the gauge at `g k` is the gauge
at `g`. -/
theorem weylGauge_mul_of_integral [IsUltrametricDist R] (g : G) {k : G}
    (u : ∀ τ, GL (Fin (N τ)) (Subring.unitClosedBall R))
    (hk : ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall R).subtype (u τ) = π k τ) :
    weylGauge ι μ e π (g * k) = weylGauge ι μ e π g := by
  -- `π((g k)⁻¹) = π(k)⁻¹ π(g⁻¹)`, and `π(k)⁻¹` is the image of `u⁻¹`.
  have hk' : π k⁻¹ = fun τ ↦ GeneralLinearGroup.map (Subring.unitClosedBall R).subtype (u τ)⁻¹ := by
    funext τ
    rw [map_inv, map_inv, Pi.inv_apply, hk]
  ext ξ
  rw [weylGauge_apply, weylGauge_apply, _root_.mul_inv_rev, map_mul, hk']
  exact norm_prodSchurRep_map_unitClosedBall_mul_mulVec μ e (fun τ ↦ (u τ)⁻¹) _ _

/-- The gauge is homogeneous for the absolute value of scalars under `ι`. -/
theorem weylGauge_smul (g : G) (c : S) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → S) :
    weylGauge ι μ e π g (c • ξ) = ‖ι c‖ * weylGauge ι μ e π g ξ := by
  have hc : ι ∘ (c • ξ) = ι c • (ι ∘ ξ) := funext fun T ↦ by simp
  rw [weylGauge_apply, weylGauge_apply, hc, mulVec_smul, norm_smul]

/-- The gauge is ultrametric. -/
theorem isNonarchimedean_weylGauge [IsUltrametricDist R] (g : G) :
    IsNonarchimedean (weylGauge ι μ e π g) := by
  intro ξ η
  simp only [weylGauge_apply, Function.comp_def, Pi.add_apply, map_add, ← Pi.add_def, mulVec_add]
  exact norm_add_le_max _ _

/-- At a point `k` whose image under `π` is integral together with its inverse, the gauge is the
sup norm of `ι(ξ)`. -/
theorem weylGauge_apply_of_integral [IsUltrametricDist R] {k : G}
    (u : ∀ τ, GL (Fin (N τ)) (Subring.unitClosedBall R))
    (hk : ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall R).subtype (u τ) = π k τ)
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → S) :
    weylGauge ι μ e π k ξ = ‖ι ∘ ξ‖ := by
  rw [← one_mul k, weylGauge_mul_of_integral 1 u hk, weylGauge_one_apply]

/-- At a point `k` whose image under `π` is integral together with its inverse, `ξ` has gauge at
most `1` exactly when every coordinate of `ι(ξ)` has absolute value at most `1`. -/
theorem weylGauge_le_one_iff_of_integral [IsUltrametricDist R] {k : G}
    (u : ∀ τ, GL (Fin (N τ)) (Subring.unitClosedBall R))
    (hk : ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall R).subtype (u τ) = π k τ)
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → S) :
    weylGauge ι μ e π k ξ ≤ 1 ↔ ∀ T, ‖ι (ξ T)‖ ≤ 1 := by
  simp only [weylGauge_apply_of_integral u hk, pi_norm_le_iff_of_nonneg zero_le_one,
    Function.comp_apply]

/-- **Nonarchimedean sum bound.** A linear combination `∑ t ∈ s, a t • V t` of vectors each of
gauge at most `1` at `g`, with coefficients `a t` of norm `‖ι (a t)‖ ≤ 1`, has gauge at most `1`
at `g`, since the gauge is ultrametric and homogeneous. -/
theorem weylGauge_sum_smul_le_one [IsUltrametricDist R] (g : G) {β : Type*} (s : Finset β)
    {a : β → S} {V : β → (∀ τ, BoundedSSYT (N τ) (μ τ)) → S} (ha : ∀ t ∈ s, ‖ι (a t)‖ ≤ 1)
    (hV : ∀ t ∈ s, weylGauge ι μ e π g (V t) ≤ 1) :
    weylGauge ι μ e π g (∑ t ∈ s, a t • V t) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hna : IsNonarchimedean (weylGauge ι μ e π g) := isNonarchimedean_weylGauge g
    obtain ⟨t, hts, ht⟩ := hna.finset_image_add_of_nonempty (fun t ↦ a t • V t) hs
    refine ht.trans ?_
    rw [weylGauge_smul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) (ha t hts)).trans (hV t hts)

end Gauge

section Gram

variable {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] {e : Φ → ℤ}

/-- **Integrality of the Gram pairing.** Let `π₁(g⁻¹)` be the transpose of `π₂(g)` (for unitary
points, `π₁` is read through `ι ∘ conj` and `π₂` through `ι`). If `u` has gauge at most `1` at
`g` for `(ι₁, π₁)` and `v` has gauge at most `1` at `g` for `(ι₂, π₂)`, then the Gram pairing of
`ι₁(u)` and `ι₂(v)` has absolute value at most `1`. -/
theorem norm_dotProduct_prodGramMatrix_mulVec_le_one [IsUltrametricDist R] {ι₁ ι₂ : S →+* R}
    {π₁ π₂ : G →* ∀ τ, GL (Fin (N τ)) R} {g : G}
    (hπ : ∀ τ, (π₁ g⁻¹ τ).val = (π₂ g τ).valᵀ)
    {u v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → S}
    (hu : weylGauge ι₁ μ e π₁ g u ≤ 1) (hv : weylGauge ι₂ μ e π₂ g v ≤ 1) :
    ‖(ι₁ ∘ u) ⬝ᵥ (prodGramMatrix R N μ *ᵥ (ι₂ ∘ v))‖ ≤ 1 := by
  let B := (prodSchurRep μ e (π₁ g⁻¹)).val
  let A := (prodSchurRep μ e (π₂ g⁻¹)).val
  -- The two translations cancel in the pairing, since they are adjoint for the Gram matrix.
  have h_pairing : (B *ᵥ (ι₁ ∘ u)) ⬝ᵥ (prodGramMatrix R N μ *ᵥ (A *ᵥ (ι₂ ∘ v))) =
      (ι₁ ∘ u) ⬝ᵥ (prodGramMatrix R N μ *ᵥ (ι₂ ∘ v)) :=
    calc (B *ᵥ (ι₁ ∘ u)) ⬝ᵥ (prodGramMatrix R N μ *ᵥ (A *ᵥ (ι₂ ∘ v)))
      _ = (ι₁ ∘ u) ⬝ᵥ ((Bᵀ * prodGramMatrix R N μ * A) *ᵥ (ι₂ ∘ v)) := by
        rw [← vecMul_transpose B, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc]
      _ = (ι₁ ∘ u) ⬝ᵥ (prodGramMatrix R N μ *ᵥ (ι₂ ∘ v)) := by
        simp only [B, A, ← prodGramMatrix_mul_prodSchurRep hπ, Matrix.mul_assoc,
          ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.mul_one]
  have hx : ‖B *ᵥ (ι₁ ∘ u)‖ ≤ 1 := by rwa [weylGauge_apply] at hu
  have hy : ‖A *ᵥ (ι₂ ∘ v)‖ ≤ 1 := by rwa [weylGauge_apply] at hv
  rw [← h_pairing, ← Subring.mem_unitClosedBall]
  exact Subring.sum_mem _ fun T _ ↦ mul_mem
    (Subring.mem_unitClosedBall.2 ((norm_le_pi_norm _ T).trans hx))
    (Subring.sum_mem _ fun U _ ↦ mul_mem (prodGramMatrix_apply_mem _ μ T U)
      (Subring.mem_unitClosedBall.2 ((norm_le_pi_norm _ U).trans hy)))

end Gram

section ClassSum

variable {ι : S →+* R} {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
  {e : Φ → ℤ} {π : G →* ∀ τ, GL (Fin (N τ)) R} [IsUltrametricDist R] [Module ℚ S]
  {H : Type*} [Group H] {Γ K : Subgroup H}

/-- **Integrality of class sums.** If `c • f(x)` has gauge at most `1` at `g` for every `x`, and
`A` is a common multiple of the orders of all stabilisers `Γ ∩ x K x⁻¹`, then `(A c) • S_{Γ,K}(f)`
has gauge at most `1` at `g`. -/
theorem weylGauge_natCast_mul_smul_doubleCosetClassSum_le_one (g : G) {A : ℕ}
    (hA : ∀ x, Nat.card (mackeySubgroup x K Γ) ∣ A) {c : S}
    {f : H → (∀ τ, BoundedSSYT (N τ) (μ τ)) → S}
    (hf : ∀ x, weylGauge ι μ e π g (c • f x) ≤ 1) :
    weylGauge ι μ e π g (((A : S) * c) • doubleCosetClassSum Γ K f) ≤ 1 := by
  -- The vectors `ξ` with `c • ξ` of gauge at most `1` form an additive submonoid, because the
  -- gauge is ultrametric.
  let T : AddSubmonoid ((∀ τ, BoundedSSYT (N τ) (μ τ)) → S) :=
    { carrier := {ξ | weylGauge ι μ e π g (c • ξ) ≤ 1}
      add_mem' := fun {ξ η} hξ hη ↦ by
        simpa only [Set.mem_ofPred_eq, smul_add] using
          (isNonarchimedean_weylGauge g (c • ξ) (c • η)).trans (max_le hξ hη)
      zero_mem' := by simp }
  rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
  exact T.nsmul_doubleCosetClassSum_mem hA hf

end ClassSum

end DualWeylModule

end TauCeti
