/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.MeasureTheory.Group.Convolution.BiInvariant
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.MeasureTheory.Measure.Count.Topology

/-!
# Bi-invariant convolution and Gel'fand pairs

For a subgroup `K` of a group `G` with a measure `μ`, a function `f` on `G` is bi-`K`-invariant
when `f (k₁ x k₂) = f x` for `k₁ k₂ ∈ K`, and the convolution of two functions is
`μ.groupConvolution f h x = ∫ y, f y * h (y⁻¹ * x) ∂μ`
(`MeasureTheory.Measure.groupConvolution`, defined in
`TauCeti.MeasureTheory.Group.Convolution.Basic`). The convolution of two bi-invariant functions is
bi-invariant for a left-invariant measure. `(G, K)` is a *Gel'fand pair* for `μ` when convolution
is commutative on continuous compactly supported bi-invariant functions.

**Gel'fand's criterion**: if `μ` is left and right invariant and finite on compact sets
(for example, a Haar measure of a unimodular group) and `σ` is a continuous involutive
anti-automorphism of `G` with `σ x ∈ K x K` for every `x`, then `(G, K)` is a Gel'fand pair.
Every bi-invariant `f` satisfies `f ∘ σ = f`, `σ` preserves
integrals of continuous compactly supported functions
(`TauCeti.integral_comp_eq_self_of_involutive_antiHom`), and
`(μ.groupConvolution f h) ∘ σ = μ.groupConvolution (h ∘ σ) (f ∘ σ)`.
For a symmetric pair, a continuous endomorphism `θ` fixing `K` pointwise with
`G = K P`, `P = {p | θ p = p⁻¹}`, the anti-automorphism `σ x = θ(x⁻¹)` satisfies the criterion:
for `x = k p`, `σ x = k⁻¹ x k⁻¹`.

## Main definitions

* `Subgroup.IsBiInvariant K f` (from `TauCeti.GroupTheory.DoubleCoset.BiInvariant`):
  `f (k₁ x k₂) = f x` for `k₁ k₂ ∈ K`.
* `MeasureTheory.Measure.IsGelfandPair μ K`: convolution of continuous compactly supported
  bi-`K`-invariant complex functions is commutative.

## Main results

* `Subgroup.IsBiInvariant.groupConvolution`: the convolution of bi-invariant functions is
  bi-invariant, for a left-invariant measure (imported from
  `TauCeti.MeasureTheory.Group.Convolution.BiInvariant`).
* `MeasureTheory.Measure.isGelfandPair_of_antiAut`: Gel'fand's criterion.
* `MeasureTheory.Measure.isGelfandPair_of_involution`: symmetric pairs are Gel'fand pairs.

## References

* J. Dieudonné, *Gelfand pairs and spherical functions*, Internat. J. Math. Math. Sci. 2 (1979),
  §8, pp. 25–27.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.3,
  pp. 220–225.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §1.2.7, p. 67.

The Gel'fand-pair definition and the computation in the criterion are
adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>), file
`SFVKMathlib/MeasureTheory/Group/GelfandPair.lean` (`Subgroup.IsGelfandPair`,
`Subgroup.isGelfandPair_of_measurePreserving_anti`), where `σ` is assumed measure preserving.
-/

public section

noncomputable section

open MeasureTheory

variable {G : Type*} [Group G]

namespace MeasureTheory.Measure

variable [TopologicalSpace G] [MeasurableSpace G]

/-- `(G, K)` is a **Gel'fand pair** for the measure `μ` when the convolution of continuous
compactly supported bi-`K`-invariant complex functions is commutative. -/
def IsGelfandPair (μ : Measure G) (K : Subgroup G) : Prop :=
  ∀ f h : G → ℂ, Continuous f → HasCompactSupport f → K.IsBiInvariant f →
    Continuous h → HasCompactSupport h → K.IsBiInvariant h →
      μ.groupConvolution f h = μ.groupConvolution h f

/-- The defining property of a Gel'fand pair. -/
theorem isGelfandPair_iff {μ : Measure G} {K : Subgroup G} :
    μ.IsGelfandPair K ↔ ∀ f h : G → ℂ, Continuous f → HasCompactSupport f →
      K.IsBiInvariant f → Continuous h → HasCompactSupport h → K.IsBiInvariant h →
        μ.groupConvolution f h = μ.groupConvolution h f :=
  Iff.rfl

variable [IsTopologicalGroup G] [BorelSpace G]

/-- **Gel'fand's criterion.** Let `μ` be left and right invariant and finite on compact sets
(for example, a Haar measure of a unimodular group). If `σ` is a continuous involutive
anti-automorphism of `G` mapping every `x` into its double coset `K x K`, then `(G, K)` is a
Gel'fand pair for `μ`. -/
theorem isGelfandPair_of_antiAut (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (K : Subgroup G) (σ : G → G)
    (hσc : Continuous σ) (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : ∀ x, σ (σ x) = x)
    (hσK : ∀ x, ∃ k₁ ∈ K, ∃ k₂ ∈ K, σ x = k₁ * x * k₂) :
    μ.IsGelfandPair K := by
  intro f h hf hfc hfK hh _ hhK
  have hfix {v : G → ℂ} (hv : K.IsBiInvariant v) (x : G) : v (σ x) = v x := by
    exact Subgroup.isBiInvariant_iff_forall_mem_doubleCoset.mp hv x (σ x)
      (DoubleCoset.mem_doubleCoset.mpr (hσK x))
  let σop : G →* Gᵐᵒᵖ := MonoidHom.mk' (fun x => MulOpposite.op (σ x))
    (fun x y => by simp only [hσmul, MulOpposite.op_mul])
  have hinv (x : G) : σ x⁻¹ = (σ x)⁻¹ := by
    simpa only [σop, MonoidHom.mk'_apply, MulOpposite.unop_inv, MulOpposite.unop_op] using
      congrArg MulOpposite.unop (map_inv σop x)
  funext x
  calc μ.groupConvolution f h x = μ.groupConvolution f h (σ x) :=
        (hfix (hfK.groupConvolution hhK) x).symm
    _ = ∫ y, f (σ y) * h ((σ y)⁻¹ * σ x) ∂μ := by
        rw [groupConvolution_def]
        exact (TauCeti.integral_comp_eq_self_of_involutive_antiHom hσc hσmul hσσ
          (f := fun y => f y * h (y⁻¹ * σ x))
          (hf.mul (hh.comp (continuous_inv.mul continuous_const))) hfc.mul_right).symm
    _ = ∫ y, f y * h (x * y⁻¹) ∂μ := by
        refine integral_congr_ae <| Filter.Eventually.of_forall fun y => ?_
        simp only
        rw [hfix hfK, ← hinv, ← hσmul, hfix hhK]
    _ = ∫ y, f y⁻¹ * h (x * y) ∂μ := by
        simpa only [inv_inv] using TauCeti.integral_comp_eq_self_of_involutive_antiHom (μ := μ)
          continuous_inv mul_inv_rev inv_involutive (f := fun y => f y⁻¹ * h (x * y))
          ((hf.comp continuous_inv).mul (hh.comp (continuous_const.mul continuous_id)))
          (by
            simpa only [Homeomorph.coe_inv, Function.comp_def, Pi.mul_def] using
              (hfc.comp_homeomorph (Homeomorph.inv G)).mul_right (f' := fun y => h (x * y)))
    _ = μ.groupConvolution h f x := by
        rw [groupConvolution_def, ← integral_mul_left_eq_self (fun y => f y⁻¹ * h (x * y)) x⁻¹]
        refine integral_congr_ae <| Filter.Eventually.of_forall fun y => ?_
        simp only
        rw [mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_comm]

/-- **Symmetric pairs are Gel'fand pairs.** Let `μ` be left and right invariant and finite on
compact sets (for example, a Haar measure of a unimodular group). If `θ` is a continuous
endomorphism of `G` fixing `K` pointwise and `G = K P` for `P = {p | θ p = p⁻¹}`, then `(G, K)`
is a Gel'fand pair for `μ`. These hypotheses imply that `θ` is involutive. -/
theorem isGelfandPair_of_involution (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (K : Subgroup G) (θ : G →* G)
    (hθc : Continuous θ) (hθK : ∀ k ∈ K, θ k = k)
    (hKP : ∀ x, ∃ k ∈ K, ∃ p, θ p = p⁻¹ ∧ x = k * p) :
    μ.IsGelfandPair K := by
  -- `θ²` is the identity on `K` and on `P`, and `G = K P`.
  have hθθ (x : G) : θ (θ x) = x := by
    obtain ⟨k, hk, p, hp, rfl⟩ := hKP x
    simp [hθK k hk, hp]
  refine isGelfandPair_of_antiAut μ K (fun x => θ x⁻¹) (hθc.comp continuous_inv)
    (fun x y => by simp only [mul_inv_rev, map_mul]) (fun x => by simp only [map_inv, inv_inv, hθθ])
    fun x => ?_
  obtain ⟨k, hk, p, hp, rfl⟩ := hKP x
  refine ⟨k⁻¹, K.inv_mem hk, k⁻¹, K.inv_mem hk, ?_⟩
  simp [hp, hθK k hk]

-- The discrete infinite cyclic group with counting measure gives a nondegenerate example.
example : (Measure.count : Measure (Multiplicative ℤ)).IsGelfandPair ⊥ := by
  refine isGelfandPair_of_antiAut _ _ id continuous_id
    (fun x y => mul_comm x y) (fun _ => rfl) ?_
  intro x
  exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩

end MeasureTheory.Measure
