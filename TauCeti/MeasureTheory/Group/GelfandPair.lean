/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Bi-invariant convolution and Gel'fand pairs

For a subgroup `K` of a group `G` with a measure `μ`, a function `f` on `G` is bi-`K`-invariant
when `f (k₁ x k₂) = f x` for `k₁ k₂ ∈ K`, and the convolution of two functions is
`(f * h)(x) = ∫ f(y) h(y⁻¹ x) dμ(y)` (`MeasureTheory.Measure.groupConvolution`, defined in
`TauCeti.MeasureTheory.Group.Convolution.Basic`). The convolution of two bi-invariant functions is
bi-invariant for a left-invariant measure. `(G, K)` is a *Gel'fand pair* for `μ` when convolution
is commutative on continuous compactly supported bi-invariant functions.

**Gel'fand's criterion**: if `μ` is left and right invariant (a Haar measure of a unimodular
group) and `σ` is a continuous involutive anti-automorphism of `G` with `σ x ∈ K x K` for every
`x`, then `(G, K)` is a Gel'fand pair. Every bi-invariant `f` satisfies `f ∘ σ = f`, `σ` preserves
integrals of continuous compactly supported functions
(`TauCeti.integral_comp_eq_self_of_involutive_antiHom`), and `(f * h) ∘ σ = (h ∘ σ) * (f ∘ σ)`.
For a symmetric pair, a continuous endomorphism `θ` fixing `K` pointwise with
`G = K P`, `P = {p | θ p = p⁻¹}`, the anti-automorphism `σ x = θ(x⁻¹)` satisfies the criterion:
for `x = k p`, `σ x = k⁻¹ x k⁻¹`.

## Main definitions

* `Subgroup.IsBiInvariant K f`: `f (k₁ x k₂) = f x` for `k₁ k₂ ∈ K`.
* `MeasureTheory.Measure.IsGelfandPair μ K`: convolution of continuous compactly supported
  bi-`K`-invariant complex functions is commutative.

## Main results

* `Subgroup.IsBiInvariant.groupConvolution`: the convolution of bi-invariant functions is
  bi-invariant, for a left-invariant measure.
* `MeasureTheory.Measure.isGelfandPair_of_antiAut`: Gel'fand's criterion.
* `MeasureTheory.Measure.isGelfandPair_of_involution`: symmetric pairs are Gel'fand pairs.

## References

* J. Dieudonné, *Gelfand pairs and spherical functions*, Internat. J. Math. Math. Sci. 2 (1979),
  §8, pp. 25–27.
* J. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.3,
  pp. 220–225.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §1.2.7, p. 67.

The definitions, the bi-invariance of the convolution and the computation in the criterion are
adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>), file
`SFVKMathlib/MeasureTheory/Group/GelfandPair.lean` (`Subgroup.IsBiInvariant`,
`MeasureTheory.groupConvolution`, `Subgroup.IsBiInvariant.groupConvolution`,
`Subgroup.IsGelfandPair`, `Subgroup.isGelfandPair_of_measurePreserving_anti`), where `σ` is assumed
measure preserving.
-/

public section

noncomputable section

open MeasureTheory

variable {G : Type*} [Group G]

namespace Subgroup

/-- A function on `G` is **bi-invariant** under the subgroup `K` when `f (k₁ x k₂) = f x` for all
`k₁ k₂ ∈ K` and `x : G`. -/
def IsBiInvariant {V : Type*} (K : Subgroup G) (f : G → V) : Prop :=
  ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ x, f (k₁ * x * k₂) = f x

/-- The defining property of bi-invariance. -/
theorem isBiInvariant_iff {V : Type*} {K : Subgroup G} {f : G → V} :
    K.IsBiInvariant f ↔ ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ x, f (k₁ * x * k₂) = f x :=
  Iff.rfl

/-- Every function is bi-invariant under the trivial subgroup. -/
@[simp]
theorem isBiInvariant_bot {V : Type*} (f : G → V) : (⊥ : Subgroup G).IsBiInvariant f := by
  intro k₁ hk₁ k₂ hk₂ x
  rw [mem_bot] at hk₁ hk₂
  rw [hk₁, hk₂, one_mul, mul_one]

/-- A bi-invariant function is invariant under left multiplication by `K`. -/
theorem IsBiInvariant.apply_mul_left {V : Type*} {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) {k : G} (hk : k ∈ K) (x : G) : f (k * x) = f x := by
  simpa using hf k hk 1 K.one_mem x

/-- A bi-invariant function is invariant under right multiplication by `K`. -/
theorem IsBiInvariant.apply_mul_right {V : Type*} {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) {k : G} (hk : k ∈ K) (x : G) : f (x * k) = f x := by
  simpa using hf 1 K.one_mem k hk x

/-- A constant function is bi-invariant under every subgroup. -/
@[simp]
theorem isBiInvariant_const {V : Type*} (K : Subgroup G) (c : V) :
    K.IsBiInvariant (fun _ => c) := by
  intro k₁ _ k₂ _ x
  rfl

/-- Post-composition preserves bi-invariance. -/
theorem IsBiInvariant.comp {V W : Type*} {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) (g : V → W) : K.IsBiInvariant (g ∘ f) := by
  intro k₁ hk₁ k₂ hk₂ x
  exact congrArg g (hf k₁ hk₁ k₂ hk₂ x)

/-- The sum of bi-invariant functions is bi-invariant. -/
theorem IsBiInvariant.add {V : Type*} [Add V] {K : Subgroup G} {f h : G → V}
    (hf : K.IsBiInvariant f) (hh : K.IsBiInvariant h) : K.IsBiInvariant (f + h) := by
  intro k₁ hk₁ k₂ hk₂ x
  simp only [Pi.add_apply, hf k₁ hk₁ k₂ hk₂ x, hh k₁ hk₁ k₂ hk₂ x]

/-- Scalar multiplication preserves bi-invariance. -/
theorem IsBiInvariant.smul {S V : Type*} [SMul S V] {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) (c : S) : K.IsBiInvariant (c • f) :=
  hf.comp (c • ·)

/-- The pointwise product of bi-invariant functions is bi-invariant. -/
theorem IsBiInvariant.mul {V : Type*} [Mul V] {K : Subgroup G} {f h : G → V}
    (hf : K.IsBiInvariant f) (hh : K.IsBiInvariant h) : K.IsBiInvariant (f * h) := by
  intro k₁ hk₁ k₂ hk₂ x
  simp only [Pi.mul_apply, hf k₁ hk₁ k₂ hk₂ x, hh k₁ hk₁ k₂ hk₂ x]

/-- Negation preserves bi-invariance. -/
theorem IsBiInvariant.neg {V : Type*} [Neg V] {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) : K.IsBiInvariant (-f) :=
  hf.comp (-·)

end Subgroup

/-- The convolution of two bi-`K`-invariant functions with respect to a left-invariant measure is
bi-`K`-invariant. -/
theorem Subgroup.IsBiInvariant.groupConvolution [MeasurableSpace G] [MeasurableMul G]
    {R : Type*} [NonUnitalNormedRing R] [NormedSpace ℝ R] {K : Subgroup G} {μ : Measure G}
    [μ.IsMulLeftInvariant] {f h : G → R} (hf : K.IsBiInvariant f) (hh : K.IsBiInvariant h) :
    K.IsBiInvariant (μ.groupConvolution f h) := by
  intro a ha b hb x
  simp only [Measure.groupConvolution_def]
  rw [← integral_mul_left_eq_self (fun y => f y * h (y⁻¹ * (a * x * b))) a]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun y => ?_
  simp only
  rw [hf.apply_mul_left ha, show (a * y)⁻¹ * (a * x * b) = y⁻¹ * x * b by group,
    hh.apply_mul_right hb]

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

/-- **Gel'fand's criterion.** Let `μ` be left and right invariant and finite on compact sets (a
Haar measure of a unimodular group). If `σ` is a continuous involutive anti-automorphism of `G`
mapping every `x` into its double coset `K x K`, then `(G, K)` is a Gel'fand pair for `μ`. -/
theorem isGelfandPair_of_antiAut (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (K : Subgroup G) (σ : G → G)
    (hσc : Continuous σ) (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : ∀ x, σ (σ x) = x)
    (hσK : ∀ x, ∃ k₁ ∈ K, ∃ k₂ ∈ K, σ x = k₁ * x * k₂) :
    μ.IsGelfandPair K := by
  intro f h hf hfc hfK hh _ hhK
  have hfix {v : G → ℂ} (hv : K.IsBiInvariant v) (x : G) : v (σ x) = v x := by
    obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := hσK x
    rw [he, hv k₁ hk₁ k₂ hk₂]
  let σop : G →* Gᵐᵒᵖ := MonoidHom.mk' (fun x => MulOpposite.op (σ x))
    (fun x y => by simp only [hσmul, MulOpposite.op_mul])
  have hinv (x : G) : σ x⁻¹ = (σ x)⁻¹ :=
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
          (hfc.comp_homeomorph (Homeomorph.inv G)).mul_right
    _ = μ.groupConvolution h f x := by
        rw [groupConvolution_def, ← integral_mul_left_eq_self (fun y => f y⁻¹ * h (x * y)) x⁻¹]
        refine integral_congr_ae <| Filter.Eventually.of_forall fun y => ?_
        simp only
        rw [mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_comm]

/-- **Symmetric pairs are Gel'fand pairs.** Let `μ` be left and right invariant and finite on
compact sets (a Haar measure of a unimodular group). If `θ` is a continuous endomorphism of `G`
fixing `K` pointwise and `G = K P` for `P = {p | θ p = p⁻¹}`, then `(G, K)` is a Gel'fand pair
for `μ`. These hypotheses imply that `θ` is involutive. -/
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

end MeasureTheory.Measure
