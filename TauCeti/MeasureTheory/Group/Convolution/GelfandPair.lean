/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.Group.Convolution.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandPair
import TauCeti.MeasureTheory.Measure.Haar.Iterate

/-!
# Gel'fand pairs of topological groups and Gel'fand's criterion

Let `G` be a topological group with a Haar measure `μ`, and let `K` be a subgroup. The pair
`(G, K)` is a **Gel'fand pair** for `μ` (`MeasureTheory.Measure.IsGelfandPair`) if the convolution
`(f ⋆ₘ[μ] h) x = ∫ y, f y * h (y⁻¹ * x) ∂μ` of continuous compactly supported functions `G → ℂ`
that are invariant under left and right translation by `K` (`Subgroup.BiInvariant`) is
commutative. Such convolutions are again bi-invariant (`Subgroup.BiInvariant.mconvolution`).
For a compact `K` this is the setting of spherical functions and of the spherical transform.

**Gel'fand's criterion** (`MeasureTheory.Measure.isGelfandPair_of_antiAut`): if `σ` is a
continuous involutive anti-automorphism of `G` that maps every `x` into its double coset `K x K`,
then `(G, K)` is a Gel'fand pair. Indeed, `σ` reverses convolutions,
`(f ⋆ₘ[μ] h) (σ x) = ((h ∘ σ) ⋆ₘ[μ] (f ∘ σ)) x` (`MeasureTheory.mconvolution_comp_antiAut_apply`),
while it fixes every bi-invariant function. The change of variables behind the first identity
is through the automorphism `z ↦ σ z⁻¹`, which has order two and therefore preserves the
integrals of continuous compactly supported functions
(`MeasureTheory.integral_comp_mulEquiv_of_iterate_eq_id`). In particular neither unimodularity
of `G`, nor compactness of `K`, nor regularity of `μ` is assumed. For **symmetric pairs**
(`MeasureTheory.Measure.isGelfandPair_of_involution`), `G = K P` for a continuous involutive
automorphism `θ` fixing `K` pointwise and `P = {p | θ p = p⁻¹}`, and `σ x = θ x⁻¹` satisfies the
criterion. For a commutative group `σ` can be the identity
(`MeasureTheory.Measure.isGelfandPair_of_commGroup`).

## Main definitions

* `MeasureTheory.Measure.IsGelfandPair μ K`: convolution of continuous compactly supported
  bi-`K`-invariant functions is commutative.

## Main results

* `Subgroup.BiInvariant.mconvolution`: for a left invariant measure, convolution preserves
  bi-invariance.
* `MeasureTheory.mconvolution_comp_antiAut_apply`: a continuous involutive anti-automorphism
  reverses convolutions.
* `MeasureTheory.mconvolution_comm_of_antiAut`: under Gel'fand's criterion, bi-invariant
  functions commute under convolution as soon as one of them is continuous and compactly
  supported and the other continuous.
* `MeasureTheory.Measure.isGelfandPair_of_antiAut`: Gel'fand's criterion.
* `MeasureTheory.Measure.isGelfandPair_of_involution`: symmetric pairs are Gel'fand pairs.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §8, pp. 25–27.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.3,
  Theorem 5.3.3, pp. 220–225.
-/

public section

open MeasureTheory

section Group

variable {G α : Type*} [Group G] {K : Subgroup G}

/-- An anti-endomorphism `σ` of a group, `σ (x * y) = σ y * σ x`, commutes with inversion: it is a
homomorphism to the opposite group. -/
private theorem antiAut_inv {σ : G → G} (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (z : G) :
    σ z⁻¹ = (σ z)⁻¹ := by
  simpa using congrArg MulOpposite.unop
    (map_inv (MonoidHom.mk' (fun x ↦ MulOpposite.op (σ x)) fun a b ↦ by simp [hσmul]) z)

/-- If `σ` maps every element `x` into its double coset `K x K`, then `f ∘ σ = f` for every
`K`-bi-invariant function `f`. -/
private theorem comp_antiAut_eq_of_biInvariant {σ : G → G}
    (hσK : ∀ x, ∃ k₁ ∈ K, ∃ k₂ ∈ K, σ x = k₁ * x * k₂) {f : G → α} (hf : K.BiInvariant f) :
    (fun y ↦ f (σ y)) = f := funext fun y ↦ by
  obtain ⟨k₁, hk₁, k₂, hk₂, hy⟩ := hσK y
  rw [hy, hf.mul_right _ hk₂, hf.mul_left _ hk₁]

end Group

variable {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [RCLike 𝕜] {μ : MeasureTheory.Measure G}
  {K : Subgroup G}

/-- For a left invariant measure, the convolution of two `K`-bi-invariant functions is
`K`-bi-invariant. -/
theorem Subgroup.BiInvariant.mconvolution [MeasurableMul G] [μ.IsMulLeftInvariant]
    {f h : G → 𝕜} (hf : K.BiInvariant f) (hh : K.BiInvariant h) :
    K.BiInvariant (f ⋆ₘ[μ] h) := Subgroup.biInvariant_iff.2 fun a b x ↦ by
  simp only [mconvolution_def]
  rw [← integral_mul_left_eq_self _ (a : G)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [mul_inv_rev, ← mul_assoc, inv_mul_cancel_right, hf.mul_left y a.property]
  rw [hh.mul_right _ b.property]

namespace MeasureTheory

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

/-- A map `σ` with `σ (x * y) = σ y * σ x` and `σ (σ x) = x` gives the automorphism
`z ↦ σ z⁻¹`, of order two, which is continuous when `σ` is. -/
private def antiAutInvEquiv {σ : G → G} (hσc : Continuous σ)
    (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : ∀ x, σ (σ x) = x) : G ≃ₜ* G where
  toFun z := σ z⁻¹
  invFun z := σ z⁻¹
  left_inv z := by simp [antiAut_inv hσmul, hσσ]
  right_inv z := by simp [antiAut_inv hσmul, hσσ]
  map_mul' x y := by simp [hσmul]
  continuous_toFun := hσc.comp continuous_inv
  continuous_invFun := hσc.comp continuous_inv

/-- **A continuous involutive anti-automorphism reverses convolutions.** If `σ (x * y) = σ y * σ x`
and `σ (σ x) = x`, then for a Haar measure `μ`, a continuous compactly supported `f` and a
continuous `h`, `(f ⋆ₘ[μ] h) (σ x) = ((h ∘ σ) ⋆ₘ[μ] (f ∘ σ)) x`. -/
theorem mconvolution_comp_antiAut_apply [μ.IsHaarMeasure] {σ : G → G} (hσc : Continuous σ)
    (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : ∀ x, σ (σ x) = x) {f h : G → 𝕜}
    (hf : Continuous f) (h'f : HasCompactSupport f) (hh : Continuous h) (x : G) :
    (f ⋆ₘ[μ] h) (σ x) = ((fun y ↦ h (σ y)) ⋆ₘ[μ] fun y ↦ f (σ y)) x := by
  set φ := antiAutInvEquiv hσc hσmul hσσ
  have hφ : (φ : G → G)^[2] = id := funext fun z ↦ by
    simp [φ, antiAutInvEquiv, antiAut_inv hσmul, hσσ]
  -- The integrand of the left side, translated by `σ x`, is continuous with compact support.
  let F : G → 𝕜 := fun z ↦ f (σ x * z) * h ((σ x * z)⁻¹ * σ x)
  have hF : Continuous F := by fun_prop
  have h'F : HasCompactSupport F :=
    (h'f.mul_right (f' := fun y ↦ h (y⁻¹ * σ x))).comp_homeomorph (Homeomorph.mulLeft (σ x))
  rw [mconvolution_def, ← integral_mul_left_eq_self _ (σ x),
    ← integral_comp_mulEquiv_of_iterate_eq_id μ φ two_ne_zero hφ hF h'F, mconvolution_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  -- With `σ x * σ z⁻¹ = σ (z⁻¹ * x)`, the integrand is `h (σ z) * f (σ (z⁻¹ * x))`.
  have hx : σ x * φ z = σ (z⁻¹ * x) := (hσmul _ _).symm
  have hz : (σ (z⁻¹ * x))⁻¹ * σ x = σ z := by
    rw [← antiAut_inv hσmul, ← hσmul, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  simp only [F, hx, hz, mul_comm]

/-- **Gel'fand's criterion, for functions.** Let `σ` be a continuous involutive
anti-automorphism of `G` with `σ x ∈ K x K` for every `x`, and let `μ` be a Haar measure. Then
two `K`-bi-invariant functions commute under convolution, `f ⋆ₘ[μ] h = h ⋆ₘ[μ] f`, as soon as
`f` is continuous with compact support and `h` is continuous. -/
theorem mconvolution_comm_of_antiAut [μ.IsHaarMeasure] {σ : G → G} (hσc : Continuous σ)
    (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : ∀ x, σ (σ x) = x)
    (hσK : ∀ x, ∃ k₁ ∈ K, ∃ k₂ ∈ K, σ x = k₁ * x * k₂) {f h : G → 𝕜} (hf : Continuous f)
    (h'f : HasCompactSupport f) (hfK : K.BiInvariant f) (hh : Continuous h)
    (hhK : K.BiInvariant h) : f ⋆ₘ[μ] h = h ⋆ₘ[μ] f := by
  ext x
  -- `σ` fixes the bi-invariant function `f ⋆ₘ[μ] h`, and reverses the convolution.
  rw [← congrFun (comp_antiAut_eq_of_biInvariant hσK (hfK.mconvolution (μ := μ) hhK)) x,
    mconvolution_comp_antiAut_apply hσc hσmul hσσ hf h'f hh, comp_antiAut_eq_of_biInvariant hσK hfK,
    comp_antiAut_eq_of_biInvariant hσK hhK]

namespace Measure

/-- `(G, K)` is a **Gel'fand pair** for the measure `μ` if the convolution
`(f ⋆ₘ[μ] h) x = ∫ y, f y * h (y⁻¹ * x) ∂μ` of continuous compactly supported functions
`G → ℂ` that are invariant under left and right translation by `K` is commutative. It is meant
for a Haar measure `μ` and a compact subgroup `K`. -/
def IsGelfandPair (μ : Measure G) (K : Subgroup G) : Prop :=
  ∀ f h : G → ℂ, Continuous f → HasCompactSupport f → K.BiInvariant f →
    Continuous h → HasCompactSupport h → K.BiInvariant h → f ⋆ₘ[μ] h = h ⋆ₘ[μ] f

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- The defining property of `MeasureTheory.Measure.IsGelfandPair`. -/
theorem isGelfandPair_iff : μ.IsGelfandPair K ↔
    ∀ f h : G → ℂ, Continuous f → HasCompactSupport f → K.BiInvariant f →
      Continuous h → HasCompactSupport h → K.BiInvariant h → f ⋆ₘ[μ] h = h ⋆ₘ[μ] f :=
  Iff.rfl

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- In a Gel'fand pair, continuous compactly supported bi-invariant functions commute under
convolution. -/
theorem IsGelfandPair.mconvolution_comm (hμK : μ.IsGelfandPair K) {f h : G → ℂ}
    (hf : Continuous f) (h'f : HasCompactSupport f) (hfK : K.BiInvariant f) (hh : Continuous h)
    (h'h : HasCompactSupport h) (hhK : K.BiInvariant h) : f ⋆ₘ[μ] h = h ⋆ₘ[μ] f :=
  hμK f h hf h'f hfK hh h'h hhK

/-- **Gel'fand's criterion.** If a continuous involutive anti-automorphism `σ` of `G` maps every
`x` into its double coset `K x K`, then `(G, K)` is a Gel'fand pair for every Haar measure. -/
theorem isGelfandPair_of_antiAut (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G) {σ : G → G}
    (hσc : Continuous σ) (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : ∀ x, σ (σ x) = x)
    (hσK : ∀ x, ∃ k₁ ∈ K, ∃ k₂ ∈ K, σ x = k₁ * x * k₂) : μ.IsGelfandPair K :=
  fun _ _ hf h'f hfK hh _ hhK ↦ mconvolution_comm_of_antiAut hσc hσmul hσσ hσK hf h'f hfK hh hhK

/-- **Symmetric pairs are Gel'fand pairs.** Let `θ` be a continuous involutive automorphism of
`G` that fixes `K` pointwise, such that every element is `k * p` with `k ∈ K` and `θ p = p⁻¹`.
Then `(G, K)` is a Gel'fand pair for every Haar measure, by Gel'fand's criterion for
`σ x = θ x⁻¹`, which maps `k * p` to `k⁻¹ * (k * p) * k⁻¹`. -/
theorem isGelfandPair_of_involution (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G)
    {θ : G →* G} (hθc : Continuous θ) (hθθ : ∀ x, θ (θ x) = x) (hθK : ∀ k ∈ K, θ k = k)
    (hKP : ∀ x, ∃ k ∈ K, ∃ p, θ p = p⁻¹ ∧ x = k * p) : μ.IsGelfandPair K := by
  refine isGelfandPair_of_antiAut μ K (σ := fun x ↦ θ x⁻¹) (hθc.comp continuous_inv)
    (fun x y ↦ by simp) (fun x ↦ by simp [hθθ]) fun x ↦ ?_
  obtain ⟨k, hk, p, hp, rfl⟩ := hKP x
  refine ⟨k⁻¹, inv_mem hk, k⁻¹, inv_mem hk, ?_⟩
  simp [hp, hθK k hk]

/-- On a commutative group every subgroup gives a Gel'fand pair, by Gel'fand's criterion for
`σ = id`. -/
theorem isGelfandPair_of_commGroup {G : Type*} [CommGroup G] [MeasurableSpace G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : Subgroup G) : μ.IsGelfandPair K :=
  isGelfandPair_of_antiAut μ K continuous_id (fun x y ↦ mul_comm x y) (fun _ ↦ rfl)
    fun x ↦ ⟨1, one_mem K, 1, one_mem K, by simp⟩

end Measure

end MeasureTheory
