/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Harmonic
import TauCeti.Analysis.Fourier.Poisson.FiniteIndex
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice

/-!
# Poisson summation of a periodically weighted Hecke Gaussian

Splitting the harmonic Gaussian into cosets of a period lattice expresses its dual theta sum
with a finite exponential sum at each dual point. The formula keeps those finite sums
unevaluated, so it applies to arbitrary residue weights, not just primitive characters.
For a primitive residue character the next arithmetic step is to evaluate these sums as
Gauss sums, as in J. Neukirch, *Algebraic Number Theory*, Chapter VII, (7.7).
-/

public section

open Complex NumberField NumberField.mixedEmbedding
open scoped NumberField Real SchwartzMap

namespace TauCeti.LFunctions.Grossencharacter

open GlobalNumberFields TauCeti.NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

open scoped Classical in
/-- The harmonic Gaussian of `χ`, weighted by a function on `L / M`, transforms into a
harmonic Gaussian at the reciprocal parameter on the dual of `M`. The weight there is the
finite exponential sum over `L / M`, using any representatives of its cosets. -/
theorem tsum_mul_harmonicGaussian_eq_mixedDual (χ : Grossencharacter K 𝔪)
    {L M : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] (hML : M ≤ L)
    (hM : Submodule.span ℝ (M : Set (mixedSpace K)) = ⊤)
    [Fintype (L ⧸ M.submoduleOf L)] (w : (L ⧸ M.submoduleOf L) → ℂ)
    (r : (L ⧸ M.submoduleOf L) → L) (hr : ∀ a, Submodule.Quotient.mk (r a) = a)
    (y : realSpace K) (hy : ∀ v, 0 < y v) :
    ∑' x : L, w (Submodule.Quotient.mk x) * (χ.harmonicFactor x * archGaussian y x) =
      (ZLattice.covolume M : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
        (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ v : InfinitePlace K, (y v)⁻¹ ^ χ.harmonicExponent v : ℝ) : ℂ) *
        ∑' m : mixedDual K M, (χ.harmonicFactor m * archGaussian y⁻¹ m) *
          ∑ a, w a * cexp (2 * π * I * mixedInner K (r a) m) := by
  have : DiscreteTopology M := DiscreteTopology.of_subset ‹DiscreteTopology L› hML
  have : IsZLattice ℝ M := ⟨hM⟩
  let t := χ.toHeckeCharacter.infinityType
  have hf (x : mixedSpace K) : harmonicArchGaussianSchwartz t y hy x =
      χ.harmonicFactor x * archGaussian y x := by
    rw [harmonicArchGaussianSchwartz_apply, harmonicFactor_eq_infinityType]
  simp_rw [← hf]
  rw [SchwartzMap.tsum_mul_quotient_eq_sum_tsum _ hML w r hr]
  simp_rw [hf, χ.tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual M y]
  set C : ℂ := (ZLattice.covolume M : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
    (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
    ((∏ v : InfinitePlace K, (y v)⁻¹ ^ χ.harmonicExponent v : ℝ) : ℂ)
  have hs : Summable (fun m : mixedDual K M ↦ ‖χ.harmonicFactor m * archGaussian y⁻¹ m‖) := by
    have hy' : ∀ v, 0 < y⁻¹ v := fun v ↦ inv_pos.mpr (hy v)
    simpa only [zero_add, harmonicArchGaussianSchwartz_apply, ← harmonicFactor_eq_infinityType, t]
      using ZLattice.summable_norm_poisson_left (mixedDual K M)
        (harmonicArchGaussianSchwartz t y⁻¹ hy') 0
  have hterm (a : L ⧸ M.submoduleOf L) : Summable fun m : mixedDual K M ↦
      w a * (χ.harmonicFactor m * archGaussian y⁻¹ m *
        cexp (2 * π * I * mixedInner K (r a) m)) := by
    refine (hs.mul_left ‖w a‖).of_norm_bounded fun m ↦ ?_
    have he : ‖cexp (2 * π * I * mixedInner K (r a) m)‖ = 1 := by rw [norm_exp]; simp
    rw [norm_mul, norm_mul _ (cexp _), he, mul_one]
  simp_rw [mul_left_comm (w _) C, ← tsum_mul_left (a := w _)]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun a _ ↦ hterm a)]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

end TauCeti.LFunctions.Grossencharacter
