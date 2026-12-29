/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.Normed.Operator.LinearPMap.EssentialSpectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Bounded
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sequence
import TauCeti.Analysis.InnerProductSpace.Orthonormal.WeakSpace
import TauCeti.Topology.Algebra.Module.LinearPMap.Shift

/-!
# Weyl's criterion for the essential spectrum

Let `A` be a self-adjoint operator on a complex Hilbert space `H` and `z : ℂ`. **Weyl's criterion**
says that the following are equivalent:

* `z` lies in the essential spectrum of `A`;
* there are unit vectors `u n` in the domain of `A` with `u n ⇀ 0` weakly and
  `A (u n) - z • u n → 0`, a *singular sequence* for `z`
  (`IsSelfAdjoint.mem_essentialSpectrum_iff_exists_tendsto_inner`);
* there is an orthonormal sequence `u n` in the domain of `A` with `A (u n) - z • u n → 0`
  (`IsSelfAdjoint.mem_essentialSpectrum_iff_exists_orthonormal`).

Without the weak limit, unit vectors with `A (u n) - z • u n → 0` describe the whole spectrum
(`IsSelfAdjoint.spectrum_eq_approximatePointSpectrum`): the constant sequence at a unit eigenvector
is one, also for an isolated eigenvalue of finite multiplicity.

An orthonormal sequence is a singular sequence by Bessel's inequality. If `z = t` lies in the
essential spectrum, every spectral projection `P_A((t - ε, t + ε))` has infinite rank, and an
orthonormal sequence is chosen in the ranges for `ε = 1 / (n + 1)`, where `‖A u - t u‖ ≤ ε ‖u‖`. If
`z` does not lie in the essential spectrum, then `A - z` has finite-dimensional kernel and closed
range, and for such an operator a weakly null sequence `u n` with `A (u n) - z • u n → 0` tends to
zero in norm (`LinearPMap.tendsto_zero_of_forall_tendsto_inner_of_isClosed_range`). This direction
treats real and nonreal `z` alike.

## Main results

* `IsSelfAdjoint.mem_essentialSpectrum_of_tendsto_inner`: a singular sequence for `z`, along any
  nontrivial filter, puts `z` in the essential spectrum.
* `IsSelfAdjoint.mem_essentialSpectrum_iff_exists_tendsto_inner`,
  `IsSelfAdjoint.mem_essentialSpectrum_iff_exists_orthonormal`: Weyl's criterion.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Lemma 6.17, p. 145.
-/

public section

open Filter LinearPMap Set TauCeti Topology
open scoped InnerProductSpace

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {z : ℂ}

/-- **Singular sequences lie over the essential spectrum.** Let `A` be self-adjoint, and let `u i`
be unit vectors in its domain, along a nontrivial filter, with `u i ⇀ 0` weakly and
`A (u i) - z • u i → 0`. Then `z` lies in the essential spectrum of `A`. -/
theorem mem_essentialSpectrum_of_tendsto_inner (hA : IsSelfAdjoint A) {ι : Type*} {l : Filter ι}
    [l.NeBot] {u : ι → A.domain} (hu : ∀ i, ‖(u i : H)‖ = 1)
    (hweak : ∀ y : H, Tendsto (fun i ↦ ⟪y, (u i : H)⟫_ℂ) l (𝓝 0))
    (hlim : Tendsto (fun i ↦ A (u i) - z • (u i : H)) l (𝓝 0)) : z ∈ A.essentialSpectrum := by
  by_contra h
  obtain ⟨hker, hR, -⟩ := (hA.notMem_essentialSpectrum_iff z).1 h
  rw [range_smulSub] at hR
  have : FiniteDimensional ℂ (A.subScalar z).ker := Module.Finite.equiv (A.kerSmulSubEquiv z)
  have h0 : Tendsto (fun i ↦ (u i : H)) l (𝓝 0) :=
    tendsto_zero_of_forall_tendsto_inner_of_isClosed_range (T := A.subScalar z)
      (hA.isClosed.subScalar z) hR (u := fun i ↦ ⟨u i, by simp⟩) hweak
      (hlim.congr fun i ↦ (A.subScalar_apply z _).symm)
  simpa [hu, tendsto_const_nhds_iff] using h0.norm

/-- Every point of the essential spectrum of a self-adjoint operator has an orthonormal sequence of
approximate eigenvectors. -/
private theorem exists_orthonormal_of_mem_essentialSpectrum (hA : IsSelfAdjoint A)
    (hz : z ∈ A.essentialSpectrum) :
    ∃ u : ℕ → A.domain, Orthonormal ℂ (fun n ↦ (u n : H)) ∧
      Tendsto (fun n ↦ A (u n) - z • (u n : H)) atTop (𝓝 0) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = z :=
    hA.spectrum_subset_range_ofReal (essentialSpectrum_subset_spectrum hz)
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨u, hu, hmem⟩ := exists_orthonormal_forall_mem_of_not_finiteDimensional fun n : ℕ ↦
    (hA.ofReal_mem_essentialSpectrum_iff t).1 hz _ (hpos n)
  -- On the range of `P_A((t - ε, t + ε))` the operator is defined and `‖A x - t x‖ ≤ ε ‖x‖`.
  have hgraph (n : ℕ) : ∃ hn : u n ∈ A.domain,
      ‖A ⟨u n, hn⟩ - (t : ℂ) • u n‖ ≤ 1 / ((n : ℝ) + 1) := by
    have hcr : ∀ s ∈ Ioo (t - 1 / ((n : ℝ) + 1)) (t + 1 / ((n : ℝ) + 1)),
        |s - t| ≤ 1 / ((n : ℝ) + 1) := fun s hs ↦
      abs_sub_le_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hg := hA.mem_graph_spectralCut _ measurableSet_Ioo t _ (hpos n).le hcr (u n)
    obtain ⟨y, hy⟩ := hmem n
    rw [← hy, ContinuousLinearMap.coe_coe, ProjValMeasure.proj_apply_proj] at hg
    rw [← ContinuousLinearMap.coe_coe, hy] at hg
    obtain ⟨hn, hAn⟩ := (exists_apply_eq_iff_mem_graph A).2 hg
    refine ⟨hn, ?_⟩
    rw [hAn, add_sub_cancel_right]
    simpa [hu.1 n] using
      ContinuousLinearMap.le_of_opNorm_le _ (hA.norm_spectralCut_le _ _ _ _ _ _) (u n)
  choose hdom hle using hgraph
  exact ⟨fun n ↦ ⟨u n, hdom n⟩, hu,
    squeeze_zero_norm hle tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- **Weyl's criterion with orthonormal sequences.** For a self-adjoint operator `A` on a complex
Hilbert space, `z` lies in the essential spectrum exactly when the domain of `A` contains an
orthonormal sequence `u n` with `A (u n) - z • u n → 0`. -/
theorem mem_essentialSpectrum_iff_exists_orthonormal (hA : IsSelfAdjoint A) :
    z ∈ A.essentialSpectrum ↔ ∃ u : ℕ → A.domain, Orthonormal ℂ (fun n ↦ (u n : H)) ∧
      Tendsto (fun n ↦ A (u n) - z • (u n : H)) atTop (𝓝 0) :=
  ⟨hA.exists_orthonormal_of_mem_essentialSpectrum, fun ⟨_, hu, hlim⟩ ↦
    hA.mem_essentialSpectrum_of_tendsto_inner hu.1 hu.tendsto_inner_atTop hlim⟩

/-- **Weyl's criterion with singular sequences.** For a self-adjoint operator `A` on a complex
Hilbert space, `z` lies in the essential spectrum exactly when there are unit vectors `u n` in the
domain of `A` that tend weakly to zero and satisfy `A (u n) - z • u n → 0`. -/
theorem mem_essentialSpectrum_iff_exists_tendsto_inner (hA : IsSelfAdjoint A) :
    z ∈ A.essentialSpectrum ↔ ∃ u : ℕ → A.domain, (∀ n, ‖(u n : H)‖ = 1) ∧
      (∀ y : H, Tendsto (fun n ↦ ⟪y, (u n : H)⟫_ℂ) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ A (u n) - z • (u n : H)) atTop (𝓝 0) := by
  refine ⟨fun hz ↦ ?_, fun ⟨_, hu, hweak, hlim⟩ ↦
    hA.mem_essentialSpectrum_of_tendsto_inner hu hweak hlim⟩
  obtain ⟨u, hu, hlim⟩ := hA.exists_orthonormal_of_mem_essentialSpectrum hz
  exact ⟨u, hu.1, hu.tendsto_inner_atTop, hlim⟩

end IsSelfAdjoint
