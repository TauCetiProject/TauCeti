/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Complete
public import TauCeti.Analysis.Sobolev.Homogeneous.Conjugation
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# The Laplacian on the realised homogeneous Sobolev spaces

The Laplacian on `𝓢'(E, F)` is the Fourier multiplier by `-(2π‖ξ‖)²`. On the realised homogeneous
Sobolev spaces (`TauCeti.HomogeneousSobolevSpace`) it lowers the order by two: if
`u ∈ \dot W^{s,p}`, `f ∈ \dot W^{t,p}` and `s = t + 2`, then

`Δ u = f` exactly when `|D|^t f = -|D|^s u`

(`TauCeti.HomogeneousSobolevSpace.laplacian_toDistr_eq_iff`), and then `‖u‖ = ‖f‖`. For `t < n / p`,
where `n` is the dimension of `E`, the Laplacian maps `\dot W^{s,p}` to `\dot W^{t,p}`
(`TauCeti.HomogeneousSobolevSpace.exists_toDistr_eq_laplacian`), and real elements to real elements
(`TauCeti.HomogeneousSobolevSpace.exists_realSubmodule_toDistr_eq_laplacian`). For `s < n / p`,
every `f ∈ \dot W^{t,p}` has exactly one such `u`
(`TauCeti.HomogeneousSobolevSpace.existsUnique_laplacian_toDistr_eq`). Its blocks are
`Pⱼ u = -|D|^{-2} Pⱼ f`, as for every tempered distribution `u` with `Δ u = f`
(`TemperedDistribution.homogeneousLittlewoodPaleyBlock_eq_neg_rieszDerivBlock_laplacian`): the
solution is the Fourier multiplier by `-(4π²‖ξ‖²)⁻¹` for `ξ ≠ 0`. The zero frequency needs no
convention, since the elements of these spaces vanish at low frequencies.

## Main declarations

* `TauCeti.HomogeneousSobolevSpace.laplacian_toDistr_eq_iff`: the equation `Δ u = f` in terms of
  Riesz derivatives.
* `TauCeti.HomogeneousSobolevSpace.exists_toDistr_eq_laplacian`,
  `TauCeti.HomogeneousSobolevSpace.exists_realSubmodule_toDistr_eq_laplacian`: the Laplacian maps
  `\dot W^{t+2,p}` to `\dot W^{t,p}`, and real elements to real elements.
* `TauCeti.HomogeneousSobolevSpace.existsUnique_laplacian_toDistr_eq`: the equation `Δ u = f` has
  exactly one solution.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2
  (homogeneous Littlewood–Paley decomposition).
-/

public section

open MeasureTheory TemperedDistribution
open scoped ENNReal Laplacian SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TauCeti.HomogeneousSobolevSpace

variable [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Poisson equation in terms of Riesz derivatives.** For `u ∈ \dot W^{s,p}` and
`f ∈ \dot W^{t,p}` with `s = t + 2`, `Δ u = f` exactly when `|D|^t f = -|D|^s u`. -/
theorem laplacian_toDistr_eq_iff (hst : s = t + 2) {u : HomogeneousSobolevSpace F φ s p}
    {f : HomogeneousSobolevSpace F φ t p} :
    Δ u.toDistr = f.toDistr ↔ f.rieszDeriv = -u.rieszDeriv := by
  have hblock (j : ℤ) : homogeneousLittlewoodPaleyBlock F φ j ((-u.rieszDeriv : Lp F p volume) :
      𝓢'(E, F)) = rieszDerivBlock F φ t j (Δ u.toDistr) := by
    rw [rieszDerivBlock_laplacian, ← hst, ← u.homogeneousLittlewoodPaleyBlock_rieszDeriv,
      Lp.toTemperedDistribution_neg, map_neg]
  constructor
  · intro h
    refine Lp.toTemperedDistribution_injective (eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ
      f.mem_vanishingAtLowFrequencies_rieszDeriv ?_ fun j ↦ ?_)
    · simpa only [Lp.toTemperedDistribution_neg] using
        neg_mem u.mem_vanishingAtLowFrequencies_rieszDeriv
    · rw [f.homogeneousLittlewoodPaleyBlock_rieszDeriv, hblock, h]
  · intro h
    refine eq_of_forall_rieszDerivBlock_eq φ (s := t)
      (laplacian_mem_vanishingAtLowFrequencies φ u.mem_vanishingAtLowFrequencies_toDistr)
      f.mem_vanishingAtLowFrequencies_toDistr fun j ↦ ?_
    rw [← hblock, ← h, f.homogeneousLittlewoodPaleyBlock_rieszDeriv]

/-- A solution of the Poisson equation `Δ u = f` satisfies `‖u‖ = ‖f‖`, for the norms
`‖|D|^s u‖_p` and `‖|D|^t f‖_p`, `s = t + 2`. -/
theorem norm_eq_of_laplacian_toDistr_eq (hst : s = t + 2) {u : HomogeneousSobolevSpace F φ s p}
    {f : HomogeneousSobolevSpace F φ t p} (h : Δ u.toDistr = f.toDistr) : ‖u‖ = ‖f‖ := by
  rw [← norm_rieszDeriv, ← norm_rieszDeriv, (laplacian_toDistr_eq_iff hst).1 h, norm_neg]

/-- **The Laplacian maps `\dot W^{t+2,p}` to `\dot W^{t,p}`**, for `t < n / p`, where `n` is the
dimension of `E`. -/
theorem exists_toDistr_eq_laplacian (hst : s = t + 2)
    (ht : t < Module.finrank ℝ E * p.toReal⁻¹) (u : HomogeneousSobolevSpace F φ s p) :
    ∃ f : HomogeneousSobolevSpace F φ t p, f.toDistr = Δ u.toDistr := by
  obtain ⟨f, hf, -⟩ := exists_rieszDeriv_eq ht
    (neg_mem u.rieszDeriv_mem_vanishingAtLowFrequenciesLp)
  exact ⟨f, ((laplacian_toDistr_eq_iff hst).2 hf).symm⟩

/-- **The Laplacian maps `\dot W^{t+2,p}(E; V)` to `\dot W^{t,p}(E; V)`**, for a real inner product
space `V` and `t < n / p`: the Laplacian of a real element is real. -/
theorem exists_realSubmodule_toDistr_eq_laplacian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (hst : s = t + 2)
    (ht : t < Module.finrank ℝ E * p.toReal⁻¹) (u : realSubmodule V φ s p) :
    ∃ f : realSubmodule V φ t p, f.val.toDistr = Δ u.val.toDistr := by
  obtain ⟨f, hf⟩ := exists_toDistr_eq_laplacian hst ht u.val
  refine ⟨⟨f, mem_realSubmodule_iff_rieszDeriv.2 ?_⟩, hf⟩
  rw [(laplacian_toDistr_eq_iff hst).1 hf.symm]
  filter_upwards [mem_realSubmodule_iff_rieszDeriv.1 u.property,
    Lp.coeFn_neg u.val.rieszDeriv] with x h₁ h₂
  rw [h₂, Pi.neg_apply, map_neg, h₁]

/-- **The Poisson equation in the homogeneous Sobolev spaces.** For `s = t + 2 < n / p`, where `n`
is the dimension of `E`, every `f ∈ \dot W^{t,p}` is the Laplacian of exactly one
`u ∈ \dot W^{s,p}`. -/
theorem existsUnique_laplacian_toDistr_eq (hst : s = t + 2)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹) (f : HomogeneousSobolevSpace F φ t p) :
    ∃! u : HomogeneousSobolevSpace F φ s p, Δ u.toDistr = f.toDistr := by
  obtain ⟨u, hu, -⟩ := exists_rieszDeriv_eq hs
    (neg_mem f.rieszDeriv_mem_vanishingAtLowFrequenciesLp)
  refine ⟨u, (laplacian_toDistr_eq_iff hst).2 (by rw [hu, neg_neg]), fun v hv ↦ ?_⟩
  rw [← rieszDeriv_inj, hu, (laplacian_toDistr_eq_iff hst).1 hv, neg_neg]

end TauCeti.HomogeneousSobolevSpace
