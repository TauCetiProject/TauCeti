/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Laplacian.Resolvent
public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.Basic

/-!
# The resolvent of the free Hamiltonian

The free Hamiltonian `H₀ = -Δ / (2m)` on `L²(E; F)` (`TauCeti.freeHamiltonian`) and the resolvent
`(c - Δ)⁻¹` of the Laplacian (`MeasureTheory.Lp.laplacianResolventCLM`), for `c > 0`, are both given
by their symbols on the Fourier side. This file identifies the second as an inverse of
`c - Δ = c + 2m H₀`, and so computes the resolvent of `H₀` at every negative point when `m > 0`.

## Main results

* `TauCeti.laplacianResolventCLM_smul_add_smul_freeHamiltonian`,
  `TauCeti.laplacianResolventCLM_mem_graph_freeHamiltonian`: `(c - Δ)⁻¹` is a left and a right
  inverse of `c + 2m H₀`, for `m ≠ 0`.
* `TauCeti.isResolventAt_freeHamiltonian`: `(-c - H₀)⁻¹ = -2m (2mc - Δ)⁻¹` for `m > 0`.
* `TauCeti.resolvent_freeHamiltonian_neg`, `TauCeti.resolvent_freeHamiltonian_neg_one`: for
  `H₀ = -Δ`, `(H₀ + c)⁻¹ = (c - Δ)⁻¹` for `c > 0`, in particular `(H₀ + 1)⁻¹ = (1 - Δ)⁻¹`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Section 7.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory
open scoped SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {m c : ℝ}

/-- The resolvent `(c - Δ)⁻¹` is a left inverse of `c - Δ = c + 2m H₀` on the domain of
`H₀ = -Δ / (2m)`. -/
theorem laplacianResolventCLM_smul_add_smul_freeHamiltonian (hm : m ≠ 0) (hc : 0 < c)
    (u : (freeHamiltonian (E := E) F m).domain) :
    Lp.laplacianResolventCLM F hc
      ((c : ℂ) • (u : Lp F 2 (volume : Measure E)) + (2 * m : ℂ) • freeHamiltonian F m u) = u := by
  apply Lp.toTemperedDistribution_injective
  beta_reduce
  rw [← Lp.laplacianResolvent_toTemperedDistribution_eq hc]
  convert TemperedDistribution.laplacianResolvent_neg_laplacian_add_smul hc
    ((u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) using 2
  rw [laplacian_toTemperedDistribution_eq_freeHamiltonian hm u, Lp.toTemperedDistribution_add,
    Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_smul,
    Lp.toTemperedDistribution_smul, Complex.coe_smul]
  module

/-- The resolvent `(c - Δ)⁻¹` maps `L²` into the domain of `H₀ = -Δ / (2m)`, with
`2m H₀ (c - Δ)⁻¹ = 1 - c (c - Δ)⁻¹`. -/
theorem laplacianResolventCLM_mem_graph_freeHamiltonian (hm : m ≠ 0) (hc : 0 < c)
    (u : Lp F 2 (volume : Measure E)) :
    (Lp.laplacianResolventCLM F hc u,
      (2 * m : ℂ)⁻¹ • (u - (c : ℂ) • Lp.laplacianResolventCLM F hc u)) ∈
        (freeHamiltonian F m).graph := by
  have hm' : (2 * m : ℂ) ≠ 0 := by simpa using hm
  rw [mem_graph_freeHamiltonian_iff_laplacian hm, Lp.laplacian_laplacianResolventCLM_apply,
    neg_smul, smul_inv_smul₀ hm', neg_sub]
  congr 1
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
    Lp.smul_laplacianResolventCLM_apply_sub_laplacianMulResolventCLM_apply hc u]

/-- **The resolvent of the free Hamiltonian at a negative point**: for `H₀ = -Δ / (2m)` with
`m > 0`, `(-c - H₀)⁻¹ = -2m (2mc - Δ)⁻¹`. -/
theorem isResolventAt_freeHamiltonian (hm : 0 < m) (hc : 0 < c) :
    LinearPMap.IsResolventAt (freeHamiltonian (E := E) F m) (-c : ℂ)
      (-(2 * m : ℂ) • Lp.laplacianResolventCLM F (by positivity : 0 < 2 * m * c)) := by
  have hm' : (2 * m : ℂ) ≠ 0 := by simpa using hm.ne'
  refine LinearPMap.isResolventAt_iff_forall_mem_graph.2 ⟨fun u ↦ ?_, fun p hp ↦ ?_⟩
  · have h := (freeHamiltonian F m).graph.smul_mem (-(2 * m : ℂ))
      (laplacianResolventCLM_mem_graph_freeHamiltonian hm.ne' (by positivity : 0 < 2 * m * c) u)
    rw [Prod.smul_mk, neg_smul, neg_smul, smul_inv_smul₀ hm', neg_sub] at h
    rw [FunLike.coe_smul, Pi.smul_apply, neg_smul]
    convert h using 2
    push_cast
    module
  · obtain ⟨u, hu, hAu⟩ := (LinearPMap.mem_graph_iff _).1 hp
    have h := laplacianResolventCLM_smul_add_smul_freeHamiltonian hm.ne'
      (by positivity : 0 < 2 * m * c) u
    rw [← hu, ← hAu]
    refine Eq.trans ?_ h
    rw [FunLike.coe_smul, Pi.smul_apply, ← map_smul]
    congr 1
    push_cast
    module

/-- **The resolvent of `H₀ = -Δ` at a negative point** `-c` is `-(c - Δ)⁻¹`; the resolvent of a
partial linear map `A` at `z` is `(z - A)⁻¹`, whence the sign. This is
`TauCeti.isResolventAt_freeHamiltonian` at mass `1/2`. -/
theorem resolvent_freeHamiltonian_neg (hc : 0 < c) :
    (freeHamiltonian (E := E) F (1 / 2)).resolvent (-c) = -Lp.laplacianResolventCLM F hc := by
  rw [LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_freeHamiltonian one_half_pos hc)]
  ext1 u
  simp

/-- **The resolvent `(H₀ + 1)⁻¹` of `H₀ = -Δ`** is `(1 - Δ)⁻¹`, the case `c = 1` of
`TauCeti.resolvent_freeHamiltonian_neg`. -/
theorem resolvent_freeHamiltonian_neg_one :
    (freeHamiltonian (E := E) F (1 / 2)).resolvent (-1) =
      -Lp.laplacianResolventCLM F one_pos := by
  simpa using resolvent_freeHamiltonian_neg (E := E) (F := F) one_pos

end TauCeti
