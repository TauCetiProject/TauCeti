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
* `TauCeti.resolvent_freeHamiltonian_neg_one`: for `H₀ = -Δ`, `(H₀ + 1)⁻¹ = (1 - Δ)⁻¹`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Section 7.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory
open scoped FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {m c : ℝ}

/-- The resolvent `(c - Δ)⁻¹` is a left inverse of `c - Δ = c + 2m H₀` on the domain of
`H₀ = -Δ / (2m)`. -/
theorem laplacianResolventCLM_smul_add_smul_freeHamiltonian (hm : m ≠ 0) (hc : 0 < c)
    (u : (freeHamiltonian (E := E) F m).domain) :
    Lp.laplacianResolventCLM F hc
      ((c : ℂ) • (u : Lp F 2 (volume : Measure E)) + (2 * m : ℂ) • freeHamiltonian F m u) = u := by
  refine (Lp.fourierTransformₗᵢ E F).injective (Lp.ext ?_)
  rw [Lp.fourierTransformₗᵢ_apply, Lp.fourierTransformₗᵢ_apply]
  refine (Lp.coeFn_fourier_laplacianResolventCLM hc _).trans ?_
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, FourierTransform.fourier_smul]
  filter_upwards [Lp.coeFn_add ((c : ℂ) • 𝓕 (u : Lp F 2 (volume : Measure E)))
      ((2 * m : ℂ) • 𝓕 (freeHamiltonian F m u)),
    Lp.coeFn_smul (c : ℂ) (𝓕 (u : Lp F 2 (volume : Measure E))),
    Lp.coeFn_smul (2 * m : ℂ) (𝓕 (freeHamiltonian F m u)),
    coeFn_fourier_freeHamiltonian u] with ξ h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄, smul_smul, ← add_smul, smul_smul]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hne : (c + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < c + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2).ne'
  rw [laplacianResolventSymbol_apply]
  convert one_smul ℂ _
  push_cast
  field_simp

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
    rw [smul_neg, neg_smul, neg_neg, smul_smul]
    push_cast
    rw [mul_comm (c : ℂ)]
  · obtain ⟨u, hu, hAu⟩ := (LinearPMap.mem_graph_iff _).1 hp
    have h := laplacianResolventCLM_smul_add_smul_freeHamiltonian hm.ne'
      (by positivity : 0 < 2 * m * c) u
    rw [← hu, ← hAu]
    refine Eq.trans ?_ h
    rw [FunLike.coe_smul, Pi.smul_apply, ← map_smul]
    congr 1
    simp only [smul_sub, smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul_neg]
    rw [neg_smul, sub_neg_eq_add]

/-- **The resolvent `(H₀ + 1)⁻¹` of `H₀ = -Δ`** is `(1 - Δ)⁻¹`; the resolvent of a partial linear
map `A` at `z` is `(z - A)⁻¹`, whence the sign. -/
theorem resolvent_freeHamiltonian_neg_one :
    (freeHamiltonian (E := E) F (1 / 2)).resolvent (-1) =
      -Lp.laplacianResolventCLM F one_pos := by
  have h := isResolventAt_freeHamiltonian (E := E) (F := F) one_half_pos one_pos
  have h₁ {a : ℝ} (ha : 0 < a) (h : a = 1) : Lp.laplacianResolventCLM (E := E) F ha =
      Lp.laplacianResolventCLM F one_pos := by
    subst h
    rfl
  rw [← Complex.ofReal_one, LinearPMap.resolvent_eq_of_isResolventAt h, h₁ _ (by norm_num),
    show -(2 * ((1 / 2 : ℝ) : ℂ)) = -1 by norm_num]
  ext1 u
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_neg, Pi.neg_apply, neg_smul, one_smul]

end TauCeti
