/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Basic
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Perturbation
public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Generic.Basic

/-!
# Morse–Smale perturbations in every neighbourhood of zero among test functions

Let `f` be a `C^r` function on a finite-dimensional real inner product space `E`, with
`r ≥ dim E + 2`, whose gradient is globally Lipschitz, whose critical points are nondegenerate and
finite in number, and whose sublevel sets are compact. Every neighbourhood of `0` in the space
`𝓓^{r}(E, ℝ)` of compactly supported `C^r` functions, with its canonical LF topology
(`TestFunction`), contains a function `g` such that `f + g` is Morse–Smale, has the same critical
points as `f`, all nondegenerate, and has Lipschitz gradient
(`TauCeti.frequently_isMorseSmale_add`). For `r = ∞` this is the statement that `f` has
Morse–Smale perturbations arbitrarily close to `0` in the `C^∞` topology of compactly supported
smooth functions.

This is a consequence of `TauCeti.exists_isMorseSmale_perturb`, which gives one finite family `h`
of admissible `C^r` perturbations and parameters `s` arbitrarily close to `0` for which
`f + ∑ sᵢ hᵢ` is Morse–Smale: the map `s ↦ ∑ sᵢ hᵢ` from the finite-dimensional parameter space to
`𝓓^{r}(E, ℝ)` is continuous and vanishes at `0`, so the preimage of a neighbourhood of `0` contains
a ball around `0`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Theorem 2.2.5 (the Smale condition is generic).
-/

public section

open Set Filter Topology Module TopologicalSpace
open scoped Gradient NNReal Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {K : ℝ≥0}

/-- **Morse–Smale perturbations in every neighbourhood of `0` among test functions.** Let `f` be a
`C^r` function on a finite-dimensional real inner product space `E`, with `r ≥ dim E + 2`, whose
gradient is globally Lipschitz, whose critical points are nondegenerate and finite in number, and
whose sublevel sets are compact. Then every neighbourhood of `0` in the space `𝓓^{r}(E, ℝ)` of
compactly supported `C^r` functions contains an admissible perturbation `g` of `f` such that
`f + g` has the same critical points as `f`, all of them nondegenerate, has Lipschitz gradient, and
satisfies the Morse–Smale condition. For `r = ∞` the neighbourhoods are those of the `C^∞`
topology of compactly supported smooth functions. -/
theorem frequently_isMorseSmale_add {r : ℕ∞}
    (hr : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ r) (hfs : ContDiff ℝ r f) (hf : LipschitzWith K (∇ f))
    (hM : HasNondegenerateCriticalPointsOn f univ)
    (hcompact : ∀ c : ℝ, IsCompact {z | f z ≤ c}) (hfin : {x | fderiv ℝ f x = 0}.Finite) :
    ∃ᶠ g : 𝓓^{r}((⊤ : Opens E), ℝ) in 𝓝 0, IsAdmissiblePerturbation f g ∧
      (∀ x, fderiv ℝ (f + ⇑g) x = 0 ↔ fderiv ℝ f x = 0) ∧
      (∀ x, IsNondegenerateCriticalPoint (f + ⇑g) x ↔ IsNondegenerateCriticalPoint f x) ∧
      (∃ K' : ℝ≥0, LipschitzWith K' (∇ (f + ⇑g))) ∧
      ∀ ⦃K' : ℝ≥0⦄ (hf' : LipschitzWith K' (∇ (f + ⇑g))), IsMorseSmale (f + ⇑g) hf' := by
  obtain ⟨ι, _, h, hha, hhr, hsmall⟩ := exists_isMorseSmale_perturb hr hfs hf hM hcompact hfin
  -- The members of the family as test functions, and the parameter map `s ↦ ∑ sᵢ hᵢ`, which is
  -- continuous, vanishes at `0` and gives the perturbation `f + ∑ sᵢ hᵢ`.
  let φ : ι → 𝓓^{r}((⊤ : Opens E), ℝ) := fun i ↦ ⟨h i, hhr i, (hha i).hasCompactSupport, by simp⟩
  let G : EuclideanSpace ℝ ι → 𝓓^{r}((⊤ : Opens E), ℝ) := fun s ↦ ∑ i, s i • φ i
  have hG : Continuous G := continuous_finsetSum _ fun i _ ↦
    (EuclideanSpace.proj i).continuous.smul continuous_const
  have hG0 : G 0 = 0 := by simp [G]
  have hGapp : ∀ s y, G s y = ∑ i, s i * h i y := fun s y ↦ by simp [G, φ]
  have hGs : ∀ s, perturb f h s = f + G s := fun s ↦ by
    ext y
    simp [hGapp, perturb_apply]
  have hr2 : (2 : ℕ∞) ≤ r := le_trans (by exact_mod_cast Nat.le_add_left 2 _) hr
  have hd : Differentiable ℝ f :=
    (hfs.of_le (WithTop.coe_le_coe.2 hr2)).differentiable two_ne_zero
  refine frequently_iff.2 fun {U} hU ↦ ?_
  -- A ball of parameters is mapped into `U`; it contains a good parameter.
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.1 (hG.continuousAt.preimage_mem_nhds (hG0.symm ▸ hU))
  obtain ⟨s, hs, hcrit, hnd, hms⟩ := hsmall ε hε
  refine ⟨G s, hball (mem_ball_zero_iff.2 hs), ⟨(G s).contDiff.of_le (WithTop.coe_le_coe.2 hr2),
    (G s).hasCompactSupport, ?_⟩, ?_⟩
  · -- The perturbation vanishes near each critical point of `f`.
    refine Set.disjoint_right.2 fun x hx hmem ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hmem
    filter_upwards [perturb_eventuallyEq_of_fderiv_eq_zero hha s hx] with y hy
    simpa [hGapp] using hy
  · rw [← hGs s]
    exact ⟨hcrit, hnd, exists_lipschitzWith_gradient_perturb hd hf (fun i ↦ (hha i).contDiff)
      (fun i ↦ (hha i).hasCompactSupport) s, hms⟩

end TauCeti
