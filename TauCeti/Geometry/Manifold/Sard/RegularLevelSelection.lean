/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.MeasureTheory.Function.Jacobian.ImageBound

/-!
# Selection of transverse regular levels

Let `f` be a real function on a manifold `M` that is `C^n` at each point of a given set of interior
points, with `n` at least `max 1 (dim M)`. Let countably many side curves be given, with `f`
differentiable along each of them within its parameter set. Then almost every level of `f` is
regular on the given set and is crossed transversely by each side: the derivative of `f` along the
curve is nonzero wherever the curve meets the level
(`TauCeti.Manifold.ae_regularLevel_transverse`). The side derivatives are taken within the given
parameter sets, so endpoints can use one-sided derivatives.

So in any set of levels of nonzero finite measure there is such a level, outside a prescribed
null set of values, whose cost is at most the mean cost over that set
(`TauCeti.Manifold.exists_regularLevel_le_setLAverage`).

These are the levels needed to integrate over the sublevels of a function that is smooth on
finitely or countably many pieces, such as a maximum of smooth functions: the sides are the
interfaces between the pieces and the excluded values are those at the corners.
-/

public section

open Function Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [LindelofSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  [IsManifold I n M] {f : M → ℝ} {D : Set M} {J : Type*} [Countable J]

/-- Let `f` be `C^n` at each point of a set of interior points, with `n` at least `max 1 (dim M)`,
and differentiable along each of countably many sides. Then almost every level is regular on the
given set and has nonzero side derivatives at all intersections with the sides. The derivatives
are taken within the side parameter sets, including their endpoints. -/
theorem ae_regularLevel_transverse
    (hn : ((Module.finrank ℝ E - 1 + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hf : ∀ x ∈ D, ContMDiffAt I 𝓘(ℝ) n f x)
    (hDi : ∀ x ∈ D, I.IsInteriorPoint x)
    (γ : J → ℝ → M) (S : J → Set ℝ) {γ' : J → ℝ → ℝ}
    (hγ : ∀ i s, s ∈ S i → HasDerivWithinAt (f ∘ γ i) (γ' i s) (S i) s) :
    ∀ᵐ t, (∀ x ∈ D, f x = t → IsRegularPoint I 𝓘(ℝ) f x) ∧
      ∀ i s, s ∈ S i → f (γ i s) = t → γ' i s ≠ 0 := by
  let C := f '' {x ∈ D | ¬ IsRegularPoint I 𝓘(ℝ) f x}
  let C' (i : J) := (f ∘ γ i) '' {s ∈ S i | γ' i s = 0}
  have hC : volume C = 0 := by
    apply (isNullSet_modelWithCornersSelf_iff volume).mp
    refine isNullSet_image_of_not_isRegularPoint_of_isInteriorPoint ?_
      (fun x hx ↦ hf x hx.1) (fun _ hx ↦ hx.2) (fun x hx ↦ hDi x hx.1)
    simpa only [Module.finrank_self] using hn
  have hC' (i : J) : volume (C' i) = 0 :=
    volume_image_eq_zero_of_ae_deriv_eq_zero
      (fun s hs ↦ (hγ i s hs.1).mono (fun _ hx ↦ hx.1))
      (ae_of_all _ fun _ hs ↦ hs.2)
  let N := C ∪ ⋃ i, C' i
  have hN : volume N = 0 :=
    measure_union_null hC (measure_iUnion_null_iff.mpr hC')
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with t htN
  constructor
  · intro x hx hxt
    exact Classical.byContradiction fun hxC ↦ htN (Or.inl ⟨x, ⟨hx, hxC⟩, hxt⟩)
  · intro i s hs hst hsC
    exact htN (Or.inr (mem_iUnion.mpr ⟨i, s, ⟨hs, hsC⟩, hst⟩))

/-- Let `f` be `C^n` at each point of a set of interior points, with `n` at least `max 1 (dim M)`,
and differentiable along each of countably many sides. In a set of levels of nonzero finite
measure, a level that is regular on the given set and lies outside a prescribed null set can be
chosen so that an a.e.-measurable cost is at most its mean over the set of levels. At every
intersection with a side, the given derivative of the side restriction within its parameter set is
nonzero. -/
theorem exists_regularLevel_le_setLAverage {g : ℝ → ℝ≥0∞} {T : Set ℝ}
    (hT₀ : volume T ≠ 0) (hT : volume T ≠ ⊤) (hg : AEMeasurable g (volume.restrict T))
    (hn : ((Module.finrank ℝ E - 1 + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hf : ∀ x ∈ D, ContMDiffAt I 𝓘(ℝ) n f x)
    (hDi : ∀ x ∈ D, I.IsInteriorPoint x)
    (γ : J → ℝ → M) (S : J → Set ℝ) {γ' : J → ℝ → ℝ}
    (hγ : ∀ i s, s ∈ S i → HasDerivWithinAt (f ∘ γ i) (γ' i s) (S i) s)
    {B : Set ℝ} (hB : volume B = 0) :
    ∃ t ∈ T, t ∉ B ∧ (∀ x ∈ D, f x = t → IsRegularPoint I 𝓘(ℝ) f x) ∧
      (∀ i s, s ∈ S i → f (γ i s) = t → γ' i s ≠ 0) ∧
      g t ≤ ⨍⁻ y in T, g y := by
  obtain ⟨t, ⟨ht, htlen⟩, htB, htreg, htγ⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (measure_le_setLAverage_pos hT₀ hT hg).ne'
      (ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.mp hB).and
        (ae_regularLevel_transverse hn hf hDi γ S hγ)))
  exact ⟨t, ht, htB, htreg, htγ, htlen⟩

end TauCeti.Manifold
