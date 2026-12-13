/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Triad.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Vanishing
import TauCeti.Topology.Separation.Hausdorff

/-!
# Openness of the space of triad functions

On a compact manifold with boundary split into `V₀` and `V₁`, fix the values `0` on `V₀`
and `1` on `V₁`. Among smooth functions with those values, the triad functions form an
open set in the weak Whitney topology (`TauCeti.isOpen_setOf_isTriadFunction`). This lets
one perturb functions with the prescribed boundary values without losing the exact end fibres.

The key is a criterion purely in terms of critical values: they must all lie in `(0, 1)`.
Indeed, a function escaping `[0, 1]` would attain an extremum in the interior, and once the
range is in `[0, 1]` any extra point of either end fibre would itself be an interior extremum.
Conversely, no critical point of a triad function lies on either end. Thus one can use
openness of conditions on the zeros of the differential, without choosing a collar.
-/

public section

open Set
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {V₀ V₁ : Set M} {f : M → ℝ}

/-- If both ends lie in the boundary, every critical value of a triad function is strictly
between `0` and `1`. -/
theorem IsTriadFunction.mapsTo_criticalPoints_Ioo (hf : IsTriadFunction I V₀ V₁ f)
    (hV : V₀ ∪ V₁ ⊆ I.boundary M) : MapsTo f (criticalPoints I f) (Ioo 0 1) := by
  intro x hx
  have h : x ∉ V₀ ∪ V₁ := fun h ↦ hf.notMem_criticalPoints (hV h) hx
  exact ⟨(hf.nonneg x).lt_of_ne fun e ↦ h (.inl (hf.apply_eq_zero_iff.mp e.symm)),
    (hf.le_one x).lt_of_ne fun e ↦ h (.inr (hf.apply_eq_one_iff.mp e))⟩

/-- On a compact manifold with the prescribed boundary values, being a triad function is
equivalent to having all critical values in `(0, 1)`. Either end may be empty. -/
theorem isTriadFunction_iff_mapsTo_criticalPoints_Ioo [CompactSpace M]
    (hV : I.boundary M = V₀ ∪ V₁) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h₀ : ∀ x ∈ V₀, f x = 0) (h₁ : ∀ x ∈ V₁, f x = 1) :
    IsTriadFunction I V₀ V₁ f ↔ MapsTo f (criticalPoints I f) (Ioo 0 1) := by
  refine ⟨fun h ↦ h.mapsTo_criticalPoints_Ioo hV.ge, fun hc ↦ ?_⟩
  have hb (x : M) (hx : x ∈ I.boundary M) : f x = 0 ∨ f x = 1 :=
    (hV.le hx).imp (h₀ x) (h₁ x)
  -- Global extrema occur on the boundary or at critical points.
  have hbound (x : M) (hx : IsExtrOn f univ x) : f x ∈ Icc 0 1 := by
    rcases I.isInteriorPoint_or_isBoundaryPoint x with hi | h
    · exact Ioo_subset_Icc_self (hc (hx.mem_criticalPoints hi))
    rcases hb x h with e | e <;> simp [e]
  have hr (x : M) : f x ∈ Icc 0 1 := by
    have hne : (univ : Set M).Nonempty := ⟨x, mem_univ x⟩
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn hne hf.continuous.continuousOn
    obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn hne hf.continuous.continuousOn
    exact ⟨(hbound a (.inl ha)).1.trans (ha (mem_univ x)),
      (hb (mem_univ x)).trans (hbound b (.inr hb)).2⟩
  refine ⟨hf, hr, ?_, ?_, disjoint_left.mpr fun x hx h ↦ ?_⟩
  · ext x
    refine ⟨fun (e : f x = 0) ↦ ?_, h₀ x⟩
    have hmin : IsMinOn f univ x := fun y _ ↦ e.le.trans (hr y).1
    rcases I.isInteriorPoint_or_isBoundaryPoint x with hi | h
    · exact ((hc (hmin.mem_criticalPoints hi)).1.ne e.symm).elim
    exact (hV.le h).resolve_right fun hx ↦ zero_ne_one (e.symm.trans (h₁ x hx))
  · ext x
    refine ⟨fun (e : f x = 1) ↦ ?_, h₁ x⟩
    have hmax : IsMaxOn f univ x := fun y _ ↦ (hr y).2.trans e.ge
    rcases I.isInteriorPoint_or_isBoundaryPoint x with hi | h
    · exact ((hc (hmax.mem_criticalPoints hi)).2.ne e).elim
    exact (hV.le h).resolve_left fun hx ↦ one_ne_zero (e.symm.trans (h₀ x hx))
  · exact (hb x h).elim (hc hx).1.ne' (hc hx).2.ne

/-- Prescribing `0` on `V₀` and `1` on `V₁` cuts out a closed subspace of `C^n` functions
in the weak Whitney topology. -/
theorem isClosed_setOf_triadBoundaryValues {n : ℕ∞ω} [IsManifold I n M] :
    IsClosed {f : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ | (∀ x ∈ V₀, f x = 0) ∧ (∀ x ∈ V₁, f x = 1)} := by
  have h (V : Set M) (a : ℝ) : IsClosed {f : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ | ∀ x ∈ V, f x = a} :=
    isClosed_forall₂_eq (κ := fun x ↦ x ∈ V)
      (f := fun x _ (f : C^n⟮I, M; 𝓘(ℝ), ℝ⟯) ↦ f x) (g := fun _ _ _ ↦ a)
      (fun x _ ↦ ContMDiffMap.continuous_eval_const_manifoldWeakWhitney x)
      (fun _ _ ↦ continuous_const)
  exact (h V₀ 0).inter (h V₁ 1)

/-- **Relative openness of triad functions.** In the closed subspace of smooth functions with
fixed boundary values, the triad functions form a weak Whitney open set. -/
theorem isOpen_setOf_isTriadFunction [IsManifold I ∞ M] [LocallyCompactSpace E] [CompactSpace M]
    (hV : I.boundary M = V₀ ∪ V₁) :
    IsOpen {f : {g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ // (∀ x ∈ V₀, g x = 0) ∧ (∀ x ∈ V₁, g x = 1)} |
      IsTriadFunction I V₀ V₁ f.val} := by
  have ho := ContMDiffMap.isOpen_setOf_forall_mfderiv_eq_zero_imp
    (I := I) (J := 𝓘(ℝ)) (n := ∞) (by simp) (isCompact_univ (X := M))
    ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage continuous_snd)
  refine isOpen_induced_iff.mpr ⟨_, ho, ?_⟩
  ext f
  simp only [mem_ofPred_eq, mem_preimage, mem_univ, forall_true_left,
    isTriadFunction_iff_mapsTo_criticalPoints_Ioo hV f.val.contMDiff f.property.1 f.property.2,
    MapsTo, mem_criticalPoints_iff_mfderiv_eq_zero]

end TauCeti
