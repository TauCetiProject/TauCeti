/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Morse.Generic.Relative
import TauCeti.Geometry.Manifold.RegularValue.Open

/-!
# Finite CW type of a regular sublevel

A closed sublevel at a regular value of a smooth real function on a compact boundaryless
manifold has finite CW type. Relative Morse approximation fixes the function near the level.
Uniform closeness preserves the sublevel away from the level. Its finite CW model is then the
Morse sublevel model built upwards from the empty sublevel below the minimum.
-/

public section

open Filter Set
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

universe u

variable {E H : Type*} {M : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private theorem sublevel_sign_of_dist_lt {a b c ε : ℝ}
    (hfar : ε < |a - c|) (hnear : |b - a| < ε) :
    (b ≤ c ↔ a ≤ c) ∧ b ≠ c := by
  rw [abs_lt] at hnear
  rcases le_or_gt a c with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at hfar
    have hb : b < c := by linarith
    exact ⟨iff_of_true hb.le h, hb.ne⟩
  · rw [abs_of_pos (sub_pos.2 h)] at hfar
    have hb : c < b := by linarith
    exact ⟨iff_of_false hb.not_ge h.not_ge, hb.ne'⟩

private theorem exists_isMorse_same_sublevel (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) f c) :
    ∃ g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsMorse I g ∧ IsRegularValue I 𝓘(ℝ) g c ∧
      {x : M | g x ≤ c} = {x : M | f x ≤ c} := by
  have hOpen := isOpen_setOf_isRegularValue_of_isClosedMap f.contMDiff (by simp)
    f.contMDiff.continuous.isClosedMap
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOpen c hc
  let ε := r / 2
  have hε : 0 < ε := by positivity
  let C : Set M := f ⁻¹' Metric.closedBall c ε
  have hC : IsClosed C := Metric.isClosed_closedBall.preimage f.contMDiff.continuous
  have hregular (x : M) (hx : x ∈ C) : IsRegularPoint I 𝓘(ℝ) f x :=
    (hball (Metric.closedBall_subset_ball (by dsimp [ε]; linarith) hx)).isRegularPoint rfl
  have hMorse : IsMorseOn I f (univ ∩ C) :=
    isMorseOn_iff_criticalPoints.2 ⟨f.contMDiff.contMDiffOn, fun x hx h ↦ False.elim
      ((isRegularPoint_iff_mvfderiv_ne_zero.1 (hregular x hx.2)) (mem_criticalPoints.1 h))⟩
  have hClose := ContMDiffMap.eventually_forall_dist_lt f (K := univ) isCompact_univ
    (δ := fun _ ↦ ε) continuous_const fun _ _ ↦ hε
  obtain ⟨g, hg, hMorseG, -, hsupp⟩ :=
    f.exists_isMorseOn_hasCompactSupport_sub_compl isCompact_univ hC hMorse hClose
  have hSame (x : M) (hx : x ∈ C) : (g : M → ℝ) =ᶠ[𝓝 x] (f : M → ℝ) :=
    (notMem_tsupport_iff_eventuallyEq.1 (fun h ↦ (hsupp h) hx)).mono fun _ h ↦ sub_eq_zero.1 h
  have hOutside (x : M) (hx : x ∉ C) : (g x ≤ c ↔ f x ≤ c) ∧ g x ≠ c := by
    have hfar : ε < |f x - c| := lt_of_not_ge fun h ↦ hx (by
      change dist (f x) c ≤ ε
      rwa [Real.dist_eq])
    exact sublevel_sign_of_dist_lt hfar (by simpa only [Real.dist_eq] using hg x (mem_univ x))
  refine ⟨g, isMorseOn_univ.1 hMorseG, isRegularValue_iff.2 fun x hx ↦ ?_, ?_⟩
  · have hxC : x ∈ C := by
      by_contra h
      exact (hOutside x h).2 hx
    have h := hSame x hxC
    exact (hc.isRegularPoint (h.eq_of_nhds.symm.trans hx)).congr_of_eventuallyEq h
  · ext x
    change g x ≤ c ↔ f x ≤ c
    by_cases hx : x ∈ C
    · rw [(hSame x hx).eq_of_nhds]
    · exact (hOutside x hx).1

private theorem IsMorse.finiteCWType_regularSublevel {g : M → ℝ} (hg : IsMorse I g) {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) g c) : FiniteCWType {x : M | g x ≤ c} := by
  obtain ⟨l, hl⟩ := (isCompact_range hg.contMDiff.continuous).bddBelow
  let a := min (l - 1) c
  have hal (x : M) : a < g x := by
    have hx : l ≤ g x := hl (mem_range_self x)
    linarith [min_le_left (l - 1) c]
  have ha : IsRegularValue I 𝓘(ℝ) g a :=
    isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (hal x).ne' hx
  have : IsEmpty {x : M | g x ≤ a} := ⟨fun x ↦ (hal x).not_ge x.property⟩
  obtain ⟨W, _, _, _, _, ⟨e⟩, -⟩ := hg.exists_cwComplex_homotopyEquiv_sublevel
    (min_le_right (l - 1) c) (isClosed_Icc.preimage hg.contMDiff.continuous).isCompact ha hc
    PEmpty.{u + 1} Homeomorph.empty.toHomotopyEquiv
  exact (e.symm.trans (Homeomorph.Set.univ W).symm.toHomotopyEquiv).finiteCWType

/-- The closed sublevel of a smooth real function on a compact boundaryless manifold, at any
regular value, has finite CW type. -/
theorem FiniteCWType.of_regularSublevel {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ} (hc : IsRegularValue I 𝓘(ℝ) f c) :
    FiniteCWType {x : M | f x ≤ c} := by
  obtain ⟨g, hg, hgc, heq⟩ := exists_isMorse_same_sublevel ⟨f, hf⟩ hc
  have := hg.finiteCWType_regularSublevel hgc
  exact (Homeomorph.setCongr heq.symm).finiteCWType

end TauCeti
