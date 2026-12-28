/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Global
import TauCeti.Geometry.Manifold.SmoothIsotopy.Velocity.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Moving a manifold along a smooth path

Let `N` be a Hausdorff, σ-compact smooth manifold without boundary, modelled on a
finite-dimensional space, and let `γ : ℝ → N` be a smooth path which is constant near `-∞` and
near `+∞`. The velocity of `γ` extends to a compactly supported time-dependent vector field on
`N` (`TauCeti.exists_velocityField`), a special case of the velocity extension
`TauCeti.exists_ambientVelocityField` for the motion of a point. Its flow is a smooth family of
diffeomorphisms of `N`, stationary near `±∞`, which moves the starting point of `γ` along `γ`
(`TauCeti.exists_homeomorph_apply_mk_eq`).

This transports objects attached to the starting point, such as a chart, along the path; it is how
the tubes of `TauCeti.Geometry.Manifold.Sobolev.Path.Tube` are built.

## Main results

* `TauCeti.exists_velocityField`: a smooth path constant near `±∞` is an integral curve of a
  compactly supported time-dependent vector field vanishing near `±∞`.
* `TauCeti.exists_homeomorph_apply_mk_eq`: the motion of `N` along such a path.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, §1.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N]

/-- **A smooth path constant near `±∞` is an integral curve.** In a Hausdorff, σ-compact smooth
manifold without boundary, modelled on a finite-dimensional space, a smooth path `γ` which is
constant for `s ≤ a` and for `s ≥ b` is an integral curve of a smooth time-dependent vector field
`X`, supported in a fixed compact set and vanishing for `s ≤ a - 1` and for `s ≥ b + 1`. -/
theorem exists_velocityField {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) {a b : ℝ}
    (ha : ∀ s ≤ a, γ s = γ a) (hb : ∀ s, b ≤ s → γ s = γ b) :
    ∃ X : ℝ → (n : N) → TangentSpace J n, ∃ K : Set N, IsCompact K ∧ (∀ s, ∀ n ∉ K, X s n = 0) ∧
      (∀ s, s ≤ a - 1 ∨ b + 1 ≤ s → ∀ n, X s n = 0) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent ∞
        (fun p : ℝ × N ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle J N)) ∧
      ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) J γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s))) := by
  -- The velocity of the motion of a single point, extended to the manifold.
  obtain ⟨X, K, hK, hXK, hX, hXγ⟩ := exists_ambientVelocityField (I := 𝓘(ℝ, PUnit.{1})) (J := J)
    (M := PUnit.{1}) (n := ⊤) (m := ⊤) (G := fun z : ℝ × PUnit ↦ γ z.1) (hγ.comp contMDiff_fst)
    (fun t ↦ ⟨(contMDiff_const (c := γ t)).isImmersion_of_injective_mfderiv (by simp)
      fun _ u v _ ↦ Subsingleton.elim (α := PUnit) u v, .of_subsingleton _⟩)
    (A := univ) isCompact_univ (a := a) (b := b) (fun t ht _ _ ↦ ha t ht) (fun t ht _ _ ↦ hb t ht)
    (by simp)
  -- Cut it off in time; the velocity of the path vanishes where the cutoff differs from one.
  set χ : ℝ → ℝ := fun s ↦ Real.smoothTransition (s - (a - 1)) * Real.smoothTransition (b + 1 - s)
  have hχ : ContDiff ℝ ∞ χ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  refine ⟨fun s n ↦ χ s • X s n, K, hK,
    fun s n hn ↦ (congrArg (χ s • ·) (hXK s n hn)).trans (smul_zero _),
    fun s hs n ↦ ?_, (hχ.contMDiff.comp contMDiff_fst).smul_totalSpace hX, fun s ↦ ?_⟩
  · have : χ s = 0 := by
      rcases hs with hs | hs
      · simp [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]
      · simp [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]
    exact (congrArg (· • X s n) this).trans (zero_smul ℝ _)
  · have hs := hXγ s PUnit.unit (mem_univ _)
    suffices h : X s (γ s) = χ s • X s (γ s) from
      hs.congr_mfderiv (congrArg (fun w : E ↦ (1 : ℝ →L[ℝ] ℝ).smulRight w) h)
    by_cases hmem : a ≤ s ∧ s ≤ b
    · have : χ s = 1 := by
        simp only [χ]
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rw [this, one_smul]
    · have hzero : mfderiv 𝓘(ℝ, ℝ) J γ s = 0 := by
        rcases not_and_or.1 hmem with h | h
        · exact Manifold.mfderiv_eq_zero_of_eqOn_Iic (p := γ a) (fun t ht ↦ ha t ht) (not_le.1 h)
        · exact Manifold.mfderiv_eq_zero_of_eqOn_Ici (p := γ b) (fun t ht ↦ hb t ht) (not_le.1 h)
      have h1 := congrArg (fun A : ℝ →L[ℝ] TangentSpace J (γ s) ↦ A 1) (hs.mfderiv.symm.trans hzero)
      have h2 : X s (γ s) = 0 := (one_smul ℝ _).symm.trans h1
      rw [h2, smul_zero]

/-- **The motion of a manifold along a smooth path constant near `±∞`.** In a Hausdorff,
σ-compact smooth manifold `N` without boundary, modelled on a finite-dimensional space, let `γ` be
a smooth path which is constant for `s ≤ a` and for `s ≥ b`. Then there is a smooth family
`n ↦ (Φ (s, n)).2` of diffeomorphisms of `N`, given as a homeomorphism `Φ` of `ℝ × N` preserving
the time and smooth with its inverse, which is stationary for `s ≤ a - 1` and for `s ≥ b + 1` and
moves the starting point `γ a` along the path: `Φ (s, γ a) = (s, γ s)`. It is the flow of the
vector field of `TauCeti.exists_velocityField` from time `a - 1`. -/
theorem exists_homeomorph_apply_mk_eq {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) {a b : ℝ}
    (hab : a ≤ b) (ha : ∀ s ≤ a, γ s = γ a) (hb : ∀ s, b ≤ s → γ s = γ b) :
    ∃ Φ : ℝ × N ≃ₜ ℝ × N, (∀ z, (Φ z).1 = z.1) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ Φ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ Φ.symm ∧
      (∀ s n, (Φ (s, n)).2 = (Φ (max (a - 1) (min (b + 1) s), n)).2) ∧
      ∀ s, Φ (s, γ a) = (s, γ s) := by
  obtain ⟨X, K, hK, hXK, hX₀, hX, hXγ⟩ := exists_velocityField hγ ha hb
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hc := isCompleteVectorField_timeDependentSuspensionField hX₁ hK hXK
  have hflow := contMDiff_timeDependentFlowOf (n := ⊤) hc (by simp) hX
  -- The motion is the flow of the field from time `a - 1`.
  set φ := timeDependentFlowOf X
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      fun z : ℝ × N ↦ (z.1, φ (a - 1) z.1 z.2) :=
    contMDiff_fst.prodMk (hflow.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      fun z : ℝ × N ↦ (z.1, φ z.1 (a - 1) z.2) :=
    contMDiff_fst.prodMk (hflow.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd))
  refine ⟨⟨⟨_, _, fun z ↦ Prod.ext rfl (timeDependentFlowOf_symm hc hX₁ _ _ _),
    fun z ↦ Prod.ext rfl (timeDependentFlowOf_symm hc hX₁ _ _ _)⟩, hφ.continuous, hφ'.continuous⟩,
    fun _ ↦ rfl, hφ, hφ', fun s n ↦ ?_, fun s ↦ Prod.ext rfl ?_⟩
  · -- The field vanishes for `s ≤ a - 1` and for `s ≥ b + 1`.
    dsimp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    rcases le_total s (a - 1) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      refine Eq.trans ?_ (timeDependentFlowOf_self X (a - 1) n).symm
      exact timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero hX₁ _ _ fun u hu ↦
        hX₀ u (.inl (by rw [uIcc_of_ge h] at hu; exact hu.2)) n
    rcases le_total s (b + 1) with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (by linarith)]
      refine (timeDependentFlowOf_trans hc hX₁ (a - 1) (b + 1) s n).symm.trans ?_
      exact timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero hX₁ _ _ fun u hu ↦
        hX₀ u (.inr (by rw [uIcc_of_le h'] at hu; exact hu.1)) _
  · dsimp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    rw [← ha (a - 1) (by linarith)]
    exact timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX₁.contMDiffAt) hXγ _ _

end TauCeti
