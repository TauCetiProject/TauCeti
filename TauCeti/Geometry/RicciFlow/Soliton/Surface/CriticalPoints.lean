/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Surface.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.Geometry.Manifold.Morse.Connected
import TauCeti.Geometry.Manifold.Morse.Reeb
import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Geometry.RicciFlow.Soliton.Regularity

/-!
# Critical points of surface shrinking solitons

Scalar and Hamilton conservation determine the gradient energy relative to any critical
point. Comparing the exponential term with its tangent line shows that each critical point
of a shrinking surface is a global extremum. A critical point with
scalar curvature twice the soliton scale forces the potential to be constant.

On a preconnected shrinking surface, the sum of the scalar curvatures at two critical points
with distinct potential values exceeds four times the shrinking scale.
On a compact connected boundaryless surface, a nonconstant potential is Morse and has
exactly one minimum and one maximum.
The theorem
`exists_criticalPoints_eq_pair_and_four_mul_lt_scalarCurvature_add_of_nonconstant_surface_soliton`
gives both extrema and their strict scalar-curvature sum bound. Reeb's theorem then gives a
sphere homeomorphism.

## References

* B. Chow and D. Knopf, *The Ricci Flow: An Introduction*, Proposition 5.21.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 9.50.
* J. Milnor, *Morse Theory*, Theorem 4.1 (Reeb's sphere theorem).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {f : M → ℝ} {ρ : ℝ}

local notation "∇" => leviCivitaConnection I M

section Conservation

variable [PreconnectedSpace M]

/-- Relative to a critical point, scalar conservation and Hamilton conservation express
the squared gradient norm in terms of the potential difference. -/
theorem norm_mgradient_sq_eq_of_surface_soliton_critical (hn : Module.finrank ℝ E = 2)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    {p : M} (hp : mvfderiv I f p = 0) (x : M) :
    ‖mgradient I f x‖ ^ 2 = 2 * ρ * (f x - f p) -
      ∇.scalarCurvature p * (Real.exp (f x - f p) - 1) := by
  simpa only [mgradient_eq_zero_iff.mpr hp, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
    using norm_mgradient_sq_eq_of_surface_soliton hn hf hsol p x

private theorem four_mul_lt_scalarCurvature_add_of_surface_soliton_critical_of_lt
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    {p q : M} (hp : mvfderiv I f p = 0) (hq : mvfderiv I f q = 0)
    (hpq : f p < f q) :
    4 * ρ < ∇.scalarCurvature p + ∇.scalarCurvature q := by
  let d := f q - f p
  have hd : 0 < d := sub_pos.mpr hpq
  have hR : ∇.scalarCurvature q = ∇.scalarCurvature p * Real.exp d :=
    scalarCurvature_eq_mul_exp_sub_of_surface_soliton hn hf hsol p q
  have henergy := norm_mgradient_sq_eq_of_surface_soliton_critical hn hf hsol hp q
  rw [mgradient_eq_zero_iff.mpr hq, norm_zero, zero_pow (by decide)] at henergy
  have hsecant : ∇.scalarCurvature p * (Real.exp d - 1) = 2 * ρ * d := by
    dsimp [d]
    linarith
  have hRpos : 0 < ∇.scalarCurvature p := by
    apply pos_of_mul_pos_left (b := Real.exp d - 1) _ (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr hd.le))
    rw [hsecant]
    exact mul_pos (mul_pos (by norm_num) hρ) hd
  have hstrict := mul_lt_mul_of_pos_left (Real.two_mul_exp_sub_one_lt_mul_exp_add_one hd) hRpos
  have hscaled : d * (4 * ρ) < d * (∇.scalarCurvature p + ∇.scalarCurvature q) := by
    calc
      _ = ∇.scalarCurvature p * (2 * (Real.exp d - 1)) := by
        calc
          _ = 2 * (2 * ρ * d) := by ring
          _ = _ := by rw [← hsecant]; ring
      _ < ∇.scalarCurvature p * (d * (Real.exp d + 1)) := hstrict
      _ = _ := by rw [hR]; ring
  exact lt_of_mul_lt_mul_left hscaled hd.le

/-- On a preconnected shrinking surface, two critical points with distinct potential values
have scalar curvatures whose sum exceeds four times the shrinking scale. -/
theorem four_mul_lt_scalarCurvature_add_of_surface_soliton_critical
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    {p q : M} (hp : mvfderiv I f p = 0) (hq : mvfderiv I f q = 0)
    (hpq : f p ≠ f q) :
    4 * ρ < ∇.scalarCurvature p + ∇.scalarCurvature q := by
  rcases hpq.lt_or_gt with hlt | hgt
  · exact four_mul_lt_scalarCurvature_add_of_surface_soliton_critical_of_lt hn hρ hf hsol hp hq hlt
  · rw [add_comm]
    exact four_mul_lt_scalarCurvature_add_of_surface_soliton_critical_of_lt hn hρ hf hsol hq hp hgt

/-- At a critical point with scalar curvature at most `2 * ρ`, the potential attains a
global minimum. -/
theorem isMinOn_of_surface_soliton_critical_of_scalarCurvature_le
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    {p : M} (hp : mvfderiv I f p = 0)
    (hbound : ∇.scalarCurvature p ≤ 2 * ρ) : IsMinOn f univ p := by
  intro x _
  by_contra hx
  have hneg : f x - f p < 0 := sub_neg.mpr (lt_of_not_ge hx)
  have he := norm_mgradient_sq_eq_of_surface_soliton_critical hn hf hsol hp x
  have henergy := sq_nonneg ‖mgradient I f x‖
  rcases le_or_gt (∇.scalarCurvature p) 0 with hR | hpos
  · have hexp := sub_nonpos.mpr (Real.exp_le_one_iff.mpr hneg.le)
    have hprod := mul_nonneg_of_nonpos_of_nonpos hR hexp
    have hlin := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * ρ) hneg
    linarith only [he, henergy, hprod, hlin]
  · have hexp := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hneg.ne) hpos
    have hsign := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbound) hneg.le
    nlinarith only [he, henergy, hexp, hsign]

/-- At a critical point with scalar curvature at least `2 * ρ`, the potential attains a
global maximum. -/
theorem isMaxOn_of_surface_soliton_critical_of_le_scalarCurvature
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    {p : M} (hp : mvfderiv I f p = 0) (hbound : 2 * ρ ≤ ∇.scalarCurvature p) :
    IsMaxOn f univ p := by
  intro x _
  by_contra hx
  have hpos : 0 < f x - f p := sub_pos.mpr (lt_of_not_ge hx)
  have hR : 0 < ∇.scalarCurvature p := (by positivity : 0 < 2 * ρ).trans_le hbound
  have he := norm_mgradient_sq_eq_of_surface_soliton_critical hn hf hsol hp x
  have hexp := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hpos.ne') hR
  have hsign := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbound) hpos.le
  nlinarith only [he, sq_nonneg ‖mgradient I f x‖, hexp, hsign]

/-- A critical point with scalar curvature equal to `2 * ρ` forces the potential
to be constant. -/
theorem potential_eq_of_surface_soliton_critical_of_scalarCurvature_eq
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    {p : M} (hp : mvfderiv I f p = 0) (hR : ∇.scalarCurvature p = 2 * ρ)
    (x : M) : f x = f p := by
  apply le_antisymm
  · exact isMaxOn_of_surface_soliton_critical_of_le_scalarCurvature hn hρ hf hsol hp hR.ge
      (mem_univ x)
  · exact isMinOn_of_surface_soliton_critical_of_scalarCurvature_le hn hρ hf hsol hp hR.le
      (mem_univ x)

end Conservation

section Morse

variable [PreconnectedSpace M] [I.Boundaryless]

/-- A nonconstant `C²` shrinking-soliton potential on a boundaryless surface is Morse. -/
theorem isMorse_of_nonconstant_surface_soliton (hn : Module.finrank ℝ E = 2)
    (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    (hnt : ¬ ∃ c, ∀ x, f x = c) : IsMorse I f := by
  apply isMorseOn_univ.mp
  have hfs := hsol.contMDiff hf
  refine isMorseOn_iff_criticalPoints.mpr ⟨hfs.contMDiffOn, fun p _ hp ↦ ?_⟩
  have hp' := mem_criticalPoints.mp hp
  have hscalar : ∇.scalarCurvature p ≠ 2 * ρ := fun h ↦
    hnt ⟨f p, potential_eq_of_surface_soliton_critical_of_scalarCurvature_eq hn hρ hfs hsol hp' h⟩
  have hcoef : ρ - ∇.scalarCurvature p / 2 ≠ 0 := by
    intro h
    exact hscalar (by linarith)
  have hf₂ := hf p
  apply IsManifoldNondegenerateCriticalPoint.of_nondegenerate_criticalHessian hf₂ hp
  intro u hu
  have h := hu u
  rw [← hessian_eq_criticalHessian hf₂ BoundarylessManifold.isInteriorPoint hp',
    hessian_eq_of_surface_soliton hn (satisfiesGradientRicciSolitonEquation_iff.mp hsol p),
    real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hcoef))

end Morse

section Compact

variable [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]

/-- On a compact connected boundaryless shrinking surface soliton with nonconstant potential,
the critical set consists of a global minimum and a global maximum with strictly larger value. -/
theorem exists_criticalPoints_eq_pair_of_nonconstant_surface_soliton
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    (hnt : ¬ ∃ c, ∀ x, f x = c) :
    ∃ p q, IsMinOn f univ p ∧ IsMaxOn f univ q ∧ f p < f q ∧ criticalPoints I f = {p, q} := by
  have hm := isMorse_of_nonconstant_surface_soliton hn hρ hf hsol hnt
  have hfs := hsol.contMDiff hf
  have hlocal (p : M) (hp : p ∈ criticalPoints I f) : IsMinOn f univ p ∨ IsMaxOn f univ p := by
    rcases le_total (∇.scalarCurvature p) (2 * ρ) with h | h
    · exact Or.inl (isMinOn_of_surface_soliton_critical_of_scalarCurvature_le hn hρ hfs hsol
        (mem_criticalPoints.mp hp) h)
    · exact Or.inr (isMaxOn_of_surface_soliton_critical_of_le_scalarCurvature hn hρ hfs hsol
        (mem_criticalPoints.mp hp) h)
  have hind (p : M) (hp : p ∈ criticalPoints I f) :
      manifoldMorseIndex I f p ≠ 1 ∧ manifoldMorseIndex I (-f) p ≠ 1 := by
    have hnd := hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp
    have hsum := hnd.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    rcases hlocal p hp with h | h
    · have hz : manifoldMorseIndex I f p = 0 :=
        manifoldMorseIndex_eq_zero_of_isLocalMin ((hf p).of_le (by norm_num))
          BoundarylessManifold.isInteriorPoint (h.isLocalMin Filter.univ_mem)
      rw [hn, hz, add_zero] at hsum
      rw [hz, hsum]
      decide
    · have hz : manifoldMorseIndex I (-f) p = 0 :=
        manifoldMorseIndex_eq_zero_of_isLocalMin ((hf.neg p).of_le (by norm_num))
          BoundarylessManifold.isInteriorPoint (h.isLocalMax Filter.univ_mem).neg
      rw [hn, hz, zero_add] at hsum
      rw [hz, hsum]
      decide
  have hmin := hm.subsingleton_setOf_isLocalMin_of_manifoldMorseIndex_ne_one
    (fun p hp ↦ (hind p hp).1)
  have hmax := hm.neg.subsingleton_setOf_isLocalMin_of_manifoldMorseIndex_ne_one
    (fun p hp ↦ (hind p (by rwa [criticalPoints_neg] at hp)).2)
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  have hpq : f p < f q := lt_of_le_of_ne (hp (mem_univ q)) fun h ↦
    hnt ⟨f p, fun x ↦ le_antisymm ((hq (mem_univ x)).trans_eq h.symm) (hp (mem_univ x))⟩
  refine ⟨p, q, hp, hq, hpq, ?_⟩
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    rcases hlocal x hx with hx | hx
    · exact Or.inl (hmin (hx.isLocalMin Filter.univ_mem) (hp.isLocalMin Filter.univ_mem))
    · exact Or.inr (hmax (hx.isLocalMax Filter.univ_mem).neg (hq.isLocalMax Filter.univ_mem).neg)
  · rintro (rfl | rfl)
    · exact hp.mem_criticalPoints BoundarylessManifold.isInteriorPoint
    · exact hq.mem_criticalPoints BoundarylessManifold.isInteriorPoint

/-- On a compact connected boundaryless shrinking surface with nonconstant potential, the two
critical points are its global extrema and their scalar curvatures sum to more than `4 * ρ`. -/
theorem
    exists_criticalPoints_eq_pair_and_four_mul_lt_scalarCurvature_add_of_nonconstant_surface_soliton
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ)
    (hnt : ¬ ∃ c, ∀ x, f x = c) :
    ∃ p q, IsMinOn f univ p ∧ IsMaxOn f univ q ∧ f p < f q ∧
      criticalPoints I f = {p, q} ∧ 4 * ρ < ∇.scalarCurvature p + ∇.scalarCurvature q := by
  obtain ⟨p, q, hp, hq, hpq, hcrit⟩ :=
    exists_criticalPoints_eq_pair_of_nonconstant_surface_soliton hn hρ hf hsol hnt
  have hp' : p ∈ criticalPoints I f := by simp [hcrit]
  have hq' : q ∈ criticalPoints I f := by simp [hcrit]
  refine ⟨p, q, hp, hq, hpq, hcrit, ?_⟩
  exact four_mul_lt_scalarCurvature_add_of_surface_soliton_critical hn hρ (hsol.contMDiff hf) hsol
    (mem_criticalPoints.mp hp') (mem_criticalPoints.mp hq') hpq.ne

/-- A compact connected boundaryless shrinking surface either has a constant soliton
potential or is homeomorphic to the two-sphere by Reeb's theorem applied to the Morse potential. -/
theorem exists_const_potential_or_nonempty_homeomorph_sphere_of_surface_soliton
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ) :
    (∃ c, ∀ x, f x = c) ∨ Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  by_cases h : ∃ c, ∀ x, f x = c
  · exact Or.inl h
  · refine Or.inr ?_
    obtain ⟨p, q, _, _, hpq, hcrit⟩ :=
      exists_criticalPoints_eq_pair_of_nonconstant_surface_soliton hn hρ hf hsol h
    have htwo : totalCriticalCount I f = 2 := by
      rw [totalCriticalCount_def, hcrit]
      exact encard_pair (fun he ↦ hpq.ne (congrArg f he))
    have hm := isMorse_of_nonconstant_surface_soliton hn hρ hf hsol h
    have hdim : Module.finrank ℝ E + 1 = 3 := by rw [hn]
    exact Eq.mp (congrArg (fun n : ℕ ↦
      Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) hdim)
      (hm.nonempty_homeomorph_sphere_of_totalCriticalCount_eq_two htwo)

end Compact

end TauCeti.Manifold
