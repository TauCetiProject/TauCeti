/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.AsymptoticMap.Basic
public import TauCeti.Analysis.Fredholm.DeterminantLine.FamilyOrientation
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.W1pFredholm

/-!
# Orienting the linearized Floer operators over the maps with fixed asymptotics

Let `(J, H)` be a time-dependent almost complex structure and Hamiltonian on a symplectic vector
space, and let `D_u : W^{1,p}(ℝ × S¹) → Lᵖ(ℝ × S¹)` be the linearized Floer operator along a map `u`
of the cylinder asymptotic to the loops `x₀` and `x₁`. This file orients the determinant lines of
all the operators `D_u` at once, continuously in `u`.

The operator `D_u` depends continuously on `u` in the operator norm, for the topology of uniform
convergence of `u` and `∂t u`
(`TauCeti.SymplecticForm.AsymptoticMap.continuous_floerSobolevOperator`), because its coefficients
are a continuous function of the point, the value and the `t`-derivative of the map, which stay in a
compact set. When `x₀` and `x₁` are nondegenerate one-periodic orbits, `D_u` is Fredholm for
`2 ≤ p < ∞`. The space of maps `u` is contractible or empty, so there is a continuous orientation of
the determinant lines, and any two are equal or opposite. Such an orientation, for each pair of
orbits, is the datum from which Floer trajectories are counted with signs.

## Main definitions

* `TauCeti.SymplecticForm.AsymptoticMap.FloerOrientation ω H J x₀ x₁ p`: the continuous orientations
  of the determinant lines of `D_u`, over the maps `u` asymptotic to `x₀` and `x₁`.

## Main results

* `TauCeti.SymplecticForm.AsymptoticMap.continuous_floerSobolevOperator`: `D_u` depends continuously
  on `u`.
* `TauCeti.SymplecticForm.AsymptoticMap.FloerOrientation.nonempty`: an orientation exists when `x₀`
  and `x₁` are nondegenerate orbits.
* `TauCeti.SymplecticForm.AsymptoticMap.FloerOrientation.eq_or_eq_neg`: two orientations are equal
  or opposite.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of maps with fixed asymptotics.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

noncomputable section

open Filter Function Set Topology MeasureTheory
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

/-! ### The linearized Floer operators -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {x₀ x₁ : ℝ → V}

namespace AsymptoticMap

/-- The coefficient fields of the linearized Floer operators along the maps near `u` are uniformly
close to the one along `u`. -/
private theorem eventually_dist_floerJetCoeff_lt (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (u : AsymptoticMap ω H x₀ x₁) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ v : AsymptoticMap ω H x₀ x₁ in 𝓝 u, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      dist (ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) v z)
        (ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) u z) < r := by
  obtain ⟨g, hg, hgu⟩ := ω.exists_continuous_floerJetCoeff_eq
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := 0) u)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) contDiff_const
    (hH.comp (contDiff_fst.snd.prodMk contDiff_snd))
  obtain ⟨C, hC⟩ := u.exists_forall_norm_le hH
  -- The coefficients are a continuous function `g` of the point, the value and the `t`-derivative,
  -- which stay in a compact set for maps near `u`.
  have hK : IsCompact ((Icc (-|(0 : ℝ)|) |0| ×ˢ Icc (0 : ℝ) 1) ×ˢ
    Metric.closedBall (0 : V × V) (C + 1)) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, hδg⟩ := (Metric.uniformContinuousOn_iff (f := g)).1
    (hK.uniformContinuousOn_of_continuous (f := g) hg.continuousOn) r hr
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendsto_nhds_iff.1 tendsto_id)
    (min δ 1) (lt_min hδ one_pos)] with v hv z hz
  have hz' : z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, hz⟩
  have hd := hv z hz'
  rw [dist_comm] at hd
  have hCz := hC z hz'
  rw [hgu, hgu]
  refine hδg _ ⟨⟨Subtype.property _, hz⟩, ?_⟩ _ ⟨⟨Subtype.property _, hz⟩, ?_⟩ ?_
  · have hle := norm_le_norm_add_norm_sub' (v z, fderiv ℝ v z (0, 1)) (u z, fderiv ℝ u z (0, 1))
    refine mem_closedBall_zero_iff.2 (hle.trans (add_le_add hCz ?_))
    rw [← dist_eq_norm]
    exact (hd.trans_le (min_le_right _ _)).le
  · exact mem_closedBall_zero_iff.2 (hCz.trans (by linarith))
  · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hd.trans_le (min_le_left _ _)

/-- The coefficients of the linearized Floer operator along an asymptotic map are bounded. -/
theorem memLp_floerJetCoeff (u : AsymptoticMap ω H x₀ x₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    MemLp (ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u) ∞ StripSobolev.stripMeasure :=
  ω.memLp_floerJetCoeff hH hJ (u.contDiff.of_le one_le_two)
    u.tendstoUniformly_atBot.tendstoUniformlyOn u.tendstoUniformly_atTop.tendstoUniformlyOn
    u.tendstoUniformlyOn_sliceDefect_atBot u.tendstoUniformlyOn_sliceDefect_atTop

/-- **The linearized Floer operator depends continuously on the map.** For the topology of uniform
convergence of `u` and `∂t u` on maps with fixed ends, `u ↦ D_u` is continuous in the operator norm
on `W^{1,p} → Lᵖ`. -/
theorem continuous_floerSobolevOperator (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    Continuous fun u : AsymptoticMap ω H x₀ x₁ ↦ ω.floerSobolevOperator p
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u := by
  have hM (u : AsymptoticMap ω H x₀ x₁) := u.memLp_floerJetCoeff hH hJ
  have hev (u : AsymptoticMap ω H x₀ x₁) (r : ℝ) (hr : 0 < r) :=
    eventually_dist_floerJetCoeff_lt hH hJ u hr
  simp only [floerSobolevOperator_def]
  generalize (fun u : AsymptoticMap ω H x₀ x₁ ↦ ω.floerJetCoeff
    (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u) = _M
    at hM hev ⊢
  refine Continuous.clm_comp (continuousOn_univ.1 (continuousOn_jetOperator (fun u _ ↦ hM u)
    fun u _ ↦ ?_)) continuous_const
  exact StripSobolev.tendsto_eLpNorm_sub_of_forall_dist_lt
    (.of_forall fun v ↦ (hM v).aestronglyMeasurable.sub (hM u).aestronglyMeasurable)
    fun r hr ↦ nhdsWithin_le_nhds (hev u r hr)

variable (ω H J x₀ x₁) in
/-- A **continuous orientation of the linearized Floer operators** along the maps asymptotic to `x₀`
and `x₁`: an orientation of the determinant line of `D_u : W^{1,p} → Lᵖ` for every such map `u`,
varying continuously with `u`. -/
abbrev FloerOrientation (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type _ :=
  DetLineFamilyOrientation fun u : AsymptoticMap ω H x₀ x₁ ↦ ω.floerSobolevOperator p
    (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u

/-- **There are at most two continuous orientations** of the linearized Floer operators along the
maps with given ends: any two are equal or opposite. -/
theorem FloerOrientation.eq_or_eq_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (o o' : FloerOrientation ω H J x₀ x₁ p) : o = o' ∨ o = -o' := by
  rcases isEmpty_or_nonempty (AsymptoticMap ω H x₀ x₁) with h | h
  · exact .inl (DetLineFamilyOrientation.ext fun u ↦ h.elim u)
  · have := contractibleSpace (ω := ω) (x₀ := x₀) (x₁ := x₁) hH
    exact DetLineFamilyOrientation.eq_or_eq_neg (continuous_floerSobolevOperator p hH hJ) o o'

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F} {L : ℝ≥0}
  {x₀ x₁ : ℝ → F} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The linearized Floer operator along an asymptotic map is Fredholm** on `W^{1,p}` for
`2 ≤ p < ∞`, if the ends are nondegenerate one-periodic orbits. -/
theorem isFredholm_floerSobolevOperator (u : AsymptoticMap ω H x₀ x₁)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₀per : Periodic x₀ 1)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hx₁per : Periodic x₁ 1)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u).IsFredholm :=
  ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le hω
    (Floer.isCylindricalNearEnds_comp_snd (hJ.of_le one_le_two) (hH.of_le (by norm_num)) (R := 0) u)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ ↦ hJper) (fun z ↦ hJc z.2)
    u.contDiff u.periodic hL hH hHper hx₀ hx₀per hnd₀
    u.tendstoUniformly_atBot.tendstoUniformlyOn u.tendstoUniformlyOn_sliceDefect_atBot
    hL hH hHper hx₁ hx₁per hnd₁
    u.tendstoUniformly_atTop.tendstoUniformlyOn u.tendstoUniformlyOn_sliceDefect_atTop hp hpt

/-- **The linearized Floer operators can be oriented.** If `x₀` and `x₁` are nondegenerate
one-periodic orbits, the determinant lines of the operators `D_u` along the maps asymptotic to `x₀`
and `x₁` have a continuous orientation. -/
theorem FloerOrientation.nonempty
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₀per : Periodic x₀ 1)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hx₁per : Periodic x₁ 1)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    Nonempty (FloerOrientation ω H J x₀ x₁ p) := by
  have hH₂ : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hF (u : AsymptoticMap ω H x₀ x₁) := u.isFredholm_floerSobolevOperator hω hH hHper hJ hJper
    hJc hL hx₀ hx₀per hnd₀ hx₁ hx₁per hnd₁ hp hpt
  rcases isEmpty_or_nonempty (AsymptoticMap ω H x₀ x₁) with h | h
  · exact ⟨.ofIsDetLineCoherentOn (fun u ↦ h.elim u) (isDetLineCoherentOn_iff.2 fun u ↦ h.elim u)⟩
  · have := contractibleSpace (ω := ω) (x₀ := x₀) (x₁ := x₁) hH₂
    exact DetLineFamilyOrientation.nonempty_of_contractibleSpace
      (continuous_floerSobolevOperator p hH₂ (hJ.of_le one_le_two)) hF

end Fredholm

end AsymptoticMap

end TauCeti.SymplecticForm
