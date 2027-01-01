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

Let `(J, K_s, K_t)` be Floer data on the cylinder, equal to the data of Hamiltonians `H₀` and `H₁`
near the two ends (`TauCeti.Floer.IsCylindricalNearEnds`), and let
`D_u : W^{1,p}(ℝ × S¹) → Lᵖ(ℝ × S¹)` be the linearized Floer operator along a map `u` of the
cylinder asymptotic to the loops `x₀` and `x₁`. This file orients the determinant lines of all the
operators `D_u` at once, continuously in `u`.

The operator `D_u` depends continuously on `u` in the operator norm, for the topology of uniform
convergence of `u` and `∂t u`
(`TauCeti.SymplecticForm.AsymptoticMap.continuous_floerSobolevOperator_of_cylindrical`), because its
coefficients are a continuous function of the point, the value and the `t`-derivative of the map,
which stay in a compact set. When `x₀` and `x₁` are nondegenerate one-periodic orbits of `H₀` and
`H₁`, `D_u` is Fredholm for `2 ≤ p < ∞`. The space of maps `u` is contractible or empty, so there is
a continuous orientation of the determinant lines, and any two are equal or opposite. Such an
orientation, for each pair of orbits, is the datum from which continuation cylinders and Floer
trajectories are counted with signs. The latter are the case of data `(J_t, 0, H_t)` that do not
depend on `s`.

## Main definitions

* `TauCeti.SymplecticForm.AsymptoticMap.CylinderOrientation ω J Ks Kt H₀ H₁ x₀ x₁ p`: the continuous
  orientations of the determinant lines of `D_u`, over the maps `u` asymptotic to `x₀` and `x₁`.
* `TauCeti.SymplecticForm.AsymptoticMap.FloerOrientation ω H J x₀ x₁ p`: the same for the data
  `(J_t, 0, H_t)`.

## Main results

* `TauCeti.SymplecticForm.AsymptoticMap.continuous_floerSobolevOperator_of_cylindrical`: `D_u`
  depends continuously on `u`.
* `TauCeti.SymplecticForm.AsymptoticMap.CylinderOrientation.nonempty`: an orientation exists when
  `x₀` and `x₁` are nondegenerate orbits.
* `TauCeti.SymplecticForm.AsymptoticMap.CylinderOrientation.eq_or_eq_neg`: two orientations are
  equal or opposite.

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
  {ω : SymplecticForm V}

namespace AsymptoticMap

section Cylinder

variable {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {J₀ J₁ : ℝ → V → AlmostComplexStructure V} {H₀ H₁ : ℝ → V → ℝ} {R : ℝ} {w : ℝ × ℝ → V}
  {x₀ x₁ : ℝ → V}

/-- The coefficients of the linearized Floer operator along an asymptotic map are bounded, for data
cylindrical near the ends. -/
theorem memLp_floerJetCoeff_of_cylindrical (u : AsymptoticMap ω H₀ H₁ x₀ x₁)
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt J₀ J₁ H₀ H₁ R w)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) :
    MemLp (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
      StripSobolev.stripMeasure := by
  obtain ⟨hJ₀, hH₀⟩ := hcyl.contDiff_endData_neg hJ hKt
  obtain ⟨hJ₁, hH₁⟩ := hcyl.contDiff_endData_pos hJ hKt
  exact ω.memLp_floerJetCoeff_of_cylindrical
    (Floer.isCylindricalNearEnds_of_contDiff hcyl hJ hKs hKt u) (u.contDiff.of_le one_le_two)
    hH₀ hJ₀ u.tendstoUniformly_atBot.tendstoUniformlyOn u.tendstoUniformlyOn_sliceDefect_atBot
    hH₁ hJ₁ u.tendstoUniformly_atTop.tendstoUniformlyOn u.tendstoUniformlyOn_sliceDefect_atTop

/-- The coefficient fields of the linearized Floer operators along the maps near `u` are uniformly
close to the one along `u`. -/
private theorem eventually_dist_floerJetCoeff_lt
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt J₀ J₁ H₀ H₁ R w)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (u : AsymptoticMap ω H₀ H₁ x₀ x₁) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ v : AsymptoticMap ω H₀ H₁ x₀ x₁ in 𝓝 u, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      dist (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v z)
        (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z) < r := by
  obtain ⟨C, hC⟩ := u.exists_forall_norm_le (hcyl.contDiff_endData_neg hJ hKt).2
    (hcyl.contDiff_endData_pos hJ hKt).2
  obtain ⟨δ, hδ, h⟩ := ω.exists_pos_forall_dist_floerJetCoeff_lt hcyl hJ hKs hKt
    (fun z hz ↦ hC z ⟨mem_univ _, hz⟩) hr
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendsto_nhds_iff.1 tendsto_id) δ hδ]
    with v hv z hz
  exact h v z hz ((dist_comm _ _).trans_lt (hv z ⟨mem_univ _, hz⟩))

/-- **The linearized Floer operator depends continuously on the map.** Let the Floer data be `C¹`
(with `C²` Hamiltonians) and cylindrical near the ends. For the topology of uniform convergence of
`u` and `∂t u` on maps with fixed ends, `u ↦ D_u` is continuous in the operator norm on
`W^{1,p} → Lᵖ`. -/
theorem continuous_floerSobolevOperator_of_cylindrical (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt J₀ J₁ H₀ H₁ R w)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) :
    Continuous fun u : AsymptoticMap ω H₀ H₁ x₀ x₁ ↦ ω.floerSobolevOperator p
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u := by
  have hM (u : AsymptoticMap ω H₀ H₁ x₀ x₁) :=
    u.memLp_floerJetCoeff_of_cylindrical hcyl hJ hKs hKt
  have hev (u : AsymptoticMap ω H₀ H₁ x₀ x₁) (r : ℝ) (hr : 0 < r) :=
    eventually_dist_floerJetCoeff_lt hcyl hJ hKs hKt u hr
  simp only [floerSobolevOperator_def]
  generalize (fun u : AsymptoticMap ω H₀ H₁ x₀ x₁ ↦ ω.floerJetCoeff
    (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) = _M at hM hev ⊢
  refine Continuous.clm_comp (continuousOn_univ.1 (continuousOn_jetOperator (fun u _ ↦ hM u)
    fun u _ ↦ ?_)) continuous_const
  exact StripSobolev.tendsto_eLpNorm_sub_of_forall_dist_lt
    (.of_forall fun v ↦ (hM v).aestronglyMeasurable.sub (hM u).aestronglyMeasurable)
    fun r hr ↦ nhdsWithin_le_nhds (hev u r hr)

variable (ω J Ks Kt H₀ H₁ x₀ x₁) in
/-- A **continuous orientation of the linearized Floer operators of the data `(J, K_s, K_t)`** along
the maps asymptotic to the loops `x₀` and `x₁`, with slice defects for `H₀` and `H₁`: an orientation
of the determinant line of `D_u : W^{1,p} → Lᵖ` for every such map `u`, varying continuously with
`u`. It is meant for data interpolating between `H₀` and `H₁`, which the definition does not
require. -/
abbrev CylinderOrientation (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type _ :=
  DetLineFamilyOrientation fun u : AsymptoticMap ω H₀ H₁ x₀ x₁ ↦ ω.floerSobolevOperator p
    (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u

/-- **There are at most two continuous orientations** of the linearized Floer operators of
cylindrical data along the maps with given ends: any two are equal or opposite. -/
theorem CylinderOrientation.eq_or_eq_neg {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt J₀ J₁ H₀ H₁ R w)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (o o' : CylinderOrientation ω J Ks Kt H₀ H₁ x₀ x₁ p) : o = o' ∨ o = -o' := by
  rcases isEmpty_or_nonempty (AsymptoticMap ω H₀ H₁ x₀ x₁) with h | h
  · exact .inl (DetLineFamilyOrientation.ext fun u ↦ h.elim u)
  · have := contractibleSpace (ω := ω) (x₀ := x₀) (x₁ := x₁)
      (hcyl.contDiff_endData_neg hJ hKt).2 (hcyl.contDiff_endData_pos hJ hKt).2
    exact DetLineFamilyOrientation.eq_or_eq_neg
      (continuous_floerSobolevOperator_of_cylindrical p hcyl hJ hKs hKt) o o'

end Cylinder

section Trajectory

variable {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {x₀ x₁ : ℝ → V}

/-- The linearized Floer operator of data `(J_t, 0, H_t)` that do not depend on `s` is a continuous
function of the map, in the operator norm on `W^{1,p} → Lᵖ`: the case of
`TauCeti.SymplecticForm.AsymptoticMap.continuous_floerSobolevOperator_of_cylindrical` that concerns
Floer trajectories. -/
theorem continuous_floerSobolevOperator (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    Continuous fun u : AsymptoticMap ω H H x₀ x₁ ↦ ω.floerSobolevOperator p
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u :=
  continuous_floerSobolevOperator_of_cylindrical p
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := 0) 0)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) contDiff_const
    (hH.comp (contDiff_fst.snd.prodMk contDiff_snd))

variable (ω H J x₀ x₁) in
/-- A **continuous orientation of the linearized Floer operators** along the maps asymptotic to `x₀`
and `x₁`, for data `(J_t, 0, H_t)` that do not depend on `s`: the datum that gives signs to the
Floer trajectories from `x₀` to `x₁`. -/
abbrev FloerOrientation (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type _ :=
  CylinderOrientation ω (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) H H x₀ x₁ p

/-- **There are at most two continuous orientations** of the linearized Floer operators along the
maps with given ends: any two are equal or opposite. -/
theorem FloerOrientation.eq_or_eq_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (o o' : FloerOrientation ω H J x₀ x₁ p) : o = o' ∨ o = -o' :=
  CylinderOrientation.eq_or_eq_neg (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := 0) 0)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) contDiff_const
    (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)) o o'

end Trajectory

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {x₀ x₁ : ℝ → F} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Cylinder

variable {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
  {J₀ J₁ : ℝ → F → AlmostComplexStructure F} {H₀ H₁ : ℝ → F → ℝ} {R : ℝ} {w : ℝ × ℝ → F}
  {L₀ L₁ : ℝ≥0}

/-- **The linearized Floer operator along an asymptotic map is Fredholm** on `W^{1,p}` for
`2 ≤ p < ∞`, for data cylindrical near the ends, if the ends are nondegenerate one-periodic
orbits. -/
theorem isFredholm_floerSobolevOperator_of_cylindrical (u : AsymptoticMap ω H₀ H₁ x₀ x₁)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt J₀ J₁ H₀ H₁ R w)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 3 (uncurry Kt))
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJc : ∀ z y, ω.Compatible (J z y))
    (hL₀ : LipschitzWith L₀ (ω.timeDependentHamiltonianSuspension H₀))
    (hL₁ : LipschitzWith L₁ (ω.timeDependentHamiltonianSuspension H₁))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H₀ t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H₀ hL₀ 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H₁ t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H₁ hL₁ 0 1) (x₁ 0))
    (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm :=
  ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le hω
    (Floer.isCylindricalNearEnds_of_contDiff hcyl (hJ.of_le one_le_two) hKs
      (hKt.of_le (by norm_num)) u) hJ hJper hJc u.contDiff u.periodic
    hL₀ (hcyl.contDiff_endData_neg hJ hKt).2 (hcyl.periodic_hamiltonian_neg hKtper) hx₀
    u.left_periodic hnd₀ u.tendstoUniformly_atBot.tendstoUniformlyOn
    u.tendstoUniformlyOn_sliceDefect_atBot
    hL₁ (hcyl.contDiff_endData_pos hJ hKt).2 (hcyl.periodic_hamiltonian_pos hKtper) hx₁
    u.right_periodic hnd₁ u.tendstoUniformly_atTop.tendstoUniformlyOn
    u.tendstoUniformlyOn_sliceDefect_atTop hp hpt

/-- **The linearized Floer operators of cylindrical data can be oriented.** If `x₀` and `x₁` are
nondegenerate one-periodic orbits of the Hamiltonians of the ends, the determinant lines of the
operators `D_u` along the maps asymptotic to `x₀` and `x₁` have a continuous orientation. -/
theorem CylinderOrientation.nonempty
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt J₀ J₁ H₀ H₁ R w)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 3 (uncurry Kt))
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJc : ∀ z y, ω.Compatible (J z y))
    (hL₀ : LipschitzWith L₀ (ω.timeDependentHamiltonianSuspension H₀))
    (hL₁ : LipschitzWith L₁ (ω.timeDependentHamiltonianSuspension H₁))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H₀ t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H₀ hL₀ 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H₁ t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H₁ hL₁ 0 1) (x₁ 0))
    (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    Nonempty (CylinderOrientation ω J Ks Kt H₀ H₁ x₀ x₁ p) := by
  have hKt₂ : ContDiff ℝ 2 (uncurry Kt) := hKt.of_le (by norm_num)
  have hJ' := hJ.of_le one_le_two
  have hF (u : AsymptoticMap ω H₀ H₁ x₀ x₁) := u.isFredholm_floerSobolevOperator_of_cylindrical hω
    hcyl hKs hKt hKtper hJ hJper hJc hL₀ hL₁ hx₀ hnd₀ hx₁ hnd₁ hp hpt
  rcases isEmpty_or_nonempty (AsymptoticMap ω H₀ H₁ x₀ x₁) with h | h
  · exact ⟨.ofIsDetLineCoherentOn (fun u ↦ h.elim u) (isDetLineCoherentOn_iff.2 fun u ↦ h.elim u)⟩
  · have := contractibleSpace (ω := ω) (x₀ := x₀) (x₁ := x₁)
      (hcyl.contDiff_endData_neg hJ' hKt₂).2 (hcyl.contDiff_endData_pos hJ' hKt₂).2
    exact DetLineFamilyOrientation.nonempty_of_contractibleSpace
      (continuous_floerSobolevOperator_of_cylindrical p hcyl hJ' hKs hKt₂) hF

end Cylinder

section Trajectory

variable {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F} {L : ℝ≥0}

/-- **The linearized Floer operator along an asymptotic map is Fredholm** on `W^{1,p}` for
`2 ≤ p < ∞`, if the ends are nondegenerate one-periodic orbits. -/
theorem isFredholm_floerSobolevOperator (u : AsymptoticMap ω H H x₀ x₁)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u).IsFredholm :=
  u.isFredholm_floerSobolevOperator_of_cylindrical hω
    (Floer.isCylindricalNearEnds_comp_snd (hJ.of_le one_le_two) (hH.of_le (by norm_num)) (R := 0) 0)
    contDiff_const (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ ↦ hHper)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ ↦ hJper) (fun z ↦ hJc z.2)
    hL hL hx₀ hnd₀ hx₁ hnd₁ hp hpt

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
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    Nonempty (FloerOrientation ω H J x₀ x₁ p) :=
  CylinderOrientation.nonempty hω
    (Floer.isCylindricalNearEnds_comp_snd (hJ.of_le one_le_two) (hH.of_le (by norm_num)) (R := 0) 0)
    contDiff_const (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ ↦ hHper)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ ↦ hJper) (fun z ↦ hJc z.2)
    hL hL hx₀ hnd₀ hx₁ hnd₁ hp hpt

end Trajectory

end Fredholm

end AsymptoticMap

end TauCeti.SymplecticForm
