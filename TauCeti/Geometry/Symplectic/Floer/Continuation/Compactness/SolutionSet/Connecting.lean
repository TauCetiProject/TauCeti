/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends

/-!
# Continuation cylinders between two orbits, their energy and their action

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `(J, K_s, K_t)` be Floer data
on the cylinder. For two loops `x₋` and `x₊` and a set `B`, this file introduces the set
`TauCeti.SymplecticForm.connectingCylinderSet` of the smooth finite-energy solutions of the Floer
equation, of period one in `t` and with values in `B`, whose loops converge uniformly to `x₋` as
`s → -∞` and to `x₊` as `s → ∞`. For data `(J_t, 0, H_t)` that do not depend on `s` these are the
connecting trajectories of `(H, J)`
(`TauCeti.SymplecticForm.mem_connectingCylinderSet_comp_snd_iff`).

Let now `K_s = 0` and `K_t = H_{(s, t)}`, a homotopy that is `H₋` for `s ≤ -R` and `H₊` for `s ≥ R`,
let `B` be compact with `J` tamed by `ω` on `B`, and let `x₋` and `x₊` be orbits of `H₋` and `H₊`.
Let `b` be an integrable function on `ℝ × [0, 1]` with `-∂_s H_{(s, t)}(x) ≤ b(s, t)` for `x ∈ B`.
The energy identity of continuation cylinders gives two estimates.

* **Action shift.** If there is a cylinder from `x₋` to `x₊`, then `A(x₋) ≤ A(x₊) + ∫ b`
  (`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet`). The
  least such `b` is `max_{x ∈ B} (-∂_s H_{(s, t)}(x))`, and `b = 0` is allowed when `H` increases
  with `s`.
* **Energy bound.** Every cylinder from `x₋` to `x₊` has energy at most `A(x₊) - A(x₋) + ∫ b`
  (`TauCeti.SymplecticForm.connectingCylinderSet_subset_floerCylinderSet`). Such a `b` always
  exists, so there is one bound for the energy of all of them
  (`TauCeti.SymplecticForm.exists_connectingCylinderSet_subset_floerCylinderSet`), and the
  compactness theorems for cylinders of bounded energy apply.

The action `A` (`TauCeti.SymplecticForm.hamiltonianAction`) increases along Floer trajectories.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the action estimate for
  continuation maps.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The set of the **Floer cylinders from `x₋` to `x₊`** with values in `B`: the smooth maps
`u : ℝ × ℝ → V` of period one in `t` that solve the Floer equation of `K = K_s ds + K_t dt` and
`J`, have finite energy, and whose loops `u(s, ·)` converge uniformly to `x₋` as `s → -∞` and to
`x₊` as `s → ∞`. -/
def connectingCylinderSet (ω : SymplecticForm V) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (B : Set V) (xm xp : ℝ → V) : Set (ℝ × ℝ → V) :=
  {u | (∃ E, u ∈ ω.floerCylinderSet J Ks Kt B E) ∧
    TendstoUniformly (fun s t ↦ u (s, t)) xm atBot ∧
    TendstoUniformly (fun s t ↦ u (s, t)) xp atTop}

variable {ω : SymplecticForm V} {B : Set V} {xm xp : ℝ → V} {u : ℝ × ℝ → V}

/-- Membership in the set of Floer cylinders from `x₋` to `x₊`. -/
theorem mem_connectingCylinderSet {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} :
    u ∈ ω.connectingCylinderSet J Ks Kt B xm xp ↔
      (∃ E, u ∈ ω.floerCylinderSet J Ks Kt B E) ∧
        TendstoUniformly (fun s t ↦ u (s, t)) xm atBot ∧
        TendstoUniformly (fun s t ↦ u (s, t)) xp atTop :=
  .rfl

/-- For data `(J_t, 0, H_t)` that do not depend on `s`, the Floer cylinders from `x₋` to `x₊` are
the connecting trajectories of `(H, J)`. -/
theorem mem_connectingCylinderSet_comp_snd_iff {J : ℝ → V → AlmostComplexStructure V}
    {H : ℝ → V → ℝ} :
    u ∈ ω.connectingCylinderSet (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) B xm xp ↔
      ω.IsConnectingTrajectory H J B xm xp u := by
  constructor
  · rintro ⟨⟨E, hu⟩, hm, hp⟩
    obtain ⟨hs, hper, hB, hF, hE⟩ := mem_floerCylinderSet.1 hu
    exact ⟨hs, hper, hB, hF, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE, hm, hp⟩
  · intro h
    exact ⟨⟨_, mem_floerCylinderSet.2 ⟨h.contDiff, fun s t ↦ h.periodic s t, h.mem,
      h.isComplexLinearMap, (ENNReal.ofReal_toReal h.lintegral_floerEnergyDensity_ne_top).ge⟩⟩,
      h.tendstoUniformly_atBot, h.tendstoUniformly_atTop⟩

end Defs

section Homotopy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ u : ℝ × ℝ → V}

/-- Outside `[-R, R]` a homotopy that is cylindrical near the ends does not depend on `s`. -/
private theorem fderiv_apply_stdComplexLineReal_eq_zero
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀) {z : ℝ × ℝ}
    (hz : z.1 ∉ Icc (-R) R) (x : V) : fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal = 0 := by
  rcases not_and_or.1 hz with h | h
  · have h' : (fun w ↦ H w x) =ᶠ[𝓝 z] fun w ↦ Hm w.2 x :=
      eventuallyEq_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds (not_le.1 h))
        fun w hw ↦ congrFun (hcyl.hamiltonianT_eq_of_le_neg w (mem_ofPred.1 hw).le) x
    rw [h'.fderiv_eq, fderiv_cylindrical_apply_stdComplexLineReal]
  · have h' : (fun w ↦ H w x) =ᶠ[𝓝 z] fun w ↦ Hp w.2 x :=
      eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds (not_le.1 h))
        fun w hw ↦ congrFun (hcyl.hamiltonianT_eq_of_le w (mem_ofPred.1 hw).le) x
    rw [h'.fderiv_eq, fderiv_cylindrical_apply_stdComplexLineReal]

/-- The Floer equation `∂_s u + J (∂_t u - X_H(u)) = 0` of a cylinder for the datum `H dt`. -/
private theorem floer_eq_zero_of_mem_floerCylinderSet {E : ℝ}
    (hu : u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E) (z : ℝ × ℝ) :
    fderiv ℝ u z stdComplexLineReal +
      J z (u z) (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z) (u z)) = 0 := by
  simpa using (ω.isComplexLinearMap_perturbedFDeriv_iff _ _ _ u z).1
    (isComplexLinearMap_of_mem_floerCylinderSet hu z)

omit [FiniteDimensional ℝ V] in
/-- The derivative `∂_s H_z(x)` is continuous in `(z, x)`. -/
private theorem continuous_fderiv_apply_stdComplexLineReal (hH : ContDiff ℝ 1 (uncurry H)) :
    Continuous fun p : (ℝ × ℝ) × V ↦ fderiv ℝ (fun w ↦ H w p.2) p.1 stdComplexLineReal :=
  ((ContDiff.fderiv (f := fun (p : (ℝ × ℝ) × V) (w : ℝ × ℝ) ↦ H w p.2) (m := 1) (n := 0)
    (hH.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst (by simp)).clm_apply
      contDiff_const).continuous

/-- `∂_s H` is integrable along a continuous map of the cylinder. -/
private theorem integrableOn_fderiv_apply_stdComplexLineReal
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : Continuous u) :
    IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1) :=
  (((continuous_fderiv_apply_stdComplexLineReal hH).comp
    (continuous_id.prodMk hu)).continuousOn.integrableOn_compact
      ((isCompact_Icc (a := -R) (b := R)).prod isCompact_Icc)).of_forall_sdiff_eq_zero
    (MeasurableSet.univ.prod measurableSet_Icc) fun _ hz ↦
      fderiv_apply_stdComplexLineReal_eq_zero hcyl (fun h ↦ hz.2 ⟨h, hz.1.2⟩) _

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) {xm xp : ℝ → V}
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hcyl hH hJ hHper hB hJt hxm hxp

/-- The two ends of a cylinder: the actions of its loops for the homotopy tend to the actions of the
orbits `x₋` and `x₊`. -/
private theorem tendsto_hamiltonianAction_of_mem_connectingCylinderSet
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atBot
        (𝓝 (ω.hamiltonianAction Hm xm)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atTop
        (𝓝 (ω.hamiltonianAction Hp xp)) := by
  obtain ⟨⟨E, hu⟩, hm, hp⟩ := hu
  constructor
  · refine (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
      (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_neg hJ hH).2 hu hxm hm).congr'
        ((eventually_le_atBot (-R)).mono fun s hs ↦ ?_)
    exact congrArg (ω.hamiltonianAction · _)
      (funext fun t ↦ (hcyl.hamiltonianT_eq_of_le_neg (s, t) hs).symm)
  · refine (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
      (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_pos hJ hH).2 hu hxp hp).congr'
        ((eventually_ge_atTop R).mono fun s hs ↦ ?_)
    exact congrArg (ω.hamiltonianAction · _)
      (funext fun t ↦ (hcyl.hamiltonianT_eq_of_le (s, t) hs).symm)

/-- **The action shift of a continuation cylinder.** Let `H_{(s, t)}` be a smooth homotopy of period
one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, and let `J` be smooth, cylindrical
near the ends and tamed by `ω` on the compact set `B`. Let `b` be integrable on `ℝ × [0, 1]` with
`-∂_s H_{(s, t)}(x) ≤ b(s, t)` for `x ∈ B`. If there is a Floer cylinder in `B` from the orbit `x₋`
of `H₋` to the orbit `x₊` of `H₊`, then `A(x₋) ≤ A(x₊) + ∫ b`. -/
theorem hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet {b : ℝ × ℝ → ℝ}
    (hb : IntegrableOn b ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hHb : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      -fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal ≤ b z)
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    ω.hamiltonianAction Hm xm ≤
      ω.hamiltonianAction Hp xp + ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z := by
  obtain ⟨hAm, hAp⟩ := tendsto_hamiltonianAction_of_mem_connectingCylinderSet hcyl hH hJ hHper hB
    hJt hxm hxp hu
  obtain ⟨⟨E, hu⟩, -, -⟩ := hu
  have hint := integrableOn_fderiv_apply_stdComplexLineReal hcyl (hH.of_le (by simp))
    (contDiff_of_mem_floerCylinderSet (n := 0) hu).continuous
  set f := fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal
  have hf : -∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, f z ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z := by
    rw [← integral_neg]
    exact setIntegral_mono_on hint.neg hb (MeasurableSet.univ.prod measurableSet_Icc)
      fun z hz ↦ hHb z hz _ (mem_of_mem_floerCylinderSet hu z)
  -- On `[-s, s] × [0, 1]` with `s > R`, which carries the whole integral of `∂_s H`, this is the
  -- action estimate over a rectangle.
  refine (le_of_tendsto_of_tendsto (hAm.comp tendsto_neg_atTop_atBot)
    (hAp.sub_const (∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, f z)) ?_).trans (by linarith)
  filter_upwards [eventually_gt_atTop R, eventually_ge_atTop 0] with s hs hs₀
  have hrect : ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, f z = ∫ z in Icc (-s) s ×ˢ Icc 0 1, f z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc)
      (prod_mono (subset_univ _) subset_rfl) fun z hz ↦
        fderiv_apply_stdComplexLineReal_eq_zero hcyl
          (fun h ↦ hz.2 ⟨⟨by linarith [h.1], h.2.trans hs.le⟩, hz.1.2⟩) _
  rw [hrect]
  exact ω.hamiltonianAction_le_hamiltonianAction_sub_integral (J := fun z ↦ J z (u z))
    (fun z _ ↦ hJt z _ (mem_of_mem_floerCylinderSet hu z)) (hH.of_le (by simp)) isOpen_univ
    (contDiff_of_mem_floerCylinderSet (n := 2) hu).contDiffOn (by linarith) (subset_univ _)
    (fun s _ ↦ by simpa using periodic_of_mem_floerCylinderSet hu s 0)
    fun z _ ↦ floer_eq_zero_of_mem_floerCylinderSet hu z

/-- **The energy bound of continuation cylinders.** Under the hypotheses of
`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet` on the
homotopy `H_{(s, t)}`, on `J` and on `b`, every Floer cylinder in `B` from the orbit `x₋` of `H₋` to
the orbit `x₊` of `H₊` has energy at most `A(x₊) - A(x₋) + ∫ b`. -/
theorem connectingCylinderSet_subset_floerCylinderSet {b : ℝ × ℝ → ℝ}
    (hb : IntegrableOn b ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hHb : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      -fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal ≤ b z) :
    ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp ⊆
      ω.floerCylinderSet J (fun _ _ ↦ 0) H B
        (ω.hamiltonianAction Hp xp - ω.hamiltonianAction Hm xm +
          ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z) := by
  intro u hu
  obtain ⟨hAm, hAp⟩ := tendsto_hamiltonianAction_of_mem_connectingCylinderSet hcyl hH hJ hHper hB
    hJt hxm hxp hu
  obtain ⟨⟨E, hu⟩, -, -⟩ := hu
  have hint := integrableOn_fderiv_apply_stdComplexLineReal hcyl (hH.of_le (by simp))
    (contDiff_of_mem_floerCylinderSet (n := 0) hu).continuous
  obtain ⟨hs, hper, hBu, hF, -⟩ := mem_floerCylinderSet.1 hu
  refine mem_floerCylinderSet.2 ⟨hs, hper, hBu, hF, ?_⟩
  rw [ω.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral
    (J := fun z ↦ J z (u z)) (fun z _ ↦ hJt z _ (hBu z)) (hH.of_le (by simp)) isOpen_univ
    (contDiff_of_mem_floerCylinderSet (n := 2) hu).contDiffOn (subset_univ _)
    (fun s ↦ by simpa using hper s 0)
    (fun z _ ↦ floer_eq_zero_of_mem_floerCylinderSet hu z) hint hAm hAp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sub_eq_add_neg _ (∫ _ in _, _), ← integral_neg]
  exact add_le_add_right (setIntegral_mono_on hint.neg hb
    (MeasurableSet.univ.prod measurableSet_Icc) fun z hz ↦ hHb z hz _ (hBu z)) _

/-- **The continuation cylinders between two orbits have bounded energy.** Let `H_{(s, t)}` be a
smooth homotopy of period one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, and let
`J` be smooth, cylindrical near the ends and tamed by `ω` on the compact set `B`. Then there is one
bound for the energy of all Floer cylinders in `B` from the orbit `x₋` of `H₋` to the orbit `x₊` of
`H₊`. -/
theorem exists_connectingCylinderSet_subset_floerCylinderSet :
    ∃ E, ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp ⊆
      ω.floerCylinderSet J (fun _ _ ↦ 0) H B E := by
  -- `∂_s H` vanishes outside `[-R, R]` and is bounded on the compact set `[-R, R] × [0, 1] × B`.
  obtain ⟨C, hC⟩ := (((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod hB).exists_bound_of_continuousOn
    (continuous_fderiv_apply_stdComplexLineReal (hH.of_le (by simp))).continuousOn
  refine ⟨_, connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB hJt hxm hxp
    (b := (Icc (-R) R ×ˢ Icc (0 : ℝ) 1).indicator fun _ ↦ C) ?_ fun z hz x hx ↦ ?_⟩
  · exact ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))).integrableOn
  · by_cases h : z ∈ Icc (-R) R ×ˢ Icc (0 : ℝ) 1
    · rw [indicator_of_mem h]
      exact (neg_le_abs _).trans (hC (z, x) ⟨h, hx⟩)
    · rw [indicator_of_notMem h, fderiv_apply_stdComplexLineReal_eq_zero hcyl fun h' ↦ h ⟨h', hz.2⟩,
        neg_zero]

end Homotopy

end TauCeti.SymplecticForm
