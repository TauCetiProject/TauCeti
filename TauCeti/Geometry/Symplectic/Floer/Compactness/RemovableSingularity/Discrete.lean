/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity
import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Topology.Codiscrete

/-!
# Removal of a discrete set of finite-energy punctures in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, taming a smooth almost complex structure `J₀`, and let `u` be a `C¹`,
`J₀`-holomorphic map on `U \ Z` for an open set `U` of `ℝ × ℝ` and a set `Z` without accumulation
points in `U` (`Zᶜ ∈ Filter.codiscreteWithin U`), for instance a finite set. If the energy density
of `u` is integrable on `U`, then `u` extends across the points of `Z` in `U` to a smooth map on
`U` which is `J₀`-holomorphic on all of `U`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy`). For a
finite set `Z` in a disc `B_R(0)`, the extension also has the area of `u` over `B_R(0)`, and over
small discs about the points of `Z` it has the area of `u` over the punctured discs
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eventuallyEq_and_contMDiffOn_ball_of_finite_energy`).

This is the form in which the removal of singularities is applied to the limits of Gromov–Floer
compactness, which converge off the finitely many bubbling points: the limit of rescaled Floer
solutions at a bubbling point is holomorphic for the structure frozen there off its own bubbling
points, and extends across them.

Each point `z` of `Z` in `U` has a punctured disc `B_R(z) \ {z}` in `U \ Z`, across which the
removal of one puncture
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`) fills `u`
smoothly with its limit at `z`. Doing this at every such point gives a map which near each point of
`U` agrees either with `u`, smooth off `Z` by elliptic regularity, or with one of these fillings.
It is holomorphic off `Z` because the Floer equation only depends on the germ of the map
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq`), and at the points
of `Z` by continuity
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_ne`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M}

open Classical in
/-- **Smooth removal of a discrete set of finite-energy punctures in a closed manifold.** Let `ω`
be a nondegenerate two-form on a compact boundaryless manifold `M` taming a smooth almost complex
structure `J₀`, uniformly tame with respect to an injective differentiable map `e : M → F` with
constant `c > 0`. Let `U` be an open set of `ℝ × ℝ` and `Z` a set without accumulation points in
`U`, such as a finite set. Let `u` be `C¹` and `J₀`-holomorphic on `U \ Z`, with integrable energy
density `ω(∂ₛu, ∂ₜu)` on `U`. Then there is a map `v`, equal to `u` on `U \ Z`, which is smooth and
`J₀`-holomorphic on `U`. -/
theorem IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {U Z : Set (ℝ × ℝ)} (hU : IsOpen U) (hZ : Zᶜ ∈ codiscreteWithin U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (U \ Z))
    (hhol : ∀ z ∈ U \ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) U) :
    ∃ v : ℝ × ℝ → M, EqOn v u (U \ Z) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v U ∧
      ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (v z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v z).toLinearMap := by
  have : Nonempty M := ⟨u 0⟩
  -- `U \ Z` is open, and `u` is smooth on it by elliptic regularity.
  have hUZ : IsOpen (U \ Z) := hU.sdiff_of_compl_mem_codiscreteWithin hZ
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (U \ Z) :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero J₀ hUZ hu hhol
  -- At each point of `Z` in `U`, the filling of `u` by its limit is smooth on a small disc.
  have hfill (z : ℝ × ℝ) (hz : z ∈ U ∩ Z) : ∃ q : M, ∃ R > 0, ball z R ⊆ U ∧
      (∀ y ∈ ball z R, y ≠ z → y ∉ Z) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (update u z q) (ball z R) := by
    obtain ⟨R, hR, hsub⟩ :=
      Metric.mem_nhdsWithin_iff.1 (hU.sdiff_mem_nhdsNE_of_compl_mem_codiscreteWithin hZ hz.1)
    have hRU : ball z R ⊆ U := fun y hy ↦ by
      by_cases hyz : y = z
      · exact hyz ▸ hz.1
      · exact (hsub ⟨hy, hyz⟩).1
    obtain ⟨q, -, hq⟩ := hω.exists_contMDiffOn_update_of_finite_energy J₀ hJ₀ he he_inj hc hJc
      hR (hu.mono hsub) (fun y hy ↦ hhol y (hsub hy)) (hint.mono_set hRU)
    exact ⟨q, R, hR, hRU, fun y hy hyz ↦ (hsub ⟨hy, hyz⟩).2, hq⟩
  choose! q R hR hRU hRZ hq using hfill
  set v : ℝ × ℝ → M := fun y ↦ if y ∈ Z then q y else u y with hv
  have hvu : EqOn v u (U \ Z) := fun y hy ↦ by simp [hv, hy.2]
  -- Near a point of `U \ Z` the map `v` is `u`; near a point `z` of `U ∩ Z` it is the filling.
  have hout (y : ℝ × ℝ) (hy : y ∈ U \ Z) : v =ᶠ[𝓝 y] u :=
    (hUZ.eventually_mem hy).mono fun _ hy' ↦ hvu hy'
  have hin (z : ℝ × ℝ) (hz : z ∈ U ∩ Z) : v =ᶠ[𝓝 z] update u z (q z) := by
    filter_upwards [ball_mem_nhds z (hR z hz)] with y hy
    by_cases hyz : y = z
    · subst hyz
      simp [hv, hz.2]
    · simp [hv, hRZ z hz y hy hyz, hyz]
  have hsmooth (y : ℝ × ℝ) (hy : y ∈ U) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v y := by
    by_cases hyZ : y ∈ Z
    · exact ((hq y ⟨hy, hyZ⟩).contMDiffAt (ball_mem_nhds y (hR y ⟨hy, hyZ⟩))).congr_of_eventuallyEq
        (hin y ⟨hy, hyZ⟩)
    · exact (hsm.contMDiffAt (hUZ.mem_nhds ⟨hy, hyZ⟩)).congr_of_eventuallyEq (hout y ⟨hy, hyZ⟩)
  have hholv (y : ℝ × ℝ) (hy : y ∈ U \ Z) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap :=
    ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hout y hy) (hhol y hy)
  refine ⟨v, hvu, fun y hy ↦ (hsmooth y hy).contMDiffWithinAt, fun y hy ↦ ?_⟩
  by_cases hyZ : y ∈ Z
  · -- At a filled point, holomorphy extends from the punctured disc.
    have hyUZ : y ∈ U ∩ Z := ⟨hy, hyZ⟩
    exact isComplexLinearMap_perturbedMFDeriv_zero_of_forall_ne ω J₀ isOpen_ball
      (fun y' hy' ↦ ((hsmooth y' (hRU y hyUZ hy')).of_le (by norm_cast)).contMDiffWithinAt)
      (mem_ball_self (hR y hyUZ))
      fun y' hy' hne ↦ hholv y' ⟨hRU y hyUZ hy', hRZ y hyUZ y' hy' hne⟩
  · exact hholv y ⟨hy, hyZ⟩

/-- **Smooth removal of finitely many finite-energy punctures in a disc, with areas.** This is the
form of `IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy` for a finite set of
punctures in a disc, keeping track of the areas. Let `v` be `C¹` and holomorphic for a smooth
structure `J₀`, tamed by `ω`, with integrable area density on `B_R(0) \ Z` for a finite set `Z`.
Then `v` has the germ, off `Z`, of a map `w` which is smooth and `J₀`-holomorphic on `B_R(0)`.
The area density of `w` is integrable on `B_R(0)`, its area there is that of `v` on `B_R(0) \ Z`,
and for small `r > 0` its area over `B_r(z)`, `z ∈ Z`, is nonnegative and is that of `v` over the
punctured disc `B_r(z) \ {z}`. -/
theorem IsNondegenerate.exists_eventuallyEq_and_contMDiffOn_ball_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {R : ℝ} {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ ball (0 : ℝ × ℝ) R) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (ball 0 R \ ↑Z))
    (hhol : ∀ y ∈ ball (0 : ℝ × ℝ) R \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R \ ↑Z)) :
    ∃ w : ℝ × ℝ → M, (∀ y ∈ ball (0 : ℝ × ℝ) R \ ↑Z, w =ᶠ[𝓝 y] v) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w (ball 0 R) ∧
      (∀ y ∈ ball (0 : ℝ × ℝ) R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (w y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w) (ball 0 R) ∧
      ∫ y in ball 0 R, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y =
        ∫ y in ball 0 R \ ↑Z, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ∧
      ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y =
          ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y ∧
        0 ≤ ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hZc : (↑Z : Set (ℝ × ℝ))ᶜ ∈ codiscreteWithin (ball (0 : ℝ × ℝ) R) :=
    compl_finite_mem_codiscreteWithin Z.finite_toSet
  have hZnull : volume (↑Z : Set (ℝ × ℝ)) = 0 := Z.finite_toSet.measure_zero _
  obtain ⟨w, hwv, hwC, hwhol⟩ := hω.exists_eqOn_and_contMDiffOn_of_finite_energy J₀ hJ₀ he
    he_inj hc hJc isOpen_ball hZc hv hhol (hint.congr_set_ae (sdiff_null_ae_eq_self hZnull).symm)
  have hS : IsOpen (ball (0 : ℝ × ℝ) R \ ↑Z) := isOpen_ball.sdiff Z.finite_toSet.isClosed
  have hwv' (y : ℝ × ℝ) (hy : y ∈ ball 0 R \ ↑Z) : w =ᶠ[𝓝 y] v :=
    (hS.eventually_mem hy).mono fun _ h ↦ hwv h
  -- Off `Z`, the area density only depends on the germ of the map.
  have hdens : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w)
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R \ ↑Z) := fun y hy ↦
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hwv' y hy)
  -- Removing a null set `N` from `T ⊆ B_R(0)` with `T \ N` off `Z` changes no area.
  have harea {T N : Set (ℝ × ℝ)} (hT : MeasurableSet T) (hNm : MeasurableSet N)
      (hN : volume N = 0) (hTN : T \ N ⊆ ball 0 R \ ↑Z) :
      ∫ y in T, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y =
        ∫ y in T \ N, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y := by
    rw [← setIntegral_congr_set (sdiff_null_ae_eq_self hN)]
    exact setIntegral_congr_fun (hT.diff hNm) (hdens.mono hTN)
  refine ⟨w, hwv', hwC, hwhol, (hint.congr_fun hdens.symm hS.measurableSet).congr_set_ae
    (sdiff_null_ae_eq_self hZnull).symm,
    harea measurableSet_ball Z.finite_toSet.measurableSet hZnull subset_rfl, fun z hz ↦ ?_⟩
  -- A small disc about `z` lies in `B_R(0)` and meets `Z` only at `z`.
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.isOpen_iff.1
    (isOpen_ball.inter (Z.finite_toSet.sdiff (t := {z})).isClosed.isOpen_compl) z
    ⟨hZ hz, fun h ↦ h.2 rfl⟩
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
  have hsub : ball z r ⊆ ball 0 R ∩ (↑Z \ {z})ᶜ := (ball_subset_ball hr.2).trans hr₀s
  refine ⟨(harea measurableSet_ball (measurableSet_singleton z) (measure_singleton z)
    fun y hy ↦ ⟨(hsub hy.1).1, fun hyZ ↦ (hsub hy.1).2 ⟨hyZ, hy.2⟩⟩).symm,
    setIntegral_nonneg measurableSet_ball fun y hy ↦ ?_⟩
  exact floerEnergyDensity_nonneg hω (hJ₀ _) (hwhol y (hsub hy).1)

end TauCeti.SmoothTwoForm
