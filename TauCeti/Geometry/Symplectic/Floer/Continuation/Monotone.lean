/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Monotone continuation cylinders between orbits of equal action are stationary

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `H_{(s, t)}` be a homotopy
from `H₋` to `H₊`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, which is *monotone*:
`∂_s H ≥ 0`. The energy of a Floer cylinder `u` of the homotopy from an orbit `x₋` of `H₋` to an
orbit `x₊` of `H₊` is at most `A(x₊) - A(x₋)`
(`TauCeti.SymplecticForm.connectingCylinderSet_subset_floerCylinderSet`, with `b = 0`). This file
draws the conclusion in the extreme case.

* **Zero energy.** A Floer cylinder of energy zero for the data `(J, 0, H_{(s, t)})` is stationary,
  `u(s, t) = u(0, t)` (`TauCeti.SymplecticForm.apply_eq_apply_zero_of_mem_floerCylinderSet_zero`).
  Here `H` may depend on `s`; for `s`-independent data this is one direction of
  `TauCeti.SymplecticForm.lintegral_floerEnergyDensity_eq_zero_iff`.
* **Rigidity.** If `A(x₊) ≤ A(x₋)`, the only possible cylinder from `x₋` to `x₊` is the stationary
  one, `u(s, t) = x₋(t)`
  (`TauCeti.SymplecticForm.eq_comp_snd_of_mem_connectingCylinderSet_of_monotone`).
* **The cylinder over a common orbit.** If `x` is a one-periodic orbit of every `H_{(s, ·)}`, the
  stationary cylinder over `x` solves the Floer equation of the homotopy. So if moreover
  `A_{H₊}(x) ≤ A_{H₋}(x)`, it is the only Floer cylinder from `x` to `x`
  (`TauCeti.SymplecticForm.connectingCylinderSet_eq_singleton_of_monotone`).

The set `B` in which the cylinders take their values is arbitrary, and may be all of `V`: a
cylinder with ends at two periodic orbits is bounded
(`TauCeti.SymplecticForm.isBounded_range_of_mem_connectingCylinderSet`), so the energy estimate for
compact sets applies to each cylinder separately. No regularity of the data is assumed, and none is
claimed: the stationary cylinder need not be cut out transversely.

The action `A` (`TauCeti.SymplecticForm.hamiltonianAction`) increases along Floer trajectories.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §3, on monotone homotopies and continuation maps between different slopes.
-/

public section

open Bornology Filter Function MeasureTheory Set
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {B : Set V} {xm xp : ℝ → V} {u : ℝ × ℝ → V}

/-- **Floer cylinders of zero energy are stationary.** Let `K_{(s, t)}` be a `C¹` family of
Hamiltonians, which may depend on `s`, and let `J` be tamed by `ω` on `B`. A Floer cylinder `u` in
`B` for the data `(J, 0, K)` with energy at most zero satisfies `u(s, t) = u(0, t)`. -/
theorem apply_eq_apply_zero_of_mem_floerCylinderSet_zero (hKt : ContDiff ℝ 1 (uncurry Kt))
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (hu : u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) Kt B 0)
    (s t : ℝ) : u (s, t) = u (0, t) := by
  have hu₁ : ContDiff ℝ 1 u := contDiff_of_mem_floerCylinderSet (n := 1) hu
  have hF := isComplexLinearMap_of_mem_floerCylinderSet hu
  have hT (z : ℝ × ℝ) := hJt z _ (mem_of_mem_floerCylinderSet hu z)
  have hsub : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
  have hc : Continuous fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) Kt u z) :=
    ENNReal.continuous_ofReal.comp (continuousOn_univ.1
      (ω.continuousOn_floerEnergyDensity isOpen_univ hu₁.contDiffOn contDiffOn_const
        hKt.contDiffOn))
  -- The energy density is continuous and has zero integral, so it vanishes on the open strip.
  have hE : ∫⁻ z in (univ : Set ℝ) ×ˢ Ioo 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) Kt u z) = 0 :=
    le_antisymm ((lintegral_mono_set hsub).trans
      ((setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hu).trans_eq
        ENNReal.ofReal_zero)) zero_le
  have hzero := Measure.eqOn_open_of_ae_eq
    ((lintegral_eq_zero_iff' hc.aemeasurable).1 hE) hopen hc.continuousOn continuousOn_const
  -- There the perturbed derivative of the solution vanishes, and with it `∂_s u`.
  have hds : EqOn (fun z ↦ fderiv ℝ u z (1, 0)) 0 ((univ : Set ℝ) ×ˢ Ioo 0 1) := fun z hz ↦ by
    have h := (ω.floerEnergyDensity_eq_zero_iff (hT z) (hF z)).1
      (le_antisymm (ENNReal.ofReal_eq_zero.1 (hzero hz))
        (ω.floerEnergyDensity_nonneg (hT z) (hF z)))
    have h' := ω.perturbedFDeriv_apply_stdComplexLineReal (fun _ _ ↦ 0) Kt u z
    rw [h, hamiltonianVectorField_const, Pi.zero_apply, sub_zero, stdComplexLineReal_eq] at h'
    exact h'.symm
  have hstat := (fderiv_fst_eqOn_zero_iff fun z _ ↦ hu₁.differentiable one_ne_zero z).1 hds
  -- The loops `u(s, ·)` and `u(0, ·)` agree on `(0, 1)`, so on `[0, 1]`, so everywhere.
  have hcont (s : ℝ) : Continuous fun t ↦ u (s, t) := hu₁.continuous.comp (by fun_prop)
  have hIcc : EqOn (fun t ↦ u (s, t)) (fun t ↦ u (0, t)) (Icc 0 1) := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact EqOn.closure (fun t ht ↦ hstat s t ht) (hcont s) (hcont 0)
  have hper (s : ℝ) : Periodic (fun t ↦ u (s, t)) 1 := periodic_of_mem_floerCylinderSet hu s
  refine congrFun ((hper s).eq_of_eqOn_Ico (hper 0) one_pos 0 fun t ht ↦ ?_) t
  rw [zero_add] at ht
  exact hIcc (Ico_subset_Icc_self ht)

/-- **Floer cylinders between periodic loops are bounded.** A Floer cylinder whose loops converge
uniformly to loops `x₋` and `x₊` at its ends has bounded image. -/
theorem isBounded_range_of_mem_connectingCylinderSet
    (hu : u ∈ ω.connectingCylinderSet J Ks Kt B xm xp) : IsBounded (range u) := by
  obtain ⟨⟨E, hu⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hu
  have hcont : Continuous u := (contDiff_of_mem_floerCylinderSet (n := 0) hu).continuous
  have hper := periodic_of_mem_floerCylinderSet hu
  -- A uniform limit of the loops is continuous and periodic, so bounded, and so is every loop
  -- near it.
  have hend {l : Filter ℝ} [l.NeBot] {x : ℝ → V}
      (h : TendstoUniformly (fun s t ↦ u (s, t)) x l) :
      ∃ C, ∀ᶠ s in l, ∀ t, ‖u (s, t)‖ ≤ C := by
    have hx : Continuous x := h.continuous (.of_forall fun s ↦ hcont.comp (by fun_prop))
    have hxper : Periodic x 1 := fun t ↦ tendsto_nhds_unique (h.tendsto_at (t + 1))
      (by simpa only [hper] using h.tendsto_at t)
    obtain ⟨C, hC⟩ := (hxper.isBounded_of_continuous one_ne_zero hx).exists_norm_le
    refine ⟨C + 1, (Metric.tendstoUniformly_iff.1 h 1 one_pos).mono fun s hs t ↦ ?_⟩
    have h₁ := norm_le_norm_add_norm_sub (x t) (u (s, t))
    have h₂ := hC _ (mem_range_self t)
    have h₃ := hs t
    rw [dist_eq_norm] at h₃
    linarith
  obtain ⟨Cm, hCm⟩ := hend hm
  obtain ⟨Cp, hCp⟩ := hend hp
  obtain ⟨a, ha⟩ := eventually_atBot.1 hCm
  obtain ⟨b, hb⟩ := eventually_atTop.1 hCp
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hcont.continuousOn
  refine isBounded_iff_forall_norm_le.2 ⟨max C (max Cm Cp), ?_⟩
  rintro _ ⟨⟨s, t⟩, rfl⟩
  rcases le_or_gt s a with hsa | hsa
  · exact (ha s hsa t).trans (le_max_of_le_right (le_max_left _ _))
  rcases le_or_gt b s with hsb | hsb
  · exact (hb s hsb t).trans (le_max_of_le_right (le_max_right _ _))
  obtain ⟨t', ht', heq⟩ := Periodic.exists_mem_Ico₀ (f := fun t ↦ u (s, t)) (hper s) one_pos t
  exact (congrArg norm heq).trans_le
    ((hC (s, t') ⟨⟨hsa.le, hsb.le⟩, Ico_subset_Icc_self ht'⟩).trans (le_max_left _ _))

/-- **The stationary cylinder over a common orbit.** If `x` is a one-periodic orbit in `B` of every
Hamiltonian `H_{(s, ·)}` of a smooth family, the map `(s, t) ↦ x(t)` is a Floer cylinder from `x`
to `x` for the data `(J, 0, H_{(s, t)})`, whatever `J` is. -/
theorem comp_snd_mem_connectingCylinderSet {H : ℝ × ℝ → V → ℝ} {x : ℝ → V}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hper : Periodic x 1)
    (hx : ∀ s t, HasDerivAt x (ω.hamiltonianVectorField (H (s, t)) (x t)) t) (hxB : ∀ t, x t ∈ B) :
    (fun z ↦ x z.2) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x x := by
  -- At `z = (s, t)` the data are those of the `s`-independent Hamiltonian `H_{(s, ·)}`.
  have hzero (z : ℝ × ℝ) : ω.perturbedFDeriv (fun _ _ ↦ 0) H (fun w ↦ x w.2) z = 0 := by
    refine (ω.perturbedFDeriv_congr (Kt' := fun w ↦ H (z.1, w.2)) _ rfl rfl).trans
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [perturbedFDeriv_comp_snd_apply (H := fun t ↦ H (z.1, t)) (hx z.1 z.2).differentiableAt,
      (hx z.1 z.2).deriv, sub_self, smul_zero, zero_apply]
  have hxs : ContDiff ℝ (⊤ : ℕ∞) x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤)
    (H := fun t ↦ H (0, t))
    (hH.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)) (hx 0)
  refine mem_connectingCylinderSet.2 ⟨⟨0, mem_floerCylinderSet.2 ⟨hxs.comp contDiff_snd,
    fun _ t ↦ hper t, fun z ↦ hxB z.2, fun z ↦ ?_, ?_⟩⟩, ?_, ?_⟩
  · rw [hzero, isComplexLinearMap_stdComplexLine_iff]
    simp
  · simp [floerEnergyDensity_def, hzero]
  all_goals exact fun v hv ↦ .of_forall fun _ _ ↦ refl_mem_uniformity hv

end NormedSpace

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ : ℝ × ℝ → V}
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (hJt : ∀ z, ∀ x ∈ closure B, ω.Tames (J z x))
  (hmono : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ closure B,
    0 ≤ fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal)
include hcyl hH hJ hHper hJt hmono

/-- **Rigidity of monotone continuation cylinders.** Let `H_{(s, t)}` be a smooth homotopy of period
one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, with `∂_s H ≥ 0` on the closure of
`B`, and let `J` be smooth, cylindrical near the ends and tamed by `ω` on the closure of `B`. Let
`x₋` and `x₊` be orbits of `H₋` and `H₊` with `A(x₊) ≤ A(x₋)`. Then a Floer cylinder in `B` from
`x₋` to `x₊` is the stationary cylinder `(s, t) ↦ x₋(t)`; in particular `x₊ = x₋` if there is
one. The set `B` need not be bounded. -/
theorem eq_comp_snd_of_mem_connectingCylinderSet_of_monotone {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hA : ω.hamiltonianAction Hp xp ≤ ω.hamiltonianAction Hm xm) {u : ℝ × ℝ → V}
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) : u = fun z ↦ xm z.2 := by
  -- The cylinder lies in the compact set `C`, the closure of its image, where the energy estimate
  -- applies.
  set C := closure (range u)
  have hC : IsCompact C := (isBounded_range_of_mem_connectingCylinderSet hu).isCompact_closure
  obtain ⟨⟨E, huE⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hu
  have hCB : C ⊆ closure B :=
    closure_mono (range_subset_iff.2 (mem_of_mem_floerCylinderSet huE))
  have huC : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H C xm xp :=
    mem_connectingCylinderSet.2 ⟨⟨E, mem_floerCylinderSet.2 ⟨(mem_floerCylinderSet.1 huE).1,
      periodic_of_mem_floerCylinderSet huE, fun z ↦ subset_closure (mem_range_self z),
      isComplexLinearMap_of_mem_floerCylinderSet huE,
      setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet huE⟩⟩, hm, hp⟩
  have hJC (z : ℝ × ℝ) (x : V) (hx : x ∈ C) := hJt z x (hCB hx)
  have h0 : u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H C 0 :=
    floerCylinderSet_mono subset_rfl (by simpa using hA)
      (connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hC hJC hxm hxp
        (b := fun _ ↦ 0) integrableOn_zero (fun z hz x hx ↦ by simpa using hmono z hz x (hCB hx))
        huC)
  -- So the cylinder is stationary, and equal to its negative end.
  have hstat := apply_eq_apply_zero_of_mem_floerCylinderSet_zero (hH.of_le (by simp)) hJC h0
  refine funext fun ⟨s, t⟩ ↦ (hstat s t).trans (tendsto_nhds_unique ?_ (hm.tendsto_at t))
  exact tendsto_const_nhds.congr fun s ↦ (hstat s t).symm

/-- **The stationary cylinder is the only one.** Under the hypotheses of
`TauCeti.SymplecticForm.eq_comp_snd_of_mem_connectingCylinderSet_of_monotone` on the monotone
homotopy `H_{(s, t)}` and on `J`, let `x` be a one-periodic orbit in `B` of every Hamiltonian
`H_{(s, ·)}`, whose action for `H₊` is at most its action for `H₋`. Then there is exactly one Floer
cylinder in `B` from `x` to `x`, the stationary cylinder `(s, t) ↦ x(t)`. -/
theorem connectingCylinderSet_eq_singleton_of_monotone {x : ℝ → V}
    (hper : Periodic x 1)
    (hx : ∀ s t, HasDerivAt x (ω.hamiltonianVectorField (H (s, t)) (x t)) t) (hxB : ∀ t, x t ∈ B)
    (hA : ω.hamiltonianAction Hp x ≤ ω.hamiltonianAction Hm x) :
    ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x x = {fun z ↦ x z.2} :=
  eq_singleton_iff_unique_mem.2 ⟨comp_snd_mem_connectingCylinderSet hH hper hx hxB,
    fun _ hu ↦ eq_comp_snd_of_mem_connectingCylinderSet_of_monotone hcyl hH hJ hHper hJt hmono
      (fun t ↦ hcyl.hamiltonianT_eq_of_le_neg (-R, t) le_rfl ▸ hx (-R) t)
      (fun t ↦ hcyl.hamiltonianT_eq_of_le (R, t) le_rfl ▸ hx R t) hA hu⟩

end InnerProductSpace

end TauCeti.SymplecticForm
