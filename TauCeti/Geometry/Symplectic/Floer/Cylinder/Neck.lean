/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.CountablyGenerated

/-!
# Floer necks and their translates

Let `H` be a one-periodic Hamiltonian on a symplectic vector space `(V, ω)` and `J` a one-periodic
family of almost complex structures. A *Floer neck* over a set `S` of heights is a smooth solution
`u` of the Floer equation on `S × ℝ`, of period one in `t`, with values in a set `K` and energy at
most `E` (`TauCeti.SymplecticForm.IsFloerNeck`). For `S = (a, b)` this is a finite cylinder, as in
the neck along which two punctured surfaces are plumbed, and for `S = (a, ∞)` it is a half-cylinder,
as at an end of a punctured surface.

Read at heights `σ_n` that move away from the ends of the `S_n`, in the sense that `σ_n + r ∈ S_n`
for large `n`, for every `r`, a sequence of necks in a compact set, over open intervals `S_n`, has
a subsequence converging in `C¹`, locally uniformly on the plane, to a Floer cylinder. No energy can
concentrate at a point, since a vector space contains no nonconstant holomorphic spheres. This file
proves this compactness statement and two consequences that do not mention subsequences.

## Main definitions

* `TauCeti.SymplecticForm.IsFloerNeck`: Floer solutions over a set of heights.

## Main results

* `TauCeti.SymplecticForm.IsFloerNeck.exists_subseq_tendstoLocallyUniformly_comp_add`: translates of
  necks have a subsequence converging to a Floer cylinder.
* `TauCeti.SymplecticForm.IsFloerNeck.tendstoLocallyUniformly_fderiv_comp_add`: if translates of
  necks converge pointwise, their derivatives converge locally uniformly.
* `TauCeti.SymplecticForm.IsFloerNeck.tendsto_hamiltonianAction_comp_add`: if translates of necks
  converge locally uniformly, the actions of their loops converge.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on necks between punctured surfaces.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

/-- `ω.IsFloerNeck H J K E S u` says that over the set `S` of heights, that is, on `S × ℝ`, the map
`u` is a smooth solution of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0`, of period
one in `t`, with values in `K` and with energy at most `E`. Nothing is asked of the values of `u`
at other heights. -/
structure IsFloerNeck {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (E : ℝ) (S : Set ℝ) (u : ℝ × ℝ → V) :
    Prop where
  /-- The neck is smooth. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) u (S ×ˢ univ)
  /-- The loops of the neck have period one. -/
  periodic : ∀ s ∈ S, Periodic (fun t ↦ u (s, t)) 1
  /-- The neck takes values in `K`. -/
  mem : ∀ s ∈ S, ∀ t, u (s, t) ∈ K
  /-- The neck solves the Floer equation, in the form `(du - X_H ⊗ dt)^{0,1} = 0`. -/
  isComplexLinearMap : ∀ z ∈ S ×ˢ (univ : Set ℝ),
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)
  /-- The neck has energy at most `E`. -/
  setLIntegral_floerEnergyDensity_le : ∫⁻ z in S ×ˢ Icc 0 1,
    ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ ENNReal.ofReal E

namespace IsFloerNeck

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E : ℝ} {S : Set ℝ} {u : ℝ × ℝ → V}

/-- A neck is of class `C^n` for every natural number `n`. -/
theorem contDiffOn_nat (h : ω.IsFloerNeck H J K E S u) (n : ℕ) :
    ContDiffOn ℝ n u (S ×ˢ univ) :=
  h.contDiffOn.of_le (mod_cast le_top)

/-- A neck restricts to a neck over fewer heights. -/
theorem mono (h : ω.IsFloerNeck H J K E S u) {S' : Set ℝ} (hS : S' ⊆ S) :
    ω.IsFloerNeck H J K E S' u where
  contDiffOn := h.contDiffOn.mono (prod_mono hS subset_rfl)
  periodic s hs := h.periodic s (hS hs)
  mem s hs := h.mem s (hS hs)
  isComplexLinearMap z hz := h.isComplexLinearMap z ⟨hS hz.1, hz.2⟩
  setLIntegral_floerEnergyDensity_le :=
    (lintegral_mono_set (prod_mono hS subset_rfl)).trans h.setLIntegral_floerEnergyDensity_le

/-- **Translates of necks are necks.** -/
theorem comp_add_right (h : ω.IsFloerNeck H J K E S u) (c : ℝ) :
    ω.IsFloerNeck H J K E ((· + c) ⁻¹' S) fun z ↦ u (z + (c, 0)) where
  contDiffOn := h.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn
    fun _ hz ↦ ⟨hz.1, mem_univ _⟩
  periodic s hs t := by simpa using h.periodic (s + c) hs t
  mem s hs t := by simpa using h.mem (s + c) hs t
  isComplexLinearMap z hz := isComplexLinearMap_perturbedFDeriv_comp_add_right c z
    (h.isComplexLinearMap _ ⟨hz.1, mem_univ _⟩)
  setLIntegral_floerEnergyDensity_le := by
    have hpre : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' (S ×ˢ Icc (0 : ℝ) 1) =
        ((· + c) ⁻¹' S) ×ˢ Icc 0 1 := by ext; simp
    have hE := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u (c, 0) (S ×ˢ Icc 0 1)
    simp only [floerEnergyDensity_constSmooth, hpre, Prod.snd_add, add_zero] at hE
    exact hE.trans_le h.setLIntegral_floerEnergyDensity_le

/-- The action increases along a neck over an open interval. -/
theorem monotoneOn_hamiltonianAction [S.OrdConnected] (h : ω.IsFloerNeck H J K E S u)
    (hS : IsOpen S) (hH : ContDiff ℝ 1 (uncurry H)) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    MonotoneOn (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) S :=
  ω.monotoneOn_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (u z)) hS hH
    (h.contDiffOn_nat 2) h.periodic (fun z hz ↦ hJt _ _ (h.mem z.1 hz.1 z.2))
    fun z hz ↦ h.isComplexLinearMap z ⟨hz.1, mem_univ _⟩

/-- A neck over an interval takes every action between those of two of its loops. -/
theorem exists_hamiltonianAction_eq [hSc : S.OrdConnected] (h : ω.IsFloerNeck H J K E S u)
    (hH : Continuous (uncurry H)) {s s' c : ℝ} (hs : s ∈ S) (hs' : s' ∈ S)
    (hsc : ω.hamiltonianAction H (fun t ↦ u (s, t)) ≤ c)
    (hcs' : c ≤ ω.hamiltonianAction H (fun t ↦ u (s', t))) :
    ∃ σ ∈ S, ω.hamiltonianAction H (fun t ↦ u (σ, t)) = c := by
  -- A smooth step from `s` to `s'` makes the neck a map on the plane.
  set γ : ℝ → ℝ := fun r ↦ s + Real.smoothTransition r * (s' - s)
  have hγS (r : ℝ) : γ r ∈ S := hSc.uIcc_subset hs hs' (by
    rw [← segment_eq_uIcc]
    exact ⟨1 - Real.smoothTransition r, Real.smoothTransition r,
      sub_nonneg.2 (Real.smoothTransition.le_one r), Real.smoothTransition.nonneg r, by ring,
      by simp only [γ, smul_eq_mul]; ring⟩)
  have hγ : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ (γ z.1, z.2) :=
    (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const)).prodMk contDiff_snd
  have hcont : Continuous fun r ↦ ω.hamiltonianAction H (fun t ↦ u (γ r, t)) :=
    ω.continuous_hamiltonianAction_slice hH (u := fun z ↦ u (γ z.1, z.2))
      (contDiffOn_univ.1 ((h.contDiffOn_nat 1).comp hγ.contDiffOn fun z _ ↦
        ⟨hγS z.1, mem_univ _⟩))
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hcont
    ⟨0, by simpa [γ] using hsc⟩ ⟨1, by simpa [γ] using hcs'⟩
  exact ⟨γ r, hγS r, hr⟩

/-- The energy of a neck over a bounded number of periods is bounded: over `S × [-k, k)` it is at
most `2 k E`. -/
private theorem setLIntegral_le_mul (h : ω.IsFloerNeck H J K E S u) (hS : IsOpen S)
    (hHper : Periodic H 1) (k : ℕ) :
    ∫⁻ z in S ×ˢ Ico (-(k : ℝ)) k,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
      ENNReal.ofReal ((2 * k : ℕ) * E) := by
  classical
  have ho : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  -- Extended by a constant, the neck is periodic on the plane.
  set v : ℝ × ℝ → V := (S ×ˢ (univ : Set ℝ)).piecewise u 0
  have hv (z : ℝ × ℝ) (hz : z ∈ S ×ˢ (univ : Set ℝ)) : v =ᶠ[𝓝 z] u :=
    eventuallyEq_of_mem (ho.mem_nhds hz) fun w hw ↦ piecewise_eq_of_mem _ _ _ hw
  have hvper : Periodic v ((0 : ℝ), (1 : ℝ)) := by
    rintro ⟨s, t⟩
    by_cases hs : s ∈ S
    · simpa [v, piecewise, hs] using h.periodic s hs t
    · simp [v, hs]
  have hg : Periodic (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ H w.2) v z)) ((0 : ℝ), (1 : ℝ)) := fun z ↦ congrArg ENNReal.ofReal
    (ω.periodic_floerEnergyDensity (fun _ ↦ rfl) (fun ⟨s, t⟩ ↦ by simpa using hHper t) hvper z)
  have heq (T : Set ℝ) (hT : MeasurableSet T) : ∫⁻ z in S ×ˢ T,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
        ∫⁻ z in S ×ˢ T,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) :=
    setLIntegral_congr_fun (hS.measurableSet.prod hT) fun z hz ↦ by
      rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hv z ⟨hz.1, mem_univ _⟩)]
  rw [heq _ measurableSet_Ico, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (hg.setLIntegral_prod_le_natCast_mul_of_subset_Ico hS.measurableSet (n := -k)
    (k := 2 * k) fun t ht ↦ ⟨by simpa using ht.1, ?_⟩).trans ?_
  · push_cast
    linarith [ht.2]
  · rw [← heq _ measurableSet_Icc]
    gcongr
    exact h.setLIntegral_floerEnergyDensity_le

end NormedSpace

section Data

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E : ℝ}
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
include hH hHper hJ hK hJt

/-- **Translates of necks converge to a cylinder.** Let `u_n` be Floer necks over intervals `S_n`,
with energy at most `E` in a compact set, and let `σ_n` be heights that move away from the ends of
the intervals: for every `r`, `σ_n + r ∈ S_n` for large `n`. Then a subsequence of the translates
`u_n(· + (σ_n, 0))` converges in `C¹`, locally uniformly on the plane, to a smooth Floer cylinder
with energy at most `E`. -/
theorem exists_subseq_tendstoLocallyUniformly_comp_add {u : ℕ → ℝ × ℝ → V} {S : ℕ → Set ℝ}
    [hSc : ∀ n, (S n).OrdConnected] (hu : ∀ n, ω.IsFloerNeck H J K E (S n) (u n)) {σ : ℕ → ℝ}
    (hσ : ∀ r, ∀ᶠ n in atTop, σ n + r ∈ S n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ × ℝ → V, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ s, Periodic (fun t ↦ g (s, t)) 1) ∧ (∀ z, g z ∈ K) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g z) ≤ ENNReal.ofReal E ∧
      TendstoLocallyUniformly (fun n z ↦ u (φ n) (z + (σ (φ n), 0))) g atTop ∧
      TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (u (φ n)) (z + (σ (φ n), 0))) (fderiv ℝ g)
        atTop := by
  set U : ℕ → Set (ℝ × ℝ) := fun j ↦ Ioo (-(j : ℝ)) j ×ˢ Ioo (-(j : ℝ)) j
  have hcov (z : ℝ × ℝ) : ∃ j, z ∈ U j := by
    obtain ⟨j, hj⟩ := exists_nat_gt ‖z‖
    exact ⟨j, abs_lt.1 ((norm_fst_le z).trans_lt hj), abs_lt.1 ((norm_snd_le z).trans_lt hj)⟩
  have hU : ⋃ j, U j = univ := iUnion_eq_univ_iff.2 hcov
  have hmono : Monotone U := fun i j hij ↦ by
    have h : (i : ℝ) ≤ j := mod_cast hij
    exact prod_mono (Ioo_subset_Ioo (by linarith) h) (Ioo_subset_Ioo (by linarith) h)
  -- The translates are eventually necks over `(-j, j)`.
  have hw (j : ℕ) : ∀ᶠ n in atTop,
      ω.IsFloerNeck H J K E (Ioo (-(j : ℝ)) j) fun z ↦ u n (z + (σ n, 0)) := by
    filter_upwards [hσ (-j), hσ j] with n h₁ h₂
    exact ((hu n).comp_add_right (σ n)).mono fun s hs ↦
      (hSc n).out h₁ h₂ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hHz : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z : ℝ × ℝ ↦ H z.2) := contDiff_uncurry_cylindrical hH
  have hJz : ContDiff ℝ (⊤ : ℕ∞) fun p : (ℝ × ℝ) × V ↦
      (J p.1.2 p.2).toLinearMap.toContinuousLinearMap :=
    hJ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨φ, g, hφ, hg, hgK, hgfl, hgE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_iUnion (U := U)
      (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2)
      (fun j ↦ isOpen_Ioo.prod isOpen_Ioo) hmono hK contDiffOn_const hHz.contDiffOn hJz.contDiffOn
      (fun z _ x hx ↦ hJt z.2 x hx) (u := fun n z ↦ u n (z + (σ n, 0)))
      (fun j ↦ (hw j).mono fun n h ↦ (h.contDiffOn_nat 1).mono (prod_mono subset_rfl
        (subset_univ _)))
      (fun j ↦ (hw j).mono fun n h z hz ↦ h.mem z.1 hz.1 z.2)
      (fun j ↦ (hw j).mono fun n h z hz ↦ h.isComplexLinearMap z ⟨hz.1, mem_univ _⟩)
      (E := fun j ↦ (2 * j : ℕ) * E) fun j ↦ (hw j).mono fun n h ↦
        (lintegral_mono_set (prod_mono subset_rfl Ioo_subset_Ico_self)).trans
          (h.setLIntegral_le_mul isOpen_Ioo hHper j)
  rw [hU] at hg hgK hgfl hgE hconv hdconv
  rw [tendstoLocallyUniformlyOn_univ] at hconv hdconv
  have hev (s : ℝ) : ∀ᶠ n in atTop, s + σ (φ n) ∈ S (φ n) :=
    (hφ.tendsto_atTop.eventually (hσ s)).mono fun n hn ↦ by rwa [add_comm]
  refine ⟨φ, hφ, g, contDiffOn_univ.1 hg, fun s t ↦ ?_, fun z ↦ hgK (mem_univ z),
    fun z ↦ hgfl z (mem_univ z), ?_, hconv, hdconv.congr fun n z ↦ fderiv_comp_add_right _⟩
  · refine tendsto_nhds_unique (hconv.tendsto_at (s, t + 1))
      ((hconv.tendsto_at (s, t)).congr' ((hev s).mono fun n hn ↦ ?_))
    exact (((hu (φ n)).comp_add_right _).periodic s hn t).symm
  · refine hgE _ (subset_univ _) (MeasurableSet.univ.prod measurableSet_Icc) _ fun j ↦
      (hw j).mono fun n h ↦ (lintegral_mono_set ?_).trans h.setLIntegral_floerEnergyDensity_le
    exact fun z hz ↦ ⟨hz.2.1, hz.1.2⟩

/-- **Translates of necks that converge pointwise converge in `C¹`.** Let `u_k` be, for large `k`,
Floer necks over intervals `S_k` with energy at most `E` in a compact set, and let `σ_k` be heights
with `σ_k + r ∈ S_k` for large `k`, for every `r`, along a countably generated filter. If the
translates `u_k(· + (σ_k, 0))` converge pointwise to a map `v`, then their derivatives converge to
that of `v`, locally uniformly on the plane. -/
theorem tendstoLocallyUniformly_fderiv_comp_add {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → ℝ × ℝ → V} {S : ι → Set ℝ}
    [hSc : ∀ k, (S k).OrdConnected] (hu : ∀ᶠ k in l, ω.IsFloerNeck H J K E (S k) (u k))
    {σ : ι → ℝ} (hσ : ∀ r, ∀ᶠ k in l, σ k + r ∈ S k) {v : ℝ × ℝ → V}
    (hv : ∀ z, Tendsto (fun k ↦ u k (z + (σ k, 0))) l (𝓝 (v z))) :
    TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (u k) (z + (σ k, 0))) (fderiv ℝ v) l := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun C hC ↦
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  by_contra hcon
  -- Otherwise a sequence stays away from the limit, although a subsequence of it converges.
  obtain ⟨k, hk, hkP⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually hu)
  obtain ⟨φ, hφ, g, -, -, -, -, -, hg, hdg⟩ := exists_subseq_tendstoLocallyUniformly_comp_add hH
    hHper hJ hK hJt (fun n ↦ (hkP n).2) fun r ↦ hk.eventually (hσ r)
  obtain rfl : g = v := funext fun z ↦
    tendsto_nhds_unique (hg.tendsto_at z) ((hv z).comp (hk.comp hφ.tendsto_atTop))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hdg C hC) ε hε).exists
  exact (hkP (φ n)).1 hn

/-- **Convergence of the actions of translates.** Let `u_k` be, for large `k`, Floer necks over
intervals `S_k` with energy at most `E` in a compact set, and let `σ_k` be heights with
`σ_k + r ∈ S_k` for large `k`, for every `r`. If the translates `u_k(· + (σ_k, 0))` converge locally
uniformly to a map `g`, then the actions of their loops converge to those of the loops of `g`. -/
theorem tendsto_hamiltonianAction_comp_add {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → V}
    {S : ι → Set ℝ} [hSc : ∀ k, (S k).OrdConnected]
    (hu : ∀ᶠ k in l, ω.IsFloerNeck H J K E (S k) (u k)) {σ : ι → ℝ}
    (hσ : ∀ r, ∀ᶠ k in l, σ k + r ∈ S k) {g : ℝ × ℝ → V}
    (hug : TendstoLocallyUniformly (fun k z ↦ u k (z + (σ k, 0))) g l) (s : ℝ) :
    Tendsto (fun k ↦ ω.hamiltonianAction H fun t ↦ u k (s + σ k, t)) l
      (𝓝 (ω.hamiltonianAction H fun t ↦ g (s, t))) := by
  -- Pass to a countably generated filter coarser than `l`, along which subsequences suffice.
  obtain ⟨l₀, _, hl₀, hug⟩ := hug.exists_isCountablyGenerated_tendstoLocallyUniformly
  let A : ℕ → Set ι := fun j ↦ {k | σ k + -(j : ℝ) ∈ S k ∧ σ k + j ∈ S k}
  let N := {k | ω.IsFloerNeck H J K E (S k) (u k)}
  set l₁ := l₀ ⊓ (⨅ j, 𝓟 (A j)) ⊓ 𝓟 N
  refine Tendsto.mono_left ?_ (le_inf (le_inf hl₀ (le_iInf fun j ↦
    le_principal_iff.2 ((hσ (-j)).and (hσ j)))) (le_principal_iff.2 hu) : l ≤ l₁)
  change Tendsto _ l₁ _
  clear hu hσ
  have hu : ∀ᶠ k in l₁, ω.IsFloerNeck H J K E (S k) (u k) :=
    mem_inf_of_right (mem_principal_self N)
  have hσ (r : ℝ) : ∀ᶠ k in l₁, σ k + r ∈ S k := by
    obtain ⟨j, hj⟩ := exists_nat_ge |r|
    have hA : A j ∈ l₁ :=
      mem_inf_of_left (mem_inf_of_right (mem_iInf_of_mem j (mem_principal_self _)))
    filter_upwards [hA] with k hk
    exact (hSc k).out hk.1 hk.2 ⟨by linarith [(abs_le.1 hj).1], by linarith [(abs_le.1 hj).2]⟩
  have hg (z : ℝ × ℝ) : Tendsto (fun k ↦ u k (z + (σ k, 0))) l₁ (𝓝 (g z)) :=
    (hug.tendsto_at z).mono_left (inf_le_left.trans inf_le_left)
  have hdug := tendstoLocallyUniformly_fderiv_comp_add hH hHper hJ hK hJt hu hσ hg
  -- The limit is `C¹`, being the limit of a sequence of translates.
  obtain hbot | hne := l₁.eq_or_neBot
  · rw [hbot]
    exact tendsto_bot
  obtain ⟨k, hk⟩ := exists_seq_tendsto l₁
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hk.eventually hu)
  have hk' : Tendsto (fun n ↦ k (n + M)) atTop l₁ := hk.comp (tendsto_add_atTop_nat M)
  obtain ⟨φ, hφ, g', hg', -, -, -, -, hconv, -⟩ :=
    exists_subseq_tendstoLocallyUniformly_comp_add hH hHper hJ hK hJt
      (fun n ↦ hM (n + M) (Nat.le_add_left M n)) fun r ↦ hk'.eventually (hσ r)
  obtain rfl : g' = g := funext fun z ↦ tendsto_nhds_unique (hconv.tendsto_at z)
    ((hg z).comp (hk'.comp hφ.tendsto_atTop))
  have hsU (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : (s, t) ∈ Ioo (s - 1) (s + 1) ×ˢ (univ : Set ℝ) :=
    ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hd (k : ι) : fderiv ℝ (fun z ↦ u k (z + (σ k, 0))) =
      fun z ↦ fderiv ℝ (u k) (z + (σ k, 0)) := funext fun z ↦ fderiv_comp_add_right _
  have h := ω.tendsto_hamiltonianAction_slice_of_tendstoUniformlyOn hH.continuous (l := l₁)
    (v := fun k z ↦ u k (z + (σ k, 0))) (g := g') (isOpen_Ioo.prod isOpen_univ) hsU ?_
    (hg'.of_le (by simp)).contDiffOn
    (((hug.mono (inf_le_left.trans inf_le_left)).tendstoLocallyUniformlyOn
      (s := univ)).tendstoUniformlyOn_slice_right isCompact_Icc fun _ _ ↦ mem_univ _)
    (by simpa only [hd] using (hdug.tendstoLocallyUniformlyOn
      (s := univ)).tendstoUniformlyOn_slice_right isCompact_Icc fun _ _ ↦ mem_univ _)
  · simpa using h
  · filter_upwards [hu, hσ (s - 1), hσ (s + 1)] with k huk h₁ h₂
    exact ((huk.comp_add_right (σ k)).contDiffOn_nat 1).mono (prod_mono (fun r hr ↦
      (hSc k).out h₁ h₂ ⟨by linarith [hr.1], by linarith [hr.2]⟩) subset_rfl)

end Data

end IsFloerNeck

end TauCeti.SymplecticForm
