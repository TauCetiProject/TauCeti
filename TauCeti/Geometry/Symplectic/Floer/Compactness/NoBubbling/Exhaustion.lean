/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Subsequence
import TauCeti.MeasureTheory.Integral.Lebesgue.Exhaustion
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of Floer solutions on growing domains in a symplectic vector space

Let `U_0 ⊆ U_1 ⊆ …` be open subsets of the plane with union `W`, and let `u_n` be maps which, for
every `j` and large `n`, solve the Floer equation on `U_j`, with values in a compact set and energy
over `U_j` bounded uniformly in `n`. This file proves that a subsequence converges in `C¹`, locally
uniformly on `W`, to a smooth solution on `W`. This is the form of the compactness theorem
`TauCeti.SymplecticForm.`
`exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le` which is
needed for domains that are stretched: the solutions `u_n` live on finite cylinders of growing
length, or on punctured spheres with a neck of growing length, and none of them need be defined on
all of `W`.

## Main results

* `TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformlyOn_fderiv_iUnion`: compactness of
  Floer solutions on an increasing union of open sets.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (compactness on a noncompact domain, through an exhaustion).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ks Kt : ℝ × ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}

/-- **Lower semicontinuity of the energy on growing domains.** Let `U_0 ⊆ U_1 ⊆ …` be open sets with
union `W`, and let the maps `u_n`, which are `C¹` on `U_j` for large `n`, converge in `C¹`, locally
uniformly on `W`, to `v`. If the energies of the `u_n` over the sets `S ∩ U_j`, for a measurable
`S ⊆ W`, are at most `C` for large `n`, then the energy of `v` over `S` is at most `C`. -/
private theorem setLIntegral_floerEnergyDensity_le_of_forall_eventually_le {ω : SymplecticForm V}
    {U : ℕ → Set (ℝ × ℝ)} (hU : ∀ j, IsOpen (U j)) (hmono : Monotone U)
    (hKs : ContDiffOn ℝ 2 (uncurry Ks) ((⋃ j, U j) ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry Kt) ((⋃ j, U j) ×ˢ univ)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ j, ∀ᶠ n in atTop, ContDiffOn ℝ 1 (u n) (U j)) {v : ℝ × ℝ → V}
    (hconv : TendstoLocallyUniformlyOn u v atTop (⋃ j, U j))
    (hdconv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop (⋃ j, U j))
    {S : Set (ℝ × ℝ)} (hS : S ⊆ ⋃ j, U j) (hSm : MeasurableSet S) {C : ℝ≥0∞}
    (hC : ∀ j, ∀ᶠ n in atTop, ∫⁻ z in S ∩ U j,
      ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u n) z) ≤ C) :
    ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z) ≤ C := by
  -- The energy over `S ∩ U_j` is lower semicontinuous, and `S` is the union of these sets.
  have hS' : ⋃ j, S ∩ U j = S := by rw [← inter_iUnion, inter_eq_left.2 hS]
  rw [← hS']
  refine le_of_tendsto' (tendsto_setLIntegral_of_monotone fun i j hij ↦
    inter_subset_inter_right S (hmono hij)) fun j ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hu j).and (hC j))
  have hUW : U j ⊆ ⋃ j, U j := subset_iUnion U j
  have hUj : U j ×ˢ (univ : Set V) ⊆ (⋃ j, U j) ×ˢ univ := prod_mono hUW subset_rfl
  have hshift := tendsto_add_atTop_nat N
  have h := ω.setLIntegral_floerEnergyDensity_le_liminf_family (P := Unit) (C := univ)
    (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (isOpen_univ.prod (hU j)) (hU j) subset_rfl
    ((hKs.mono hUj).comp_prodMap_snd univ) ((hKt.mono hUj).comp_prodMap_snd univ)
    (p := fun _ ↦ ()) (fun _ ↦ mem_univ _) (p₀ := ()) (mem_univ _) tendsto_const_nhds
    (u := fun n ↦ u (n + N)) (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1)
    ((hconv.mono hUW).comp_tendsto hshift) ((hdconv.mono hUW).comp_tendsto hshift)
    inter_subset_right (hSm.inter (hU j).measurableSet)
  exact h.trans (liminf_le_of_frequently_le' (.of_forall fun n ↦
    (hN (n + N) (Nat.le_add_left N n)).2))

/-- **Compactness of Floer solutions on growing domains.** Let `U_0 ⊆ U_1 ⊆ …` be open sets with
union `W`, let the perturbation `K_s ds + K_t dt` and `J(z, x)` be smooth on `W × V`, and let `K` be
compact, with `J(z, x)` tamed by `ω` for `z ∈ W` and `x ∈ K`. Suppose that for every `j` the maps
`u_n` are, for large `n`, `C¹` solutions of the Floer equation on `U_j`, with values in `K` and
energy over `U_j` at most `E_j`. Then a subsequence converges in `C¹`, locally uniformly on `W`, to
a smooth solution `v` on `W` with values in `K`. If the energies of the `u_n` over the sets
`S ∩ U_j`, for a measurable `S ⊆ W`, are at most `C` for large `n`, then the energy of `v` over `S`
is at most `C`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_iUnion (ω : SymplecticForm V)
    {U : ℕ → Set (ℝ × ℝ)} (hU : ∀ j, IsOpen (U j)) (hmono : Monotone U) {K : Set V}
    (hK : IsCompact K) (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks) ((⋃ j, U j) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt) ((⋃ j, U j) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ((⋃ j, U j) ×ˢ univ))
    (htame : ∀ z ∈ ⋃ j, U j, ∀ x ∈ K, ω.Tames (J z x)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ j, ∀ᶠ n in atTop, ContDiffOn ℝ 1 (u n) (U j))
    (huK : ∀ j, ∀ᶠ n in atTop, MapsTo (u n) (U j) K)
    (hfl : ∀ j, ∀ᶠ n in atTop, ∀ z ∈ U j, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u n z)) (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V)) {E : ℕ → ℝ}
    (hE : ∀ j, ∀ᶠ n in atTop, ∫⁻ z in U j, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u n) z) ≤
      ENNReal.ofReal (E j)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → V), StrictMono φ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v (⋃ j, U j) ∧ MapsTo v (⋃ j, U j) K ∧
      (∀ z ∈ ⋃ j, U j, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      (∀ S ⊆ ⋃ j, U j, MeasurableSet S → ∀ C : ℝ≥0∞, (∀ j, ∀ᶠ n in atTop, ∫⁻ z in S ∩ U j,
        ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u n) z) ≤ C) →
          ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z) ≤ C) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (⋃ j, U j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop (⋃ j, U j) := by
  have hUW (j : ℕ) : U j ⊆ ⋃ j, U j := subset_iUnion U j
  -- One subsequence converges on every `U_j`.
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_antitone
    (P := fun (j : ℕ) l ↦ ∃ v : ℝ × ℝ → V, ContDiffOn ℝ (⊤ : ℕ∞) v (U j) ∧ MapsTo v (U j) K ∧
      (∀ z ∈ U j, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      TendstoLocallyUniformlyOn u v l (U j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) l (U j))
    (fun j l l' hl ⟨v, h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨v, h₁, h₂, h₃,
      h₄.comp_tendsto (tendsto_id'.2 hl), h₅.comp_tendsto (tendsto_id'.2 hl)⟩)
    fun j ψ hψ ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually
        ((hu j).and ((huK j).and ((hfl j).and (hE j)))))
      have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
      have hUj : U j ×ˢ (univ : Set V) ⊆ (⋃ j, U j) ×ˢ univ := prod_mono (hUW j) subset_rfl
      obtain ⟨θ, v, hθ, hv, hvK, hvfl, -, hconv, hdconv⟩ :=
        ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le
          (hU j) hK (hKs.mono hUj) (hKt.mono hUj) (hJ.mono hUj) (fun z hz ↦ htame z (hUW j hz))
          (u := fun n ↦ u (ψ (n + N))) (fun n ↦ (hN' n).1) (fun n ↦ (hN' n).2.1)
          (fun n ↦ (hN' n).2.2.1) fun C hC _ ↦
            ⟨E j, fun n ↦ (lintegral_mono_set hC).trans (hN' n).2.2.2⟩
      exact ⟨(· + N) ∘ θ, fun _ _ h ↦ Nat.add_lt_add_right (hθ h) N, v, hv, hvK, hvfl,
        tendstoLocallyUniformlyOn_map_iff.2 hconv, tendstoLocallyUniformlyOn_map_iff.2 hdconv⟩
  choose w hw hwK hwfl hconv hdconv using hP
  simp only [tendstoLocallyUniformlyOn_map_iff, comp_def] at hconv hdconv
  -- The limits glue.
  obtain ⟨v, hv, hvconv⟩ := exists_tendstoLocallyUniformlyOn_iUnion hU hconv
  have hvw (j : ℕ) (z) (hz : z ∈ U j) : v =ᶠ[𝓝 z] w j :=
    eventuallyEq_of_mem ((hU j).mem_nhds hz) (hv j)
  have hvdconv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop
      (⋃ j, U j) := tendstoLocallyUniformlyOn_iUnion hU fun j ↦
    (hdconv j).congr_right fun z hz ↦ (hvw j z hz).fderiv_eq.symm
  refine ⟨φ, v, hφ, contDiffOn_iUnion_iff_of_isOpen hU |>.2 fun j ↦ (hw j).congr (hv j),
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun S hS hSm C hC ↦ ?_, hvconv, hvdconv⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact hv j hj ▸ hwK j hj
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ (hvw j z hj), hv j hj]
    exact hwfl j z hj
  · exact setLIntegral_floerEnergyDensity_le_of_forall_eventually_le hU hmono (hKs.of_le (by simp))
      (hKt.of_le (by simp)) (fun j ↦ hφ.tendsto_atTop.eventually (hu j)) hvconv hvdconv hS hSm
      fun j ↦ hφ.tendsto_atTop.eventually (hC j)

end TauCeti.SymplecticForm
