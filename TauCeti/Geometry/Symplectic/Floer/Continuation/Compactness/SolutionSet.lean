/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness of continuation cylinders in a symplectic vector space

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `K_s ds + K_t dt` be a smooth
Hamiltonian perturbation and `J(z, x)` a smooth family of almost complex structures on the cylinder
`ℝ × S¹`, that is, on `ℝ × ℝ` and of period one in `t`. The maps `u : ℝ × ℝ → V` of period one in
`t` that solve the Floer equation `(du - X_K)^{0,1} = 0`, with values in a fixed set `B` and energy
at most `E` over the fundamental strip `ℝ × [0, 1]`, form the set
`TauCeti.SymplecticForm.floerCylinderSet`. Its main examples are continuation cylinders between two
Hamiltonians, whose data are cylindrical outside a compact part of the cylinder
(`TauCeti.Floer.isCylindricalNearEnds_continuationHomotopy`).

Let `B` be compact, with `J` tamed by `ω` on `B`. A symplectic vector space contains no holomorphic
spheres, so the energy of these solutions does not concentrate at a point. This file draws two
conclusions.

* If the data are cylindrical near the ends, the derivatives of the solutions are bounded on the
  whole cylinder by one constant
  (`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_mem_floerCylinderSet`). On a compact
  part this is the bound for one window; at the ends the data do not depend on `s`, and one window
  serves for all its translates.
* Every sequence of these solutions has a subsequence that converges in `C¹` on compact sets to an
  element of the same set
  (`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_floerCylinderSet`). The limit is
  given by the Arzelà–Ascoli theorem, is smooth by elliptic regularity and has energy at most `E`
  by Fatou's lemma. It may run between other orbits than the members of the sequence, when Floer
  cylinders break off at the ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness and on continuation cylinders.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Theorem 4.1.1 and Appendix B.4.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace TauCeti.SymplecticForm

open Floer

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The smooth maps `u : ℝ × ℝ → V` of period one in `t`, with values in `B`, that solve the Floer
equation `(du - X_K)^{0,1} = 0` for the perturbation `K = K_s ds + K_t dt` and the almost complex
structures `J(z, u z)`, and have Floer energy at most `E` over the strip `ℝ × [0, 1]`. -/
def floerCylinderSet (ω : SymplecticForm V) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (B : Set V) (E : ℝ) : Set (ℝ × ℝ → V) :=
  {u | ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ s t, u (s, t + 1) = u (s, t)) ∧ (∀ z, u z ∈ B) ∧
    (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∫⁻ z in univ ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤ ENNReal.ofReal E}

variable {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {B : Set V} {E : ℝ} {u : ℝ × ℝ → V}

/-- Membership in the set of Floer cylinders with values in `B` and energy at most `E`. -/
theorem mem_floerCylinderSet :
    u ∈ ω.floerCylinderSet J Ks Kt B E ↔
      ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ s t, u (s, t + 1) = u (s, t)) ∧ (∀ z, u z ∈ B) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in univ ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤
        ENNReal.ofReal E :=
  .rfl

/-- An element of the set of Floer cylinders of bounded energy is `C^n` for every `n ≤ ∞`. -/
theorem contDiff_of_mem_floerCylinderSet {n : ℕ∞} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    ContDiff ℝ n u :=
  (mem_floerCylinderSet.1 hu).1.of_le (WithTop.coe_le_coe.2 le_top)

/-- An element of the set of Floer cylinders has period one in `t`. -/
theorem periodic_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) (s t : ℝ) :
    u (s, t + 1) = u (s, t) :=
  (mem_floerCylinderSet.1 hu).2.1 s t

/-- An element of the set of Floer cylinders with values in `B` takes its values in `B`. -/
theorem mem_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) (z : ℝ × ℝ) :
    u z ∈ B :=
  (mem_floerCylinderSet.1 hu).2.2.1 z

/-- An element of the set of Floer cylinders solves the Floer equation
`(du - X_K)^{0,1} = 0` for the almost complex structures `J(z, u z)`. -/
theorem isComplexLinearMap_of_mem_floerCylinderSet (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V) :=
  (mem_floerCylinderSet.1 hu).2.2.2.1 z

/-- An element of the set of Floer cylinders of energy at most `E` has energy at most `E` over the
strip `ℝ × [0, 1]`. -/
theorem setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∫⁻ z in univ ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤ ENNReal.ofReal E :=
  (mem_floerCylinderSet.1 hu).2.2.2.2

/-- The set of Floer cylinders is monotone in the target set `B` and the energy bound `E`. -/
theorem floerCylinderSet_mono {B' : Set V} {E' : ℝ} (hB : B ⊆ B') (hE : E ≤ E') :
    ω.floerCylinderSet J Ks Kt B E ⊆ ω.floerCylinderSet J Ks Kt B' E' :=
  fun _ hu ↦ mem_floerCylinderSet.2 ⟨contDiff_of_mem_floerCylinderSet hu,
    periodic_of_mem_floerCylinderSet hu, fun z ↦ hB (mem_of_mem_floerCylinderSet hu z),
    isComplexLinearMap_of_mem_floerCylinderSet hu,
    (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hu).trans
      (ENNReal.ofReal_le_ofReal hE)⟩

/-- The energy of a Floer cylinder of energy at most `E` over a set `S × (-1, 2)`, which lies in
three periods, is at most `3 E`. -/
private theorem setLIntegral_floerEnergyDensity_le_three_mul
    (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ z in S ×ˢ Ioo (-1) 2, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤
      ENNReal.ofReal (3 * E) := by
  have hg : Periodic (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z)) ((0 : ℝ), (1 : ℝ)) :=
    fun z ↦ congrArg ENNReal.ofReal (ω.periodic_floerEnergyDensity
      (fun ⟨s, t⟩ ↦ by simpa using hKs s t) (fun ⟨s, t⟩ ↦ by simpa using hKt s t)
      (fun ⟨s, t⟩ ↦ by simpa using periodic_of_mem_floerCylinderSet hu s t) z)
  refine (hg.setLIntegral_prod_le_natCast_mul_of_subset_Ico hS (n := -1) (k := 3)
    fun t ht ↦ ⟨by simpa using ht.1.le, by norm_num; exact ht.2⟩).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  gcongr
  exact (lintegral_mono_set (prod_mono (subset_univ _) le_rfl)).trans
    (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hu)

end NormedSpace

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {B : Set V} {E : ℝ}

/-- **The derivative bound on a compact set.** For `C²` data of period one in `t`, tamed on `B`,
the derivatives of the Floer cylinders with values in `B` and energy at most `E` are bounded on
every compact set by one constant. -/
private theorem exists_forall_norm_fderiv_le_of_isCompact
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (E : ℝ) {C : Set (ℝ × ℝ)}
    (hC : IsCompact C) :
    ∃ M, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, ∀ z ∈ C, ‖fderiv ℝ u z‖ ≤ M := by
  obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨M, hM⟩ :=
    ω.exists_forall_norm_fderiv_le_of_isCompact_of_setLIntegral_floerEnergyDensity_le
      (U := Ioo (-(r + 1)) (r + 1) ×ˢ Ioo (-1) 2) (D := Icc (-r) r ×ˢ Icc 0 1)
      (isOpen_Ioo.prod isOpen_Ioo) (isCompact_Icc.prod isCompact_Icc)
      (prod_mono (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) hB hKs.contDiffOn hKt.contDiffOn
      hJ.contDiffOn (fun z _ x hx ↦ hJt z x hx) (3 * E)
  refine ⟨M, fun u hu ⟨s, t⟩ hz ↦ ?_⟩
  have hs : |s| ≤ r := (norm_fst_le (s, t)).trans (mem_closedBall_zero_iff.1 (hr hz))
  have hper : Periodic (fun t ↦ fderiv ℝ u (s, t)) 1 :=
    fun t ↦ fderiv_add_snd_of_periodic_snd (periodic_of_mem_floerCylinderSet hu) s t
  obtain ⟨t', ht', heq⟩ := hper.exists_mem_Ico₀ one_pos t
  rw [heq]
  exact hM (contDiff_of_mem_floerCylinderSet hu).contDiffOn
    (fun z _ ↦ mem_of_mem_floerCylinderSet hu z)
    (fun z _ ↦ isComplexLinearMap_of_mem_floerCylinderSet hu z)
    (setLIntegral_floerEnergyDensity_le_three_mul hKsper hKtper hu measurableSet_Ioo)
    (s, t') ⟨abs_le.1 hs, Ico_subset_Icc_self ht'⟩

/-- **The derivative bound where the data do not depend on `s`.** For data `(Jₑ_t, 0, Hₑ_t)` there
is one constant that bounds the derivatives on `{s₀} × [0, 1]` of all Floer cylinders with values
in `B` and energy at most `E`, for all data that agree with `(Jₑ_t, 0, Hₑ_t)` for `|s - s₀| < 1`:
the bound of one window, translated by `s₀`. -/
private theorem exists_forall_norm_fderiv_le_of_eq_cylindrical {He : ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V} (hHe : ContDiff ℝ 2 (uncurry He))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hB : IsCompact B) (hJt : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (E : ℝ) :
    ∃ M, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, ∀ s₀ : ℝ,
      (∀ z : ℝ × ℝ, z.1 ∈ Ioo (s₀ - 1) (s₀ + 1) →
        J z = Je z.2 ∧ Ks z = (fun _ ↦ 0) ∧ Kt z = He z.2) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ u (s₀, t)‖ ≤ M := by
  have hUo : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨M, hM⟩ :=
    ω.exists_forall_norm_fderiv_le_of_isCompact_of_setLIntegral_floerEnergyDensity_le
      (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ He w.2) (J := fun w ↦ Je w.2)
      (D := {0} ×ˢ Icc 0 1) hUo (isCompact_singleton.prod isCompact_Icc)
      (prod_mono (by simp) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) hB
      contDiffOn_const (contDiff_uncurry_cylindrical hHe).contDiffOn
      (hJe.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      (fun z _ x hx ↦ hJt z.2 x hx) (3 * E)
  refine ⟨M, fun u hu s₀ hdata t ht ↦ ?_⟩
  have hd (z : ℝ × ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) :=
    hdata (z + (s₀, 0)) (by
      simp only [Prod.fst_add, mem_Ioo]
      exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
  -- On the window, the translate `w = u(· + (s₀, 0))` has the perturbed derivative of `u`.
  set w : ℝ × ℝ → V := fun z ↦ u (z + (s₀, 0))
  have hw (z : ℝ × ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) :
      ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ He w.2) w z =
        ω.perturbedFDeriv Ks Kt u (z + (s₀, 0)) := by
    rw [← ω.perturbedFDeriv_comp_add_right]
    exact ω.perturbedFDeriv_congr _ (hd z hz).2.1.symm (by simpa using (hd z hz).2.2.symm)
  have hpre : (· + (s₀, (0 : ℝ))) ⁻¹' (Ioo (s₀ - 1) (s₀ + 1) ×ˢ Ioo (-1) 2) =
      Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Ioo, Prod.fst_add, Prod.snd_add, add_zero]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h⟩
  have hE : ∫⁻ z in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ He w.2) w z) ≤ ENNReal.ofReal (3 * E) := by
    refine le_of_eq_of_le ?_
      (setLIntegral_floerEnergyDensity_le_three_mul hKs hKt hu (S := Ioo (s₀ - 1) (s₀ + 1))
        measurableSet_Ioo)
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have htr := (measurePreserving_add_right volume (s₀, (0 : ℝ))).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight _) (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z))
      (Ioo (s₀ - 1) (s₀ + 1) ×ˢ Ioo (-1) 2)
    rw [← htr, hpre]
    exact setLIntegral_congr_fun hUo.measurableSet fun z hz ↦ by
      simp only [floerEnergyDensity_def, hw z hz]
  have h := hM (u := w)
    (((contDiff_of_mem_floerCylinderSet hu).comp (contDiff_id.add contDiff_const)).contDiffOn)
    (fun z _ ↦ mem_of_mem_floerCylinderSet hu _) (fun z hz ↦ by
      have hF := isComplexLinearMap_of_mem_floerCylinderSet hu (z + (s₀, 0))
      rw [(hd z hz).1, Prod.snd_add, add_zero] at hF
      rwa [hw z hz]) hE (0, t) ⟨rfl, ht⟩
  simpa [w, fderiv_comp_add_right] using h

/-- **Continuation cylinders of bounded energy in a symplectic vector space have bounded
derivatives.** Let the perturbation `K_s ds + K_t dt` and the almost complex structures `J(z, x)`
be `C²`, of period one in `t` and cylindrical near the ends, and let `B ⊆ V` be compact with
`J(z, x)` tamed by `ω` for `x ∈ B`. For every `E` there is a bound `M` such that every Floer
cylinder `u` with values in `B` and energy at most `E` satisfies `‖du‖ ≤ M` everywhere. -/
theorem exists_forall_norm_fderiv_le_of_mem_floerCylinderSet
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ}
    {u₀ : ℝ × ℝ → V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (E : ℝ) :
    ∃ M, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, ∀ z, ‖fderiv ℝ u z‖ ≤ M := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hKt
  obtain ⟨hJp, hHp⟩ := hcyl.contDiff_endData_pos hJ hKt
  -- The bounds beyond `±(R + 1)` and on the core `[-(R + 1), R + 1] × [0, 1]`.
  obtain ⟨Mm, hMm⟩ := exists_forall_norm_fderiv_le_of_eq_cylindrical (J := J) hHm hJm hB
    (hcyl.tames_almostComplex_neg hJt) hKsper hKtper E
  obtain ⟨Mp, hMp⟩ := exists_forall_norm_fderiv_le_of_eq_cylindrical (J := J) hHp hJp hB
    (hcyl.tames_almostComplex_pos hJt) hKsper hKtper E
  obtain ⟨Mc, hMc⟩ := exists_forall_norm_fderiv_le_of_isCompact hKs hKt hJ hKsper hKtper hB hJt E
    ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  refine ⟨max Mc (max Mm Mp), fun u hu ⟨s, t⟩ ↦ ?_⟩
  -- Reduce to `t ∈ [0, 1)` by periodicity.
  have hper : Periodic (fun t ↦ fderiv ℝ u (s, t)) 1 :=
    fun t ↦ fderiv_add_snd_of_periodic_snd (periodic_of_mem_floerCylinderSet hu) s t
  obtain ⟨t', ht', heq⟩ := hper.exists_mem_Ico₀ one_pos t
  rw [heq]
  have ht₀ := Ico_subset_Icc_self ht'
  rcases lt_or_ge s (-(R + 1)) with hs | hs
  · refine (hMm u hu s (fun z hz ↦ ?_) t' ht₀).trans (le_max_of_le_right (le_max_left _ _))
    have hz' : z.1 ≤ -R := by linarith [hz.2]
    exact ⟨hcyl.almostComplex_eq_of_le_neg z hz',
      hcyl.hamiltonianS_eq_zero z fun h ↦ h.1.not_ge hz', hcyl.hamiltonianT_eq_of_le_neg z hz'⟩
  rcases lt_or_ge (R + 1) s with hs' | hs'
  · refine (hMp u hu s (fun z hz ↦ ?_) t' ht₀).trans (le_max_of_le_right (le_max_right _ _))
    have hz' : R ≤ z.1 := by linarith [hz.1]
    exact ⟨hcyl.almostComplex_eq_of_le z hz',
      hcyl.hamiltonianS_eq_zero z fun h ↦ h.2.not_ge hz', hcyl.hamiltonianT_eq_of_le z hz'⟩
  · exact (hMc u hu (s, t') ⟨⟨hs, hs'⟩, ht₀⟩).trans (le_max_left _ _)

/-- **Floer cylinders of bounded energy in a symplectic vector space are compact in `C¹_loc`.** Let
the perturbation `K_s ds + K_t dt` and the almost complex structures `J(z, x)` be smooth and of
period one in `t`, and let `B ⊆ V` be compact with `J(z, x)` tamed by `ω` for `x ∈ B`. Every
sequence of Floer cylinders with values in `B` and energy at most `E` has a subsequence that
converges, together with its derivatives and locally uniformly, to a Floer cylinder with values in
`B` and energy at most `E`. -/
theorem exists_subseq_tendstoLocallyUniformly_floerCylinderSet
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ ω.floerCylinderSet J Ks Kt B E,
      TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop := by
  have htop : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hW : IsOpen (univ : Set ((ℝ × ℝ) × V)) := isOpen_univ
  -- No energy concentrates, so the derivatives are bounded on compact sets.
  have hbd (C : Set (ℝ × ℝ)) (hC : IsCompact C) (_ : C ⊆ univ) :
      ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M :=
    (exists_forall_norm_fderiv_le_of_isCompact (hKs.of_le htop) (hKt.of_le htop) (hJ.of_le htop)
      hKsper hKtper hB hJt E hC).imp fun M hM n ↦ hM (u n) (hu n)
  -- By Arzelà–Ascoli a subsequence converges to a map `v` with values in `B`.
  obtain ⟨φ, hφ, v, -, hv⟩ := exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    isOpen_univ (equicontinuousOn_of_forall_isCompact_norm_fderiv_le isOpen_univ
      (fun n ↦ ((contDiff_of_mem_floerCylinderSet (n := 1) (hu n)).differentiable
        one_ne_zero).differentiableOn) hbd)
    fun z _ ↦ ⟨B, hB, fun n ↦ mem_of_mem_floerCylinderSet (hu n) z⟩
  have hpt (z : ℝ × ℝ) : Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := hv.tendsto_at (mem_univ z)
  -- The derivatives converge as well, and `v` solves the Floer equation.
  obtain ⟨hv₁, hdv, hvF⟩ := ω.tendstoLocallyUniformlyOn_fderiv_of_floer hW
    (hKs.of_le htop).contDiffOn (hKt.of_le htop).contDiffOn
    (hJ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn isOpen_univ (fun z _ ↦ mem_univ _)
    (fun n ↦ (contDiff_of_mem_floerCylinderSet (hu (φ n))).contDiffOn)
    (fun n z _ ↦ isComplexLinearMap_of_mem_floerCylinderSet (hu (φ n)) z)
    (fun C hC hCU ↦ (hbd C hC hCU).imp fun M hM n ↦ hM (φ n)) fun z _ ↦ hpt z
  have hX := ω.contDiffOn_uncurry_hamiltonianOneForm (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hW
    (by simpa using hKs.contDiffOn) (by simpa using hKt.contDiffOn)
  refine ⟨φ, hφ, v, ⟨?_, fun s t ↦ ?_, fun z ↦ ?_, fun z ↦ hvF z (mem_univ z), ?_⟩,
    tendstoLocallyUniformlyOn_univ.1 hv, tendstoLocallyUniformlyOn_univ.1 hdv⟩
  · -- Elliptic regularity makes the `C¹` solution `v` smooth.
    exact contDiffOn_univ.1 (contDiffOn_of_fderiv_stdComplexLineImag_sub isOpen_univ hW
      hJ.contDiffOn hX (fun _ _ ↦ mem_univ _) (fun z _ w ↦ AlmostComplexStructure.apply_apply _ w)
      hv₁ fun z hz ↦ (ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub).1
        (hvF z hz))
  · exact tendsto_nhds_unique
      ((hpt (s, t + 1)).congr fun n ↦ periodic_of_mem_floerCylinderSet (hu (φ n)) s t) (hpt (s, t))
  · exact hB.isClosed.mem_of_tendsto (hpt z)
      (.of_forall fun n ↦ mem_of_mem_floerCylinderSet (hu (φ n)) z)
  · -- The energy is lower semicontinuous.
    refine (ω.setLIntegral_floerEnergyDensity_le_liminf
      (MeasurableSet.univ.prod measurableSet_Icc) (fun z _ ↦ ?_) (fun n ↦ ?_) (fun z _ ↦ hpt z)
      fun z _ ↦ hdv.tendsto_at (mem_univ z)).trans
        (liminf_le_of_frequently_le' (.of_forall fun n ↦
          setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet (hu (φ n))))
    · exact (hX.continuousOn.continuousAt (hW.mem_nhds (mem_univ _))).comp
        (f := fun x ↦ (z, x)) (Continuous.prodMk_right z).continuousAt
    · exact ((continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity isOpen_univ
        (contDiff_of_mem_floerCylinderSet (n := 1) (hu (φ n))).contDiffOn
        (hKs.of_le (by simp)).contDiffOn
        (hKt.of_le (by simp)).contDiffOn)).measurable.ennreal_ofReal).aemeasurable

end InnerProductSpace

end TauCeti.SymplecticForm
