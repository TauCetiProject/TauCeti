/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Family
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of continuation cylinders for families of data

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let the perturbation
`K_{s,p} ds + K_{t,p} dt` and the almost complex structures `J_p(z, x)`, tamed by `ω`, depend
smoothly on a parameter `p` in an open set `O` of a finite-dimensional space, with period one in
`t`. This file proves that Floer cylinders `u_n` for the data at parameters `p_n` in a compact set
`C ⊆ O`, with values in a compact set and bounded energy, have a subsequence along which
`p_n → p₀ ∈ C` and `u_n` converges in `C¹` on compact sets to a Floer cylinder for the data at `p₀`,
with the same bounds
(`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_floerCylinderSet_family`). For a
homotopy between two choices of continuation data, `C` is the interval of the homotopy.

The period in `t` turns the energy bound on `ℝ × [0, 1]` into one on every compact set of the plane,
so the theorem is the compactness theorem for local solutions of
`TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Family`. The data need not be cylindrical
near the ends. The loss of energy at the ends is described in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain`.

For a single datum, `TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_floerCylinderSet`
needs `J` to be tamed by `ω` only over the compact set of values. Floer cylinders for a sequence of
data that become equal to fixed data on every compact set subconverge in the same way to a Floer
cylinder for the fixed data
(`exists_subseq_tendstoLocallyUniformly_of_eventually_eq_of_mem_floerCylinderSet`, in the namespace
`TauCeti.SymplecticForm`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the homotopy of continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Theorem 4.1.1 and Appendix B.4.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : P → ℝ × ℝ → V → ℝ} {B : Set V} {E : ℝ} {O C : Set P}

/-- **Continuation cylinders for a family of data are compact in `C¹_loc`.** Let the perturbations
`K_{s,p} ds + K_{t,p} dt` and the almost complex structures `J_p(z, x)` be smooth in `(p, z, x)` for
`p` in the open subset `O` of a finite-dimensional space, with `J_p(z, x)` tamed by `ω` and with
`K_{s,p}` and `K_{t,p}` of period one in `t`. Let `B ⊆ V` and `C ⊆ O` be compact, and let `u_n` be
Floer cylinders for the data at `p_n ∈ C`, with values in `B` and energy at most `E`. Then along a
subsequence the parameters converge to some `p₀ ∈ C`, and the `u_n` converge, together with their
derivatives and locally uniformly, to a Floer cylinder for the data at `p₀`, with values in `B` and
energy at most `E`. -/
theorem exists_subseq_tendstoLocallyUniformly_floerCylinderSet_family (hO : IsOpen O)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hKsper : ∀ p ∈ O, ∀ s t, Ks p (s, t + 1) = Ks p (s, t))
    (hKtper : ∀ p ∈ O, ∀ s t, Kt p (s, t + 1) = Kt p (s, t))
    (hB : IsCompact B) (hJt : ∀ p ∈ O, ∀ z x, ω.Tames (J p z x)) (hC : IsCompact C) (hCO : C ⊆ O)
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerCylinderSet (J (p n)) (Ks (p n)) (Kt (p n)) B E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
      ∃ v ∈ ω.floerCylinderSet (J p₀) (Ks p₀) (Kt p₀) B E,
        TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop ∧
        TendstoLocallyUniformly (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop := by
  -- A compact set of the plane lies in finitely many periods, so the energy over it is bounded.
  have hE (D : Set (ℝ × ℝ)) (hD : IsCompact D) : ∃ E' : ℝ, ∀ n, ∫⁻ z in D, ENNReal.ofReal
      (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) z) ≤ ENNReal.ofReal E' := by
    obtain ⟨r, hr⟩ := hD.isBounded.subset_ball (0 : ℝ × ℝ)
    obtain ⟨N, hN⟩ := exists_nat_ge r
    refine ⟨(2 * N : ℕ) * E, fun n ↦ (lintegral_mono_set fun z hz ↦ ?_).trans
      (setLIntegral_floerEnergyDensity_le_natCast_mul_of_mem_floerCylinderSet
        (hKsper _ (hCO (hp n))) (hKtper _ (hCO (hp n))) (hu n) MeasurableSet.univ
        (T := Ico (-N : ℝ) N) (n := -N) (k := 2 * N) fun t ht ↦ ?_)⟩
    · have h := abs_lt.1 ((Real.norm_eq_abs z.2).symm.trans_lt
        (((norm_snd_le z).trans_lt (mem_ball_zero_iff.1 (hr hz))).trans_le hN))
      exact ⟨mem_univ _, h.1.le, h.2⟩
    · push_cast
      exact ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨φ, p₀, v, hφ, hp₀, hpp₀, hv, hvB, hvF, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le_family
      (hO.prod isOpen_univ) hKs hKt hJ (fun q hq x ↦ hJt q.1 hq.1 q.2 x) hB hC isOpen_univ
      (prod_mono hCO subset_rfl) hp (fun n ↦ (contDiff_of_mem_floerCylinderSet (hu n)).contDiffOn)
      (fun n z _ ↦ mem_of_mem_floerCylinderSet (hu n) z)
      (fun n z _ ↦ isComplexLinearMap_of_mem_floerCylinderSet (hu n) z) fun D _ hD ↦ hE D hD
  have hpt (z : ℝ × ℝ) : Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
    hconv.tendsto_at (mem_univ z)
  refine ⟨φ, hφ, p₀, hp₀, hpp₀, v, mem_floerCylinderSet.2 ⟨contDiffOn_univ.1 hv, fun s t ↦ ?_,
    fun z ↦ hvB (mem_univ z), fun z ↦ hvF z (mem_univ z), ?_⟩,
    tendstoLocallyUniformlyOn_univ.1 hconv, tendstoLocallyUniformlyOn_univ.1 hdconv⟩
  · exact tendsto_nhds_unique
      ((hpt (s, t + 1)).congr fun n ↦ periodic_of_mem_floerCylinderSet (hu (φ n)) s t) (hpt (s, t))
  · -- The energy is lower semicontinuous.
    exact (hvE _ (subset_univ _) (MeasurableSet.univ.prod measurableSet_Icc)).trans
      (liminf_le_of_frequently_le' (.of_forall fun n ↦
        setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet (hu (φ n))))

/-- **Floer cylinders for data that become constant on compact sets.** Let the data
`(J, K_s, K_t)` be smooth and let `J` be tamed by `ω` on the compact set `B`. Let `w_n` be Floer
cylinders in `B` of energy at most `E` for data `(J_n, K_{s,n}, K_{t,n})`, with `K_{s,n}` and
`K_{t,n}` of period one in `t`, that agree with `(J, K_s, K_t)` on `(-r, r) × ℝ` for large `n`, for
every `r`. Then a subsequence of the `w_n` converges in `C¹`, locally uniformly, to a Floer cylinder
in `B` of energy at most `E` for `(J, K_s, K_t)`. -/
theorem exists_subseq_tendstoLocallyUniformly_of_eventually_eq_of_mem_floerCylinderSet
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {J' : ℕ → ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℕ → ℝ × ℝ → V → ℝ}
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
    (hKs'per : ∀ n s t, Ks' n (s, t + 1) = Ks' n (s, t))
    (hKt'per : ∀ n s t, Kt' n (s, t + 1) = Kt' n (s, t))
    (heq : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ z : ℝ × ℝ, |z.1| < r →
      J' n z = J z ∧ Ks' n z = Ks z ∧ Kt' n z = Kt z)
    {w : ℕ → ℝ × ℝ → V}
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J' n) (Ks' n) (Kt' n) B E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ ω.floerCylinderSet J Ks Kt B E,
      TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop := by
  set U : ℕ → Set (ℝ × ℝ) := fun j ↦ Ioo (-(j : ℝ)) j ×ˢ Ioo (-(j : ℝ)) j
  have hU : ⋃ j, U j = univ := iUnion_eq_univ_iff.2 fun z ↦ by
    obtain ⟨j, hj⟩ := exists_nat_gt ‖z‖
    exact ⟨j, abs_lt.1 ((norm_fst_le z).trans_lt hj), abs_lt.1 ((norm_snd_le z).trans_lt hj)⟩
  have hmono : Monotone U := fun i j hij ↦ by
    have h : (i : ℝ) ≤ j := mod_cast hij
    exact prod_mono (Ioo_subset_Ioo (by linarith) h) (Ioo_subset_Ioo (by linarith) h)
  have hdata (j : ℕ) : ∀ᶠ n in atTop, ∀ z ∈ U j,
      J' n z = J z ∧ Ks' n z = Ks z ∧ Kt' n z = Kt z :=
    (heq j).mono fun n hn z hz ↦ hn z (abs_lt.2 hz.1)
  -- For large `n` the energy density over `U_j` is that for the data at `n`.
  have hE (j : ℕ) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) (hTU : T ⊆ U j) : ∀ᶠ n in atTop,
      ∫⁻ z in T, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (w n) z) =
        ∫⁻ z in T, ENNReal.ofReal (ω.floerEnergyDensity (Ks' n) (Kt' n) (w n) z) :=
    (hdata j).mono fun n hn ↦ setLIntegral_congr_fun hT fun z hz ↦ by
      rw [ω.floerEnergyDensity_congr_perturbation (w n) (hn z (hTU hz)).2.1 (hn z (hTU hz)).2.2]
  have hUm (j : ℕ) : MeasurableSet (U j) := measurableSet_Ioo.prod measurableSet_Ioo
  obtain ⟨φ, v, hφ, hv, hvB, hvF, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_iUnion (U := U) (Ks := Ks) (Kt := Kt) (J := J)
      (fun j ↦ isOpen_Ioo.prod isOpen_Ioo) hmono hB hKs.contDiffOn hKt.contDiffOn
      hJ.contDiffOn (fun z _ ↦ hJt z) (u := w)
      (fun j ↦ .of_forall fun n ↦ (contDiff_of_mem_floerCylinderSet (n := 1) (hw n)).contDiffOn)
      (fun j ↦ .of_forall fun n z _ ↦ mem_of_mem_floerCylinderSet (hw n) z)
      (fun j ↦ (hdata j).mono fun n hn z hz ↦ by
        rw [← (hn z hz).1, ω.perturbedFDeriv_congr (w n) (hn z hz).2.1.symm (hn z hz).2.2.symm]
        exact isComplexLinearMap_of_mem_floerCylinderSet (hw n) z)
      (E := fun j ↦ (2 * j : ℕ) * E) fun j ↦ (hE j (hUm j) subset_rfl).mono fun n hn ↦ by
        rw [hn]
        refine setLIntegral_floerEnergyDensity_le_natCast_mul_of_mem_floerCylinderSet
          (hKs'per n) (hKt'per n) (hw n) measurableSet_Ioo (n := -j) fun t ht ↦ ?_
        push_cast
        exact ⟨ht.1.le, by linarith [ht.2]⟩
  rw [hU] at hv hvB hvF hvE hconv hdconv
  rw [tendstoLocallyUniformlyOn_univ] at hconv hdconv
  refine ⟨φ, hφ, v, mem_floerCylinderSet.2 ⟨contDiffOn_univ.1 hv, fun s t ↦ ?_,
    fun z ↦ hvB (mem_univ z), fun z ↦ hvF z (mem_univ z), ?_⟩, hconv, hdconv⟩
  · exact tendsto_nhds_unique (hconv.tendsto_at (s, t + 1)) ((hconv.tendsto_at (s, t)).congr
      fun n ↦ (periodic_of_mem_floerCylinderSet (hw _) s t).symm)
  · have hS : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
      MeasurableSet.univ.prod measurableSet_Icc
    refine hvE _ (subset_univ _) hS _ fun j ↦
      (hE j (hS.inter (hUm j)) inter_subset_right).mono fun n hn ↦ ?_
    rw [hn]
    exact (lintegral_mono_set inter_subset_left).trans
      (setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet (hw n))

end TauCeti.SymplecticForm
