/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.EnergyBound
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Differences of Floer pairs of pants with the same ends in `W^{1,p}`

Let `S = ℂ ∖ {0, 1}` carry its cylindrical metric, and consider the Floer pairs of pants in a
compact subset `B` of a symplectic vector space, whose loops along the three ends converge to given
nondegenerate orbits. Two of them, `u` and `v`, possibly for perturbations and almost complex
structures that differ over a compact part of `S`, converge exponentially to the same orbits, so
their difference and its derivative lie in `Lᵖ(S)` for every `1 ≤ p < ∞`
(`TauCeti.SymplecticForm.memLp_orthonormalJet_sub_of_mem_floerPairsOfPants`). If pairs of pants
`u_n` with the same actions at the ends converge to `v` pointwise on `S`, their differences from `v`
tend to zero in this norm
(`TauCeti.SymplecticForm.tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants`). So for
sequences of these maps pointwise convergence already implies convergence in the Sobolev space
`W^{1,p}`, in which the implicit function theorem is applied.

The second statement combines the uniform energy bound for given actions at the ends
(`TauCeti.SymplecticForm.exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction`) and
Gromov compactness with the fact that no energy is lost at an end when the actions at the ends are
those of the limit
(`TauCeti.SymplecticForm.`
`exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on exponential decay and compactness.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti

/-- **Maps decaying exponentially at the ends have `Lᵖ` orthonormal jets.** Let `ξ` be `C¹` on
`S = ℂ ∖ {0, 1}` and suppose that along every end `r`, read in its positive end chart `φ'_r`, the
norms of `ξ` and of its derivative are at most `C exp(-κ s)`, `κ > 0`, for large `s`. Then for
`1 ≤ p < ∞` the orthonormal jet of `ξ` for the cylindrical weight `ρ` lies in `Lᵖ(S, ρ ds dt)`. -/
theorem Floer.memLp_orthonormalJet_of_norm_comp_positiveEndChart_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {ξ : ℝ × ℝ → V} (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal) {C κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ s in atTop, ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ‖(ξ ∘ positiveEndChart r) (s, t)‖ +
      ‖fderiv ℝ (ξ ∘ positiveEndChart r) (s, t)‖ ≤ C * Real.exp (-(κ * s))) :
    MemLp (orthonormalJet cylindricalWeight ξ) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  have hS := isOpen_thricePuncturedSphereReal
  -- The multiples `c_k ξ`, `c_k = 1 / (k + 1)`, converge to zero with the same decay at the ends.
  set c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hc (k : ℕ) : 0 < c k := by positivity
  have hc1 (k : ℕ) : c k ≤ 1 :=
    div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)
  have hlim {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ × ℝ → W}
      (hg : ContinuousOn g thricePuncturedSphereReal) :
      TendstoLocallyUniformlyOn (fun k ↦ c k • g) 0 atTop thricePuncturedSphereReal := by
    refine hS.tendstoLocallyUniformlyOn_iff_forall_tendsto_sub.2 fun z hz ↦ ?_
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_fst).smul
      ((hg.continuousAt (hS.mem_nhds hz)).tendsto.comp (tendsto_snd (f := atTop)))
    rw [zero_smul] at h
    exact h.congr fun q ↦ (sub_zero _).symm
  have hd (k : ℕ) : fderiv ℝ (c k • ξ) = c k • fderiv ℝ ξ := fderiv_const_smul_field _
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 h
  have hmem := (eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub (y := fun _ _ ↦ (0 : V))
    (u := 0) (w := fun k ↦ c k • ξ) (C := max C 0) (T₁ := T₁) hpt hκ contDiffOn_const
    (fun k ↦ hξ.const_smul (c k)) (hlim hξ.continuousOn)
    (by simpa only [hd, show fderiv ℝ (0 : ℝ × ℝ → V) = 0 from fderiv_zero] using
      hlim (hξ.continuousOn_fderiv_of_isOpen hS le_rfl))
    (fun r ↦ .of_forall fun s t _ ↦ by
      rw [Pi.zero_comp, fderiv_zero]
      simpa using by positivity)
    (fun r ↦ .of_forall fun k s hs t ht ↦ ?_)).1
  · obtain ⟨k, hk⟩ := hmem.exists
    rw [sub_zero, orthonormalJet_smul] at hk
    simpa only [inv_smul_smul₀ (hc k).ne'] using hk.const_smul (c k)⁻¹
  · have hk : fderiv ℝ ((c k • ξ) ∘ positiveEndChart r) (s, t) =
        c k • fderiv ℝ (ξ ∘ positiveEndChart r) (s, t) :=
      congrFun (fderiv_const_smul_field (c k)) (s, t)
    rw [hk]
    simp only [deriv_const, ContinuousLinearMap.smulRight_zero, sub_zero, comp_apply, Pi.smul_apply,
      norm_smul, Real.norm_of_nonneg (hc k).le, ← mul_add]
    calc _ ≤ 1 * (‖ξ (positiveEndChart r (s, t))‖ +
          ‖fderiv ℝ (ξ ∘ positiveEndChart r) (s, t)‖) := by gcongr; exact hc1 k
      _ ≤ C * Real.exp (-(κ * s)) := by rw [one_mul]; exact hT₁ s hs r t ht
      _ ≤ _ := by gcongr; exact le_max_left _ _

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **Floer pairs of pants with the same ends differ by an element of `W^{1,p}`.** Let the data be
as in `TauCeti.SymplecticForm.exists_add_continuousValue_mem_floerPairsOfPants`, with every
`1`-periodic orbit in the compact set `B` of the Hamiltonians at the ends nondegenerate, and let
`K'` and `J'` be a second perturbation and family of almost complex structures, with the same data
`H` and `J_r` at the ends. If the loops of a Floer pair of pants `u` for `(K, J)` and of one `v` for
`(K', J')`, both in `B`, converge to the same loop `y_r` along every end `r`, then for
`1 ≤ p < ∞` the orthonormal jet of `u - v` lies in `Lᵖ(S, ρ ds dt)`, for the cylindrical weight `ρ`
on `S = ℂ ∖ {0, 1}`. -/
theorem memLp_orthonormalJet_sub_of_mem_floerPairsOfPants {K' : ℂ → V → ℂ →L[ℝ] ℝ}
    {J' : ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K' w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJt' : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J' z x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hJeq' : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J' (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKs' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt' : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {E E' : ℝ} {a a' : Puncture → ℝ} {u v : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPairsOfPants K J H B E a) (hv : v ∈ ω.floerPairsOfPants K' J' H B E' a')
    {y : Puncture → ℝ → V}
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hvy : ∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    MemLp (orthonormalJet cylindricalWeight (u - v)) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  have hJet := fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)
  have hJet' := fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt' (hJeq' r)
  obtain ⟨κ, hκ, C, hC⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants
      hKH hH hB hJet hJeq hL hnd hKs hKt hJ hu huy
  obtain ⟨κ', hκ', C', hC'⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants
      hKH' hH hB hJet' hJeq' hL hnd hKs' hKt' hJ' hv hvy
  have hu₁ := contDiffOn_one_of_mem_floerPairsOfPants hu
  have hv₁ := contDiffOn_one_of_mem_floerPairsOfPants hv
  refine memLp_orthonormalJet_of_norm_comp_positiveEndChart_le hpt (hu₁.sub hv₁)
    (C := max C 0 + max C' 0) (lt_min hκ hκ') ?_
  filter_upwards [hC, hC', eventually_gt_atTop 0] with s hs hs' hs0 r t _
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
      DifferentiableAt ℝ (f ∘ positiveEndChart r) (s, t) :=
    ((hf.comp_positiveEndChart r).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨mem_Ioi.2 hs0, mem_univ t⟩)).differentiableAt
        one_ne_zero
  -- Both maps are exponentially close to the stationary cylinder over `y_r`.
  have hfd : fderiv ℝ ((u - v) ∘ positiveEndChart r) (s, t) =
      fderiv ℝ (u ∘ positiveEndChart r) (s, t) - fderiv ℝ (v ∘ positiveEndChart r) (s, t) :=
    fderiv_sub (hd hu₁) (hd hv₁)
  have h₁ := norm_sub_le_norm_sub_add_norm_sub ((u ∘ positiveEndChart r) (s, t)) (y r t)
    ((v ∘ positiveEndChart r) (s, t))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (u ∘ positiveEndChart r) (s, t))
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)))
    (fderiv ℝ (v ∘ positiveEndChart r) (s, t))
  rw [norm_sub_rev (y r t) ((v ∘ positiveEndChart r) (s, t))] at h₁
  rw [norm_sub_rev (ContinuousLinearMap.smulRight _ _)
    (fderiv ℝ (v ∘ positiveEndChart r) (s, t))] at h₂
  have hexp {A δ : ℝ} (hδ : min κ κ' ≤ δ) :
      A * Real.exp (-(δ * s)) ≤ max A 0 * Real.exp (-(min κ κ' * s)) := by
    gcongr
    exact le_max_left _ _
  have h₃ := (hs r t).trans (hexp (min_le_left κ κ'))
  have h₄ := (hs' r t).trans (hexp (min_le_right κ κ'))
  rw [hfd, add_mul, show ((u - v) ∘ positiveEndChart r) (s, t) =
    (u ∘ positiveEndChart r) (s, t) - (v ∘ positiveEndChart r) (s, t) from rfl]
  linarith

/-- **Floer pairs of pants converging pointwise converge in `W^{1,p}`.** Let the data be as in
`TauCeti.SymplecticForm.exists_add_continuousValue_mem_floerPairsOfPants`, with every `1`-periodic
orbit in the compact set `B` of the Hamiltonians at the ends nondegenerate. Let `u_n` and `v` be
Floer pairs of pants in `B` of finite energy, with the same actions at the ends. If `u_n → v`
pointwise on `S = ℂ ∖ {0, 1}`, then for `1 ≤ p < ∞` the `Lᵖ` norms over `S` of the orthonormal jets
of `u_n - v` for the cylindrical weight tend to zero. -/
theorem tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {a : Puncture → ℝ}
    {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} (hu : ∀ n, ∃ E, u n ∈ ω.floerPairsOfPants K J H B E a)
    (hv : ∃ E, v ∈ ω.floerPairsOfPants K J H B E a)
    (huv : ∀ z ∈ thricePuncturedSphereReal, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    Tendsto (fun n ↦ eLpNorm (orthonormalJet cylindricalWeight (u n - v)) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) atTop (𝓝 0) := by
  have hJet := fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)
  -- All these maps satisfy one energy bound `E`, since they have the same actions at the ends.
  obtain ⟨E, hE₀, hE⟩ := exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction (J := J)
    hKH hH hB hJt (hKs.of_le (by simp)) (hKt.of_le (by simp)) a
  have hmem {w : ℝ × ℝ → V} (hw : ∃ E', w ∈ ω.floerPairsOfPants K J H B E' a) :
      w ∈ ω.floerPairsOfPants K J H B E a := by
    obtain ⟨E', hw⟩ := hw
    exact hE w ((contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp))
      hJ hw).of_le (by simp)) (mapsTo_of_mem_floerPairsOfPants hw)
      (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hw)
      (tendsto_hamiltonianAction_of_mem_floerPairsOfPants hw)
  replace hu (n : ℕ) := hmem (hu n)
  replace hv := hmem hv
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  -- A subsequence converges in `C¹`, locally uniformly on `S`, and its limit is `v`.
  obtain ⟨φ, b, hφ, -, v', -, -, hlim, hdlim⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants hKH hH hB hJeq hL hnd hKs hKt
      hJ hJt hE₀ fun n ↦ hu (ns n)
  have hvv' : EqOn v' v thricePuncturedSphereReal := fun z hz ↦
    tendsto_nhds_unique (hlim.tendsto_at hz) ((huv z hz).comp (hns.comp hφ.tendsto_atTop))
  exact ⟨φ, (exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants
    (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (fun _ ↦ hKH) hH hB hJet (fun _ ↦ hJeq) hL hnd
    (fun _ ↦ hKs) (fun _ ↦ hKt) (fun _ ↦ hJ) (c₀ := ()) hv (c := fun _ ↦ ())
    (fun n ↦ hu (ns (φ n))) (hlim.congr_right hvv')
      (hdlim.congr_right fun z hz ↦ (eventuallyEq_of_mem
        (isOpen_thricePuncturedSphereReal.mem_nhds hz) hvv').fderiv_eq) p hpt).2.2⟩

end SymplecticForm

end TauCeti
