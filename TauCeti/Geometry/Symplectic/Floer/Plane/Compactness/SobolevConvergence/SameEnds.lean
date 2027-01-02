/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.SobolevConvergence

/-!
# Floer planes with the same end differ by an element of `W^{1,p}`

Two Floer planes `u`, `v` in a compact set that are asymptotic to the same nondegenerate orbit
converge to it exponentially along the end, together with their derivatives. So their difference and
its derivative, in the orthonormal frame of the cylindrical metric of the plane, lie in `Lᵖ` for
every `1 ≤ p < ∞`. The perturbations and almost complex structures of `u` and `v` may differ over a
disc. Thus all the planes with a given end orbit, for all such data, lie in one affine space
modelled on `W^{1,p}`, in which the implicit function theorem and the Sard–Smale theorem are
applied.

## Main results

* `TauCeti.Floer.PSSPlane.memLp_orthonormalJet_of_norm_comp_realChart_le`: a `C¹` map of the plane
  which decays exponentially along the end, with its derivative, has an `Lᵖ` orthonormal jet.
* `TauCeti.SymplecticForm.memLp_orthonormalJet_sub_of_mem_floerPlanes`: the difference of two Floer
  planes with the same end orbit.

The counterparts for the pair of pants are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence.SameEnds`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the decay of solutions at the ends.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes.
-/

public section

open Filter Set Function Topology MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)
open TauCeti.ConformalSobolev (orthonormalJet areaMeasure orthonormalJet_smul)
open scoped ENNReal NNReal Manifold

namespace TauCeti

/-- **Maps decaying exponentially at the end have `Lᵖ` orthonormal jets.** Let `ξ` be `C¹` on the
plane and suppose that, read in the end lift `φ` of the positive plane, the norms of `ξ` and of its
derivative are at most `C exp(-κ s)`, `κ > 0`, for large `s`. Then for `1 ≤ p < ∞` the orthonormal
jet of `ξ` for the cylindrical weight `ρ` lies in `Lᵖ(ℂ, ρ ds dt)`. -/
theorem Floer.PSSPlane.memLp_orthonormalJet_of_norm_comp_realChart_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) {C κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ξ ∘ realChart positive.cylindricalEndLift) (s, t)‖ +
        ‖fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) (s, t)‖ ≤ C * Real.exp (-(κ * s))) :
    MemLp (orthonormalJet cylindricalWeight ξ) p (areaMeasure univ cylindricalWeight) := by
  -- The multiples `c ξ` converge to zero as `c → 0`, with the same decay at the end.
  have hlim {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ × ℝ → W}
      (hg : Continuous g) : TendstoLocallyUniformly (fun c : ℝ ↦ c • g) 0 (𝓝[≠] 0) := by
    rw [← tendstoLocallyUniformlyOn_univ]
    refine isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_sub.2 fun z _ ↦ ?_
    have h₀ := (tendsto_fst.mono_right (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).smul
      ((hg.tendsto z).comp (tendsto_snd (f := 𝓝[≠] (0 : ℝ))))
    rw [zero_smul] at h₀
    exact h₀.congr fun q ↦ (sub_zero _).symm
  have hd (c : ℝ) : fderiv ℝ (c • ξ) = c • fderiv ℝ ξ := fderiv_const_smul_field _
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 h
  have hmem := (eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub (y := fun _ ↦ (0 : V))
    (u := 0) (w := fun c : ℝ ↦ c • ξ) (l := 𝓝[≠] 0) (C := max C 0) (T₁ := T₁) hpt hκ contDiff_const
    (fun c ↦ hξ.const_smul c) (hlim hξ.continuous)
    (by simpa only [hd, show fderiv ℝ (0 : ℝ × ℝ → V) = 0 from fderiv_zero] using
      hlim (hξ.continuous_fderiv one_ne_zero))
    (.of_forall fun s t _ ↦ by
      rw [Pi.zero_comp, fderiv_zero]
      simpa using by positivity) ?_).1
  · obtain ⟨c, hc, hc₀⟩ := (hmem.and self_mem_nhdsWithin).exists
    rw [sub_zero, orthonormalJet_smul] at hc
    simpa only [inv_smul_smul₀ (show c ≠ 0 from hc₀)] using hc.const_smul c⁻¹
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with c hc s hs t ht
    have hk : fderiv ℝ ((c • ξ) ∘ realChart positive.cylindricalEndLift) (s, t) =
        c • fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) (s, t) :=
      congrFun (fderiv_const_smul_field c) (s, t)
    have hc₁ : ‖c‖ ≤ 1 := (mem_ball_zero_iff.1 hc).le
    rw [hk]
    simp only [deriv_const, ContinuousLinearMap.smulRight_zero, sub_zero, comp_apply, Pi.smul_apply,
      norm_smul, ← mul_add]
    calc _ ≤ 1 * (‖ξ (realChart positive.cylindricalEndLift (s, t))‖ +
          ‖fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) (s, t)‖) := by gcongr
      _ ≤ C * Real.exp (-(κ * s)) := by rw [one_mul]; exact hT₁ s hs t ht
      _ ≤ _ := by gcongr; exact le_max_left _ _

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K K' : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **Floer planes with the same end differ by an element of `W^{1,p}`.** Let `(K, J)` and
`(K', J')` be smooth data on the plane with the same end: beyond the height `T₀` both perturbations
are `H(t) dt`, for a `1`-periodic Hamiltonian `H`, and both families of structures, read in the end
lift, are `J_e(t, x)`, tamed by `ω` for `x` in the compact set `B`. Suppose that the suspended
Hamiltonian vector field of `H` is globally Lipschitz, and that every `1`-periodic orbit of `H` in
`B` is nondegenerate. If the loops of a Floer plane `u` for `(K, J)` and of one `v` for `(K', J')`,
both in `B`, converge along the end to the same loop `y`, then for `1 ≤ p < ∞` the orthonormal jet
of `u - v` lies in `Lᵖ(ℂ, ρ ds dt)`, for the cylindrical weight `ρ` of the plane. -/
theorem memLp_orthonormalJet_sub_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hKH' : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K' w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJeq' : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J' (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hKs' : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1))
    (hKt' : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJ' : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {E E' a a' : ℝ} {u v : ℝ × ℝ → V}
    (hu : u ∈ ω.floerPlanes K J H B E a) (hv : v ∈ ω.floerPlanes K' J' H B E' a') {y : ℝ → V}
    (huy : ∀ t, Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
      (𝓝 (y t)))
    (hvy : ∀ t, Tendsto (fun s ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
      (𝓝 (y t))) :
    MemLp (orthonormalJet cylindricalWeight (u - v)) p (areaMeasure univ cylindricalWeight) := by
  obtain ⟨y₁, -, -, -, -, κ, hκ, C, hC⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes hKH hH hB hJet hJeq
      hL hnd hKs hKt hJ hu
  obtain ⟨y₂, -, -, -, -, κ', hκ', C', hC'⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes hKH' hH hB hJet
      hJeq' hL hnd hKs' hKt' hJ' hv
  -- The exponential limits are the given loop.
  have hlim {f : ℝ × ℝ → V} {x : ℝ → V} {A : ℝ → V} {c δ : ℝ} (hδ : 0 < δ)
      (hf : ∀ᶠ s in atTop, ∀ t, ‖(f ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (f ∘ realChart positive.cylindricalEndLift) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (A t)‖ ≤ c * Real.exp (-(δ * s)))
      (hfy : ∀ t, Tendsto (fun s ↦ (f ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
        (𝓝 (y t))) : x = y := funext fun t ↦ tendsto_nhds_unique
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (hf.mono fun s hs ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t))
      (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).const_mul c))) (hfy t)
  obtain rfl := hlim hκ hC huy
  obtain rfl := hlim hκ' hC' hvy
  have hφ := contDiff_realChart (positive.contDiff_cylindricalEndLift (n := 1))
  have hd {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (ζ) :
      DifferentiableAt ℝ (f ∘ realChart positive.cylindricalEndLift) ζ :=
    (hf.comp hφ).differentiable one_ne_zero ζ
  have hu₁ := contDiff_one_of_mem_floerPlanes hu
  have hv₁ := contDiff_one_of_mem_floerPlanes hv
  refine memLp_orthonormalJet_of_norm_comp_realChart_le hpt (hu₁.sub hv₁)
    (C := max C 0 + max C' 0) (lt_min hκ hκ') ?_
  filter_upwards [hC, hC', eventually_ge_atTop 0] with s hs hs' hs0 t _
  -- Both maps are exponentially close to the stationary cylinder over `y`.
  set φ := realChart positive.cylindricalEndLift
  set D := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y₂ t))
  have hfd : fderiv ℝ ((u - v) ∘ φ) (s, t) = fderiv ℝ (u ∘ φ) (s, t) - fderiv ℝ (v ∘ φ) (s, t) :=
    fderiv_sub (hd hu₁ _) (hd hv₁ _)
  have h₁ := norm_sub_le_norm_sub_add_norm_sub ((u ∘ φ) (s, t)) (y₂ t) ((v ∘ φ) (s, t))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (u ∘ φ) (s, t)) D
    (fderiv ℝ (v ∘ φ) (s, t))
  rw [norm_sub_rev (y₂ t)] at h₁
  rw [norm_sub_rev D] at h₂
  have hexp {A δ : ℝ} (hδ : min κ κ' ≤ δ) :
      A * Real.exp (-(δ * s)) ≤ max A 0 * Real.exp (-(min κ κ' * s)) := by
    gcongr
    exact le_max_left _ _
  have h₃ := (hs t).trans (hexp (min_le_left κ κ'))
  have h₄ := (hs' t).trans (hexp (min_le_right κ κ'))
  rw [hfd, add_mul, show ((u - v) ∘ φ) (s, t) = (u ∘ φ) (s, t) - (v ∘ φ) (s, t) from rfl]
  linarith

end SymplecticForm

end TauCeti
