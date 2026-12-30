/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck
import TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori

/-!
# Exponential decay at the two ends of a cylinder

Let `u : ℝ × ℝ → V` be a map of period one in `t` with values in a compact subset of a symplectic
vector space `(V, ω)`, which solves the Floer equation of `(H₋, J₋)` for `s < -R` and that of
`(H₊, J₊)` for `s > R`, as connecting trajectories and continuation cylinders do. If the loops
`u(s, ·)` converge uniformly at both ends to orbits `x₋` of `H₋` and `x₊` of `H₊` whose linearized
return maps fix no nonzero vector, and the actions of the loops converge, then `u` and its first
derivatives converge exponentially at both ends
(`TauCeti.SymplecticForm.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoUniformly`).

This is the uniform estimate for families of cylinders with thin necks and ends
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen`)
applied to `u` alone, with an empty neck: near an end the loops of `u` are close to the orbit, and
the energy of a window is a difference of actions, which is small
(`TauCeti.SymplecticForm.exists_mem_forall_norm_sub_le_and_integral_floerEnergyDensity_le`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Proposition 1.21, on exponential decay.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Section 8.9.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {xm xp : ℝ → V} {u : ℝ × ℝ → V} {R cm cp : ℝ}

/-- **Cylinders that solve Floer equations near their ends converge exponentially.** Let `H₋`, `H₊`
be `C³` Hamiltonians and `J₋`, `J₊` `C²` families of almost complex structures, of period one in
time, with `J₋` and `J₊` tamed by `ω` on the compact set `K`. Let `u` be a `C³` map of period one in
`t` with values in `K` that solves the Floer equation of `(H₋, J₋)` for `s < -R` and that of
`(H₊, J₊)` for `s > R`. Suppose that the loops `u(s, ·)` converge uniformly to an orbit `x₋` of `H₋`
as `s → -∞` and to an orbit `x₊` of `H₊` as `s → ∞`, whose linearized return maps fix no nonzero
vector, and that their actions converge at both ends. There are `κ > 0`, `C` and `T` such that, for
`t ∈ [0, 1]`, the sum of the distances of `u(s, t)` and `du(s, t)` to the value and the derivative
of the stationary cylinder at `x₋` is at most `C e^{-κ |s|}` for `s ≤ -T`, and likewise at `x₊` for
`s ≥ T`. -/
theorem exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoUniformly
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1)
    (hJm : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJmper : Periodic Jm 1) (hJmt : ∀ t, ∀ y ∈ K, ω.Tames (Jm t y))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1)
    (hJp : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJpper : Periodic Jp 1) (hJpt : ∀ t, ∀ y ∈ K, ω.Tames (Jp t y))
    (hK : IsCompact K)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t)) 1 v = v → v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t)) 1 v = v → v = 0)
    (hu : ContDiff ℝ 3 u) (huper : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (huK : ∀ z, u z ∈ K)
    (hFm : ∀ z : ℝ × ℝ, z.1 < -R → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jm z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hFp : ∀ z : ℝ × ℝ, R < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jp z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hAm : Tendsto (fun s ↦ ω.hamiltonianAction Hm fun t ↦ u (s, t)) atBot (𝓝 cm))
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop)
    (hAp : Tendsto (fun s ↦ ω.hamiltonianAction Hp fun t ↦ u (s, t)) atTop (𝓝 cp)) :
    ∃ κ > 0, ∃ C T, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -T → ‖u (s, t) - xm t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
          C * Real.exp (-(κ * |s|))) ∧
      (T ≤ s → ‖u (s, t) - xp t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
          C * Real.exp (-(κ * |s|))) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu0 (s : ℝ) : u (s, 1) = u (s, 0) := by simpa using huper s 0
  have hx1 {x : ℝ → V} {l : Filter ℝ} [l.NeBot] (hx : TendstoUniformly (fun s t ↦ u (s, t)) x l) :
      x 1 = x 0 :=
    tendsto_nhds_unique (hx.tendsto_at 1) ((hx.tendsto_at 0).congr fun s ↦ (hu0 s).symm)
  -- `u` is a constant family with gluing parameter `0`: the neck is empty, and the ends are thin.
  obtain ⟨C, κ, hκ, ρ, hρ, -, hm, hp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen (l := pure ())
      (w := fun _ ↦ u) (R := fun _ ↦ 0) (Um := fun _ ↦ Iio (-R)) (Up := fun _ ↦ Ioi R)
      hHm hHmper isOpen_univ hJm.contDiffOn hJmper (subset_univ _) hJmt
      hHp hHpper isOpen_univ hJp.contDiffOn hJpper (subset_univ _) hJpt hK
      hxm (hx1 hum) hndm hxm (hx1 hum) hndm hxp (hx1 hup) hndp
      (fun _ ↦ isOpen_Iio) (fun _ ↦ isOpen_Ioi) (fun _ ↦ hu) (fun _ ↦ huper)
      (fun _ _ _ _ ↦ huK _) (fun _ _ _ _ ↦ huK _) (fun _ z hz ↦ hFm z hz.1)
      (fun _ z hz ↦ hFp z hz.1)
      (fun δ hδ ↦ ⟨1, .of_forall fun _ ↦ by simp [hδ.le]⟩)
      (fun δ hδ ↦ by
        obtain ⟨S, hS, h⟩ := ω.exists_mem_forall_norm_sub_le_and_integral_floerEnergyDensity_le
          hu2 hu0 (hHm.of_le (by norm_num)) hum hAm hδ
        obtain ⟨T, hT⟩ := mem_atBot_sets.1 (inter_mem (Iio_mem_atBot (-R)) hS)
        exact ⟨-T, .of_forall fun _ a ↦ ⟨fun s hs ↦ (hT s (by simpa using hs.2)).1,
          h _ _ fun s hs ↦ (hT s (by simpa using hs.2)).2⟩⟩)
      (fun δ hδ ↦ by
        obtain ⟨S, hS, h⟩ := ω.exists_mem_forall_norm_sub_le_and_integral_floerEnergyDensity_le
          hu2 hu0 (hHp.of_le (by norm_num)) hup hAp hδ
        obtain ⟨T, hT⟩ := mem_atTop_sets.1 (inter_mem (Ioi_mem_atTop R) hS)
        exact ⟨T, .of_forall fun _ b ↦ ⟨fun s hs ↦ (hT s (by simpa using hs.1)).1,
          h _ _ fun s hs ↦ (hT s (by simpa using hs.1)).2⟩⟩)
  refine ⟨κ, hκ, C, ρ, fun s t ht ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · refine (eventually_pure.1 hm s (by simpa using hs) t ht).trans_eq ?_
    rw [abs_of_nonpos (by linarith [hρ]), add_zero, mul_neg, neg_neg]
  · refine (eventually_pure.1 hp s (by simpa using hs) t ht).trans_eq ?_
    rw [abs_of_nonneg (by linarith [hρ]), sub_zero]

end TauCeti.SymplecticForm
