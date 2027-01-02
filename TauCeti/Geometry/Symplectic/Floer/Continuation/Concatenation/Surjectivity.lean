/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Concatenation.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Concatenation.Compactness
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.EndDecay
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Surjectivity
import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Continuation cylinders of long concatenations are glued ones

Let `(V, ω)` be a finite-dimensional symplectic vector space. Let `(J₁, H₁)` be a homotopy of Floer
data from `(J₋, H₋)` to `(J, H)` and `(J₂, H₂)` one from `(J, H)` to `(J₊, H₊)`, and let `u` be a
continuation cylinder of the first from `x` to `y` and `v` one of the second from `y` to `z`. For
large `R`, the pre-glued map `u #_R v` (`TauCeti.Floer.preglue`) runs from `x` to `z` and nearly
solves the Floer equation for the concatenated data `(H₁ #_R H₂, J₁ #_R J₂)`
(`TauCeti.Floer.concatHomotopy`).

Let `w_n` be continuation cylinders from `x` to `z` for the data concatenated with parameters
`R_n → ∞`, whose translates `w_n(s - R_n, t)` and `w_n(s + R_n, t)` converge to `u` and to `v` in
`C¹`, locally uniformly. If for large `R` there is at most one solution near the pre-glued map
`u #_R v`, this file proves that `w_n` is that solution for large `n`
(`TauCeti.SymplecticForm.`
`eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet_concatHomotopy`). This is
the surjectivity of the gluing map near `(u, v)`.

The point is that the difference `w_n - u #_{R_n} v` tends to zero in `W^{1,q}` of the whole
cylinder, while the hypothesis is only about compact sets. The limits `u` and `v` share the orbit
`y`, and their outer ends are those of the `w_n`, so nothing breaks off: the `w_n` decay
exponentially to `y` on the neck `|s| ≤ R_n - ρ`, to `x` below it and to `z` above it, at a rate
that does not depend on `n`. The decay to `x` and `z` is the uniform decay at the ends of converging
cylinders (`TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.EndDecay`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Sections 3.3 and 3.4, on gluing and on the composition of
  continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of gluing maps.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (jet stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {B : Set V} {S : ℝ} {R : ℕ → ℝ} {w : ℕ → ℝ × ℝ → V} {u v : ℝ × ℝ → V}

section Concat

variable {J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V} {H₁ H₂ : ℝ × ℝ → V → ℝ}
  {Jm J Jp : ℝ → V → AlmostComplexStructure V} {Hm H Hp : ℝ → V → ℝ} {w₁ w₂ : ℝ × ℝ → V}
  {Mm M Mp : ℝ≥0}

variable (hcyl₁ : IsCylindricalNearEnds J₁ (fun _ _ ↦ 0) H₁ Jm J Hm H S w₁)
  (hcyl₂ : IsCylindricalNearEnds J₂ (fun _ _ ↦ 0) H₂ J Jp H Hp S w₂)
  (hH₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₁)) (hH₂ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₂))
  (hJ₁ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJ₂ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hH₁per : ∀ s t, H₁ (s, t + 1) = H₁ (s, t)) (hH₂per : ∀ s t, H₂ (s, t + 1) = H₂ (s, t))
  (hJ₁per : ∀ s t, J₁ (s, t + 1) = J₁ (s, t)) (hJ₂per : ∀ s t, J₂ (s, t + 1) = J₂ (s, t))
  (hB : IsCompact B) (hJ₁t : ∀ z, ∀ y ∈ B, ω.Tames (J₁ z y)) (hJ₂t : ∀ z, ∀ y ∈ B, ω.Tames (J₂ z y))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hL : LipschitzWith M (ω.timeDependentHamiltonianSuspension H))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn H B} {z : ω.periodicOrbitsIn Hp B}
  (hu : u ∈ ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ B x y)
  (hv : v ∈ ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ B y z)
  (hR : Tendsto R atTop atTop)
  (hw : ∀ n, w n ∈ ω.connectingCylinderSet (concatHomotopy J₁ J₂ (R n)) (fun _ _ ↦ 0)
    (concatHomotopy H₁ H₂ (R n)) B x z)
  (hwu : TendstoLocallyUniformly (fun n ζ ↦ w n (ζ - (R n, 0))) u atTop)
  (hdwu : TendstoLocallyUniformly (fun n ζ ↦ fderiv ℝ (w n) (ζ - (R n, 0))) (fderiv ℝ u) atTop)
  (hwv : TendstoLocallyUniformly (fun n ζ ↦ w n (ζ + (R n, 0))) v atTop)
  (hdwv : TendstoLocallyUniformly (fun n ζ ↦ fderiv ℝ (w n) (ζ + (R n, 0))) (fderiv ℝ v) atTop)

include hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hJ₁per hB hJ₁t hJ₂t hnd hu hv hR hw hwu hdwu hwv
  hdwv

/-- **Uniform decay on the neck.** The cylinders `w_n` decay to `y` at a uniform exponential rate
for `|s| ≤ R_n - ρ`. -/
private theorem exists_pos_eventually_norm_sub_le_exp_neck :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ n in atTop, ∀ s, |s| ≤ R n - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w n (s, t) - y.val t‖ + ‖fderiv ℝ (w n) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y.val t))‖ ≤
          C * Real.exp (-(κ * (R n - |s|))) := by
  obtain ⟨hJ, hH⟩ := hcyl₁.contDiff_endData_pos hJ₁ hH₁
  obtain ⟨⟨E, huE⟩, -, huy⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hvE⟩, hvy, -⟩ := mem_connectingCylinderSet.1 hv
  choose Ew hwE using fun n ↦ (mem_connectingCylinderSet.1 (hw n)).1
  -- The cylinders translated by `-R_n` are necks over `(S, 2 R_n - S)`.
  have hneck (n : ℕ) : ω.IsFloerNeck H J B (Ew n) (Ioo S (2 * R n - S))
      fun ζ ↦ w n (ζ + (-R n, 0)) :=
    ((isFloerNeck_of_mem_floerCylinderSet_concatHomotopy hcyl₁ hcyl₂
      (by simpa only [concatHomotopy_const] using hwE n)).comp_add_right (-R n)).mono
        subset_rfl le_rfl fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hw1 (n : ℕ) : ContDiff ℝ 1 (w n) := contDiff_of_mem_floerCylinderSet (hwE n)
  simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero] at hwu hdwu
  have hadd (n : ℕ) (s : ℝ) : s + 2 * R n + -R n = s + R n := by ring
  obtain ⟨C, κ, hκ, ρ, hρ, h⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_tendsto
      (hH.of_le (by simp)) (hcyl₁.periodic_hamiltonian_pos hH₁per) isOpen_univ
      (hJ.of_le (by simp)).contDiffOn (hcyl₁.periodic_almostComplex_pos hJ₁per) hB (subset_univ _)
      (hcyl₁.tames_almostComplex_pos hJ₁t) hL hnd (periodicOrbitsIn.periodic y)
      (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.apply_mem y) (u := u) (v := v)
      (huy.tendsto_at 0)
      (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl₁ contDiff_const hH₁ hJ₁
        (fun _ _ ↦ rfl) hH₁per hB hJ₁t hH huE (periodicOrbitsIn.hasDerivAt y) huy)
      (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl₂ contDiff_const hH₂ hJ₂
        (fun _ _ ↦ rfl) hH₂per hB hJ₂t hH hvE (periodicOrbitsIn.hasDerivAt y) hvy) hR
      (.of_forall fun n ↦ (hneck n).contDiffOn_nat 3) (.of_forall fun n ↦ (hneck n).periodic)
      (.of_forall fun n ζ hζ ↦ (hneck n).mem ζ.1 hζ ζ.2)
      (.of_forall fun n ζ hζ ↦ (hneck n).isComplexLinearMap ζ ⟨hζ.1, mem_univ _⟩)
      (.of_forall fun s ↦ hwu.tendsto_at (s, 0))
      (.of_forall fun s ↦ by
        simpa using ω.tendsto_hamiltonianAction_comp_add hH.continuous (c := fun n ↦ -R n) (s := s)
          (.of_forall fun n ↦ (hw1 n).contDiffOn) (contDiff_of_mem_floerCylinderSet huE) hwu hdwu)
      (.of_forall fun s ↦ by
        simpa [hadd] using ω.tendsto_hamiltonianAction_comp_add hH.continuous (s := s)
          (.of_forall fun n ↦ (hw1 n).contDiffOn) (contDiff_of_mem_floerCylinderSet hvE) hwv hdwv)
  refine ⟨C, κ, hκ, ρ, hρ, h.mono fun n hn s hs t ht ↦ ?_⟩
  simpa [fderiv_comp_add_right] using hn (s + R n) (by simpa using hs) t ht

include hJ₂per hndm hndp

/-- **Uniform decay along the whole cylinder.** The three bounds hold with common constants. -/
private theorem exists_pos_eventually_norm_sub_le_exp_concatHomotopy (hRS : ∀ n, |S| < R n) :
    ∃ C, ∃ κ > 0, ∃ ρ,
      (∀ᶠ n in atTop, ∀ s, |s| ≤ R n - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w n (s, t) - y.val t‖ +
        ‖fderiv ℝ (w n) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (H t) (y.val t))‖ ≤ C * Real.exp (-(κ * (R n - |s|)))) ∧
      (∀ᶠ n in atTop, ∀ s ≤ -R n - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w n (s, t) - x.val t‖ +
        ‖fderiv ℝ (w n) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (Hm t) (x.val t))‖ ≤ C * Real.exp (κ * (s + R n))) ∧
      (∀ᶠ n in atTop, ∀ s, R n + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w n (s, t) - z.val t‖ +
        ‖fderiv ℝ (w n) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (Hp t) (z.val t))‖ ≤ C * Real.exp (-(κ * (s - R n)))) := by
  obtain ⟨hJm, hHm⟩ := hcyl₁.contDiff_endData_neg hJ₁ hH₁
  obtain ⟨hJp, hHp⟩ := hcyl₂.contDiff_endData_pos hJ₂ hH₂
  have hcyl (n : ℕ) := hcyl₁.concat hcyl₂ (hJ₁.of_le (by simp)) contDiff_const
    (hH₁.of_le (by simp)) (hJ₂.of_le (by simp)) contDiff_const (hH₂.of_le (by simp)) (hRS n) w₁
  simp only [concatHomotopy_const] at hcyl
  obtain ⟨huE, hum, -⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨hvE, -, hvp⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨C₀, κ₀, hκ₀, ρ₀, hρ₀, h₀⟩ := exists_pos_eventually_norm_sub_le_exp_neck hcyl₁ hcyl₂ hH₁
    hH₂ hJ₁ hJ₂ hH₁per hH₂per hJ₁per hB hJ₁t hJ₂t hL hnd hu hv hR hw hwu hdwu hwv hdwv
  obtain ⟨C₁, κ₁, hκ₁, ρ₁, -, h₁⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoLocallyUniformly_atBot hHm
    (hcyl₁.periodic_hamiltonian_neg hH₁per) hJm (hcyl₁.periodic_almostComplex_neg hJ₁per) hB
    (hcyl₁.tames_almostComplex_neg hJ₁t) hLm hndm hcyl₁ (fun _ _ ↦ rfl) hH₁per hcyl
    (fun _ _ _ ↦ rfl) (fun _ ↦ concatHomotopy_add_one hH₁per hH₂per)
    (fun n ↦ (mem_connectingCylinderSet.1 (hw n)).1)
    (fun n ↦ (mem_connectingCylinderSet.1 (hw n)).2.1) huE hum hwu hdwu
  obtain ⟨C₂, κ₂, hκ₂, ρ₂, -, h₂⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoLocallyUniformly_atTop hHp
    (hcyl₂.periodic_hamiltonian_pos hH₂per) hJp (hcyl₂.periodic_almostComplex_pos hJ₂per) hB
    (hcyl₂.tames_almostComplex_pos hJ₂t) hLp hndp hcyl₂ hcyl
    (fun n ↦ (mem_connectingCylinderSet.1 (hw n)).1)
    (fun n ↦ (mem_connectingCylinderSet.1 (hw n)).2.2) hvE hvp hwv hdwv
  -- Take the largest constants and the smallest rate.
  obtain ⟨C, hC₀, hC₁, hC₂, hC⟩ : ∃ C, C₀ ≤ C ∧ C₁ ≤ C ∧ C₂ ≤ C ∧ 0 ≤ C :=
    ⟨max (max C₀ (max C₁ C₂)) 0, by simp⟩
  obtain ⟨κ, hκ, hκ₀', hκ₁', hκ₂'⟩ : ∃ κ > 0, κ ≤ κ₀ ∧ κ ≤ κ₁ ∧ κ ≤ κ₂ :=
    ⟨min κ₀ (min κ₁ κ₂), lt_min hκ₀ (lt_min hκ₁ hκ₂), by simp⟩
  obtain ⟨ρ, hρ₀', hρ₁', hρ₂'⟩ : ∃ ρ, ρ₀ ≤ ρ ∧ ρ₁ ≤ ρ ∧ ρ₂ ≤ ρ := ⟨max ρ₀ (max ρ₁ ρ₂), by simp⟩
  refine ⟨C, κ, hκ, ρ, h₀.mono fun n hn s hs t ht ↦ (hn s (by linarith) t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC hκ₀' (by linarith)),
    h₁.mono fun n hn s hs t ht ↦ (hn s (by linarith) t ht).trans ?_,
    h₂.mono fun n hn s hs t ht ↦ (hn s (by linarith) t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hC₂ hC hκ₂' (by linarith))⟩
  simpa only [mul_neg, neg_neg] using
    mul_exp_neg_mul_le_mul_exp_neg_mul (D := -(s + R n)) hC₁ hC hκ₁' (by linarith)

/-- **The a priori estimate.** The cylinders differ from the pre-glued maps by elements of `W^{1,q}`
that tend to zero. -/
private theorem exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue_concatHomotopy
    (hRS : ∀ n, |S| < R n) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqt : q ≠ ∞) :
    ∃ η : ℕ → CylinderSobolev.W1p V q, Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (η n : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure]
        jet (w n - preglue y u v (R n)) := by
  have hH := (hcyl₁.contDiff_endData_pos hJ₁ hH₁).2
  obtain ⟨⟨E, huE⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  choose Ew hwE using fun n ↦ (mem_connectingCylinderSet.1 (hw n)).1
  obtain ⟨C', κ', hκ', ρ, hwy, hwx, hwz⟩ :=
    exists_pos_eventually_norm_sub_le_exp_concatHomotopy hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per
      hJ₁per hJ₂per hB hJ₁t hJ₂t hLm hL hLp hndm hnd hndp hu hv hR hw hwu hdwu hwv hdwv hRS
  obtain ⟨κ, hκ, C, hux, huy, hvy, hvz⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl₂ hH₂
      hH₂per hJ₂ hJ₂per hB hJ₂t hL hLp (periodicOrbitsIn.hasDerivAt y)
      (hnd _ (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
        (periodicOrbitsIn.apply_mem y)) (periodicOrbitsIn.hasDerivAt z)
      (hndp _ (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z)
        (periodicOrbitsIn.apply_mem z)) hcyl₁ hH₁ hH₁per hJ₁ hJ₁per hJ₁t hLm
      (periodicOrbitsIn.hasDerivAt x) (hndm _ (periodicOrbitsIn.periodic x)
        (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x)) hu hv
  simp only [← (periodicOrbitsIn.hasDerivAt x _).deriv, ← (periodicOrbitsIn.hasDerivAt y _).deriv,
    ← (periodicOrbitsIn.hasDerivAt z _).deriv] at hwy hwx hwz hux huy hvy hvz
  exact exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue hqt hκ hκ' hR
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hH.of_le (by simp))
      (periodicOrbitsIn.hasDerivAt y))
    (contDiff_of_mem_floerCylinderSet huE) (contDiff_of_mem_floerCylinderSet hvE)
    (fun n ↦ contDiff_of_mem_floerCylinderSet (hwE n)) (periodicOrbitsIn.periodic y)
    (periodic_of_mem_floerCylinderSet huE) (periodic_of_mem_floerCylinderSet hvE)
    (fun n ↦ periodic_of_mem_floerCylinderSet (hwE n)) hwu hdwu hwv hdwv huy hux hvy hvz hwy hwx hwz

/-- **Continuation cylinders of long concatenations that converge to a pair are glued ones.** Let
`(J₁, H₁)` and `(J₂, H₂)` be homotopies of Floer data from `(J₋, H₋)` to `(J, H)` and from `(J, H)`
to `(J₊, H₊)`, smooth, of period one in `t`, tamed by `ω` on the compact set `B`, and constant in
`s` for `|s| ≥ S`. Let the suspended vector fields of `H₋`, `H` and `H₊` be globally Lipschitz, and
let their one-periodic orbits in `B` be nondegenerate. Let `u` be a continuation cylinder in `B` of
`(J₁, H₁)` from `x` to `y` and `v` one of `(J₂, H₂)` from `y` to `z`.

Let `2 < q < ∞` and suppose that for large `R` the only `η ∈ W^{1,q}` of norm at most `r` for which
`u #_R v + η` can be a continuation cylinder in `B` from `x` to `z` for the concatenated data
`(H₁ #_R H₂, J₁ #_R J₂)` is `ξ_R`. Let `w_n` be such cylinders for parameters `R_n → ∞`, and let
`w_n(s - R_n, t)` converge to `u` and `w_n(s + R_n, t)` to `v`, in `C¹` and locally uniformly. Then
`w_n = u #_{R_n} v + ξ_{R_n}` for large `n`. -/
theorem eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet_concatHomotopy
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) {r : ℝ} (hr : 0 < r)
    {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : CylinderSobolev.W1p V q, ‖η‖ ≤ r →
      (fun ζ ↦ preglue y u v R ζ + continuousValue q η ζ) ∈ ω.connectingCylinderSet
        (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0) (concatHomotopy H₁ H₂ R) B x z → η = ξ R) :
    ∀ᶠ n in atTop, w n = fun ζ ↦ preglue y u v (R n) ζ + continuousValue q (ξ (R n)) ζ := by
  -- Only the cylinders with `|S| < R_n` matter.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.eventually_gt_atTop |S|)
  have hN' := tendsto_add_atTop_nat N
  obtain ⟨η, hη0, hη⟩ := exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue_concatHomotopy
    hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hJ₁per hJ₂per hB hJ₁t hJ₂t hLm hL hLp hndm hnd hndp hu
    hv (hR.comp hN') (fun n ↦ hw (n + N)) (hwu.comp_tendsto hN') (hdwu.comp_tendsto hN')
    (hwv.comp_tendsto hN') (hdwv.comp_tendsto hN') (fun n ↦ hN _ (Nat.le_add_left N n)) hqt
  obtain ⟨⟨E, huE⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  rw [← map_add_atTop_eq_nat N, eventually_map]
  filter_upwards [hη, hη0.eventually_le_const hr, (hR.comp hN').eventually hξ] with n hn hnr hnξ
  obtain ⟨⟨Ew, hwE⟩, -, -⟩ := mem_connectingCylinderSet.1 (hw (n + N))
  have hp : Continuous (preglue y u v (R (n + N))) := (differentiable_preglue
    (fun t ↦ (periodicOrbitsIn.hasDerivAt y t).differentiableAt)
    ((contDiff_of_mem_floerCylinderSet (n := 1) huE).differentiable one_ne_zero)
    ((contDiff_of_mem_floerCylinderSet (n := 1) hvE).differentiable one_ne_zero)).continuous
  have hpper := periodic_preglue (R := R (n + N)) (periodicOrbitsIn.periodic y)
    (periodic_of_mem_floerCylinderSet huE) (periodic_of_mem_floerCylinderSet hvE)
  have h : ⇑(continuousValue q (η n)) = w (n + N) - preglue y u v (R (n + N)) :=
    coe_continuousValue_eq_of_ae_eq_jet hq hqt
      ((contDiff_of_mem_floerCylinderSet (n := 0) hwE).continuous.sub hp)
      (fun s t ↦ by
        simp only [Pi.sub_apply, periodic_of_mem_floerCylinderSet hwE s t, hpper s t]) _ hn
  -- The pre-glued map corrected by the difference is the cylinder itself.
  have hw' : (fun ζ ↦ preglue y u v (R (n + N)) ζ + continuousValue q (η n) ζ) = w (n + N) :=
    funext fun ζ ↦ by rw [h, Pi.sub_apply, add_sub_cancel]
  have hηξ : η n = ξ (R (n + N)) := hnξ (η n) hnr (hw' ▸ hw (n + N))
  rw [← hηξ, hw']

end Concat

end TauCeti.SymplecticForm
