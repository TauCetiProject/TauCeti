/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.ThinNeck
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Surjectivity
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Continuation cylinders converging to a broken one are glued

Let `u` be a connecting trajectory of the negative end `(H₋, J₋)` of a homotopy from `x₀` to `x`,
and `v` a continuation cylinder from `x` to `x₁`. Continuation cylinders `w_k` from `x₀` to `x₁`
converge to the broken cylinder `(u, v)` with necks of length `2 R_k → ∞` if `w_k → v` and
`w_k(· - (2 R_k, 0)) → u`, locally uniformly. This file proves that such `w_k` eventually lie in the
glued family `w_R + ξ_R`, where `w_R = TauCeti.Floer.preglue x u v R`.

The sections `ξ_R` in `W^{1,q}(ℝ × S¹, V)` are given here, with one property: for a point `zu` and a
functional `lu` on `V`, `ξ_R` is the only section `η` in a ball of radius independent of `R` that
satisfies the scalar constraint `lu (η (zu - (R, 0))) = 0` and for which `w_R + η`, translated by
`R`, is a continuation cylinder from `x₀` to `x₁`. This uniqueness is a hypothesis, which the gluing
theorem provides when `u` is regular and rigid modulo translation and `v` is regular and rigid.
Regularity and the index enter only through it. So this is a conditional form of the surjectivity of
the gluing map, as `TauCeti.Geometry.Symplectic.Floer.Gluing.Surjectivity` is for trajectories.

* **`C¹` convergence.** The derivatives converge too, locally uniformly
  (`TauCeti.SymplecticForm.tendstoLocallyUniformly_fderiv_of_mem_connectingCylinderSet`): on
  compact sets the translates eventually solve the equation of the negative end.
* **The a priori estimate.** The orbits being nondegenerate, the `w_k` are exponentially close to
  `x` in the neck and to `x₀` and `x₁` beyond the pieces. So their differences from the pre-glued
  maps tend to zero in `W^{1,q}`.
* **Uniqueness.** If `w_k` crosses the hyperplane of the constraint where `u` does, the difference
  is the section `ξ_{R_k}`, for large `k` (`TauCeti.SymplecticForm.`
  `eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet`). In general this holds
  after a small change of the neck length, since `u` crosses the hyperplane transversely
  (`TauCeti.SymplecticForm.`
  `exists_tendsto_zero_eventually_eq_preglue_sub_of_mem_connectingCylinderSet`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing and on continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of gluing.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (jet stripMeasure)

/-- **Pointwise limits of solutions of a limiting Floer equation are limits in `C¹`.** Let `w_k` be
smooth maps with uniformly bounded derivatives that converge pointwise to a `C¹` map `f` along a
countably generated filter. If near every point the `w_k` eventually solve the Floer equation of
fixed data `(J, 0, H)`, then their derivatives converge to that of `f`, locally uniformly. -/
private theorem tendstoLocallyUniformly_fderiv_of_eventually_floer {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (w k)) {M : ℝ} (hM : ∀ k z, ‖fderiv ℝ (w k) z‖ ≤ M)
    (hF : ∀ z₀ : ℝ × ℝ, ∃ Ω : Set (ℝ × ℝ), IsOpen Ω ∧ z₀ ∈ Ω ∧ ∀ᶠ k in l, ∀ z ∈ Ω,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (w k z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) H (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (hlim : ∀ z, Tendsto (fun k ↦ w k z) l (𝓝 (f z))) :
    TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ f) l := by
  -- Convergence in the compact-open topology is detected by sequences.
  let F (k : ι) : C(ℝ × ℝ, ℝ × ℝ →L[ℝ] V) :=
    ⟨fderiv ℝ (w k), (hw k).continuous_fderiv (by simp)⟩
  let F' : C(ℝ × ℝ, ℝ × ℝ →L[ℝ] V) := ⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩
  have hF' : Tendsto F l (𝓝 F') → TendstoLocallyUniformly (fun k ↦ ⇑(F k)) F' l :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
  refine hF' (tendsto_of_seq_tendsto fun k hk ↦
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 fun U hU z₀ ↦ ?_)
  -- Near `z₀` a tail of the sequence solves the equation of the fixed data.
  obtain ⟨Ω, hΩ, hz₀, h⟩ := hF z₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hk.eventually h)
  obtain ⟨t, ht, hev⟩ := (ω.tendstoLocallyUniformlyOn_fderiv_of_floer isOpen_univ
    (Ks := fun _ _ ↦ 0) contDiffOn_const hH.contDiffOn hJ.contDiffOn hΩ (fun _ _ ↦ mem_univ _)
    (fun n ↦ (hw (k (n + N))).contDiffOn) (fun n ↦ hN _ (Nat.le_add_left N n))
    (fun _ _ _ ↦ ⟨M, fun n z _ ↦ hM _ z⟩)
    fun z _ ↦ ((hlim z).comp hk).comp (tendsto_add_atTop_nat N)).2.1 U hU z₀ hz₀
  rw [hΩ.nhdsWithin_eq hz₀] at ht
  refine ⟨t, ht, ?_⟩
  rw [← map_add_atTop_eq_nat N]
  exact hev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R₀ : ℝ} {B : Set V}
  {u₀ u v : ℝ × ℝ → V} {x₀ x x₁ : ℝ → V} {Mm Mp : ℝ≥0}

variable
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R₀ u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
  (hu : ω.IsConnectingTrajectory Hm Jm B x₀ x u)
  (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x x₁)

include hcyl hH hHper hJ hB hJt hx₀ hx₁ in
/-- **Continuation cylinders converging to a broken one converge in `C¹`.** Let `w k` be
continuation cylinders from `x₀` to `x₁` in a compact set `B`, and let `R k → ∞`. If `w k` tends to
`v` pointwise and its translate `w k (· - (2 R k, 0))` to `u`, where `u` and `v` are `C¹`, then the
derivatives converge to those of `v` and `u`, locally uniformly. -/
theorem tendstoLocallyUniformly_fderiv_of_mem_connectingCylinderSet
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, w k ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁) (hR : Tendsto R l atTop)
    (hwu : ∀ z, Tendsto (fun k ↦ w k (z - (2 * R k, 0))) l (𝓝 (u z)))
    (hwv : ∀ z, Tendsto (fun k ↦ w k z) l (𝓝 (v z))) :
    TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (2 * R k, 0))) (fderiv ℝ u) l ∧
      TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB hJt hx₀
    hx₁
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl contDiff_const
    (hH.of_le (by simp)) (hJ.of_le (by simp)) (fun _ _ ↦ rfl) hHper hB hJt E
  have hsub (k : ι) (z : ℝ × ℝ) : z - (2 * R k, 0) = z + (-(2 * R k), 0) := by
    simp [sub_eq_add_neg]
  constructor
  · have hd (k : ι) (z : ℝ × ℝ) : fderiv ℝ (fun z ↦ w k (z - (2 * R k, 0))) z =
        fderiv ℝ (w k) (z - (2 * R k, 0)) := fderiv_comp_sub _
    simp only [← hd]
    refine tendstoLocallyUniformly_fderiv_of_eventually_floer (J := fun z ↦ Jm z.2)
      (H := fun z ↦ Hm z.2) (M := M) (ω := ω)
      ((hHm.of_le (by simp)).comp (by fun_prop : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2)))
      ((hJm.of_le (by simp)).comp (by fun_prop : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2)))
      (fun k ↦ (contDiff_of_mem_floerCylinderSet (hE (hw k))).comp (by fun_prop))
      (fun k z ↦ (hd k z).symm ▸ hM _ (hE (hw k)) _) (fun z₀ ↦ ?_) hu hwu
    -- On compact sets the translated cylinders eventually solve the equation of the negative end.
    refine ⟨{z | z.1 < z₀.1 + 1}, isOpen_lt continuous_fst continuous_const, by simp,
      (hR.eventually_ge_atTop ((z₀.1 + 1 + R₀) / 2)).mono fun k hk z hz ↦ ?_⟩
    simp only [hsub]
    refine isComplexLinearMap_perturbedFDeriv_comp_add_right _ z
      ((hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le_neg _ ?_).2
        (isComplexLinearMap_of_mem_floerCylinderSet (hE (hw k)) _))
    simp only [Prod.fst_add]
    linarith [mem_ofPred_eq ▸ hz]
  · exact tendstoLocallyUniformly_fderiv_of_eventually_floer (hH.of_le (by simp))
      (hJ.of_le (by simp)) (fun k ↦ contDiff_of_mem_floerCylinderSet (hE (hw k)))
      (fun k ↦ hM _ (hE (hw k))) (fun z₀ ↦ ⟨univ, isOpen_univ, mem_univ _, .of_forall fun k z _ ↦
        isComplexLinearMap_of_mem_floerCylinderSet (hE (hw k)) z⟩) hv hwv

omit [FiniteDimensional ℝ V] in
/-- The difference of cylinders `w k` from the pre-glued maps lies in `W^{1,q}` and tends to zero,
if the pieces `u` and `v` converge to their ends at the rate `κ`, and the `w k` are close to the
ends and to the orbit in the neck at another rate `κ'`. -/
private theorem exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue_of_rates
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C C' κ κ' ρ : ℝ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hqt : q ≠ ∞) (hκ : 0 < κ) (hκ' : 0 < κ') (hρ : 0 ≤ ρ) (hR : Tendsto R l atTop)
    (hx : ContDiff ℝ 2 x) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hw : ∀ k, ContDiff ℝ 2 (w k)) (hxper : Periodic x 1)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hwper : ∀ k s t, w k (s, t + 1) = w k (s, t))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l)
    {X X₀ X₁ : ℝ → V} (hX : ∀ t, deriv x t = X t) (hX₀ : ∀ t, deriv x₀ t = X₀ t)
    (hX₁ : ∀ t, deriv x₁ t = X₁ t)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ + ‖fderiv ℝ u (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * Real.exp (-(κ * s)))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x₀ t‖ + ‖fderiv ℝ u (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X₀ t)‖ ≤ C * Real.exp (κ * s))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ + ‖fderiv ℝ v (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * Real.exp (κ * s))
    (hvp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x₁ t‖ + ‖fderiv ℝ v (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X₁ t)‖ ≤ C * Real.exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
      ‖fderiv ℝ (w k) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C' * Real.exp (-(κ' * (R k - |s|))))
    (hwm : ∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x₀ t‖ +
      ‖fderiv ℝ (w k) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X₀ t)‖ ≤
        C' * Real.exp (κ' * (s + R k)))
    (hwp : ∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x₁ t‖ +
      ‖fderiv ℝ (w k) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X₁ t)‖ ≤
        C' * Real.exp (-(κ' * (s - R k)))) :
    ∃ η : ι → CylinderSobolev.W1p V q, Tendsto (fun k ↦ ‖η k‖) l (𝓝 0) ∧
      ∀ᶠ k in l, (η k : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure]
        jet (w k - preglue x u v (R k)) := by
  -- The smaller rate and the larger constant serve all the bounds at once.
  have hC : C ≤ max (max C C') 0 := le_max_of_le_left (le_max_left _ _)
  have hC' : C' ≤ max (max C C') 0 := le_max_of_le_left (le_max_right _ _)
  have hC₁ : 0 ≤ max (max C C') 0 := le_max_right _ 0
  have hκ₁ : min κ κ' ≤ κ := min_le_left κ κ'
  have hκ₁' : min κ κ' ≤ κ' := min_le_right κ κ'
  simp only [← hX, ← hX₀, ← hX₁] at hux hum hvx hvp hwx hwm hwp
  exact exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue (xm := x₀) (xp := x₁)
    (C := max (max C C') 0) (ρ := ρ) hqt (lt_min hκ hκ') hR hx hu hv hw hxper hup hvper hwper hwu
    hdwu hwv hdwv
    ((hux.and (eventually_ge_atTop 0)).mono fun s hs t ht ↦
      (hs.1 t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC₁ hκ₁ hs.2))
    ((hum.and (eventually_le_atBot 0)).mono fun s hs t ht ↦
      (hs.1 t ht).trans (mul_exp_mul_le_mul_exp_mul hC hC₁ hκ₁ hs.2))
    ((hvx.and (eventually_le_atBot 0)).mono fun s hs t ht ↦
      (hs.1 t ht).trans (mul_exp_mul_le_mul_exp_mul hC hC₁ hκ₁ hs.2))
    ((hvp.and (eventually_ge_atTop 0)).mono fun s hs t ht ↦
      (hs.1 t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC₁ hκ₁ hs.2))
    (hwx.mono fun k hk s hs t ht ↦
      (hk s hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC' hC₁ hκ₁' (by linarith)))
    (hwm.mono fun k hk s hs t ht ↦
      (hk s hs t ht).trans (mul_exp_mul_le_mul_exp_mul hC' hC₁ hκ₁' (by linarith)))
    (hwp.mono fun k hk s hs t ht ↦
      (hk s hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC' hC₁ hκ₁' (by linarith)))

include hcyl hH hHper hJ hB hJt hx₀ hx₁ in
/-- The translate by `R` of a continuation cylinder from `x₀` to `x₁` solves the Floer equations of
the two ends for `s < R - R₀` and for `s > R + R₀`, and the actions of its loops tend to those of
`x₀` and `x₁`. -/
private theorem floer_and_tendsto_hamiltonianAction_comp_sub {w : ℝ × ℝ → V}
    (hw : w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁) (R : ℝ) :
    (∀ z : ℝ × ℝ, z.1 < R - R₀ → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jm z.2 (w (z - (R, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (fun z ↦ w (z - (R, 0))) z :
        ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ z : ℝ × ℝ, R + R₀ < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jp z.2 (w (z - (R, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (fun z ↦ w (z - (R, 0))) z :
        ℝ × ℝ →ₗ[ℝ] V)) ∧
    Tendsto (fun s ↦ ω.hamiltonianAction Hm fun t ↦ w ((s, t) - (R, 0))) atBot
      (𝓝 (ω.hamiltonianAction Hm x₀)) ∧
    Tendsto (fun s ↦ ω.hamiltonianAction Hp fun t ↦ w ((s, t) - (R, 0))) atTop
      (𝓝 (ω.hamiltonianAction Hp x₁)) := by
  obtain ⟨⟨E, hE⟩, hwm, hwp⟩ := mem_connectingCylinderSet.1 hw
  have hF := isComplexLinearMap_of_mem_floerCylinderSet hE
  have hadd (z : ℝ × ℝ) : z - (R, 0) = z + (-R, 0) := by
    simp [sub_eq_add_neg]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, ?_, ?_⟩
  · simp only [hadd]
    exact isComplexLinearMap_perturbedFDeriv_comp_add_right _ z
      ((hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le_neg _
        (by simp only [Prod.fst_add]; linarith)).2 (hF _))
  · simp only [hadd]
    exact isComplexLinearMap_perturbedFDeriv_comp_add_right _ z
      ((hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le _
        (by simp only [Prod.fst_add]; linarith)).2 (hF _))
  · simpa [comp_def, sub_eq_add_neg] using (tendsto_hamiltonianAction_of_mem_floerCylinderSet
      hcyl contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_neg hJ hH).2 hE
      hx₀ hwm).comp (tendsto_atBot_add_const_right atBot (-R) tendsto_id)
  · simpa [comp_def, sub_eq_add_neg] using (tendsto_hamiltonianAction_of_mem_floerCylinderSet
      hcyl contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_pos hJ hH).2 hE
      hx₁ hwp).comp (tendsto_atTop_add_const_right atTop (-R) tendsto_id)

include hcyl hH hHper hJ hJper hB hJt hndm hndp hx₀ hx hx₁ hu hv

omit hndm hndp in
/-- The two pieces of a broken continuation cylinder converge to their ends exponentially in `C¹`,
at a common rate `κ` and with a common constant. -/
private theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_broken
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x₀ 0))
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x 0))
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (x₁ 0)) :
    ∃ κ > 0, ∃ C,
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x₀ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x₀ t))‖ ≤
          C * Real.exp (κ * s)) ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
          C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
          C * Real.exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x₁ t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (x₁ t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨κ₁, hκ₁, C₁, R₁, h₁⟩ := hu.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp
    (hHm.of_le (by simp)) (hcyl.periodic_hamiltonian_neg hHper) (hJm.of_le (by simp))
    (hcyl.periodic_almostComplex_neg hJper) hB (hcyl.tames_almostComplex_neg hJt) hLm hx₀ hnd₀ hx
    hnd
  obtain ⟨κ₂, hκ₂, C₂, R₂, h₂⟩ :=
    exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl hH hHper hJ
      hJper hB hJt hLm hLp hx hnd hx₁ hnd₁ hv
  -- Weaken both estimates to the smaller rate and the larger constant.
  have hle {κ' C' : ℝ} (hκ' : min κ₁ κ₂ ≤ κ') (hC' : C' ≤ max |C₁| |C₂|) (s : ℝ) :=
    mul_exp_neg_mul_le_mul_exp_neg_mul hC' ((abs_nonneg _).trans (le_max_left _ _)) hκ'
      (abs_nonneg s)
  have hle₁ := hle (min_le_left _ _) ((le_abs_self _).trans (le_max_left _ _))
  have hle₂ := hle (min_le_right _ _) ((le_abs_self _).trans (le_max_right _ _))
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max |C₁| |C₂|, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_le_atBot (-R₁), eventually_le_atBot 0] with s hs hs0 t ht
    simpa [abs_of_nonpos hs0] using ((h₁ s t ht).1 hs).trans (hle₁ s)
  · filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa [abs_of_nonneg hs0] using ((h₁ s t ht).2 hs).trans (hle₁ s)
  · filter_upwards [eventually_le_atBot (-R₂), eventually_le_atBot 0] with s hs hs0 t ht
    simpa [abs_of_nonpos hs0] using ((h₂ s t ht).1 hs).trans (hle₂ s)
  · filter_upwards [eventually_ge_atTop R₂, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa [abs_of_nonneg hs0] using ((h₂ s t ht).2 hs).trans (hle₂ s)

/-- **The a priori estimate for continuation cylinders converging to a broken one.** Continuation
cylinders `w k` that converge to a broken one, with necks of length `2 R k`, differ from the
pre-glued maps by elements of `W^{1,q}` that tend to zero. -/
private theorem exists_tendsto_norm_and_eventually_ae_eq_jet_comp_sub_sub_preglue
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, w k ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁) (hR : Tendsto R l atTop)
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (2 * R k, 0))) u l)
    (hwv : TendstoLocallyUniformly w v l) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqt : q ≠ ∞) :
    ∃ η : ι → CylinderSobolev.W1p V q, Tendsto (fun k ↦ ‖η k‖) l (𝓝 0) ∧
      ∀ᶠ k in l, (η k : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure]
        jet ((fun z ↦ w k (z - (R k, 0))) - preglue x u v (R k)) := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨hJp, hHp⟩ := hcyl.contDiff_endData_pos hJ hH
  have hHm3 : ContDiff ℝ 3 (uncurry Hm) := hHm.of_le (by simp)
  obtain ⟨⟨Ev, hvE⟩, -, hvp⟩ := mem_connectingCylinderSet.1 hv
  have hvs {n : ℕ∞} : ContDiff ℝ n v := contDiff_of_mem_floerCylinderSet hvE
  have hx₀B := hu.left_mem hB.isClosed
  have hxB := hu.right_mem hB.isClosed
  have hx₁B := mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hvE hvp.tendsto_at
  have hx₁per := periodic_of_tendsto_of_mem_floerCylinderSet hvE hvp.tendsto_at
  choose E hE using fun k ↦ (mem_connectingCylinderSet.1 (hw k)).1
  obtain ⟨hdwu, hdwv⟩ := tendstoLocallyUniformly_fderiv_of_mem_connectingCylinderSet hcyl hH hHper
    hJ hB hJt hx₀ hx₁ (hu.contDiff_nat 1) hvs hw hR hwu.tendsto_at hwv.tendsto_at
  obtain ⟨κ, hκ, C, hum, hux, hvx, hvxp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_broken hcyl hH hHper hJ hJper hB
      hJt hLm hLp hx₀ hx hx₁ hu hv (hndm x₀ hu.left_periodic hx₀ hx₀B)
      (hndm x hu.right_periodic hx hxB) (hndp x₁ hx₁per hx₁ hx₁B)
  have hws (k : ι) {n : ℕ∞} : ContDiff ℝ n fun z ↦ w k (z - (R k, 0)) :=
    (contDiff_of_mem_floerCylinderSet (hE k)).comp (by fun_prop)
  have hwper (k : ι) (s : ℝ) : Periodic (fun t ↦ w k ((s, t) - (R k, 0))) 1 := fun t ↦ by
    simpa using periodic_of_mem_floerCylinderSet (hE k) (s - R k) t
  have hd (k : ι) (z : ℝ × ℝ) : fderiv ℝ (fun z ↦ w k (z - (R k, 0))) z =
      fderiv ℝ (w k) (z - (R k, 0)) := fderiv_comp_sub _
  have hsub (k : ι) (z : ℝ × ℝ) : z - (R k, 0) - (R k, 0) = z - (2 * R k, 0) := by
    ext <;> simp; ring
  simp only [← hsub, ← hd] at hwu hdwu
  have hadd (k : ι) (z : ℝ × ℝ) : z + (R k, 0) - (R k, 0) = z := add_sub_cancel_right _ _
  replace hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0) - (R k, 0))) v l := by
    simpa only [hadd] using hwv
  replace hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (fun z ↦ w k (z - (R k, 0))) (z + (R k, 0))) (fderiv ℝ v) l := by
    simpa only [hd, hadd] using hdwv
  choose hFm hFp hAm hAp using fun k ↦ floer_and_tendsto_hamiltonianAction_comp_sub hcyl hH hHper hJ
    hB hJt hx₀ hx₁ (hw k) (R k)
  obtain ⟨C', κ', hκ', ρ, hρ, hwx, hwm, hwp⟩ :=
    ω.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto hHm3
      (hcyl.periodic_hamiltonian_neg hHper) isOpen_univ (hJm.of_le (by simp)).contDiffOn
      (hcyl.periodic_almostComplex_neg hJper) (subset_univ _) (hcyl.tames_almostComplex_neg hJt) hLm
      hndm (hHp.of_le (by simp)) (hcyl.periodic_hamiltonian_pos hHper) isOpen_univ
      (hJp.of_le (by simp)).contDiffOn (hcyl.periodic_almostComplex_pos hJper) (subset_univ _)
      (hcyl.tames_almostComplex_pos hJt) hLp hndp hB hx hu.right_periodic hxB hx₀ hu.left_periodic
      hx₀B hx₁ hx₁per hx₁B (hu.contDiff_nat 1) hvs hκ hux hum hvx hvxp hR
      (w := fun k z ↦ w k (z - (R k, 0))) (S₀ := R₀) (fun k ↦ hws k (n := 3)) hwper
      (fun k _ _ _ ↦ mem_of_mem_floerCylinderSet (hE k) _)
      (fun k _ _ _ ↦ mem_of_mem_floerCylinderSet (hE k) _) (fun k z hz ↦ hFm k z hz.1)
      (fun k z hz ↦ hFp k z hz.1) (.of_forall hAm) (.of_forall hAp) hwu hdwu hwv hdwv
  exact exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue_of_rates hqt hκ hκ' hρ hR
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHm3.of_le (by norm_num)) hx)
    (hu.contDiff_nat 2) hvs (fun k ↦ hws k) hu.right_periodic hu.periodic
    (periodic_of_mem_floerCylinderSet hvE) hwper hwu hdwu hwv hdwv (fun t ↦ (hx t).deriv)
    (fun t ↦ (hx₀ t).deriv) (fun t ↦ (hx₁ t).deriv) hux hum hvx hvxp hwx hwm hwp

/-- **Continuation cylinders converging to a broken one are eventually glued ones.** Let `u` be a
connecting trajectory of the negative end from `x₀` to `x` and `v` a continuation cylinder from `x`
to `x₁`, where the orbits of both ends in `B` are nondegenerate. Let `w k` be continuation cylinders
from `x₀` to `x₁` such that `w k` tends to `v`, and its translate by `2 R k` to `u`, where
`R k → ∞`, and which cross the hyperplane `lu = lu (u zu)` where `u` does.

Suppose that, for large `R`, a section `η` of norm at most `r` in `W^{1,q}` with
`lu (η (zu - (R, 0))) = 0` corrects the pre-glued map to a continuation cylinder from `x₀` to `x₁`
only if `η = ξ R`. Then `w k` is the glued cylinder of parameter `R k` for all large `k`. -/
theorem eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, w k ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁) (hR : Tendsto R l atTop)
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (2 * R k, 0))) u l)
    (hwv : TendstoLocallyUniformly w v l) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hcross : ∀ᶠ k in l, lu (w k (zu - (2 * R k, 0))) = lu (u zu))
    {r : ℝ} (hr : 0 < r) {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : CylinderSobolev.W1p V q,
      lu (continuousValue q η (zu - (R, 0))) = 0 → ‖η‖ ≤ r →
        (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁ → η = ξ R) :
    ∀ᶠ k in l, ∀ z, w k z = preglue x u v (R k) (z + (R k, 0)) +
      continuousValue q (ξ (R k)) (z + (R k, 0)) := by
  obtain ⟨⟨Ev, hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  have hvs {n : ℕ∞} : ContDiff ℝ n v := contDiff_of_mem_floerCylinderSet hvE
  obtain ⟨η, hη0, hη⟩ := exists_tendsto_norm_and_eventually_ae_eq_jet_comp_sub_sub_preglue hcyl hH
    hHper hJ hJper hB hJt hLm hLp hndm hndp hx₀ hx hx₁ hu hv hw hR hwu hwv hqt
  filter_upwards [hη, hη0.eventually_le_const hr, hcross, hR.eventually hξ,
    hR.eventually_ge_atTop (zu.1 + 1)] with k hk hkr hkc hkξ hkR z
  obtain ⟨⟨E, hE⟩, -, -⟩ := mem_connectingCylinderSet.1 (hw k)
  have hp : Differentiable ℝ (preglue x u v (R k)) :=
    differentiable_preglue (fun t ↦ (hx t).differentiableAt)
      ((hu.contDiff_nat 1).differentiable one_ne_zero)
      ((hvs (n := 1)).differentiable one_ne_zero)
  have hpper := periodic_preglue (R := R k) hu.right_periodic hu.periodic
    (periodic_of_mem_floerCylinderSet hvE)
  have hwd : Differentiable ℝ fun z ↦ w k (z - (R k, 0)) :=
    ((contDiff_of_mem_floerCylinderSet (n := 1) hE).differentiable one_ne_zero).comp (by fun_prop)
  have hwper (s t : ℝ) : w k ((s, t + 1) - (R k, 0)) = w k ((s, t) - (R k, 0)) := by
    simpa using periodic_of_mem_floerCylinderSet hE (s - R k) t
  have h : ⇑(continuousValue q (η k)) =
      (fun z ↦ w k (z - (R k, 0))) - preglue x u v (R k) :=
    coe_continuousValue_eq_of_ae_eq_jet hq hqt (hwd.continuous.sub hp.continuous)
      (fun s t ↦ by simp only [Pi.sub_apply, hwper, hpper s t]) _ hk
  have hc : lu (continuousValue q (η k) (zu - (R k, 0))) = 0 := by
    have hz : zu - (R k, 0) - (R k, 0) = zu - (2 * R k, 0) := by
      ext
      · simp
        ring
      · simp
    rw [h, Pi.sub_apply, hz,
      preglue_of_le_neg_one (by simp only [Prod.fst_sub]; linarith), sub_add_cancel, map_sub, hkc,
      sub_self]
  -- The pre-glued map corrected by the difference is the cylinder itself.
  have hw' : (fun z ↦ preglue x u v (R k) (z + (R k, 0)) +
      continuousValue q (η k) (z + (R k, 0))) = w k := funext fun z ↦ by
    rw [h, Pi.sub_apply, add_sub_cancel_right, add_sub_cancel]
  rw [← hkξ _ hc hkr (hw' ▸ hw k)]
  exact (congrFun hw' z).symm

/-- **Continuation cylinders converging to a broken one are eventually glued ones, with a slightly
different neck.** Compare `eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet`:
here the `w k` need not cross the hyperplane at the prescribed point. As the hyperplane is
transverse to `u`, they cross it nearby, and correcting `R k` by a null sequence `s k` moves the
crossing to that point. -/
theorem exists_tendsto_zero_eventually_eq_preglue_sub_of_mem_connectingCylinderSet
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, w k ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁) (hR : Tendsto R l atTop)
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (2 * R k, 0))) u l)
    (hwv : TendstoLocallyUniformly w v l) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
    {r : ℝ} (hr : 0 < r) {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : CylinderSobolev.W1p V q,
      lu (continuousValue q η (zu - (R, 0))) = 0 → ‖η‖ ≤ r →
        (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁ → η = ξ R) :
    ∃ s : ι → ℝ, Tendsto s l (𝓝 0) ∧
      ∀ᶠ k in l, ∀ z, w k z = preglue x u v (R k - s k) (z + (R k - s k, 0)) +
        continuousValue q (ξ (R k - s k)) (z + (R k - s k, 0)) := by
  obtain ⟨s, hs, hsu⟩ := exists_tendsto_eventually_apply_add_smul_eq_of_hasLineDerivAt
    (f := fun k z ↦ w k (z - (2 * R k, 0))) (l := l) univ_mem
    (.of_forall fun k ↦ by
      obtain ⟨⟨E, hE⟩, -, -⟩ := mem_connectingCylinderSet.1 (hw k)
      exact ((contDiff_of_mem_floerCylinderSet (n := 1) hE).continuous.comp
        (by fun_prop)).continuousOn)
    (.of_forall hwu.tendsto_at)
    (((hu.contDiff_nat 1).differentiable one_ne_zero zu).hasFDerivAt.hasLineDerivAt (1, 0)) hlu
  have hshift (k : ι) (z : ℝ × ℝ) :
      z - (2 * (R k - s k / 2), 0) = z + (s k, 0) - (2 * R k, 0) := by
    ext
    · simp
      ring
    · simp
  have hs2 : Tendsto (fun k ↦ s k / 2) l (𝓝 0) := by simpa using hs.div_const 2
  refine ⟨_, hs2, eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet hcyl hH
    hHper hJ hJper hB hJt hLm hLp hndm hndp hx₀ hx hx₁ hu hv hw
    (by simpa [sub_eq_add_neg] using hR.atTop_add hs2.neg) ?_ hwv hq hqt
    (hsu.mono fun k hk ↦ by simpa [hshift] using hk) hr hξ⟩
  simpa only [hshift, Prod.mk_zero_zero, add_zero] using
    hwu.comp_add_of_tendsto (hu.contDiff_nat 0).continuous
      (hs.prodMk_nhds tendsto_const_nhds : Tendsto (fun k ↦ ((s k, 0) : ℝ × ℝ)) l (𝓝 0))

end TauCeti.SymplecticForm
