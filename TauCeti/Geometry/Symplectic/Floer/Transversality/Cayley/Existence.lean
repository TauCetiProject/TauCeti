/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Gluing.Differential
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Transversality.Cayley.Residual
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.PeriodicOrbit
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace

/-!
# Regular Floer data exist in a symplectic vector space

Let `H` be a smooth one-periodic Hamiltonian on a finite-dimensional complex inner product space
`F`, with `ω = Im ⟪·, ·⟫`, whose one-periodic orbits in a compact set `C` are nondegenerate. Every
smooth one-periodic family `J_t` of compatible complex structures can be perturbed, over a ball that
contains the orbits, to a family `J'_t` for which all nonstationary connecting trajectories in `C`
are regular: their linearized operators are onto `L²`. The orbits are finite in number, so one
perturbation can be generic for every pair of them, and it can be taken small enough to define a
compatible family.

For Hamiltonians quadratic at infinity, all orbits lie in a ball and `J` can be kept unchanged
outside a slightly larger one. The perturbed data satisfy the transversality assumptions of
`TauCeti.SymplecticForm.floerMatrix_closedBall_mul_self_eq_zero`, so the Floer differential over
`ℤ/2`, which counts the trajectories of index one, squares to zero.

## Main results

* `TauCeti.SymplecticForm.exists_compatible_forall_surjective_floerSobolevOperator`: regular
  compatible structures exist.
* `TauCeti.SymplecticForm.exists_compatible_floerMatrix_closedBall_mul_self_eq_zero`: for a
  Hamiltonian quadratic at infinity there are regular data with `∂² = 0`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, Section 5.
* D. Salamon, *Lectures on Floer homology*, in: Symplectic Geometry and Topology, IAS/Park City
  Math. Ser. 7, AMS, 1999, Sections 2 and 3.
-/

public section

open Filter Function Matrix Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F} {L : ℝ≥0}

/-- A trajectory between different orbits is not stationary. -/
private theorem IsConnectingTrajectory.exists_ne_of_ne {C : Set F} {x₀ x₁ : ℝ → F}
    {u : ℝ × ℝ → F} (h : ω.IsConnectingTrajectory H J C x₀ x₁ u) (hne : x₀ ≠ x₁) :
    ∃ s t, u (s, t) ≠ u (0, t) := by
  by_contra! hu
  refine hne (funext fun t ↦ ?_)
  have h₀ := (h.tendstoUniformly_atBot.tendsto_at t).congr fun s ↦ hu s t
  have h₁ := (h.tendstoUniformly_atTop.tendsto_at t).congr fun s ↦ hu s t
  exact (tendsto_nhds_unique h₀ tendsto_const_nhds).trans
    (tendsto_nhds_unique h₁ tendsto_const_nhds).symm

/-- **The perturbed structures.** Small elements of the separable carrier are Cayley coordinates of
smooth one-periodic compatible structures, equal to `J` off the ball that the perturbations see. -/
private theorem exists_mem_nhds_forall_compatible {K : Compacts (ℝ × F)}
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJper : Periodic J 1) (hJc : ∀ t y, ω.Compatible (J t y))
    (hK₀ : (K : Set (ℝ × F)) ⊆ Ioo 0 1 ×ˢ univ) :
    ∃ 𝒱 ∈ 𝓝 (0 : ω.CayleyCarrier K), ∀ b ∈ 𝒱, ∃ J' : ℝ → F → AlmostComplexStructure F,
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × F ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic J' 1 ∧ (∀ t y, ω.Compatible (J' t y)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsUnit (1 + cayleyCoordinate J b (t, y)) ∧
        (1 + cayleyCoordinate J b (t, y)) * (J' t y).toLinearMap.toContinuousLinearMap =
          (1 - cayleyCoordinate J b (t, y)) * (J t y).toLinearMap.toContinuousLinearMap) ∧
      ∀ y, (∀ t, (t, y) ∉ K) → ∀ t, J' t y = J t y := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_exists_compatible_one_add_mul_eq hJ hJper hJc K.isCompact
    hK₀
  obtain ⟨B, hB⟩ := exists_seminorm_supportedInCarrierMap_le (ℝ × F) ω.skewEndomorphisms ⊤ K 0
  refine ⟨{b | B * ‖b‖ < ε}, (continuous_const.mul continuous_norm).continuousAt.eventually_lt
    continuousAt_const (by simpa using hε), fun b hb ↦ ?_⟩
  set Y := supportedInCarrierMap (ℝ × F) ω.skewEndomorphisms ⊤ K b
  simp only [cayleyCoordinate_def]
  refine h (fun q ↦ (Y q : F →L[ℝ] F)) (ContDiff.comp (g := ω.skewEndomorphisms.subtypeL)
    (ContinuousLinearMap.contDiff _) Y.contDiff) ?_ (fun q ↦ (Y q).property) fun q ↦
      ((ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ).trans (hB b)).trans hb.le
  refine closure_minimal (fun q hq ↦ ?_) K.isCompact.isClosed
  by_contra hqK
  exact hq (by simp [Y.zero_on_compl hqK])

/-- **Regular Floer data exist.** Let `ω = Im ⟪·, ·⟫`, let `H` be a smooth one-periodic Hamiltonian
with globally Lipschitz suspended vector field, and `J` a smooth one-periodic family of structures
compatible with `ω`. Suppose that the one-periodic orbits of `H` in a compact set `C` are
nondegenerate and of norm less than `R`. Then there is a smooth one-periodic compatible family `J'`,
equal to `J` at the points of norm greater than `R`, such that every nonstationary connecting
trajectory of `(H, J')` in `C` is regular: its linearized operator maps `W^{1,2}` onto `L²`. -/
theorem exists_compatible_forall_surjective_floerSobolevOperator
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJper : Periodic J 1) (hJc : ∀ t y, ω.Compatible (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {C : Set F} (hC : IsCompact C)
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ C) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {R : ℝ} (hR : ∀ y ∈ ω.periodicOrbitsIn H C, ∀ t, ‖y t‖ < R) :
    ∃ J' : ℝ → F → AlmostComplexStructure F,
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × F ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic J' 1 ∧ (∀ t y, ω.Compatible (J' t y)) ∧ (∀ t y, R < ‖y‖ → J' t y = J t y) ∧
      ∀ x₀ x₁ u, ω.IsConnectingTrajectory H J' C x₀ x₁ u → (∃ s t, u (s, t) ≠ u (0, t)) →
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J' w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ F := .complexToReal F
  -- Perturb `J` over `[1/4, 3/4] × B_R`, whose interior every trajectory meets.
  let K : Compacts (ℝ × F) := ⟨Icc (1 / 4) (3 / 4) ×ˢ closedBall 0 R,
    isCompact_Icc.prod (isCompact_closedBall 0 R)⟩
  have hK₀ : (K : Set (ℝ × F)) ⊆ Ioo 0 1 ×ˢ univ := fun q hq ↦
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩
  obtain ⟨𝒱, h𝒱, hex⟩ := exists_mem_nhds_forall_compatible (K := K) hJ hJper hJc hK₀
  have : Nonempty (ℝ → F → AlmostComplexStructure F) := ⟨J⟩
  choose! J' hJ' hJ'per hJ'c hrel hoff using hex
  -- There are finitely many pairs of orbits; take one perturbation regular for each of them.
  have := (ω.finite_periodicOrbitsIn hL hC hnd).to_subtype
  have hres := (eventually_countable_forall (l := residual (ω.CayleyCarrier K))).2
    fun y : ω.periodicOrbitsIn H C × ω.periodicOrbitsIn H C ↦
      mem_residual_setOf_forall_surjective_floerSobolevOperator hω hH hHper hJ hJc hK₀ hJ' hJ'per
        hJ'c (fun b hb t ht y ↦ (hrel b hb t ht y).1) (fun b hb t ht y ↦ (hrel b hb t ht y).2) hL
        (periodicOrbitsIn.hasDerivAt y.1) (periodicOrbitsIn.periodic y.1)
        (hnd _ (periodicOrbitsIn.periodic _) (periodicOrbitsIn.hasDerivAt _)
          (periodicOrbitsIn.apply_mem _))
        (periodicOrbitsIn.hasDerivAt y.2) (periodicOrbitsIn.periodic y.2)
        (hnd _ (periodicOrbitsIn.periodic _) (periodicOrbitsIn.hasDerivAt _)
          (periodicOrbitsIn.apply_mem _))
  obtain ⟨b, hb𝒱, hb⟩ := mem_closure_iff_nhds.1 (dense_of_mem_residual hres 0) 𝒱 h𝒱
  refine ⟨J' b, hJ' b hb𝒱, hJ'per b hb𝒱, hJ'c b hb𝒱, fun t y hy ↦
    hoff b hb𝒱 y (fun s hs ↦ hy.not_ge (mem_closedBall_zero_iff.1 hs.2)) t, fun x₀ x₁ u hu hns ↦ ?_⟩
  -- The ends of the trajectory are orbits, and it is inside the ball near the end `x₀`.
  obtain ⟨hx₀, hx₁⟩ := hu.hasDerivAt_ends (hH.of_le (by simp)) hHper (hJ' b hb𝒱).continuous
    (hJ'per b hb𝒱) hC fun t y _ ↦ (hJ'c b hb𝒱 t y).tames
  have hy₀ : x₀ ∈ ω.periodicOrbitsIn H C :=
    mem_periodicOrbitsIn.2 ⟨hu.left_periodic, hx₀, hu.left_mem hC.isClosed⟩
  have hy₁ : x₁ ∈ ω.periodicOrbitsIn H C :=
    mem_periodicOrbitsIn.2 ⟨hu.right_periodic, hx₁, hu.right_mem hC.isClosed⟩
  obtain ⟨s, hs⟩ := ((hu.tendstoUniformly_atBot.tendsto_at (1 / 2)).norm.eventually_lt_const
    (hR x₀ hy₀ (1 / 2))).exists
  refine hb (⟨x₀, hy₀⟩, ⟨x₁, hy₁⟩) hb𝒱 C u hu hns ⟨(s, 1 / 2), ?_⟩
  refine interior_maximal (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
    (isOpen_Ioo.prod isOpen_ball) (mk_mem_prod ⟨by norm_num, by norm_num⟩ (mem_ball_zero_iff.2 hs))

/-- **Regular Floer data with `∂² = 0` exist.** Let `ω = Im ⟪·, ·⟫`, let `H` be a smooth
one-periodic Hamiltonian with globally Lipschitz suspended vector field and nondegenerate
one-periodic orbits, equal to `a ‖x‖² + b(t)` at the points `x` of norm greater than `R`, where `a`
is not an integer multiple of `π`. Let `J` be a smooth one-periodic compatible family with
`Re ⟪x, J_t(x) v⟫ = -ω(x, v)` at the same points, as for the standard structure. For
`R < R₁ < R'` there is a smooth one-periodic compatible family `J'`, equal to `J` at the points of
norm greater than `R₁`, such that every nonstationary connecting trajectory of `(H, J')` in the ball
of radius `R'` is regular, and the matrix over `ℤ/2` counting the trajectories between orbits of
consecutive degree squares to zero. -/
theorem exists_compatible_floerMatrix_closedBall_mul_self_eq_zero {R R₁ R' a : ℝ} {b : ℝ → ℝ}
    (hR : 0 ≤ R) (hR₁ : R < R₁) (hR' : R₁ < R') (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (ha : ∀ k : ℤ, a ≠ k * Real.pi) (hHR : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t)
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, (inner ℂ x (J t x v)).re = -ω x v)
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    [Fintype (ω.periodicOrbitsIn H (closedBall 0 R'))] :
    ∃ J' : ℝ → F → AlmostComplexStructure F,
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × F ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic J' 1 ∧ (∀ t y, ω.Compatible (J' t y)) ∧ (∀ t y, R₁ < ‖y‖ → J' t y = J t y) ∧
      (∀ x₀ x₁ u, ω.IsConnectingTrajectory H J' (closedBall 0 R') x₀ x₁ u →
        (∃ s t, u (s, t) ≠ u (0, t)) → Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J' w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u)) ∧
      ∀ hH₂ : ContDiff ℝ 2 (uncurry H),
        ω.floerMatrix J' (closedBall 0 R') hH₂ * ω.floerMatrix J' (closedBall 0 R') hH₂ = 0 := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨J', hJ', hJ'per, hJ'c, hoff, hreg⟩ :=
    exists_compatible_forall_surjective_floerSobolevOperator (R := R₁) hω hH hHper hJ hJper hJc hL
      (isCompact_closedBall 0 R') (fun y hy hy' _ ↦ hnd y hy hy') fun y hy t ↦
        (norm_le_of_hasDerivAt_hamiltonianVectorField_of_periodic
          (ω.apply_ofComplexModule_eq_inner hω) hR ha hHR (mem_periodicOrbitsIn.1 hy).2.1
          (mem_periodicOrbitsIn.1 hy).1 t).trans_lt hR₁
  refine ⟨J', hJ', hJ'per, hJ'c, hoff, hreg, fun hH₂ ↦ ?_⟩
  have hH3 : ContDiff ℝ 3 (uncurry H) := hH.of_le (WithTop.coe_le_coe.2 le_top)
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  refine floerMatrix_closedBall_mul_self_eq_zero (q := 3) (hR.trans hR₁.le) hR' (by norm_num)
    (by norm_num) hω hH hHper hJ' hJ'per hJ'c hL ha (fun t x hx ↦ hHR t x (hR₁.trans hx))
    (fun t x hx v ↦ by rw [hoff t x hx]; exact hJx t x (hR₁.trans hx) v) hnd hreg
    fun y₀ y₁ hne _ v hv ↦ ?_
  -- Between different orbits, regularity on `W^{1,2}` gives regularity and the index on `W^{1,3}`.
  have hJ'2 := hJ'.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hnd₀ := hnd _ (periodicOrbitsIn.periodic y₀) (periodicOrbitsIn.hasDerivAt y₀)
  have hnd₁ := hnd _ (periodicOrbitsIn.periodic y₁) (periodicOrbitsIn.hasDerivAt y₁)
  have hsurj := hreg _ _ v hv (hv.exists_ne_of_ne (Subtype.coe_injective.ne hne))
  refine ⟨(hv.surjective_floerSobolevOperator_iff hω hH3 hHper hJ'2 hJ'per hJ'c hL
    (periodicOrbitsIn.hasDerivAt y₀) hnd₀ (periodicOrbitsIn.hasDerivAt y₁) hnd₁ le_rfl
    ENNReal.ofNat_ne_top (by norm_num) (by norm_num)).1 hsurj, ?_⟩
  have hker := hv.finrank_ker_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le hω hH3
    hHper hJ'2 hJ'per hJ'c hL (periodicOrbitsIn.hasDerivAt y₀) hnd₀ (periodicOrbitsIn.hasDerivAt y₁)
    hnd₁ hsurj (q := 3) (by norm_num) (by norm_num)
  rw [← intCast_floerDegree hH₂ hL y₀ hnd₀, ← intCast_floerDegree hH₂ hL y₁ hnd₁] at hker
  exact_mod_cast hker

end TauCeti.SymplecticForm
