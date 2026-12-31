/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Compactification
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Geometry.Manifold.Boundary.AdjoinPoints
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Truncation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Congr
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ExponentIndependence
import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent.Truncation

/-!
# One-dimensional moduli spaces of pairs of pants: once-broken ones come in pairs

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, let `K` be a smooth perturbation and
`J(z, x)` smooth compatible almost complex structures, which far out on every end `r` are given by a
one-periodic Hamiltonian and by structures `J_r(t, x)`. Let `B` be a compact set in which the
one-periodic orbits of the end Hamiltonians are nondegenerate, and let `x_r` be such orbits with
`∑ r, CZ(x_r) = n + 1`. Then the Floer pairs of pants in `B` with ends `x_r` have index one, and
`TauCeti.SymplecticForm.CompactifiedPairOfPantsSpace` adds the once-broken ones to them. This file
proves that the compactified space is a compact one-dimensional manifold whose boundary points are
exactly the once-broken pairs of pants, so that their number is even, under two conditions:

* **Regularity.** The linearized operators on `W^{1,2}` of the Floer pairs of pants in `B`, and of
  the nonstationary connecting trajectories in `B` at the three ends, are onto.
* **The a priori bound.** The Floer pairs of pants in `B` with ends `x_r`, and both members of the
  once-broken ones, lie in a compact set `B₀` of which `B` is a neighbourhood. Without a bound, a
  family of pairs of pants may leave `B`.

The charts of the moduli space
(`TauCeti.SymplecticForm.nonempty_chartedSpace_floerPairOfPantsSpace`) and the gluing theorem
(`TauCeti.SymplecticForm.exists_isOpenEmbedding_floerPairOfPantsSpace_of_broken`) are for data
with derivatives bounded on all of `F`. The given data are therefore first changed away from `B`, by
`exists_almostComplexStructure_pairOfPants_eventually_nhdsSet_eq_and_bounds`, in the namespace
`TauCeti.SymplecticForm`. This changes neither the moduli spaces of maps into `B` nor the linearized
operators along such maps.

## Main results

* `TauCeti.SymplecticForm.exists_isOpenEmbedding_map_atTop_eq_pairOfPantsBreakingFilter`: a
  once-broken pair of pants is the limit of exactly one end of the moduli space, the image of an
  open embedding of a ray.
* `TauCeti.SymplecticForm.exists_chartedSpace_compactifiedPairOfPantsSpace_boundary_eq`: the
  compactified moduli space is a compact one-manifold with boundary the once-broken pairs of pants.
* `TauCeti.SymplecticForm.even_natCard_brokenPairOfPantsSpace`: their number is even.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the ends of the one-dimensional moduli spaces of pairs of pants.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing and the pair-of-pants product.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  compactified spaces of trajectories as manifolds with boundary.
-/

public section

open Filter Set Function Topology TauCeti.ThricePuncturedSphere TauCeti.Floer
open TauCeti.ConformalSobolev
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Bounded

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Floer data `(K', H', J', J_r')` on the pair of pants that agree with `(K, H, J, J_r)` near `B`
and satisfy the hypotheses of the charts of the moduli space and of the gluing theorem, among them
the bounds on the derivatives in the target point that are uniform on all of `V`. -/
private structure BoundedData (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (H : Puncture → ℝ → V → ℝ) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Je : Puncture → ℝ → V → AlmostComplexStructure V) (B : Set V) where
  /-- The perturbation. -/
  K' : ℂ → V → ℂ →L[ℝ] ℝ
  /-- The Hamiltonians at the ends. -/
  H' : Puncture → ℝ → V → ℝ
  /-- The almost complex structures. -/
  J' : ℝ × ℝ → V → AlmostComplexStructure V
  /-- The almost complex structures at the ends. -/
  Je' : Puncture → ℝ → V → AlmostComplexStructure V
  /-- The height beyond which the data are cylindrical. -/
  T : ℝ
  /-- The Lipschitz constants of the suspended Hamiltonian vector fields. -/
  L : Puncture → ℝ≥0
  /-- The bound on the derivatives. -/
  C : ℝ≥0
  eq_smul : ∀ q w x, T ≤ q.endSign * (q.endCoord w).re →
    K' w x = H' q (q.endCoord w).im x • q.endAngularForm w
  periodic : ∀ q, Periodic (H' q) 1
  tames : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J' z x)
  eq_end : ∀ r, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → J' (positiveEndChart r ζ) = Je' r ζ.2
  lipschitz : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H' r))
  nondegenerate : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H' r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H' r) (lipschitz r) 0 1) (y 0)
  contDiffOn_one : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1) (thricePuncturedSphereReal ×ˢ univ)
  contDiffOn_I : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ)
  contDiffOn_structure : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ)
  eventually_eq : ∀ᶠ y in 𝓝ˢ B, (∀ z ∈ thricePuncturedSphereReal, J' z y = J z y ∧
      K' (Complex.equivRealProdCLM.symm z) y = K (Complex.equivRealProdCLM.symm z) y) ∧
    ∀ r t, Je' r t y = Je r t y ∧ H' r t y = H r t y
  differentiable : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    fun x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I) y
  bounds_structure : ∀ z,
    (∀ y, ‖(J' z y).toLinearMap.toContinuousLinearMap‖ ≤ C) ∧
    Differentiable ℝ (fun y ↦ (J' z y).toLinearMap.toContinuousLinearMap) ∧
    (∀ y, ‖fderiv ℝ (fun y ↦ (J' z y).toLinearMap.toContinuousLinearMap) y‖ ≤ C) ∧
    LipschitzWith C (fderiv ℝ fun y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
  bounds_zerothOrder : ∀ z,
    letI G := ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I) z
    Differentiable ℝ G ∧ (∀ y, ‖fderiv ℝ G y‖ ≤ C) ∧ LipschitzWith C (fderiv ℝ G)

variable {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- Data near `B` agree at the ends as well, in the positive end charts. -/
private theorem BoundedData.eventually_eq_end (D : BoundedData ω K H J Je B) (r : Puncture) :
    ∀ᶠ y in 𝓝ˢ B, ∀ t, D.Je' r t y = Je r t y ∧
      positiveEndHamiltonian D.H' r t y = positiveEndHamiltonian H r t y :=
  D.eventually_eq.mono fun y hy t ↦ ⟨(hy.2 r t).1, by
    simp only [positiveEndHamiltonian_apply, (hy.2 r _).2]⟩

/-- The moduli spaces of the bounded data are those of the given data. -/
private theorem BoundedData.floerPairOfPantsSpace_eq (D : BoundedData ω K H J Je B)
    (hB : IsCompact B) (y : Puncture → ℝ → V) :
    ω.floerPairOfPantsSpace D.K' D.J' D.H' B y = ω.floerPairOfPantsSpace K J H B y :=
  floerPairOfPantsSpace_congr_of_eventually_nhdsSet hB.isClosed
    (D.eventually_eq.mono fun _ hy ↦ ⟨hy.1, fun r t ↦ (hy.2 r t).2⟩)

/-- The linearized operator of the bounded data along a map into `B` is that of the given data. -/
private theorem BoundedData.floerConformalW1pOperator_eq (D : BoundedData ω K H J Je B)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {u : ℝ × ℝ → V} (hu : MapsTo u thricePuncturedSphereReal B) :
    ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (D.J' z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ D.K' (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ D.K' (Complex.equivRealProdCLM.symm z) x Complex.I) u =
      ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u :=
  ω.floerConformalW1pOperator_congr_data_of_eventuallyEq
    isOpen_thricePuncturedSphereReal.measurableSet cylindricalWeight p fun z hz ↦
      (eventually_nhdsSet_iff_forall.1 D.eventually_eq (u z) (hu hz)).mono fun y hy ↦ by
        simp only [(hy.1 z hz).1, (hy.1 z hz).2, and_self]

omit [FiniteDimensional ℝ V] in
/-- A `C²` map whose first two iterated derivatives are bounded by `C` is differentiable, with
derivative bounded by `C` and `C`-Lipschitz. -/
private theorem differentiable_and_bounds_of_norm_iteratedFDeriv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} (hf : ContDiff ℝ 2 f) {C : ℝ≥0}
    (h₁ : ∀ y, ‖iteratedFDeriv ℝ 1 f y‖ ≤ C) (h₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C) :
    Differentiable ℝ f ∧ (∀ y, ‖fderiv ℝ f y‖ ≤ C) ∧ LipschitzWith C (fderiv ℝ f) := by
  refine ⟨hf.differentiable (by norm_num), fun y ↦ ?_, ?_⟩
  · rw [← norm_iteratedFDeriv_one]
    exact h₁ y
  simpa only [Real.toNNReal_coe] using lipschitzWith_fderiv_of_norm_iteratedFDeriv_le
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) h₂

/-- **Smooth data agree near a compact set with bounded data.** -/
private theorem nonempty_boundedData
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
      (thricePuncturedSphereReal ×ˢ univ)) :
    Nonempty (BoundedData ω K H J Je B) := by
  obtain ⟨K', H', J', Je', hKH', hH', hJeq', hKs', hKt', hJ', heq, hL', hsm, hbd⟩ :=
    ω.exists_almostComplexStructure_pairOfPants_eventually_nhdsSet_eq_and_bounds hKH hH hJeq hKs hKt
      hJ hB
  choose L' hL' using hL'
  choose C hC using hbd
  have hC' {k : ℕ} (hk : k < 3) : (C k : ℝ) ≤ (∑ i ∈ Finset.range 3, C i : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.2 hk))
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have hLe (r : Puncture) :=
    lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL' r)
  refine ⟨⟨K', H', J', Je', _, L', ∑ i ∈ Finset.range 3, C i, hKH', hH', fun z hz x hx ↦ ?_, hJeq',
    hLe, fun r y hy hyH hyB ↦ ?_, hKs', hKt', hJ', heq, fun z y ↦ ?_, fun z ↦ ⟨fun y ↦ ?_, ?_⟩,
    fun z ↦ ?_⟩⟩
  · rw [((heq.self_of_nhdsSet x hx).1 z hz).1]
    exact hJt z hz x hx
  · -- Near the orbit the two Hamiltonians agree.
    have hr (t : ℝ) : positiveEndHamiltonian H' r t =ᶠ[𝓝 (y t)] positiveEndHamiltonian H r t :=
      (eventually_nhdsSet_iff_forall.1 heq (y t) (hyB t)).mono fun x hx ↦ by
        simp only [positiveEndHamiltonian_apply, (hx.2 r _).2]
    have hyH' (t : ℝ) :
        HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t :=
      ω.hamiltonianVectorField_congr_of_eventuallyEq (hr t) ▸ hyH t
    exact (ω.isNondegenerateFixedPt_timeDependentHamiltonianFlow_iff_of_eventuallyEq (hL r) (hLe r)
      ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm (hKH r) (hH r)
        hKs hKt).of_le h2)
      ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm (hKH' r) (hH' r)
        hKs' hKt').of_le h2) hyH' hr).2 (hnd r y hy hyH' hyB)
  · exact ((ω.contDiff_hamiltonianVectorField (n := 1) ((hsm z).2.2.of_le (by simp))).differentiable
      one_ne_zero) y
  · simpa only [norm_iteratedFDeriv_zero] using (hC 0 z y).1.trans (hC' (by norm_num))
  · exact differentiable_and_bounds_of_norm_iteratedFDeriv_le ((hsm z).1.of_le h2)
      (fun y ↦ (hC 1 z y).1.trans (hC' (by norm_num)))
      fun y ↦ (hC 2 z y).1.trans (hC' (by norm_num))
  · exact differentiable_and_bounds_of_norm_iteratedFDeriv_le ((hsm z).2.1.of_le h2)
      (fun y ↦ (hC 1 z y).2.trans (hC' (by norm_num)))
      fun y ↦ (hC 2 z y).2.trans (hC' (by norm_num))

end Bounded

section Ray

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V} {x : Puncture → ℝ → V}

/-- **The end of a ray of pairs of pants.** Let `G_R` be a ray of Floer pairs of pants with ends
`x_r` that converges to the pair of pants `u` of a once-broken pair `b`, broken at the end `q`, and
whose ends at `q`, translated by `2R`, converge to its trajectory `v`. If the ray contains all pairs
of pants close to this limit, in the same sense, then the image of `atTop` is the filter of `b`. -/
private theorem map_atTop_eq_pairOfPantsBreakingFilter {b : ω.BrokenPairOfPantsSpace K J H Je B x}
    {u : ℝ × ℝ → V} (hu : ∀ z, b.2.2.1.val z = u z)
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) {R₀ : ℝ} {g : ℝ → ℝ × ℝ → V}
    {G : Ioi R₀ → ω.floerPairOfPantsSpace K J H B x} (hG : ∀ R z, (G R).val z = g R z)
    (hgu : TendstoLocallyUniformlyOn g u atTop thricePuncturedSphereReal)
    (hgv : TendstoLocallyUniformly
      (fun (R : ℝ) ζ ↦ g R (positiveEndChart b.1 (ζ + (2 * R, 0)))) v.val atTop)
    (hnear : ∀ r : ℝ, ∃ C ⊆ thricePuncturedSphereReal, IsCompact C ∧ ∃ D : Set (ℝ × ℝ),
      IsCompact D ∧ ∃ ε > 0, ∃ ρ, ∀ f ∈ ω.floerPairOfPantsSpace K J H B x,
        ∀ w : ℝ × ℝ → V, (∀ z, f z = w z) → ∀ R ≥ ρ,
        (∀ z ∈ C, dist (w z) (u z) < ε) →
        (∀ ζ ∈ D, dist (w (positiveEndChart b.1 (ζ + (2 * R, 0)))) (v.val ζ) < ε) →
        ∃ R' : Ioi R₀, r < R' ∧ (G R').val = f) :
    map G atTop = pairOfPantsBreakingFilter b := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  have hval : Tendsto (Subtype.val : Ioi R₀ → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.2 tendsto_id
  have hσ : Tendsto (fun R : Ioi R₀ ↦ 2 * R.val) atTop atTop := hval.const_mul_atTop two_pos
  refine le_antisymm (tendsto_pairOfPantsBreakingFilter hv hσ ?_ ?_) fun S hS ↦ ?_
  · refine ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (((TendstoLocallyUniformly.congr
      (fun U hU z ↦ ?_) fun R z ↦ (hG R z).symm)).congr_right fun z ↦ (hu z).symm)
    obtain ⟨t, ht, h⟩ :=
      (tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.1 hgu) U hU z
    exact ⟨t, ht, hval.eventually h⟩
  · refine (tendsto_translationFlow_comp_positiveEndLift_iff (w := fun R : Ioi R₀ ↦ g R) hG hσ).2
      fun U hU z ↦ ?_
    obtain ⟨t, ht, h⟩ := hgv U hU z
    exact ⟨t, ht, hval.eventually h⟩
  · obtain ⟨r, hr⟩ := mem_atTop_sets.1 (mem_map.1 hS)
    obtain ⟨C, hCS, hC, D, hD, ε, hε, ρ, h⟩ := hnear r
    refine mem_pairOfPantsBreakingFilter_of_forall_dist_lt hu hv hCS hC hD hε (ρ := 2 * ρ)
      fun f w hfw σ hσ hwC hwD ↦ ?_
    obtain ⟨R', hR', hf⟩ := h f.val f.property w hfw (σ / 2) (by linarith) hwC
      (by simpa only [mul_div_cancel₀ σ (two_ne_zero' ℝ)] using hwD)
    exact (Subtype.ext hf : G R' = f) ▸ hr R' (Subtype.coe_le_coe.1 hR'.le)

end Ray

section Broken

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B B₀ : Set V} {x : Puncture → ℝ → V}

/-- **The ray at a regular broken pair of pants**, for data that agree near `B` with bounded ones.
The gluing theorem for the bounded data, whose moduli spaces and linearized operators along maps
into `B` are the same, gives an open embedding of a ray whose end is the filter of the pair. -/
private theorem BoundedData.exists_isOpenEmbedding_map_atTop_eq (D : BoundedData ω K H J Je B)
    (hB : IsCompact B) (b : ω.BrokenPairOfPantsSpace K J H Je B x) {u : ℝ × ℝ → V}
    (hu : ∀ z, b.2.2.1.val z = u z)
    {v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1)}
    (hv : Quotient.mk _ v = b.2.2.2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hsu : Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hku : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker = ⊥)
    (hsv : Surjective (ω.floerSobolevOperator p
      (fun w y ↦ (Je b.1 w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H b.1 w.2) v.val))
    (hkv : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun w y ↦ (Je b.1 w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H b.1 w.2) v.val).ker = 1)
    (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀) (huB₀ : ∀ z, b.2.2.1.val z ∈ B₀)
    (hvB₀ : ∀ z, v.val z ∈ B₀) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.floerPairOfPantsSpace K J H B x),
      IsOpenEmbedding G ∧ map G atTop = pairOfPantsBreakingFilter b := by
  have hvt := isConnectingTrajectory_val v
  have huB₀' : MapsTo u thricePuncturedSphereReal B₀ := fun z hz ↦ hu ⟨z, hz⟩ ▸ huB₀ ⟨z, hz⟩
  have huB : MapsTo u thricePuncturedSphereReal B :=
    huB₀'.mono_right (subset_of_mem_nhdsSet hB₀B)
  -- The members of the pair are solutions for the bounded data, with the same operators.
  obtain ⟨huE, huy⟩ := (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq hu).1
    ((Set.ext_iff.1 (D.floerPairOfPantsSpace_eq hB _) _).2 b.2.2.1.property)
  have hend := D.eventually_eq_end b.1
  have hop := ω.floerSobolevOperator_congr_data_of_eventually_nhdsSet p
    (J := fun t y ↦ (Je b.1 t y).toLinearMap.toContinuousLinearMap)
    (J' := fun t y ↦ (D.Je' b.1 t y).toLinearMap.toContinuousLinearMap)
    (hend.mono fun y hy t ↦ ⟨by simp only [(hy t).1], (hy t).2⟩) hvt.mem
  have hopu := D.floerConformalW1pOperator_eq p huB
  have key := exists_isOpenEmbedding_floerPairOfPantsSpace_of_broken D.eq_smul D.periodic hB
    D.tames D.eq_end D.lipschitz D.nondegenerate D.contDiffOn_one D.contDiffOn_I
    D.contDiffOn_structure huE huy (q := b.1) (xp := x b.1)
    (by simpa only [update_self] using
      (isConnectingTrajectory_congr_of_eventually_nhdsSet hend).2 hvt)
    (hvt.exists_apply_ne_apply_zero b.2.1.property.2) hp hpt
    (fun z ↦ (D.bounds_structure z).1) (fun z y ↦ ((D.bounds_structure z).2.1 y).hasFDerivAt)
    (fun z ↦ (D.bounds_structure z).2.2.1) (fun z ↦ (D.bounds_structure z).2.2.2)
    (fun z y ↦ ((D.bounds_zerothOrder z).1 y).hasFDerivAt) (fun z ↦ (D.bounds_zerothOrder z).2.1)
    (fun z ↦ (D.bounds_zerothOrder z).2.2) D.differentiable (hopu ▸ hsu) (hopu ▸ hku) (hop ▸ hsv)
    (hop ▸ hkv) hB₀ hB₀B huB₀' hvB₀
  rw [update_idem, update_eq_self, D.floerPairOfPantsSpace_eq hB] at key
  obtain ⟨R₀, g, G, hG, hemb, -, -, hgu, hgv, hnear⟩ := key
  exact ⟨R₀, G, hemb, map_atTop_eq_pairOfPantsBreakingFilter hu hv hG hgu hgv hnear⟩

/-- **The moduli space of regular pairs of pants in the interior of `B` is a manifold**, for data
that agree near `B` with bounded ones. -/
private theorem BoundedData.nonempty_chartedSpace (D : BoundedData ω K H J Je B)
    (hB : IsCompact B) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) (hB₀ : IsCompact B₀)
    (hB₀B : B ∈ 𝓝ˢ B₀) (hconf : ∀ f ∈ ω.floerPairOfPantsSpace K J H B x, ∀ z, f z ∈ B₀) {d : ℕ}
    (hreg : ∀ w : ℝ × ℝ → V, (∃ E, w ∈ ω.floerPairsOfPants K J H B E fun r ↦
        ω.hamiltonianAction (positiveEndHamiltonian H r) (x r)) →
      (∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (x r) atTop) →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).IsFredholm ∧
      Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w) ∧
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).index = d) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (ω.floerPairOfPantsSpace K J H B x)) := by
  rw [← D.floerPairOfPantsSpace_eq hB]
  refine nonempty_chartedSpace_floerPairOfPantsSpace D.eq_smul D.periodic hB
    D.tames D.eq_end D.lipschitz D.nondegenerate D.contDiffOn_one D.contDiffOn_I
    D.contDiffOn_structure hp hpt (fun z _ ↦ (D.bounds_structure z).1)
    (fun z _ y ↦ ((D.bounds_structure z).2.1 y).hasFDerivAt)
    (fun z _ ↦ (D.bounds_structure z).2.2.1)
    (LipschitzWith.uniformEquicontinuous _ D.C fun z : thricePuncturedSphereReal ↦
      (D.bounds_structure z).2.2.2)
    (fun z _ y ↦ ((D.bounds_zerothOrder z).1 y).hasFDerivAt)
    (fun z _ ↦ (D.bounds_zerothOrder z).2.1)
    (LipschitzWith.uniformEquicontinuous _ D.C fun z : thricePuncturedSphereReal ↦
      (D.bounds_zerothOrder z).2.2)
    (fun f hf ↦ ?_) fun w hw hwx ↦ ?_
  · rw [D.floerPairOfPantsSpace_eq hB] at hf
    exact (closure_minimal (range_subset_iff.2 (hconf f hf)) hB₀.isClosed).trans
      (subset_interior_iff_mem_nhdsSet.2 hB₀B)
  · -- The restriction of `w` to `S` lies in the moduli space of the given data.
    obtain ⟨E, hE⟩ := id hw
    let f : C(thricePuncturedSphereReal, V) :=
      ⟨_, continuousOn_iff_continuous_domRestrict.1
        (contDiffOn_one_of_mem_floerPairsOfPants hE).continuousOn⟩
    have hf : f ∈ ω.floerPairOfPantsSpace K J H B x :=
      D.floerPairOfPantsSpace_eq hB x ▸ mem_floerPairOfPantsSpace.2 ⟨w, fun _ ↦ rfl, hw, hwx⟩
    rw [D.floerConformalW1pOperator_eq p (mapsTo_of_mem_floerPairsOfPants hE)]
    exact hreg w ((mem_floerPairOfPantsSpace_iff_of_forall_apply_eq fun _ ↦ rfl).1 hf).1 hwx

end Broken

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B B₀ : Set F}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
  {L : Puncture → ℝ≥0}
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc

/-- **A regular pair of pants on `W^{1,p}`, for `2 ≤ p < ∞`.** If the linearized operator on
`W^{1,2}` of a Floer pair of pants in `B` with asymptotic orbits `y_r` is onto, then so is that on
`W^{1,p}`, which is Fredholm of index `∑ r, CZ(y_r) - dim_ℂ F`. -/
private theorem isFredholm_and_surjective_and_index_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hpt : p ≠ ∞) {y : Puncture → ℝ → F}
    (hy : ∀ r t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    {E : ℝ} {a : Puncture → ℝ} {w : ℝ × ℝ → F} (hw : w ∈ ω.floerPairsOfPants K J H B E a)
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hs : Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w)) :
    letI D := ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w
    D.IsFredholm ∧ Surjective D ∧ (D.index : ℝ) = ∑ r, ω.orbitConleyZehnderIndex
      ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
        (hKH r) (hH r) hKs hKt).of_le (by simp))
      (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) - Module.finrank ℂ F := by
  have hHs (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) :=
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt).of_le (by simp)
  have hF := (isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω
    hKH hH hHs hB hJeq hL hnd hKs hKt hJ hJc hw hy hwy).1
  obtain ⟨hFp, hip⟩ := isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPairsOfPants hω
    hKH hH hHs hB hJeq hL hnd hKs hKt hJ hJc hw hy hwy hp hpt
  exact ⟨hFp, (surjective_floerConformalW1pOperator_iff_of_mem_floerPairsOfPants hKH hH hB
    (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames (fun z hz x _ ↦ (hJc z hz x).tames)
      (hJeq r)) hJeq hL hnd hKs hKt hJ hw hp hpt hF).2 hs, hip⟩

variable
  (hreg : ∀ E b, ∀ u ∈ ω.floerPairsOfPants K J H B E b, Surjective
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregEnd : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (Je r) B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) →
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H r w.2) v))
  {x : Puncture → ℝ → F}
  (hx : ∀ r t, HasDerivAt (x r)
    (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)
  (hindex : ∑ r, ω.orbitConleyZehnderIndex
      ((contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
        (hKH r) (hH r) hKs hKt).of_le (by simp))
      (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) = Module.finrank ℂ F + 1)
  (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)

include hreg hregEnd hx hindex hB₀ hB₀B

/-- **The glued pairs of pants are all the pairs of pants close to a once-broken one.** Let `F` be a
complex inner product space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × F`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` compatible
with `ω`. Suppose that beyond `T₀` the structures `J(z, x)` read in the positive end chart of every
end `r` are `J_r(t, x)`, that the suspended Hamiltonian vector field of every end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, and that every `1`-periodic orbit in
the compact set `B` of every `H'_r` is nondegenerate. Suppose that the data are regular: the
linearized operator on `W^{1,2}` of every Floer pair of pants in `B` is onto (`hreg`), and so is
that of every nonstationary connecting trajectory in `B` for `(H'_r, J_r)` (`hregEnd`).

Let `x_r` be orbits of the `H'_r` with `∑ r, CZ(x_r) = dim_ℂ F + 1`, and let `b` be a once-broken
pair of pants with asymptotic orbits `x_r` whose two members lie in a compact set `B₀` of which `B`
is a neighbourhood. Then there is an open embedding of a ray `(R₀, ∞)` into the moduli space of
Floer pairs of pants in `B` with asymptotic orbits `x_r`, such that the sets containing the end of
the ray are those containing all pairs of pants close to `b`. -/
theorem exists_isOpenEmbedding_map_atTop_eq_pairOfPantsBreakingFilter
    (b : ω.BrokenPairOfPantsSpace K J H Je B x) (hub : ∀ z, b.2.2.1.val z ∈ B₀)
    (hvb : ∀ v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1
      (x b.1), Quotient.mk _ v = b.2.2.2 → ∀ z, v.val z ∈ B₀) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.floerPairOfPantsSpace K J H B x),
      IsOpenEmbedding G ∧ map G atTop = pairOfPantsBreakingFilter b := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨D⟩ := nonempty_boundedData hKH hH hB (fun z hz x _ ↦ (hJc z hz x).tames) hJeq hL hnd hKs
    hKt hJ
  obtain ⟨u, hu, ⟨E, huE⟩, huy⟩ := mem_floerPairOfPantsSpace.1 b.2.2.1.property
  obtain ⟨v, hv⟩ := Quotient.exists_rep b.2.2.2
  have hvt := isConnectingTrajectory_val v
  have hs := hregEnd _ _ _ _ hvt (hvt.exists_apply_ne_apply_zero b.2.1.property.2)
  -- The pair of pants is rigid and the trajectory has index one.
  obtain ⟨h₁, h₂⟩ := BrokenPairOfPantsSpace.orbitConleyZehnderIndex_add_one_eq_and_sum_eq hω hKH hH
    hB hJeq hL hnd hKs hKt hJ hJc hx hindex b hu (hreg _ _ u huE) hs
  have hy := (mem_periodicOrbitsIn.1 b.2.1.property.1).2.1
  obtain ⟨hFu, hsu, hiu⟩ := isFredholm_and_surjective_and_index_eq (p := 4) hω hKH hH hB hJeq hL hnd
    hKs hKt hJ hJc (by norm_num) ENNReal.ofNat_ne_top
    (ω.hasDerivAt_update_hamiltonianVectorField (fun r _ ↦ hx r) hy) huE huy (hreg _ _ u huE)
  have hku := hFu.finite_ker
  rw [ContinuousLinearMap.index_of_surjective _ hsu, Int.cast_natCast, h₂, sub_self,
    Nat.cast_eq_zero, Submodule.finrank_eq_zero] at hiu
  have hHe : ContDiff ℝ 3 (uncurry (positiveEndHamiltonian H b.1)) :=
    (contDiff_uncurry_positiveEndHamiltonian_of_forall_eq_smul_endAngularForm
      (hKH b.1) (hH b.1) hKs hKt).of_le (by simp)
  have hHp := periodic_positiveEndHamiltonian (hH b.1)
  have hJe := contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq
    (hJ.of_le (m := 2) (by simp)) (hJeq b.1)
  have hJp := periodic_of_forall_positiveEndChart_eq b.1 (hJeq b.1)
  have hJec (t : ℝ) (x : F) : ω.Compatible (Je b.1 t x) :=
    forall_apply_of_forall_positiveEndChart_eq (B := univ) ω.Compatible
      (fun z hz x _ ↦ hJc z hz x) (hJeq b.1) t x (mem_univ x)
  have hnd₀ := hnd b.1 _ hvt.left_periodic hy (hvt.left_mem hB.isClosed)
  have hnd₁ := hnd b.1 _ hvt.right_periodic (hx b.1) (hvt.right_mem hB.isClosed)
  exact D.exists_isOpenEmbedding_map_atTop_eq hB b hu hv (p := 4) (by norm_num) ENNReal.ofNat_ne_top
    hsu hiu ((hvt.surjective_floerSobolevOperator_iff hω hHe hHp hJe hJp hJec (hL b.1) hy hnd₀
      (hx b.1) hnd₁ le_rfl ENNReal.ofNat_ne_top (by norm_num) ENNReal.ofNat_ne_top).1 hs)
    (hvt.finrank_ker_floerSobolevOperator_eq_one hω hHe hHp hJe hJp hJec (hL b.1) hy hnd₀
      (hx b.1) hnd₁ h₁.symm hs (by norm_num) ENNReal.ofNat_ne_top) hB₀ hB₀B hub (hvb v hv)

variable (hconf : ∀ f ∈ ω.floerPairOfPantsSpace K J H B x, ∀ z, f z ∈ B₀)
  (hconfBroken : ∀ b : ω.BrokenPairOfPantsSpace K J H Je B x, (∀ z, b.2.2.1.val z ∈ B₀) ∧
    ∀ v : ω.connectingTrajectorySpace (positiveEndHamiltonian H b.1) (Je b.1) B b.2.1 (x b.1),
      Quotient.mk _ v = b.2.2.2 → ∀ z, v.val z ∈ B₀)

include hconf hconfBroken

/-- **The compactified moduli space of index one is a compact one-manifold with boundary.** For
regular data and orbits `x_r` with `∑ r, CZ(x_r) = dim_ℂ F + 1` as in
`TauCeti.SymplecticForm.exists_isOpenEmbedding_map_atTop_eq_pairOfPantsBreakingFilter`, suppose that
the Floer pairs of pants in `B` with asymptotic orbits `x_r` (`hconf`), and both members of every
once-broken one (`hconfBroken`), lie in a compact set `B₀` of which `B` is a neighbourhood. Then the
space of Floer pairs of pants and once-broken Floer pairs of pants in `B` with asymptotic orbits
`x_r` is a compact Hausdorff space with an atlas modelled on the half-line, whose boundary points
are exactly the once-broken pairs. The atlas is topological: no compatibility of its charts is
claimed. -/
theorem exists_chartedSpace_compactifiedPairOfPantsSpace_boundary_eq :
    CompactSpace (ω.CompactifiedPairOfPantsSpace K J H Je B x) ∧
    T2Space (ω.CompactifiedPairOfPantsSpace K J H Je B x) ∧
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1) (ω.CompactifiedPairOfPantsSpace K J H Je B x),
      (𝓡∂ 1).boundary (ω.CompactifiedPairOfPantsSpace K J H Je B x) =
        range AdjoinPoints.point := by
  have hJt (z) (hz : z ∈ thricePuncturedSphereReal) (x) (_ : x ∈ B) := (hJc z hz x).tames
  have hT := t2Space_compactifiedPairOfPantsSpace (x := x) hKH hH hB hJt hKs hKt hJ hJeq
  refine ⟨compactSpace_compactifiedPairOfPantsSpace hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hx hreg
    hregEnd hindex, hT, ?_⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨D⟩ := nonempty_boundedData hKH hH hB hJt hJeq hL hnd hKs hKt hJ
  obtain ⟨_⟩ := D.nonempty_chartedSpace hB (p := 4) (d := 1) (by norm_num) ENNReal.ofNat_ne_top hB₀
    hB₀B hconf fun w ⟨E, hw⟩ hwx ↦ by
      obtain ⟨hF, hs, hi⟩ := isFredholm_and_surjective_and_index_eq (p := 4) hω hKH hH hB hJeq hL
        hnd hKs hKt hJ hJc (by norm_num) ENNReal.ofNat_ne_top hx hw hwx (hreg _ _ w hw)
      refine ⟨hF, hs, ?_⟩
      rw [hindex, add_sub_cancel_left] at hi
      exact_mod_cast hi
  refine AdjoinPoints.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq
    (F := EuclideanSpace ℝ (Fin 1)) (by simp) (fun _ _ ↦ interior_mem_pairOfPantsBreakingFilter)
    fun b ↦ ?_
  obtain ⟨R₀, g, hg, hgb⟩ := exists_isOpenEmbedding_map_atTop_eq_pairOfPantsBreakingFilter hω hKH hH
    hB hJeq hL hnd hKs hKt hJ hJc hreg hregEnd hx hindex hB₀ hB₀B b (hconfBroken b).1
    (hconfBroken b).2
  exact ⟨R₀, g, hg.continuous, hg.injective, hgb⟩

/-- **Once-broken pairs of pants come in pairs.** Under the assumptions of
`TauCeti.SymplecticForm.exists_chartedSpace_compactifiedPairOfPantsSpace_boundary_eq`, among them
`∑ r, CZ(x_r) = dim_ℂ F + 1`, the number of once-broken Floer pairs of pants in `B` with asymptotic
orbits `x_r` is even. -/
theorem even_natCard_brokenPairOfPantsSpace :
    Even (Nat.card (ω.BrokenPairOfPantsSpace K J H Je B x)) := by
  obtain ⟨_, _, _, hb⟩ := exists_chartedSpace_compactifiedPairOfPantsSpace_boundary_eq hω hKH hH hB
    hJeq hL hnd hKs hKt hJ hJc hreg hregEnd hx hindex hB₀ hB₀B hconf hconfBroken
  exact AdjoinPoints.even_natCard_of_boundary_eq hb

end Index

end TauCeti.SymplecticForm
