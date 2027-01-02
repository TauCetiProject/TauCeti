/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CutEnd.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Convergence

/-!
# Limits of Floer pairs of pants with one end cut higher and higher

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `K` be a smooth
perturbation which is `H_r(t) dt` beyond a height `T₀` on every end `r`, and let `J(z, x)` be smooth
almost complex structures on a symplectic vector space `V`, which beyond `T₀` on the end `r`, read
in the positive end chart `φ'_r` (`TauCeti.Floer.positiveEndChart`), are `J_r(t, x)`.

When a surface is glued from `S` and another surface along a neck attached to the end `p`, a
solution of the Floer equation on the glued surface restricts to a solution on the part of `S` below
some height `a` of the end `p` (`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`), and `a → ∞` as
the neck gets long. This file studies limits of such solutions, with values in a compact set `B` on
which `J` is tamed by `ω`. The solutions themselves, and their ends, are described in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CutEnd.Basic`.

* **Limits.** Let `a_n → ∞`, and let `u_n` be solutions below the heights `a_n`, of energy at most
  `E`. A subsequence converges in `C¹`, locally uniformly on `S`, to a Floer pair of pants `v` on
  all of `S`. No energy concentrates at a point: `ω` is exact on `V`, so there are no nonconstant
  holomorphic spheres in `B`. If the one-periodic orbits of the end Hamiltonians in `B` are
  nondegenerate, then `v` converges to such an orbit along every end, including `p`.
* **Breaking.** If the `u_n` all converge to the orbit `x` along an end `r ≠ p`, and `v` converges
  to `y`, then `y` and `x` are joined by a finite chain of connecting trajectories in `B`, along
  each of which the action increases strictly.

## Main results

In the namespace `TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`:

* `exists_subseq_tendstoLocallyUniformlyOn_fderiv`: compactness as the height of the cut tends to
  infinity.
* `reflTransGen_isActionIncreasingConnection`: the trajectories broken off at the other ends.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of solutions on surfaces with long necks.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (compactness on a noncompact domain, through an exhaustion).
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm.IsFloerPairOfPantsBelow

section Limits

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {E : ℝ} {p r : Puncture}
  {a : ℕ → ℝ} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V}

variable
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hB : IsCompact B)
include hKs hKt hJ hB

/-- **Compactness of solutions with an end cut higher and higher.** Let the data `(K, J)` be smooth
on `S × V`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` tamed by `ω` for `z ∈ S` and `x` in the compact set
`B`. Let `K` be `H_r(t) dt` beyond the height `T₀` of every end `r`, for `H_r` of period one, and
let `J` be `J_r(t, x)` there, in the positive end chart. Suppose that the suspended Hamiltonian
vector fields of the end Hamiltonians `H'_r` are globally Lipschitz, and that their one-periodic
orbits in `B` are nondegenerate.

Let `u_n` be solutions in `B` below the height `a_n` of the end `p`, of energy at most `E`, with
`a_n → ∞`. Then a subsequence converges in `C¹`, locally uniformly on `S`, to a smooth solution `v`
on `S`, with values in `B` and energy at most `E`, which converges along every end to a one-periodic
orbit in `B`, uniformly and in action. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv
    (hKH : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ r, Periodic (H r) 1)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0} (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hu : ∀ n, ω.IsFloerPairOfPantsBelow K J B E p (a n) (u n)) (ha : Tendsto a atTop atTop) :
    ∃ (φ : ℕ → ℕ) (y : ∀ r, ω.periodicOrbitsIn (H r) B) (v : ℝ × ℝ → V), StrictMono φ ∧
      v ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart y ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v thricePuncturedSphereReal ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v z) ≤ ENNReal.ofReal E ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop
        thricePuncturedSphereReal := by
  set U : ℕ → Set (ℝ × ℝ) := fun j ↦
    thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord p z).1) ⁻¹' Iio j
  have hU : ⋃ j, U j = thricePuncturedSphereReal := by
    refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun z hz ↦ ?_
    obtain ⟨j, hj⟩ := exists_nat_gt (positiveEndCoord p z).1
    exact mem_iUnion.2 ⟨j, hz, hj⟩
  have hmono : Monotone U := fun i j hij ↦
    inter_subset_inter_right _ (preimage_mono (Iio_subset_Iio (mod_cast hij)))
  have hev (j : ℕ) : ∀ᶠ n in atTop, ω.IsFloerPairOfPantsBelow K J B E p j (u n) :=
    (ha.eventually_ge_atTop j).mono fun n hn ↦ (hu n).mono subset_rfl le_rfl hn
  obtain ⟨φ, v, hφ, hv, hvB, hvfl, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_iUnion (U := U) (J := J)
      (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (fun j ↦ isOpen_fst_positiveEndCoord_lt p j) hmono hB (hU ▸ hKs) (hU ▸ hKt) (hU ▸ hJ)
      (hU ▸ hJt) (fun j ↦ (hev j).mono fun n h ↦ h.contDiffOn_one)
      (fun j ↦ (hev j).mono fun n h ↦ h.mapsTo)
      (fun j ↦ (hev j).mono fun n h ↦ h.isComplexLinearMap) (E := fun _ ↦ E)
      fun j ↦ (hev j).mono fun n h ↦ h.setLIntegral_floerEnergyDensity_le
  have hvE := hvE _ subset_rfl (hU ▸ isOpen_thricePuncturedSphereReal.measurableSet)
    (ENNReal.ofReal E) fun j ↦ (hev j).mono fun n h ↦
      (lintegral_mono_set inter_subset_right).trans h.setLIntegral_floerEnergyDensity_le
  rw [hU] at hv hvB hvfl hvE hconv hdconv
  -- The limit has finite energy, so it converges along its ends.
  choose y hyp hy hyB hvy hAy using fun r ↦
    (exists_tendstoUniformly_comp_positiveEndChart_and_norm_fderiv_le (hKH r) (hH r)
      (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) (hKs.of_le (by simp))
        (hKt.of_le (by simp))) isOpen_univ
      (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (n := 2)
        (hJ.of_le (by simp)) (hJeq r)).contDiffOn hB (subset_univ _)
      (forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)) (hJeq r) (hL r) (hnd r)
      (hv.of_le (by simp)) hvB hvfl (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvE)).1
  let y' (r : Puncture) : ω.periodicOrbitsIn (H r) B :=
    (positiveEndOrbitEquiv r).symm ⟨y r, mem_periodicOrbitsIn.2 ⟨hyp r, hy r, hyB r⟩⟩
  have hy' (r : Puncture) : (fun t ↦ (y' r).val (r.endSign * t)) = y r := by
    rw [← coe_positiveEndOrbitEquiv_apply, Equiv.apply_symm_apply]
  refine ⟨φ, y', v, hφ, mem_floerPairsOfPantsWithEnds.2 ⟨hv.of_le (by simp), hvB, hvfl,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvE, fun r ↦ ?_⟩, hv, hvE, hconv, hdconv⟩
  rw [hy' r]
  exact ⟨hAy r, hvy r⟩

/-- **Breaking at the uncut ends.** Let the data `(K, J)`, with the end Hamiltonian `H'_r` and the
structures `J_r` at an end `r ≠ p`, be as in
`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow.exists_subseq_tendstoLocallyUniformlyOn_fderiv`, and
let `u_n` be solutions below heights `a_n → ∞` of the end `p`, of energy at most `E`, whose loops
along `r` all converge uniformly to the same loop `x`. Suppose that they converge in `C¹`, locally
uniformly on `S`, to a Floer pair of pants `v` with the ends `y`. Then the end `y_r` of `v`, read in
the positive end chart, and `x` are joined by a finite, possibly empty, chain of connecting
trajectories in `B` for `(H'_r, J_r)`, along each of which the action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) {Je : ℝ → V → AlmostComplexStructure V}
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2)
    {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) hL 0 1) (y 0))
    (hu : ∀ n, ω.IsFloerPairOfPantsBelow K J B E p (a n) (u n)) (ha : Tendsto a atTop atTop)
    (hr : r ≠ p) {y : ∀ r, ω.periodicOrbitsIn (H r) B}
    (hv : v ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart y)
    (huv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal) {x : ℝ → V}
    (hux : ∀ n, TendstoUniformly (fun s t ↦ (u n ∘ positiveEndChart r) (s, t)) x atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection (positiveEndHamiltonian H r) Je B)
      (fun t ↦ (y r).val (r.endSign * t)) x := by
  obtain ⟨hv, -, -, -, hvy⟩ := mem_floerPairsOfPantsWithEnds.1 hv
  replace hvy := hvy r
  rw [← coe_positiveEndOrbitEquiv_apply] at hvy ⊢
  let yr := positiveEndOrbitEquiv r (y r)
  have hHe := contDiff_uncurry_positiveEndHamiltonian
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm hKH hH hKs hKt)
  -- Only the solutions with `a_n > 0` matter.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually_gt_atTop 0)
  have hsh := tendsto_add_atTop_nat N
  have hlim {s : ℝ} (hs : max T₀ 0 < s) :=
    tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction hu ha hv huv hduv hHe.continuous r
      ((le_max_right _ _).trans_lt hs)
  exact SymplecticForm.reflTransGen_isActionIncreasingConnection_of_tendsto hHe
    (periodic_positiveEndHamiltonian hH)
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ hJeq)
    (periodic_of_forall_positiveEndChart_eq r hJeq) hB
    (forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt hJeq) hL hnd
    (fun n ↦ (hu (n + N)).isFloerHalfCylinder_comp_positiveEndChart hKs hKt hJ hKH hH hJeq
      (hN _ (Nat.le_add_left N n)) hr (hux _))
    (periodicOrbitsIn.periodic yr) (periodicOrbitsIn.hasDerivAt yr) (periodicOrbitsIn.apply_mem yr)
    (fun s hs ↦ (hlim hs).1.comp hsh) (fun s hs ↦ (hlim hs).2.comp hsh)
    (hvy.2.tendsto_at 0) hvy.1

end Limits

end TauCeti.SymplecticForm.IsFloerPairOfPantsBelow
