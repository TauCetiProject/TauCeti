/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Prod
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.ContractibleOrbit
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Index
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Fin.Chain
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Monotone
import TauCeti.Topology.ContinuousMap.CompactConvergence.Sequential

/-!
# Floer planes of small index do not bubble in monotone manifolds

Let `(M, σ)` be a closed symplectic manifold that is positively spherically monotone: `σ = τ c₁` on
spherical classes, with `τ > 0`. Let `K` and `J` be smooth Floer data on a PSS plane `p` with end
sign `ε`, equal to `H(t) dt` and `J_e(t)` far out on the end, with `J` tamed by `σ` and the
one-periodic orbits of `H` nondegenerate. On the rest of the plane the data are arbitrary, as is
needed to make the moduli spaces of planes regular.

This file shows that no holomorphic spheres occur in the limits of Floer planes of index `0` and
`1`, which are those that move in moduli spaces of dimension `0` and `1`. So the planes of index `0`
with a given orbit form a compact set, and a sequence of planes of index `1` breaks at most once, at
a Floer trajectory of index `1`. The first statement makes the counts of planes finite which define
the Piunikhin–Salamon–Schwarz chains, among them the unit of the pair-of-pants product, and the
second describes the ends of the one-dimensional moduli spaces which show that these chains are
cycles.

The assumption on the data for excluding spheres is that Floer planes and the Floer trajectories
along the end have nonnegative index. The results on index `0` and `1` assume moreover that
trajectories of index `0` have equal ends. These hold for regular data. Nothing is assumed of the
holomorphic spheres of the `J(z, ·)`.

**The proof** compares energies instead of dimensions. By monotonicity the energy of a Floer plane
`u` with orbit `x` is `(τ / 2) ind(u) - ∫ R_K(u)` plus a constant that depends only on `x`, where
`R_K` is the curvature of `K`
(`TauCeti.SmoothTwoForm.IsFloerPlane.integral_floerEnergyDensity_eq_div_two_mul_index_add`). The
constants for the limit plane and for the trajectories add up to that for the sequence. The
curvature integrals converge, since the bubbling points form a null set. So the indices of the
pieces of the limit add up to at most the index `d` of the sequence, and the difference is `2 / τ`
times the energy of the spheres. The sum has the parity of `d`, and it is nonnegative. So it is `d`
if `d ≤ 1`, and there are no spheres. The corresponding results for pairs of pants are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone.SmallIndex`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_subseq_isFloerPlane_index_add_sum_index_le`: planes of any index `d` have a subsequence
  with a limit configuration of total index at most `d` and of the parity of `d`, and the
  convergence is without bubbles if the total index is `d`. This does not use the assumption on the
  indices of solutions.
* `exists_subseq_tendsto_isFloerPlane_of_index_le_one`: planes of index at most `1` have a
  subsequence which converges without bubbles to a configuration of the same total index.
* `exists_subseq_tendsto_isFloerPlane_of_index_eq_zero`: planes of index `0` have a subsequence
  which converges to a plane of index `0` with the same orbit.
* `isCompact_setOf_isFloerPlane_index_eq_zero`: the planes of index `0` form a compact set.
* `exists_subseq_tendsto_isFloerPlane_of_index_eq_one`: planes of index `1` converge to a plane of
  index `1`, or break into one of index `0` and one trajectory of index `1`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the relation between energy and index in monotone manifolds and the exclusion of
  bubbles for solutions of small index.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on Floer homology of monotone manifolds.
-/

public section

open Complex Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
  TopologicalSpace
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {p : PSSPlane}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ τ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hnd : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (y 0))
  (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)

section Configuration

/-! ### Broken configurations without spheres -/

variable {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  {v : ℝ × ℝ → M} (hv : IsFloerPlane σ p K J y.val v) {m : ℕ}
  {γ : Fin (m + 1) → contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1}
  {w : Fin m → ℝ × ℝ → M}
  (hw : ∀ i, IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
    (fun t ↦ Jₑ (p.endSign * t)) (γ i.castSucc).val (γ i.succ).val (w i))
  (hγ₀ : γ 0 = pssPlaneEndOrbit σ H p y) (hγ₁ : γ (Fin.last m) = pssPlaneEndOrbit σ H p x)
  (k : ∀ j, OrbitCapClass a c (γ j))

include hH hnd hγ₀ hγ₁

include hK hKH hJ hJt hJe hmon in
/-- The energy of a Floer plane `v` with a chain of levels up to the orbit `x` is
`(τ / 2) (ind - n) + ε Â(x) - ∫ R_K(v)`, where `ind` is the sum of the indices of `v` and of the
levels: the augmented actions of all other orbits cancel. -/
private theorem integral_floerEnergyDensity_add_sum_level :
    (∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) +
      ∑ i, ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun z x ↦ p.endSign * H (p.endSign * z.2) x) (w i) z =
      τ / 2 * ((hv.index a hσ hc hHs + ∑ i, (hw i).index hσ hc
          (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (k i.castSucc) (k i.succ) :
            ℤ) - (Module.finrank ℝ E / 2 : ℕ)) +
        p.endSign * augmentedAction τ hσ ha hc hHs x -
        ∫ z, σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (v z) := by
  have hJ' (s t : ℝ) (y : M) (hs : T₀ ≤ s) :
      J (realChart positive.cylindricalEndLift (s, t)) y = Jₑ (p.endSign * t) y :=
    congrFun (p.apply_realChart_positive_cylindricalEndLift_eq (fun ζ hζ ↦ funext (hJe ζ hζ))
      (ζ := (s, t)) hs) y
  have hnd' (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1) :=
    hnd _ (contractiblePeriodicSolutions_subset y.property)
  open IsFloerTrajectory in
  rw [hv.integral_floerEnergyDensity_eq_div_two_mul_index_add hσ ha hc hmon hK hKH hH hHs hJ hJt
      hJe, sum_setIntegral_floerEnergyDensity_eq_mul_sum_index_add_augmentedAction_sub
    hσ ha hc (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (p.periodic_endSign_mul hH)
    (fun α ↦ contDiffOn_almostComplexInChartAt_end (hJ α) hJ')
    (periodic_endStructure_of_eq fun ζ hζ ↦ funext (hJ' ζ.1 ζ.2 · hζ))
    (fun t x ↦ hJ' T₀ t x le_rfl ▸ hJt _ x) hmon hw k, hγ₀, hγ₁,
    augmentedAction_pssPlaneEndOrbit hσ hH hHs _ (hnd' y) ha hc hmon,
    augmentedAction_pssPlaneEndOrbit hσ hH hHs _ (hnd' x) ha hc hmon, Int.cast_add]
  ring

/-- The sum of the indices of a Floer plane with a chain of levels up to the orbit `x` has the
parity of the index of any Floer plane with the orbit `x`. -/
private theorem even_index_add_sum_index_sub {u : ℝ × ℝ → M} (hu : IsFloerPlane σ p K J x.val u) :
    Even (hv.index a hσ hc hHs + ∑ i, (hw i).index hσ hc
      (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (k i.castSucc) (k i.succ) -
        hu.index a hσ hc hHs) := by
  have key {γ' : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1}
      {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
      (h : γ' = pssPlaneEndOrbit σ H p y) (k : OrbitCapClass a c γ') (κ : OrbitCapClass a c y) :
      Even (CappedOrbit.hamiltonianGrading hσ hc
        (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) ⟨γ', k⟩ -
          CappedOrbit.hamiltonianGrading hσ hc hHs ⟨y, κ⟩) := by
    subst h
    exact even_hamiltonianGrading_pssPlaneEndOrbit_sub hσ hH hHs _
      (hnd _ (contractiblePeriodicSolutions_subset y.property)) hc k κ
  let κ₀ := hv.capClass a c
  let κ₁ := hu.capClass a c
  have h₁ := hv.even_index_sub hσ hc hHs κ₀
  have h₂ := hu.even_index_sub hσ hc hHs κ₁
  have h₃ := key hγ₀ (k 0) κ₀
  have h₄ := key hγ₁ (k (Fin.last m)) κ₁
  have h₅ := IsFloerTrajectory.even_sum_index_sub hσ hc
    (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) hw k
  rw [Int.even_iff] at *
  lia

end Configuration

include hσ ha hH hnd hτ hmon hK hKH hJ hJt hJe

/-- **The index can only drop in the limit of Floer planes in a monotone manifold, by an even
number, and spheres can only bubble off if it does.** Let `σ` be positively spherically monotone,
`σ = τ c₁` on spherical classes with `τ > 0`, and let the one-periodic orbits of `H` be
nondegenerate. Let `u_n` be Floer planes with the orbit `x`, of any index `d`. Then there are a
subsequence `φ`, a Floer plane `v` with an orbit `y`, and heights `s i n → ∞` which drift apart and
Floer trajectories `w i` of `ε H(ε t)` forming a chain from `y` to `x`, read on the end of the
positive plane, such that the indices of `v` and of all the `w i` add up to at most `d` and to a
number of the parity of `d`, for every choice of cap classes. If they add up to `d`, then
`u_(φ n)` converges to `v` locally uniformly on the plane, and the translates of the end by `s i n`
converge to `w i` locally uniformly on the whole plane.

If the indices add up to less than `d`, nothing is asserted here about convergence of the maps. No
sign of the indices is assumed. -/
theorem exists_subseq_isFloerPlane_index_add_sum_index_le {d : ℤ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, IsFloerPlane σ p K J x.val (u n)) (hud : ∀ n, (hu n).index a hσ hc hHs = d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
        (v : ℝ × ℝ → M) (hv : IsFloerPlane σ p K J y.val v) (m : ℕ) (s : Fin m → ℕ → ℝ)
        (γ : Fin (m + 1) → contractiblePeriodicSolutions
          (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1)
        (w : Fin m → ℝ × ℝ → M)
        (hw : ∀ i, IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
          (fun t ↦ Jₑ (p.endSign * t)) (γ i.castSucc).val (γ i.succ).val (w i)),
        γ 0 = pssPlaneEndOrbit σ H p y ∧ γ (Fin.last m) = pssPlaneEndOrbit σ H p x ∧
        (∀ i, Tendsto (s i) atTop atTop) ∧
        (∀ i j, i < j → Tendsto (fun n ↦ s j n - s i n) atTop atTop) ∧
        ∀ k : ∀ j, OrbitCapClass a c (γ j),
          hv.index a hσ hc hHs + ∑ i, (hw i).index hσ hc
            (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (k i.castSucc) (k i.succ) ≤
              d ∧
          Even (hv.index a hσ hc hHs + ∑ i, (hw i).index hσ hc
            (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (k i.castSucc) (k i.succ) -
              d) ∧
          (hv.index a hσ hc hHs + ∑ i, (hw i).index hσ hc
            (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (k i.castSucc) (k i.succ) =
              d →
            (∀ z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦ u (φ r.1) r.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
            ∀ i z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦
              u (φ r.1) (realChart positive.cylindricalEndLift (r.2 + (s i r.1, 0))))
              (atTop ×ˢ 𝓝 z) (𝓝 (w i z))) := by
  have hω := hσ.isNondegenerate
  have hKs := (hK 1).of_le (m := 1) (by simp)
  have hKt := (hK Complex.I).of_le (m := 1) (by simp)
  have hHs₁ := hHs.of_le (m := 1) (by simp)
  -- Pass to a subsequence along which the integrated curvatures converge, to `ρ`.
  obtain ⟨B, -, hB⟩ := hω
    |>.exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm hKs hKt hKH
      hH hHs₁ isCompact_univ
  obtain ⟨ρ, -, φ₀, hφ₀, hρ⟩ := (isCompact_Icc (a := -B) (b := B)).tendsto_subseq
    fun n ↦ abs_le.1 (hB (u n) fun _ ↦ mem_univ _)
  -- So the energies converge, and there is a limit configuration.
  obtain ⟨φ₁, hφ₁, y, v, m, s, γ, w, hv, hw, hγ₀, hγ₁, htop, hs, ⟨Z, hZ⟩, hle, hconv⟩ :=
    exists_strictMono_levels_isFloerPlane hω hK hKH hH hHs hJ hJt hJe hnd (u := u ∘ φ₀)
      (A := τ / 2 * (d - (Module.finrank ℝ E / 2 : ℕ)) +
        p.endSign * augmentedAction τ hσ ha hc hHs x - ρ) (fun _ ↦ hu _) <|
      (hρ.const_sub _).congr fun n ↦ Eq.symm <|
        ((hu (φ₀ n)).integral_floerEnergyDensity_eq_div_two_mul_index_add hσ ha hc hmon hK hKH hH
          hHs hJ hJt hJe).trans (by rw [hud, comp_apply])
  -- The curvature integral of the limit is `ρ`, since the bubbling points form a null set.
  have hRv := tendsto_nhds_unique
    (hω.tendsto_integral_hamiltonianCurvature_of_eq_smul_pssPlaneEndAngularForm hKs hKt hKH hH hHs₁
      isCompact_univ (fun n ↦ (hu (φ₀ (φ₁ n))).contMDiff_one.continuous) (fun _ _ ↦ mem_univ _)
      ((Z.finite_toSet.countable.ae_notMem volume).mono fun z hz ↦ hZ z hz))
    (hρ.comp hφ₁.tendsto_atTop)
  refine ⟨_, hφ₀.comp hφ₁, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, hs, fun k ↦ ?_⟩
  rw [integral_floerEnergyDensity_add_sum_level hσ ha hc hH hHs hnd hmon hK hKH hJ hJt hJe hv hw hγ₀
    hγ₁ k, hRv] at hle hconv
  have hpar := even_index_add_sum_index_sub hσ hc hH hHs hnd hv hw hγ₀ hγ₁ k (hu 0)
  rw [hud] at hpar
  refine ⟨Int.cast_le (R := ℝ).1 (le_of_mul_le_mul_left ?_ (half_pos hτ)), hpar,
    fun h ↦ hconv (by rw [h])⟩
  linarith

variable
  (hplane : ∀ ⦃y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1⦄
    ⦃v : ℝ × ℝ → M⦄ (hv : IsFloerPlane σ p K J y.val v), 0 ≤ hv.index a hσ hc hHs)
  (hind : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1⦄
    ⦃w : ℝ × ℝ → M⦄ (hw : IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
      (fun t ↦ Jₑ (p.endSign * t)) y₀.val y₁.val w)
    (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
    0 ≤ hw.index hσ hc (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁)
  (hind_eq : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1⦄
    ⦃w : ℝ × ℝ → M⦄ (hw : IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
      (fun t ↦ Jₑ (p.endSign * t)) y₀.val y₁.val w)
    (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
    hw.index hσ hc (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁ = 0 → y₀ = y₁)

include hplane hind

/-- **Floer planes of index at most one do not bubble in a monotone manifold.** Let `σ` be
positively spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, and let the
one-periodic orbits of `H` be nondegenerate. Suppose that the Floer planes for the data `K` and `J`,
and the Floer trajectories of `ε H(ε t)`, have nonnegative index, as for regular data. Let `u_n` be
Floer planes with the orbit `x`, of index `d ≤ 1`. Then there are a subsequence `φ` along which
`u_n` converges, locally uniformly on the plane, to a Floer plane `v`, and heights `s i n → ∞` which
drift apart such that the translates of the end by `s i n` converge, locally uniformly on the whole
plane, to Floer trajectories `w i` of `ε H(ε t)`, which form a chain from the orbit of `v` to `x`.
The indices of `v` and of the `w i` add up to `d`, for every choice of cap classes. -/
theorem exists_subseq_tendsto_isFloerPlane_of_index_le_one {d : ℤ} (hd : d ≤ 1)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ n, IsFloerPlane σ p K J x.val (u n))
    (hud : ∀ n, (hu n).index a hσ hc hHs = d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
        (v : ℝ × ℝ → M) (hv : IsFloerPlane σ p K J y.val v) (m : ℕ) (s : Fin m → ℕ → ℝ)
        (γ : Fin (m + 1) → contractiblePeriodicSolutions
          (fun t ↦ σ.hamiltonianVectorField fun x ↦ p.endSign * H (p.endSign * t) x) 1)
        (w : Fin m → ℝ × ℝ → M)
        (hw : ∀ i, IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
          (fun t ↦ Jₑ (p.endSign * t)) (γ i.castSucc).val (γ i.succ).val (w i)),
        γ 0 = pssPlaneEndOrbit σ H p y ∧ γ (Fin.last m) = pssPlaneEndOrbit σ H p x ∧
        (∀ i, Tendsto (s i) atTop atTop) ∧
        (∀ i j, i < j → Tendsto (fun n ↦ s j n - s i n) atTop atTop) ∧
        (∀ z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦ u (φ r.1) r.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
        (∀ i z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦
          u (φ r.1) (realChart positive.cylindricalEndLift (r.2 + (s i r.1, 0)))) (atTop ×ˢ 𝓝 z)
          (𝓝 (w i z))) ∧
        ∀ k : ∀ j, OrbitCapClass a c (γ j),
          hv.index a hσ hc hHs + ∑ i, (hw i).index hσ hc
            (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (k i.castSucc) (k i.succ) =
              d := by
  obtain ⟨φ, hφ, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, hs, key⟩ :=
    exists_subseq_isFloerPlane_index_add_sum_index_le hσ ha hc hH hHs hnd hτ hmon hK hKH hJ hJt hJe
      hu hud
  -- The total index is nonnegative, at most `d ≤ 1`, and of the parity of `d`, so it is `d`.
  have hd' (k : ∀ j, OrbitCapClass a c (γ j)) :
      hv.index a hσ hc hHs + ∑ i, (hw i).index hσ hc
        (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) (k i.castSucc) (k i.succ) =
          d := by
    obtain ⟨hle, hpar, -⟩ := key k
    have h₀ := hplane hv
    have h₁ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      hind (hw i) (k i.castSucc) (k i.succ)
    rw [Int.even_iff] at hpar
    lia
  let k (i : Fin (m + 1)) : OrbitCapClass a c (γ i) := Classical.arbitrary _
  obtain ⟨hconv, hlev⟩ := (key k).2.2 (hd' k)
  exact ⟨φ, hφ, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, hs, hconv, hlev, hd'⟩

include hind_eq

/-- **Rigid Floer planes converge in a monotone manifold.** Under the assumptions of
`exists_subseq_tendsto_isFloerPlane_of_index_le_one`, and if moreover Floer trajectories of
`ε H(ε t)` of index `0` have equal ends, as for regular data, let `u_n` be Floer planes of index `0`
with the orbit `x`. A subsequence converges, locally uniformly on the plane, to a Floer plane of
index `0` with the same orbit: neither can a sphere bubble off, nor can a trajectory break off at
the end. -/
theorem exists_subseq_tendsto_isFloerPlane_of_index_eq_zero {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, IsFloerPlane σ p K J x.val (u n)) (hu₀ : ∀ n, (hu n).index a hσ hc hHs = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (v : ℝ × ℝ → M) (hv : IsFloerPlane σ p K J x.val v),
      hv.index a hσ hc hHs = 0 ∧
        ∀ z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦ u (φ r.1) r.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)) := by
  obtain ⟨φ, hφ, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, -, -, hconv, -, hsum⟩ :=
    exists_subseq_tendsto_isFloerPlane_of_index_le_one hσ ha hc hH hHs hnd hτ hmon hK hKH hJ hJt hJe
      hplane hind zero_le_one hu hu₀
  let k (i : Fin (m + 1)) : OrbitCapClass a c (γ i) := Classical.arbitrary _
  have hnn (i : Fin m) := hind (hw i) (k i.castSucc) (k i.succ)
  have h₀ := hplane hv
  have h₁ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnn i
  have h := hsum k
  -- All trajectories have index `0`, so they do not change the orbit.
  obtain rfl : y = x := (pssPlaneEndOrbit σ H p).injective <| by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun i _ ↦ hnn i).1 (by lia)
    rw [← hγ₀, ← hγ₁]
    exact Fin.induction rfl (fun i h ↦ h.trans (hind_eq (hw i) _ _ (hi i (Finset.mem_univ i))))
      (Fin.last m)
  exact ⟨φ, hφ, v, hv, by lia, hconv⟩

/-- **The rigid Floer planes form a compact set in a monotone manifold.** Under the assumptions of
`exists_subseq_tendsto_isFloerPlane_of_index_eq_zero`, the Floer planes of index `0` with the orbit
`x` form a compact subset of `C(ℂ, M)`. For regular data this set is also discrete, so it is finite,
and the Piunikhin–Salamon–Schwarz chains count its elements. -/
theorem isCompact_setOf_isFloerPlane_index_eq_zero :
    IsCompact {f : C(ℝ × ℝ, M) | ∃ hu : IsFloerPlane σ p K J x.val f,
      hu.index a hσ hc hHs = 0} := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  have h := isOpen_univ.isCompact_setOf_exists_forall_apply_eq
    (P := fun u : ℝ × ℝ → M ↦ ∃ hu : IsFloerPlane σ p K J x.val u, hu.index a hσ hc hHs = 0)
    fun u hu ↦ by
      choose hu hu₀ using hu
      obtain ⟨φ, hφ, v, hv, hv₀, hconv⟩ :=
        exists_subseq_tendsto_isFloerPlane_of_index_eq_zero hσ ha hc hH hHs hnd hτ hmon hK hKH hJ
          hJt hJe hplane hind hind_eq hu hu₀
      exact ⟨φ, hφ, v, ⟨hv, hv₀⟩, fun z _ ↦ hconv z⟩
  -- Maps on `univ` are maps on the plane.
  convert h.image (ContinuousMap.continuous_precomp
    (⟨fun z ↦ ⟨z, mem_univ z⟩, by fun_prop⟩ : C(ℝ × ℝ, (univ : Set (ℝ × ℝ))))) using 1
  ext f
  constructor
  · exact fun hf ↦ ⟨f.restrict univ, ⟨f, hf, fun _ ↦ rfl⟩, rfl⟩
  · rintro ⟨g, ⟨u, hu, hgu⟩, rfl⟩
    obtain rfl : u = _ := funext fun z ↦ (hgu ⟨z, mem_univ z⟩).symm
    exact hu

/-- **One-dimensional families of Floer planes break at most once in a monotone manifold.** Under
the assumptions of `exists_subseq_tendsto_isFloerPlane_of_index_eq_zero`, let `u_n` be Floer planes
of index `1` with the orbit `x`. A subsequence `φ` converges, locally uniformly on the plane, to a
Floer plane `v`, and

* either `v` has index `1` and the same orbit `x`,
* or `v` has index `0`, and the translates of the end by suitable heights `s n → ∞` converge,
  locally uniformly on the whole plane, to a Floer trajectory of `ε H(ε t)` of index `1` from the
  orbit `y` of `v` to `x`, read on the end of the positive plane. -/
theorem exists_subseq_tendsto_isFloerPlane_of_index_eq_one {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, IsFloerPlane σ p K J x.val (u n)) (hu₁ : ∀ n, (hu n).index a hσ hc hHs = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
        (v : ℝ × ℝ → M) (hv : IsFloerPlane σ p K J y.val v),
        (∀ z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦ u (φ r.1) r.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
        ((y = x ∧ hv.index a hσ hc hHs = 1) ∨ hv.index a hσ hc hHs = 0 ∧
          ∃ (s : ℕ → ℝ) (w : ℝ × ℝ → M)
            (hw : IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
              (fun t ↦ Jₑ (p.endSign * t)) (pssPlaneEndOrbit σ H p y).val
              (pssPlaneEndOrbit σ H p x).val w),
            (∀ κ₀ κ₁, hw.index (a := a) hσ hc
              (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁ = 1) ∧
            Tendsto s atTop atTop ∧
            ∀ z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦
              u (φ r.1) (realChart positive.cylindricalEndLift (r.2 + (s r.1, 0))))
              (atTop ×ˢ 𝓝 z) (𝓝 (w z))) := by
  obtain ⟨φ, hφ, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, -, hconv, hlev, hsum⟩ :=
    exists_subseq_tendsto_isFloerPlane_of_index_le_one hσ ha hc hH hHs hnd hτ hmon hK hKH hJ hJt hJe
      hplane hind le_rfl hu hu₁
  refine ⟨φ, hφ, y, v, hv, hconv, ?_⟩
  let k (i : Fin (m + 1)) : OrbitCapClass a c (γ i) := Classical.arbitrary _
  have hν₀ {i : Fin m} := hind_eq (hw i) (k i.castSucc) (k i.succ)
  obtain ⟨hv₁, h⟩ | ⟨hv₀, i, hi₁, hother⟩ := Fintype.eq_one_or_exists_eq_one_of_add_sum_eq_one
    (hplane hv) (fun i ↦ hind (hw i) (k i.castSucc) (k i.succ)) (hsum k)
  · refine .inl ⟨(pssPlaneEndOrbit σ H p).injective ?_, hv₁⟩
    rw [← hγ₀, ← hγ₁]
    exact Fin.induction rfl (fun i hi ↦ hi.trans (hν₀ (h i))) (Fin.last m)
  obtain ⟨hs₀, hs₁⟩ := Fin.apply_castSucc_eq_apply_zero_and_apply_succ_eq_apply_last
    (γ := γ) fun l hl ↦ hν₀ (hother l hl)
  -- Read the level as a trajectory between the orbits of `v` and of the sequence.
  have hcast {z₀ z₁} (h₀ : γ i.castSucc = z₀) (h₁ : γ i.succ = z₁) :
      ∃ hw' : IsFloerTrajectory σ (fun t x ↦ p.endSign * H (p.endSign * t) x)
          (fun t ↦ Jₑ (p.endSign * t)) z₀.val z₁.val (w i),
        ∀ κ₀ κ₁, hw'.index (a := a) hσ hc
          (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) κ₀ κ₁ = 1 := by
    subst h₀ h₁
    exact ⟨hw i, fun κ₀ κ₁ ↦ ((hw i).index_eq_index hσ hc _ _ _ _ _).trans hi₁⟩
  obtain ⟨hwi, hwi₁⟩ := hcast (hs₀.trans hγ₀) (hs₁.trans hγ₁)
  exact .inr ⟨hv₀, s i, w i, hwi, hwi₁, htop i, hlev i⟩

end TauCeti.SmoothTwoForm
