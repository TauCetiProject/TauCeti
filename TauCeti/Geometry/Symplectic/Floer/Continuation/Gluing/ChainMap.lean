/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Breaking
import TauCeti.Geometry.Manifold.Boundary.AdjoinPoints
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Chart
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Confinement
import TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.End
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Confinement
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ExponentIndependence
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.PeriodicOrbit

/-!
# The continuation map is a chain map

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, let `H_{(s, t)}` be a smooth homotopy of period one in `t` from the Hamiltonian
`H₋` to the Hamiltonian `H₊`, with almost complex structures `J` that are compatible with `ω` and
cylindrical near the ends, and let `B` be a compact set. Write `∂₋` and `∂₊` for the matrices
`TauCeti.SymplecticForm.floerMatrix` of the mod-two Floer differentials of `(H₋, J₋)` and
`(H₊, J₊)`, and `Φ` for the matrix `TauCeti.SymplecticForm.continuationMatrix` of the mod-two
continuation map, all read by rows. This file proves that `∂₋ Φ = Φ ∂₊`
(`TauCeti.SymplecticForm.floerMatrix_mul_continuationMatrix_eq`): the continuation map is a chain
map. The suspended Hamiltonian vector fields of `H₋` and `H₊` are assumed to be globally Lipschitz,
and their one-periodic orbits in `B` to be nondegenerate. There are two further conditions.

* **Regularity.** The linearized operators on `W^{1,2}` of the finite-energy Floer cylinders of the
  homotopy in `B`, and of the nonstationary connecting trajectories in `B` of the two ends, are
  onto.
* **The a priori bound.** The cylinders and trajectories in `B` that enter the argument lie in a
  compact set `B₀` of which `B` is a neighbourhood. Without a bound, a family of cylinders may leave
  `B`.

Let `x` and `z` be orbits of `H₋` and `H₊` in `B` such that the degree of `z` is that of `x` plus
one. The proof studies the space `TauCeti.SymplecticForm.CompactifiedCylinderSpace` of the Floer
cylinders in `B` from `x` to `z`, together with the once-broken ones.

* The cylinders form a one-dimensional manifold, by the implicit function theorem
  (`TauCeti.SymplecticForm.nonempty_chartedSpace_connectingCylinderSpace`).
* Each once-broken cylinder is exactly one end of this manifold, by gluing
  (`TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.End`), and there are no other ends
  (`TauCeti.SymplecticForm.iSup_cylinderBreakingFilter_eq_cocompact`).
* So `TauCeti.SymplecticForm.CompactifiedCylinderSpace` is compact and Hausdorff
  (`TauCeti.SymplecticForm.compactSpace_compactifiedCylinderSpace`,
  `TauCeti.SymplecticForm.t2Space_compactifiedCylinderSpace`), a one-dimensional manifold with
  boundary, and its boundary consists of the once-broken cylinders
  (`TauCeti.SymplecticForm.exists_chartedSpace_compactifiedCylinderSpace_of_floerDegree_eq`).

A compact one-dimensional manifold has an even number of boundary points, so the number of
once-broken cylinders is even (`TauCeti.SymplecticForm.even_natCard_brokenCylinderSpace`). This
number is, modulo two, the entry of `∂₋ Φ + Φ ∂₊` at `(x, z)`.

The a priori bound is a theorem for homotopies that are quadratic at infinity: if `H_{(s, t)}(x)` is
`a(s, t) ‖x‖² + b(s, t)` outside a ball, with a slope `a` that does not decrease along `s` and is
not a multiple of `π` at the two ends, and `J` is of contact type there, the bound holds by the
maximum principle. So the continuation map of regular data of this kind is a chain map, for the
solutions in a larger ball
(`TauCeti.SymplecticForm.floerMatrix_closedBall_mul_continuationMatrix_eq`).

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 11, on the
  invariance of Floer homology.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3, for continuation maps between Hamiltonians linear at infinity.
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B B₀ : Set F}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x)) {Lm Lp : ℝ≥0}
  (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hreg : ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E,
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u))
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

section Operator

include hω hcyl hH hJ hHper hJper hB hJc hndm hndp hreg

/-- The linearized operator on `W^{1,q}`, for `2 ≤ q < ∞`, of a regular continuation cylinder from
`x` to `z` is Fredholm and onto, with index `deg z - deg x`. -/
private theorem isFredholm_and_surjective_and_index_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q)
    (hqt : q ≠ ∞) {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B} {u : ℝ × ℝ → F}
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x z) :
    (ω.floerSobolevOperator q (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        H u).IsFredholm ∧
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u) ∧
      (ω.floerSobolevOperator q (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        H u).index = floerDegree hHp z - floerDegree hHm x := by
  obtain ⟨⟨E, hE⟩, -⟩ := mem_connectingCylinderSet.1 hu
  exact isFredholm_floerSobolevOperator_and_surjective_and_index_eq_of_mem_connectingCylinderSet hω
    hcyl contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hJper hB hJc hLm hLp
    (hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.apply_mem x))
    (hndp _ (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z)
      (periodicOrbitsIn.apply_mem z)) hu (hreg E _ hE) hq hqt

/-- A regular continuation cylinder does not lower the degree, and one between orbits of the same
degree is rigid: its linearized operator on `W^{1,q}` is bijective, for `2 ≤ q < ∞`. -/
private theorem floerDegree_le_and_bijective {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞)
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (v : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z) :
    floerDegree hHm x ≤ floerDegree hHp z ∧ (floerDegree hHp z = floerDegree hHm x →
      Bijective (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H v.val)) := by
  have hv := mem_connectingCylinderSpace.1 v.property
  refine ⟨floerDegree_le_of_nonempty_connectingCylinderSet hω hcyl contDiff_const hH hJ
    (fun _ _ ↦ rfl) hHper hB hJc hLm hLp hreg
    (hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.apply_mem x))
    (hndp _ (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z)
      (periodicOrbitsIn.apply_mem z)) ⟨v.val, hv⟩, fun hxz ↦ ?_⟩
  obtain ⟨hF, hs, hi⟩ := isFredholm_and_surjective_and_index_eq hω hcyl hH hJ hHper hJper hB hJc
    hLm hLp hndm hndp hreg (hHm := hHm) (hHp := hHp) hq hqt hv
  exact ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hF.finite_ker hs
    (by rw [hi, hxz, sub_self])

end Operator

variable
  (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
  (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
  (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
  (hconf : ∀ (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B),
    floerDegree hHp z ≤ floerDegree hHm x + 1 →
      ∀ u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x z, ∀ w, u w ∈ B₀)
  (hconfm : ∀ x y : ω.periodicOrbitsIn Hm B, floerDegree hHm y = floerDegree hHm x + 1 →
    ∀ v, ω.IsConnectingTrajectory Hm Jm B x y v → ∀ w, v w ∈ B₀)
  (hconfp : ∀ y z : ω.periodicOrbitsIn Hp B, floerDegree hHp z = floerDegree hHp y + 1 →
    ∀ v, ω.IsConnectingTrajectory Hp Jp B y z v → ∀ w, v w ∈ B₀)
include hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp

include hB₀ hB₀B hconf hconfm hconfp

/-- **Each once-broken cylinder is one end of the space of cylinders of index one.** -/
private theorem exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHp z = floerDegree hHm x + 1)
    (b : ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x z),
      IsOpenEmbedding G ∧ map G atTop = cylinderBreakingFilter b := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  obtain ⟨hJm, hHms⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨hJp, hHps⟩ := hcyl.contDiff_endData_pos hJ hH
  have hHmper := hcyl.periodic_hamiltonian_neg hHper
  have hHpper := hcyl.periodic_hamiltonian_pos hHper
  have hJmper := hcyl.periodic_almostComplex_neg hJper
  have hJpper := hcyl.periodic_almostComplex_pos hJper
  have hJmc (t : ℝ) (x : F) : ω.Compatible (Jm t x) :=
    hcyl.compatible_almostComplex_neg (B := univ) (fun z x _ ↦ hJc z x) t x (mem_univ x)
  have hJpc (t : ℝ) (x : F) : ω.Compatible (Jp t x) :=
    hcyl.compatible_almostComplex_pos (B := univ) (fun z x _ ↦ hJc z x) t x (mem_univ x)
  have hndmw (w : ω.periodicOrbitsIn Hm B) := hndm _ (periodicOrbitsIn.periodic w)
    (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
  have hndpw (w : ω.periodicOrbitsIn Hp B) := hndp _ (periodicOrbitsIn.periodic w)
    (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
  induction b using BrokenCylinderSpace.induction with
  | inl y g v =>
    have : Nonempty (ω.ConnectingModuliSpace Hm Jm B x y.val) := ⟨Quotient.mk _ g⟩
    have h₁ := floerDegree_add_one_le (hH₂ := hHm) hω hHmper hJmper hJmc hLm hndm hregm
      (hHms.of_le (by simp)) (hJm.of_le (by simp)) y.property.symm
    obtain ⟨h₂, hbv⟩ := floerDegree_le_and_bijective hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
      hndp hreg (hHm := hHm) (hHp := hHp) (q := 4) (by norm_num) ENNReal.ofNat_ne_top v
    have hg := isConnectingTrajectory_val g
    obtain ⟨hs, hk⟩ := surjective_floerSobolevOperator_and_finrank_ker_eq hω (hHms.of_le (by simp))
      hHmper (hJm.of_le (by simp)) hJmper hJmc hLm (hH₂ := hHm) (hndmw x) (hndmw y.val) hg
      (hregm _ _ _ hg (hg.exists_apply_ne_apply_zero fun h ↦ y.property.symm (Subtype.ext h)))
      (q := 4) (by norm_num) ENNReal.ofNat_ne_top
    exact exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter_inl hcyl hH hHper hJ hB hJt
      hJper hLm hLp hndm hndp (q := 4) (by norm_num) ENNReal.ofNat_ne_top hB₀ hB₀B y g v
      (hconfm _ _ (by omega) _ hg)
      (hconf _ _ (by omega) _ (mem_connectingCylinderSpace.1 v.property)) hs (by omega)
      (hbv (by omega))
  | inr y v g =>
    have : Nonempty (ω.ConnectingModuliSpace Hp Jp B y.val z) := ⟨Quotient.mk _ g⟩
    have h₁ := floerDegree_add_one_le (hH₂ := hHp) hω hHpper hJpper hJpc hLp hndp hregp
      (hHps.of_le (by simp)) (hJp.of_le (by simp)) y.property
    obtain ⟨h₂, hbv⟩ := floerDegree_le_and_bijective hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
      hndp hreg (hHm := hHm) (hHp := hHp) (q := 4) (by norm_num) ENNReal.ofNat_ne_top v
    have hg := isConnectingTrajectory_val g
    obtain ⟨hs, hk⟩ := surjective_floerSobolevOperator_and_finrank_ker_eq hω (hHps.of_le (by simp))
      hHpper (hJp.of_le (by simp)) hJpper hJpc hLp (hH₂ := hHp) (hndpw y.val) (hndpw z) hg
      (hregp _ _ _ hg (hg.exists_apply_ne_apply_zero fun h ↦ y.property (Subtype.ext h)))
      (q := 4) (by norm_num) ENNReal.ofNat_ne_top
    exact exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter_inr hcyl hH hHper hJ hB hJt
      hJper hLm hLp hndm hndp (q := 4) (by norm_num) ENNReal.ofNat_ne_top hB₀ hB₀B y v g
      (hconf _ _ (by omega) _ (mem_connectingCylinderSpace.1 v.property))
      (hconfp _ _ (by omega) _ hg) (hbv (by omega)) hs (by omega)

/-- **The compactified space of continuation cylinders of index one.** Let `H` be a smooth homotopy
and `J` a smooth family of almost complex structures, of period one in `t` and cylindrical near the
ends, with `J` compatible with `ω = Im ⟪·, ·⟫`. Let the suspended vector fields of `H₋` and `H₊` be
globally Lipschitz, and let the one-periodic orbits of `H₋` and `H₊` in the compact set `B` be
nondegenerate. Suppose that the linearized operators on `W^{1,2}` of the finite-energy Floer
cylinders in `B`, and of the nonstationary connecting trajectories in `B` of the two ends, are onto.
Suppose also that a compact set `B₀`, of which `B` is a neighbourhood, contains

* the Floer cylinders in `B` between orbits `x` of `H₋` and `z` of `H₊` in `B` with
  `deg z ≤ deg x + 1`;
* the connecting trajectories in `B` of the two ends between orbits in `B` whose degree increases by
  one.

If the degree of the orbit `z` of `H₊` is that of the orbit `x` of `H₋` plus one, then the space of
Floer cylinders and once-broken cylinders in `B` from `x` to `z` is a compact Hausdorff space with
an atlas modelled on the half-line, whose boundary points are exactly the once-broken cylinders. The
atlas is topological: no compatibility of its charts is claimed. -/
theorem exists_chartedSpace_compactifiedCylinderSpace_of_floerDegree_eq
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHp z = floerDegree hHm x + 1) :
    CompactSpace (ω.CompactifiedCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) ∧
    T2Space (ω.CompactifiedCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) ∧
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1)
        (ω.CompactifiedCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z),
      (𝓡∂ 1).boundary (ω.CompactifiedCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) =
        range AdjoinPoints.point := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  have hT := t2Space_compactifiedCylinderSpace (x := x) (z := z) hcyl hH hJ hHper hB hJt
  refine ⟨compactSpace_compactifiedCylinderSpace hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp
    hreg hregm hregp h, hT, ?_⟩
  obtain ⟨_⟩ := nonempty_chartedSpace_connectingCylinderSpace (q := 4) (d := 1) (by norm_num)
    ENNReal.ofNat_ne_top hcyl hH hHper hJ hJper hB hJt hLm hLp (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt z) hndm hndp
    (fun w hw ↦ ⟨B₀, hB₀, hB₀B, hconf x z h.le w hw⟩) fun w hw ↦ by
      obtain ⟨hF, hs, hi⟩ := isFredholm_and_surjective_and_index_eq hω hcyl hH hJ hHper hJper hB
        hJc hLm hLp hndm hndp hreg (hHm := hHm) (hHp := hHp) (q := 4) (by norm_num)
        ENNReal.ofNat_ne_top hw
      exact ⟨hF, hs, by rw [hi, h]; simp⟩
  refine AdjoinPoints.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq
    (F := EuclideanSpace ℝ (Fin 1)) (by simp) (fun _ _ ↦ interior_mem_cylinderBreakingFilter)
    fun b ↦ ?_
  obtain ⟨R₀, G, hG, hGb⟩ := exists_isOpenEmbedding_map_atTop_eq_cylinderBreakingFilter hω hcyl hH
    hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp hB₀ hB₀B hconf hconfm hconfp h b
  exact ⟨R₀, G, hG.continuous, hG.injective, hGb⟩

/-- **Once-broken continuation cylinders come in pairs.** Under the assumptions of
`TauCeti.SymplecticForm.exists_chartedSpace_compactifiedCylinderSpace_of_floerDegree_eq`, if the
degree of the orbit `z` of `H₊` is that of the orbit `x` of `H₋` plus one, the number of once-broken
continuation cylinders in `B` from `x` to `z` is even. -/
theorem even_natCard_brokenCylinderSpace {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHp z = floerDegree hHm x + 1) :
    Even (Nat.card (ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z)) := by
  obtain ⟨_, _, _, hb⟩ := exists_chartedSpace_compactifiedCylinderSpace_of_floerDegree_eq hω hcyl hH
    hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp hB₀ hB₀B hconf hconfm hconfp h
  exact AdjoinPoints.even_natCard_of_boundary_eq hb

/-- **The continuation map is a chain map.** Let `H` be a smooth homotopy of period one in `t` from
`H₋` to `H₊` and `J` a smooth family of almost complex structures from `J₋` to `J₊`, of period one
in `t`, compatible with `ω = Im ⟪·, ·⟫` and cylindrical near the ends. Let the suspended vector
fields of `H₋` and `H₊` be globally Lipschitz, and let the one-periodic orbits of `H₋` and `H₊` in
the compact set `B` be nondegenerate. Suppose that the linearized operators on `W^{1,2}` of the
finite-energy Floer cylinders in `B`, and of the nonstationary connecting trajectories in `B` of the
two ends, are onto. Suppose also that a compact set `B₀`, of which `B` is a neighbourhood, contains
the Floer cylinders in `B` between orbits in `B` whose degree increases by at most one, and the
connecting trajectories in `B` of the two ends between orbits in `B` whose degree increases by one.

Then `∂₋ Φ = Φ ∂₊`, where `∂₋` and `∂₊` are the matrices of the mod-two Floer differentials of
`(H₋, J₋)` and `(H₊, J₊)`, and `Φ` is that of the mod-two continuation map. -/
theorem floerMatrix_mul_continuationMatrix_eq
    [Fintype (ω.periodicOrbitsIn Hm B)] [Fintype (ω.periodicOrbitsIn Hp B)] :
    ω.floerMatrix Jm B hHm * ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B =
      ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B * ω.floerMatrix Jp B hHp :=
  (floerMatrix_mul_continuationMatrix_eq_iff hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp
    hreg hregm hregp).2 fun _ _ h ↦ even_natCard_brokenCylinderSpace hω hcyl hH hJ hHper hJper hB
      hJc hLm hLp hndm hndp hreg hregm hregp hB₀ hB₀B hconf hconfm hconfp h

omit hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp hB₀ hB₀B hconf hconfm
  hconfp in
/-- **The continuation map of a homotopy quadratic at infinity is a chain map.** Let `H` be a smooth
homotopy of period one in `t` from `H₋` to `H₊` and `J` a smooth family of almost complex structures
from `J₋` to `J₊`, of period one in `t`, compatible with `ω = Im ⟪·, ·⟫` and cylindrical near the
ends. Let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz and their one-periodic
orbits nondegenerate. Suppose that, for `‖x‖ > R`,

* `H_{(s, t)}(x) = a(s, t) ‖x‖² + b(s, t)`, where the slope `a` does not decrease along `s`;
* `H₋` and `H₊` are `a₋ ‖x‖² + b₋(t)` and `a₊ ‖x‖² + b₊(t)`, where `a₋` and `a₊` are not integer
  multiples of `π`;
* `J` is of contact type, `Re ⟪x, J_z(x) v⟫ = -ω(x, v)`, as is multiplication by `i`.

Let `R' > R`, and suppose that the linearized operators on `W^{1,2}` of the finite-energy Floer
cylinders in the closed ball of radius `R'`, and of the nonstationary connecting trajectories in
this ball of the two ends, are onto. Then the continuation matrix `Φ` for this ball satisfies
`∂₋ Φ = Φ ∂₊`. The a priori bound of `TauCeti.SymplecticForm.floerMatrix_mul_continuationMatrix_eq`
holds here by the maximum principle. -/
theorem floerMatrix_closedBall_mul_continuationMatrix_eq {r R' am ap : ℝ} {a b : ℝ × ℝ → ℝ}
    {bm bp : ℝ → ℝ} (hR : 0 ≤ R) (hR' : R < R') (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp r u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hHR : ∀ z x, R < ‖x‖ → H z x = a z * ‖x‖ ^ 2 + b z) (has : ∀ t, Monotone fun s ↦ a (s, t))
    (hHmR : ∀ t x, R < ‖x‖ → Hm t x = am * ‖x‖ ^ 2 + bm t) (ham : ∀ k : ℤ, am ≠ k * Real.pi)
    (hHpR : ∀ t x, R < ‖x‖ → Hp t x = ap * ‖x‖ ^ 2 + bp t) (hap : ∀ k : ℤ, ap ≠ k * Real.pi)
    (hJx : ∀ z x, R < ‖x‖ → ∀ v, (inner ℂ x (J z x v)).re = -ω x v)
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hreg : ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H (closedBall 0 R') E,
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u))
    (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm (closedBall 0 R') y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp (closedBall 0 R') y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    [Fintype (ω.periodicOrbitsIn Hm (closedBall 0 R'))]
    [Fintype (ω.periodicOrbitsIn Hp (closedBall 0 R'))] :
    ω.floerMatrix Jm (closedBall 0 R') hHm *
        ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp (closedBall 0 R') =
      ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp (closedBall 0 R') *
        ω.floerMatrix Jp (closedBall 0 R') hHp := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hg := ω.apply_ofComplexModule_eq_inner hω
  have hJx' (z : ℝ × ℝ) (x : F) (hx : R < ‖x‖) (v : F) : inner ℝ x (J z x v) = -ω x v :=
    (real_inner_eq_re_inner ℂ _ _).trans (hJx z x hx v)
  have hJt (z : ℝ × ℝ) (x : F) (_ : R < ‖x‖) (v : F) : 0 ≤ ω v (J z x v) :=
    (hJc z x).symplecticForm_apply_apply_self_nonneg v
  have hJz (z : ℝ × ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J z x).toLinearMap.toContinuousLinearMap :=
    hJ.comp (contDiff_prodMk_right z)
  -- The almost complex structures of the ends are those of `J` far out on the cylinder.
  have hJm (t : ℝ) : Jm t = J (-r, t) := (hcyl.almostComplex_eq_of_le_neg (-r, t) le_rfl).symm
  have hJp (t : ℝ) : Jp t = J (r, t) := (hcyl.almostComplex_eq_of_le (r, t) le_rfl).symm
  have hballm (y : ω.periodicOrbitsIn Hm (closedBall 0 R')) (t : ℝ) : ‖y.val t‖ ≤ R :=
    norm_le_of_hasDerivAt_hamiltonianVectorField_of_periodic hg hR ham hHmR
      (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.periodic y) t
  have hballp (y : ω.periodicOrbitsIn Hp (closedBall 0 R')) (t : ℝ) : ‖y.val t‖ ≤ R :=
    norm_le_of_hasDerivAt_hamiltonianVectorField_of_periodic hg hR hap hHpR
      (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.periodic y) t
  refine floerMatrix_mul_continuationMatrix_eq hω hcyl hH hJ hHper hJper
    (isCompact_closedBall 0 R') hJc hLm hLp (fun y hy hy' _ ↦ hndm y hy hy')
    (fun y hy hy' _ ↦ hndp y hy hy') hreg hregm hregp (isCompact_closedBall 0 R)
    (mem_of_superset (isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball hR'))
      ball_subset_closedBall)
    (fun x z _ u hu w ↦ mem_closedBall_zero_iff.2 <|
      norm_le_of_mem_connectingCylinderSet hu (hH.differentiable (by simp)) hHR has hJz hJx' hJt
        (hballm x) (hballp z) w)
    (fun x y _ v hv w ↦ mem_closedBall_zero_iff.2 <|
      hv.norm_le hHmR (differentiable_const am) (fun t ↦ by rw [hJm]; exact hJz _)
        (fun t ↦ by rw [hJm]; exact hJx' _) (fun t ↦ by rw [hJm]; exact hJt _)
        (hballm x) (hballm y) w)
    fun y z _ v hv w ↦ mem_closedBall_zero_iff.2 <|
      hv.norm_le hHpR (differentiable_const ap) (fun t ↦ by rw [hJp]; exact hJz _)
        (fun t ↦ by rw [hJp]; exact hJx' _) (fun t ↦ by rw [hJp]; exact hJt _)
        (hballp y) (hballp z) w

end TauCeti.SymplecticForm
