/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.ExtendedOperator

/-!
# The mod-two homotopy between unit chains

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. The mod-two unit chain `TauCeti.SymplecticForm.planeUnitChain` depends on a
perturbation `K` and almost complex structures `J` on the plane `ℂ`. Two choices `(K_0, J_0)` and
`(K_1, J_1)` with the same data `H(t) dt` and `J_e(t, x)` on the end can be joined by a path
`(K_p, J_p)`, `0 ≤ p ≤ 1`, with the same data on the end. Let `m_0` and `m_1` be the two unit
chains, let `∂` be the Floer differential of `(H, J_e)`, and let `h` be the chain of the path
(`TauCeti.SymplecticForm.planeFamilyUnitChain`), which counts, modulo two, the pairs `(p, u)` of a
parameter and a Floer plane `u` for `(K_p, J_p)` whose output has degree `n + 1`. This file
expresses the failure of the equation

`m_0 + m_1 = ∂h`

as a count of boundary points. When the equation holds, and `m_0` and `m_1` are cycles, they have
the same class in the homology of `∂`.

The path is assumed to extend to a smooth family over an open set of parameters containing `[0, 1]`,
and to be regular: the linearized operators of all Floer planes for the data at `p = 0` and at
`p = 1`, the extended operators at all pairs `(p, u)` with `0 < p < 1`, and the linearized operators
of all nonstationary connecting trajectories of the end data are onto.

* **Boundary.** `TauCeti.SymplecticForm.PlaneHomotopyBoundary` is the space of boundary points of
  the path with output `x`: the Floer planes with output `x` for the data at `p = 0` and at `p = 1`,
  and the once-broken solutions of the path with output `x`. If `deg x = n`, it is finite
  (`TauCeti.SymplecticForm.finite_planeHomotopyBoundary`), and the coefficient of `m_0 + m_1 + ∂h`
  at `x` is its number of elements modulo two
  (`TauCeti.SymplecticForm.planeUnitChain_add_add_floerMatrix_mulVec_apply`).
* **Homotopy.** So `m_0 + m_1 = ∂h` exactly when all these numbers are even
  (`TauCeti.SymplecticForm.planeUnitChain_add_eq_floerMatrix_mulVec_iff`).

The boundary points are those which the compactified one-dimensional space of the pairs `(p, u)`
with output `x` is expected to have. Their number is expected to be even if `B` satisfies an a
priori bound: every finite-energy solution in the path, and every finite-energy Floer trajectory of
the end data, whose ends are orbits in `B`, has all its values in `B`. For an arbitrary compact set
`B` a one-dimensional family of solutions may leave `B`, and the numbers need not be even. The
evenness is not proved here, and no result of this file assumes the bound.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit and the independence of the auxiliary data.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the independence of the operations of the data on the surface.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on chain homotopies defined by homotopies of the data.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

/-- **The boundary points of a path of data** `(K_p, J_p)`, `0 ≤ p ≤ 1`, on the plane, for the
output `x`. A boundary point is a Floer plane in `B` with output `x` for the data at `p = 0` or at
`p = 1`, or a once-broken solution of the path: a connecting trajectory of `(H, J_e)` modulo
translation from `x` to an orbit `y ≠ x`, and a pair of a parameter `p ∈ [0, 1]` and a Floer plane
for `(K_p, J_p)` with output `y` (`TauCeti.SymplecticForm.BrokenPlaneFamilySpace`). If `2 deg x` is
the dimension of `V`, these are the boundary points that the compactified one-dimensional space of
the solutions `(p, u)` of the path with output `x` is expected to have. -/
abbrev PlaneHomotopyBoundary {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (K : ℝ → ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V) (Je : ℝ → V → AlmostComplexStructure V)
    {H : ℝ → V → ℝ} {B : Set V} (x : ω.periodicOrbitsIn H B) : Type _ :=
  (ω.floerPlaneSpace (K 0) (J 0) B (fun t ↦ x.val (-t)) ⊕
    ω.floerPlaneSpace (K 1) (J 1) B fun t ↦ x.val (-t)) ⊕
      ω.BrokenPlaneFamilySpace K J Je (Icc 0 1) x

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℝ → ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {B : Set F} {L : ℝ≥0} {O : Set ℝ}

attribute [local instance] InnerProductSpace.complexToReal

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hH : Periodic H 1) (hB : IsCompact B)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  {hHs : ContDiff ℝ 2 (uncurry H)}
  (hO : IsOpen O) (hIO : Icc 0 1 ⊆ O)
  (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K p w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ →
    J p (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ univ) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hreg : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ y u, ω.IsFloerPlane (K p) (J p) B y u →
    Surjective (ω.floerPlaneExtendedOperator K J p u))
  (hregBdry : ∀ p ∈ ({0, 1} : Set ℝ), ∀ y u, ω.IsFloerPlane (K p) (J p) B y u → Surjective
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))

/-- A regular path of data is regular over `[0, 1]` as a family: at the ends of the path the
extended operators are onto since the linearized operators are. -/
private theorem surjective_floerPlaneExtendedOperator_of_mem_Icc
    (hreg : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ y u, ω.IsFloerPlane (K p) (J p) B y u →
      Surjective (ω.floerPlaneExtendedOperator K J p u))
    (hregBdry : ∀ p ∈ ({0, 1} : Set ℝ), ∀ y u, ω.IsFloerPlane (K p) (J p) B y u → Surjective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    ∀ p ∈ Icc (0 : ℝ) 1, ∀ y u, ω.IsFloerPlane (K p) (J p) B y u →
      Surjective (ω.floerPlaneExtendedOperator K J p u) := fun p hp y u hu ↦ by
  by_cases h : p ∈ Ioo (0 : ℝ) 1
  · exact hreg p h y u hu
  · rw [floerPlaneExtendedOperator_def]
    exact ω.surjective_floerConformalSobolevExtendedOperator_of_surjective
      (hregBdry p (Icc_sdiff_Ioo_same (zero_le_one (α := ℝ)) ▸ ⟨hp, h⟩) y u hu)

include hω hH hB hnd hIO hKH hJeq hJc hKs hKt hJ hregBdry hregEnd

/-- For the data at an end of the path, the Floer planes whose output has degree `dim_ℂ F` are
finite in number. -/
private theorem finite_floerPlaneSpace_of_mem_pair {p : ℝ} (hp : p ∈ ({0, 1} : Set ℝ))
    {x : ω.periodicOrbitsIn H B} (hx : floerDegree hHs x = Module.finrank ℂ F) :
    Finite (ω.floerPlaneSpace (K p) (J p) B fun t ↦ x.val (-t)) := by
  have hp' : p ∈ O := hIO (by obtain rfl | rfl := hp <;> simp)
  exact finite_floerPlaneSpace_of_floerDegree_eq hω (hKH p hp') hH hB (hJeq p hp') hL hnd
    (hJc p hp') (hKs.contDiff_slice hp') (hKt.contDiff_slice hp') (hJ.contDiff_slice hp')
    (hregBdry p hp) hregEnd hx

include hO hreg

/-- **Finiteness of the boundary points of a path.** Let `(K_p, J_p)` be a family of data over an
open set `O ⊇ [0, 1]` of real parameters which satisfies the assumptions of
`TauCeti.SymplecticForm.finite_floerPlaneFamilySpace_of_floerDegree_eq` on the data and on `B`.
Suppose that the path is regular: the linearized operator of every Floer plane in `B` for the data
at `p = 0` or `p = 1` is surjective (`hregBdry`), and so are the extended operator at every Floer
plane in `B` for the data at a parameter `0 < p < 1` (`hreg`) and the linearized operator of every
nonstationary connecting trajectory in `B` for `(H, J_e)` (`hregEnd`). If `deg x = dim_ℂ F`, then
the path has only finitely many boundary points in `B` with output `x`. -/
theorem finite_planeHomotopyBoundary {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x = Module.finrank ℂ F) :
    Finite (ω.PlaneHomotopyBoundary K J Je x) := by
  have h₀ := finite_floerPlaneSpace_of_mem_pair hω hH hB hL hnd hIO hKH hJeq hJc hKs hKt hJ
    hregBdry hregEnd (p := 0) (by simp) hx
  have h₁ := finite_floerPlaneSpace_of_mem_pair hω hH hB hL hnd hIO hKH hJeq hJc hKs hKt hJ
    hregBdry hregEnd (p := 1) (by simp) hx
  have h₂ := finite_brokenPlaneFamilySpace hω hH hB hL hnd hO hKH hJeq hJc hKs hKt hJ isCompact_Icc
    hIO (surjective_floerPlaneExtendedOperator_of_mem_Icc hreg hregBdry) hregEnd (x := x)
    (by rw [hx, Module.finrank_self, Nat.cast_one])
  infer_instance

variable [Fintype (ω.periodicOrbitsIn H B)]

/-- **The failure of the homotopy equation counts boundary points.** For a regular path as in
`TauCeti.SymplecticForm.finite_planeHomotopyBoundary`, let `m_0` and `m_1` be the unit chains of the
data at `p = 0` and `p = 1`, let `h` be the chain of the path and let `M` be the matrix of the Floer
differential of `(H, J_e)`. If `deg x = dim_ℂ F`, the coefficient at `x` of `m_0 + m_1 + M *ᵥ h` is
the number modulo two of boundary points of the path in `B` with output `x`. -/
theorem planeUnitChain_add_add_floerMatrix_mulVec_apply {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x = Module.finrank ℂ F) :
    (ω.planeUnitChain (K 0) (J 0) B hHs + ω.planeUnitChain (K 1) (J 1) B hHs +
      ω.floerMatrix Je B hHs *ᵥ ω.planeFamilyUnitChain K J B (Icc 0 1) hHs) x =
      (Nat.card (ω.PlaneHomotopyBoundary K J Je x) : ZMod 2) := by
  have hx' : floerDegree hHs x + 1 = Module.finrank ℂ F + Module.finrank ℝ ℝ := by
    rw [hx, Module.finrank_self, Nat.cast_one]
  have h₀ := finite_floerPlaneSpace_of_mem_pair hω hH hB hL hnd hIO hKH hJeq hJc hKs hKt hJ
    hregBdry hregEnd (p := 0) (by simp) hx
  have h₁ := finite_floerPlaneSpace_of_mem_pair hω hH hB hL hnd hIO hKH hJeq hJc hKs hKt hJ
    hregBdry hregEnd (p := 1) (by simp) hx
  have h₂ := finite_brokenPlaneFamilySpace hω hH hB hL hnd hO hKH hJeq hJc hKs hKt hJ isCompact_Icc
    hIO (surjective_floerPlaneExtendedOperator_of_mem_Icc hreg hregBdry) hregEnd hx'
  rw [Pi.add_apply, Pi.add_apply, planeUnitChain_apply_of_floerDegree_eq_finrank hx,
    planeUnitChain_apply_of_floerDegree_eq_finrank hx,
    floerMatrix_mulVec_planeFamilyUnitChain_apply hω hH hB hL hnd hO hKH hJeq hJc hKs hKt hJ
      isCompact_Icc hIO (surjective_floerPlaneExtendedOperator_of_mem_Icc hreg hregBdry) hregEnd
      hx',
    Nat.card_sum, Nat.card_sum, Nat.cast_add, Nat.cast_add]

/-- **The homotopy equation between two unit chains reduces to a parity of boundary points.** For a
regular path as in `TauCeti.SymplecticForm.finite_planeHomotopyBoundary`, let `m_0` and `m_1` be the
unit chains of the data at `p = 0` and `p = 1`, let `h` be the chain of the path and let `M` be the
matrix of the Floer differential of `(H, J_e)`. Then `m_0 + m_1 = M *ᵥ h` if and only if, for every
orbit `x` in `B` with `deg x = dim_ℂ F`, the number of boundary points of the path in `B` with
output `x` is even. For an arbitrary compact set `B` these numbers need not be even, since solutions
may leave `B`. -/
theorem planeUnitChain_add_eq_floerMatrix_mulVec_iff :
    ω.planeUnitChain (K 0) (J 0) B hHs + ω.planeUnitChain (K 1) (J 1) B hHs =
        ω.floerMatrix Je B hHs *ᵥ ω.planeFamilyUnitChain K J B (Icc 0 1) hHs ↔
      ∀ x : ω.periodicOrbitsIn H B, floerDegree hHs x = Module.finrank ℂ F →
        Even (Nat.card (ω.PlaneHomotopyBoundary K J Je x)) := by
  have hcount {x} (hx : floerDegree hHs x = Module.finrank ℂ F) :=
    planeUnitChain_add_add_floerMatrix_mulVec_apply hω hH hB hL hnd hO hIO hKH hJeq hJc hKs hKt hJ
      hreg hregBdry hregEnd hx
  simp_rw [← ZMod.natCast_eq_zero_iff_even]
  rw [← sub_eq_zero, ZModModule.sub_eq_add]
  refine ⟨fun h0 x hx ↦ by rw [← hcount hx, h0, Pi.zero_apply], fun h0 ↦ funext fun x ↦ ?_⟩
  by_cases hx : floerDegree hHs x = Module.finrank ℂ F
  · rw [hcount hx, h0 x hx, Pi.zero_apply]
  · -- All three chains have degree `n`: the differential lowers the degree `n + 1` of `h` by one.
    rw [Pi.add_apply, Pi.add_apply, planeUnitChain_apply_of_floerDegree_ne_finrank hx,
      planeUnitChain_apply_of_floerDegree_ne_finrank hx, add_zero, zero_add, mulVec_apply_eq_sum,
      Pi.zero_apply]
    refine Finset.sum_eq_zero fun y _ ↦ by_contra fun hne ↦ hx ?_
    have h₁ := floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hne)
    have h₂ := floerDegree_eq_finrank_of_planeFamilyUnitChain_ne_zero (right_ne_zero_of_mul hne)
    rw [Module.finrank_self] at h₂
    omega

end TauCeti.SymplecticForm
