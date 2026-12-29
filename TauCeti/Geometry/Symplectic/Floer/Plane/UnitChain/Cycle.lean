/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Output
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift

/-!
# When the mod-two unit chain is a cycle

Let `F` be a complex inner product space of finite complex dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. Let `H` be a one-periodic Hamiltonian whose one-periodic orbits in a compact set
`B` are nondegenerate. On the plane, let `K` be a smooth perturbation and `J(z, x)` smooth almost
complex structures, compatible with `ω`, which far out on the end of the negative PSS plane are
`H(t) dt` and `J_e(t, x)`; for instance, `K` is the perturbation of the negative PSS plane given by
`H`. This file studies the unit chain `TauCeti.SymplecticForm.pssUnitChain`, which counts the
negative PSS planes in `B` by their ends, for *regular* data: the linearized operators of these
planes, and of the nonstationary connecting trajectories of `(H, J_e)` in `B`, are surjective.

* **Index.** The linearized operator along a negative PSS plane with end `x` is Fredholm of index
  `n - CZ(H, x)`
  (`isFredholm_and_index_eq_finrank_sub_orbitConleyZehnderIndex_of_mem_negativePSSPlanes`, in the
  namespace `TauCeti.SymplecticForm`). So for regular data the planes end at orbits of degree at
  most `n`, and finitely many end at each orbit of degree `n`.
* **Boundary.** The matrix `M` of the Floer differential, `TauCeti.SymplecticForm.floerMatrix`, has
  at `(x, y)` the number of connecting trajectories from `x` to `y`. On chains it acts by `c ↦ M c`,
  which lowers the degree by one: this is the homological differential, dual to `c ↦ c M`. A plane
  with output end `y` and a trajectory from `x` to `y` are glued to a plane with end `x`. So the
  value of `M c` at an orbit `x` of degree `n - 1` is the number of once-broken planes with end `x`
  (`TauCeti.SymplecticForm.floerMatrix_mulVec_pssUnitChain_apply`), which are finite in number
  (`TauCeti.SymplecticForm.finite_brokenPlaneSpace`).
* **The cycle condition.** Hence the unit chain is a cycle exactly when all these numbers are even
  (`TauCeti.SymplecticForm.floerMatrix_mulVec_pssUnitChain_eq_zero_iff`). That they are even when
  `B` satisfies an a priori bound is a statement about the ends of the one-dimensional spaces of
  planes with end `x`, and is not proved here. For an arbitrary compact set `B` planes may leave
  `B`, and the numbers need not be even.

## Main definitions

* `TauCeti.SymplecticForm.BrokenPlaneSpace`: the space of once-broken planes with a given end.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `isFredholm_and_index_eq_finrank_sub_orbitConleyZehnderIndex_of_mem_negativePSSPlanes`: the index
  of a negative PSS plane.
* `finite_negativePSSPlanes_of_floerDegree_eq`: finiteness of the sets counted by the unit chain.
* `finite_brokenPlaneSpace`: finiteness of the set of once-broken planes of index one.
* `floerMatrix_mulVec_pssUnitChain_apply`: the boundary of the unit chain.
* `floerMatrix_mulVec_pssUnitChain_eq_zero_iff`: the cycle condition as a parity.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes, their index and their ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the Floer complex.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- The space of **once-broken Floer planes** in `B` with output `x`. An element consists of an
orbit `y ≠ x` of `H` in `B`, the class modulo translation of a connecting trajectory of `(H, J_e)`
from `x` to `y`, and a Floer plane of `(K, J)` with output `y`. Trajectories go from the orbit at
`s = -∞` to the orbit at `s = +∞`. The orbit `y = x` is excluded since the stationary cylinder over
`x` connects it to itself. -/
abbrev BrokenPlaneSpace (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (Je : ℝ → V → AlmostComplexStructure V)
    {H : ℝ → V → ℝ} {B : Set V} (x : ω.periodicOrbitsIn H B) : Type _ :=
  Σ y : {y : ω.periodicOrbitsIn H B // y ≠ x},
    ω.ConnectingModuliSpace H Je B x y.val × ω.floerPlaneSpace K J B fun t ↦ y.val.val (-t)

/-- **The degree of the boundary of the unit chain.** The chain `M c`, for the matrix `M` of the
Floer differential and the unit chain `c`, vanishes at the orbits `z` with `deg z + 1 ≠ n`, for `n`
half the dimension of `V`. No regularity of the data is needed. -/
theorem floerMatrix_mulVec_pssUnitChain_apply_of_ne
    [Fintype (ω.periodicOrbitsIn H B)] {hH : ContDiff ℝ 2 (uncurry H)}
    {z : ω.periodicOrbitsIn H B}
    (hz : floerDegree hH z + 1 ≠ (Module.finrank ℝ V / 2 : ℕ)) :
    (ω.floerMatrix Je B hH *ᵥ ω.pssUnitChain K J B hH) z = 0 := by
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ ↦ by_contra fun hne ↦ hz ?_
  rw [← floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hne),
    floerDegree_eq_of_pssUnitChain_ne_zero (right_ne_zero_of_mul hne)]

end Defs

section Regular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {B : Set F}
  {L : ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hH : Periodic H 1) (hB : IsCompact B)
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJc : ∀ z x, ω.Compatible (J z x))
  {hHs : ContDiff ℝ 2 (uncurry H)}

/-- At an orbit of degree `dim_ℂ F`, the coefficient of the unit chain is the number of negative PSS
planes ending there, modulo two. -/
theorem pssUnitChain_apply_of_floerDegree_eq_finrank {x : ω.periodicOrbitsIn H B}
    (h : floerDegree hHs x = Module.finrank ℂ F) :
    ω.pssUnitChain K J B hHs x = ((ω.negativePSSPlanes K J H B x).ncard : ZMod 2) :=
  pssUnitChain_apply_of_floerDegree_eq <| by
    rw [h, finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]

/-- The coefficient of the unit chain vanishes at the orbits of degree other than `dim_ℂ F`. -/
theorem pssUnitChain_apply_of_floerDegree_ne_finrank {x : ω.periodicOrbitsIn H B}
    (h : floerDegree hHs x ≠ Module.finrank ℂ F) : ω.pssUnitChain K J B hHs x = 0 :=
  pssUnitChain_apply_of_floerDegree_ne <| by
    rwa [finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]

/-- **The unit chain has degree `dim_ℂ F`.** -/
theorem floerDegree_eq_finrank_of_pssUnitChain_ne_zero {x : ω.periodicOrbitsIn H B}
    (h : ω.pssUnitChain K J B hHs x ≠ 0) : floerDegree hHs x = Module.finrank ℂ F :=
  not_imp_comm.1 pssUnitChain_apply_of_floerDegree_ne_finrank h

include hω hKH hH hB hJeq hnd hJc

/-- **The index of a negative PSS plane.** Let `F` be a finite-dimensional complex inner product
space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `H` be a one-periodic Hamiltonian with globally
Lipschitz suspended vector field whose one-periodic orbits in a compact set `B` are nondegenerate.
Let `K` be a `C⁴` perturbation and `J(z, x)` be `C³` almost complex structures, compatible with `ω`,
which on the part `s ≤ -T₀` of the end are `H(t) dt` and `J_e(t, x)`. Then the linearized operator
`D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` along a negative PSS plane `u` in `B` with end `x` is Fredholm, of
index `dim_ℂ F - CZ(H, x)`. For an orbit `x`, the index is expressed by the integer degree of `x` in
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`. -/
theorem isFredholm_and_index_eq_finrank_sub_orbitConleyZehnderIndex_of_mem_negativePSSPlanes
    (hHs : ContDiff ℝ 2 (uncurry H))
    (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {x : ℝ → F} (hx : Continuous x) {u : ℝ × ℝ → F} (hu : u ∈ ω.negativePSSPlanes K J H B x) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
    ((ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index : ℝ) =
      Module.finrank ℂ F - ω.orbitConleyZehnderIndex hHs hx := by
  have hxp := periodic_of_mem_negativePSSPlanes hu
  obtain ⟨⟨E, hE⟩, hux⟩ := mem_negativePSSPlanes_iff_exists_mem_floerPlanes.1 hu
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  -- On the end of the positive plane, `K` is `-H(-t) dt`.
  have h := isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes
    (Je := fun t ↦ Je (-t)) hω (eq_smul_endAngularForm_positive_of_negative hKH) hH'
    hHs.uncurry_neg_comp_neg hB
    (fun _ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ) hL'
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH hnd)
    hKs hKt hJ hJc hE (hx.comp continuous_neg)
    (tendstoUniformly_comp_realChart_negative_iff.1 hux).tendsto_at
  rwa [ω.orbitConleyZehnderIndex_comp_neg hHs hH hx hxp, ← sub_eq_add_neg] at h

/-- **Regular negative PSS planes end at orbits of degree at most `n`.** Under the hypotheses of the
index theorem above, if the linearized operator along a negative PSS plane `u` in `B` ending at the
orbit `x` is surjective, the degree of `x` is at most the complex dimension of `F`: the difference
is the index of the operator, which is the dimension of its kernel. -/
theorem floerDegree_le_finrank_of_mem_negativePSSPlanes
    (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {x : ω.periodicOrbitsIn H B} {u : ℝ × ℝ → F} (hu : u ∈ ω.negativePSSPlanes K J H B x)
    (hsurj : Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    floerDegree hHs x ≤ Module.finrank ℂ F :=
  floerDegree_le_finrank_of_isFloerPlane_comp_neg hω hKH hH hB hJeq hL hnd hJc hKs hKt hJ
    (isFloerPlane_of_mem_negativePSSPlanes hu) hsurj

variable
  (hreg : ∀ y u, ω.IsFloerPlane K J B y u → Surjective
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))

include hKs hKt hJ hreg hregEnd

/-- **The unit chain counts finite sets.** Suppose that the linearized operators of the Floer planes
in `B` are surjective (`hreg`), and so are those of the nonstationary connecting trajectories in `B`
of `(H, J_e)` (`hregEnd`). Then there are finitely many negative PSS planes in `B` ending at an
orbit of degree equal to the complex dimension of `F`. No energy bound is needed. -/
theorem finite_negativePSSPlanes_of_floerDegree_eq {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x = Module.finrank ℂ F) :
    (ω.negativePSSPlanes K J H B x).Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  rw [← image_coe_floerPlaneSpace_eq_negativePSSPlanes hKH hH hB (fun z y _ ↦ (hJc z y).tames) hJeq
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))]
  have := finite_floerPlaneSpace_of_floerDegree_eq hω hKH hH hB hJeq hL hnd hJc hKs hKt hJ hreg
    hregEnd hx
  exact (toFinite _).image _

/-- For regular data and an orbit `x` of degree `n - 1`, the planes broken at an orbit `y ≠ x` are
finite in number, and the product of the entry of the Floer matrix at `(x, y)` and the coefficient
of the unit chain at `y` counts them. -/
private theorem finite_and_floerMatrix_mul_pssUnitChain {x y : ω.periodicOrbitsIn H B}
    (hyx : y ≠ x) (hx : floerDegree hHs x + 1 = Module.finrank ℂ F) :
    Finite (ω.ConnectingModuliSpace H Je B x y ×
        ω.floerPlaneSpace K J B fun t ↦ y.val (-t)) ∧
      ω.floerMatrix Je B hHs x y * ω.pssUnitChain K J B hHs y =
        (Nat.card (ω.ConnectingModuliSpace H Je B x y ×
          ω.floerPlaneSpace K J B fun t ↦ y.val (-t)) : ZMod 2) := by
  obtain ⟨hHt, hJe, hJp, hJec⟩ :=
    contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ hJc
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  by_cases hy : floerDegree hHs y = Module.finrank ℂ F
  · have := finite_floerPlaneSpace_of_floerDegree_eq hω hKH hH hB hJeq hL hnd hJc hKs hKt hJ hreg
      hregEnd hy
    have := finite_connectingModuliSpace_of_floerDegree_eq_add_one (hH₂ := hHs) hω hH hJp hJec hL
      hnd hregEnd hB hHt hJe (hy.trans hx.symm)
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_eq (hy.trans hx.symm),
        pssUnitChain_apply_of_floerDegree_eq_finrank hy,
        ncard_negativePSSPlanes hKH hH hB (fun z y _ ↦ (hJc z y).tames) hJeq
          (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2))),
        Nat.card_prod, Nat.cast_mul]⟩
  · -- Otherwise there is no trajectory from `x` to `y` or no plane with output `y`.
    have : IsEmpty (ω.ConnectingModuliSpace H Je B x y ×
        ω.floerPlaneSpace K J B fun t ↦ y.val (-t)) := by
      refine ⟨fun p ↦ hy ?_⟩
      have : Nonempty (ω.ConnectingModuliSpace H Je B x y) := ⟨p.1⟩
      have h₁ := floerDegree_add_one_le (hH₂ := hHs) hω hH hJp hJec hL hnd hregEnd
        (hHt.of_le (by simp)) (hJe.of_le (by simp)) hyx.symm
      have h₂ := floerDegree_le_finrank_of_isFloerPlane_comp_neg (hHs := hHs) hω hKH hH hB hJeq hL
        hnd hJc (hKs.of_le (hle (n := 4))) (hKt.of_le (hle (n := 4))) (hJ.of_le (hle (n := 3)))
        (isFloerPlane_val p.2) (hreg _ _ (isFloerPlane_val p.2))
      omega
    exact ⟨inferInstance, by
      rw [pssUnitChain_apply_of_floerDegree_ne_finrank hy, mul_zero, Nat.card_of_isEmpty,
        Nat.cast_zero]⟩

/-- **Finiteness of the once-broken planes of index one.** For regular data as in
`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`, if `deg x + 1 = dim_ℂ F`, then
there are only finitely many once-broken Floer planes in `B` with output `x`. -/
theorem finite_brokenPlaneSpace {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F) :
    Finite (ω.BrokenPlaneSpace K J Je x) := by
  have := (ω.finite_periodicOrbitsIn hL hB hnd).to_subtype
  have (y : {y : ω.periodicOrbitsIn H B // y ≠ x}) :=
    (finite_and_floerMatrix_mul_pssUnitChain hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg hregEnd
      y.property hx).1
  infer_instance

variable [Fintype (ω.periodicOrbitsIn H B)]

/-- **The differential of the unit chain counts once-broken planes.** For regular data as in
`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`, if `deg x + 1 = dim_ℂ F`, then
the coefficient at `x` of the Floer differential of the unit chain is the number modulo two of
once-broken Floer planes in `B` with output `x`. -/
theorem floerMatrix_mulVec_pssUnitChain_apply {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F) :
    (ω.floerMatrix Je B hHs *ᵥ ω.pssUnitChain K J B hHs) x =
      (Nat.card (ω.BrokenPlaneSpace K J Je x) : ZMod 2) := by
  classical
  have h (y : {y : ω.periodicOrbitsIn H B // y ≠ x}) :=
    finite_and_floerMatrix_mul_pssUnitChain hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg hregEnd
      y.property hx
  have := fun y ↦ (h y).1
  -- The term with `y = x` vanishes, since a diagonal entry of the Floer matrix does.
  rw [mulVec_apply_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ x, floerMatrix_apply_self, zero_mul,
    zero_add, Nat.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ ↦ (h y).2

/-- **The unit chain is a cycle exactly when once-broken planes are even in number.** For regular
data as in `TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`, the Floer differential
of the unit chain vanishes if and only if, for every orbit `x` in `B` with `deg x + 1 = dim_ℂ F`,
the number of once-broken Floer planes in `B` with output `x` is even. For an arbitrary compact set
`B` these numbers need not be even, since solutions may leave `B`; see
`TauCeti.SymplecticForm.pssUnitChain`. -/
theorem floerMatrix_mulVec_pssUnitChain_eq_zero_iff :
    ω.floerMatrix Je B hHs *ᵥ ω.pssUnitChain K J B hHs = 0 ↔
      ∀ x : ω.periodicOrbitsIn H B, floerDegree hHs x + 1 = Module.finrank ℂ F →
        Even (Nat.card (ω.BrokenPlaneSpace K J Je x)) := by
  have hcount {x} (h : floerDegree hHs x + 1 = Module.finrank ℂ F) :=
    floerMatrix_mulVec_pssUnitChain_apply hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg hregEnd h
  simp_rw [← ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h0 x h ↦ by rw [← hcount h, h0, Pi.zero_apply], fun h0 ↦ funext fun x ↦ ?_⟩
  by_cases h : floerDegree hHs x + 1 = Module.finrank ℂ F
  · rw [hcount h, h0 x h, Pi.zero_apply]
  · exact floerMatrix_mulVec_pssUnitChain_apply_of_ne (by
      rwa [finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos])

end Regular

end TauCeti.SymplecticForm
