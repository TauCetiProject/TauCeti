/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Index
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# When the mod-two unit chain is a cycle

Let `F` be a complex inner product space of finite complex dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. Let `H` be a smooth one-periodic Hamiltonian whose one-periodic orbits in a compact
set `B` are nondegenerate, and let `J(z, x)` be smooth almost complex structures on the plane,
compatible with `ω`, which far out on the end are `J_e(t, x)`. This file studies the unit chain
`TauCeti.SymplecticForm.pssUnitChain`, which counts the negative PSS planes in `B` by their ends,
when the linearized operators of these planes, and of the nonstationary connecting trajectories in
`B`, are surjective.

* **Index.** The linearized operator along a negative PSS plane with end `x` is Fredholm of index
  `n - CZ(H, x)`
  (`isFredholm_and_index_eq_finrank_sub_orbitConleyZehnderIndex_of_mem_negativePSSPlanes`, in the
  namespace `TauCeti.SymplecticForm`). So for regular data the planes end at orbits of degree at
  most `n`, and finitely many end at each orbit of degree `n`.
* **Boundary.** The matrix `M` of the Floer differential, `TauCeti.SymplecticForm.floerMatrix`, has
  at `(z, y)` the number of connecting trajectories from `z` to `y`. On chains it acts by `c ↦ M c`,
  which lowers the degree by one: this is the homological differential, dual to `c ↦ c M`. A plane
  with output end `y` and a trajectory from `z` to `y` are glued to a plane with end `z`. So the
  value of `M c` at an orbit `z` of degree `n - 1` is the number of once-broken planes with end `z`
  (`TauCeti.SymplecticForm.floerMatrix_mulVec_pssUnitChain_apply`).
* **The cycle condition.** Hence the unit chain is a cycle exactly when all these numbers are even
  (`TauCeti.SymplecticForm.floerMatrix_mulVec_pssUnitChain_eq_zero_iff`). For an arbitrary compact
  set `B` planes may leave `B`, and the numbers need not be even. When the planes and trajectories
  involved satisfy an a priori bound, the unit chain is a cycle
  (`TauCeti.SymplecticForm.floerMatrix_mulVec_pssUnitChain_eq_zero`, in
  `TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Gluing`).

The regularity of trajectories is assumed for the reversed data `(-H(-t), J_e(-t))`, as in
`TauCeti.SymplecticForm.finite_floerPlanes_perturbation_negative_of_orbitConleyZehnderIndex_eq`: the
end of the negative plane is read there as a positive end.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `isFredholm_and_index_eq_finrank_sub_orbitConleyZehnderIndex_of_mem_negativePSSPlanes`: the index
  of a negative PSS plane.
* `finite_negativePSSPlanes_of_floerDegree_eq`: finiteness of the sets counted by the unit chain.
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

open Filter Function Matrix Set Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {B : Set F}

/-- **The degree of the boundary of the unit chain.** The chain `M c`, for the matrix `M` of the
Floer differential and the unit chain `c`, vanishes at the orbits `z` with `deg z + 1 ≠ n`, for `n`
half the dimension of `V`. No regularity of the data is needed. -/
theorem floerMatrix_mulVec_pssUnitChain_apply_of_ne {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {H : ℝ → V → ℝ}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
    [Fintype (ω.periodicOrbitsIn H B)] {hH : ContDiff ℝ 2 (uncurry H)}
    {z : ω.periodicOrbitsIn H B}
    (hz : floerDegree hH z + 1 ≠ (Module.finrank ℝ V / 2 : ℕ)) :
    (ω.floerMatrix Je B hH *ᵥ ω.pssUnitChain J B hH) z = 0 := by
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ ↦ by_contra fun hne ↦ hz ?_
  rw [← floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hne),
    floerDegree_eq_of_pssUnitChain_ne_zero (right_ne_zero_of_mul hne)]

attribute [local instance] InnerProductSpace.complexToReal

/-- **The index of a negative PSS plane.** Let `F` be a finite-dimensional complex inner product
space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `H` be a one-periodic `C⁴` Hamiltonian with
globally Lipschitz suspended vector field whose one-periodic orbits in a compact set `B` are
nondegenerate, and let `J(z, x)` be `C³` almost complex structures, compatible with `ω`, which on
the part `s ≤ -T₀` of the end are `J_e(t, x)`. Then the linearized operator
`D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` along a negative PSS plane `u` in `B` with end `x` is Fredholm, of
index `dim_ℂ F - CZ(H, x)`. -/
theorem isFredholm_and_index_eq_finrank_sub_orbitConleyZehnderIndex_of_mem_negativePSSPlanes
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : Periodic H 1)
    (hHs : ContDiff ℝ 4 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hJ : ContDiff ℝ 3
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {x : ℝ → F} (hx : Continuous x) {u : ℝ × ℝ → F}
    (hu : u ∈ ω.negativePSSPlanes J H B x) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).IsFredholm ∧
    ((ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).index : ℝ) =
      Module.finrank ℂ F - ω.orbitConleyZehnderIndex (hHs.of_le (by norm_num)) hx := by
  have hxp := periodic_of_mem_negativePSSPlanes hu
  obtain ⟨⟨E, hE⟩, hux⟩ := mem_negativePSSPlanes_iff_exists_mem_floerPlanes.1 hu
  have hHs₂ : ContDiff ℝ 2 (uncurry H) := hHs.of_le (by norm_num)
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  -- The negative plane given by `H` is the positive one given by `-H(-t)`.
  have h := isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes
    (T₀ := max T₀ 2) (Je := fun t ↦ Je (-t)) hω
    (fun w x _ hw ↦ perturbation_negative_eq_smul_endAngularForm_positive
      ((le_max_right _ _).trans hw) x) hH' hHs₂.uncurry_neg_comp_neg hB
    (fun ζ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq
      ((le_max_left _ _).trans hζ)) hL'
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs₂ hH hnd)
    (contDiff_uncurry_perturbation (n := 4) hH hHs 1)
    (contDiff_uncurry_perturbation (n := 4) hH hHs Complex.I) hJ hJc hE
    (hx.comp continuous_neg) (tendstoUniformly_comp_realChart_negative_iff.1 hux).tendsto_at
  rwa [ω.orbitConleyZehnderIndex_comp_neg hHs₂ hH hx hxp, ← sub_eq_add_neg] at h

/-- **Regular negative PSS planes end at orbits of degree at most `n`.** Under the hypotheses of the
index theorem above, if the linearized operator along a negative PSS plane `u` in `B` ending at the
orbit `x` is surjective, the degree of `x` is at most the complex dimension of `F`: the difference
is the index of the operator, which is the dimension of its kernel. -/
theorem floerDegree_le_finrank_of_mem_negativePSSPlanes (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hJ : ContDiff ℝ 3
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {hH₂ : ContDiff ℝ 2 (uncurry H)}
    {x : ω.periodicOrbitsIn H B} {u : ℝ × ℝ → F} (hu : u ∈ ω.negativePSSPlanes J H B x)
    (hsurj : Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    floerDegree hH₂ x ≤ Module.finrank ℂ F := by
  have hind :=
    (isFredholm_and_index_eq_finrank_sub_orbitConleyZehnderIndex_of_mem_negativePSSPlanes hω hH
      hHs hB hJeq hL hnd hJ hJc (periodicOrbitsIn.continuous x) hu).2
  rw [ContinuousLinearMap.index_of_surjective _ hsurj, Int.cast_natCast,
    ← intCast_floerDegree hH₂ hL x (hnd _ (periodicOrbitsIn.periodic x)
      (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x))] at hind
  have h : (0 : ℝ) ≤ Module.finrank ℂ F - floerDegree hH₂ x := hind ▸ Nat.cast_nonneg _
  exact_mod_cast sub_nonneg.1 h

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : Periodic H 1)
  (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hB : IsCompact B)
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJc : ∀ z x, ω.Compatible (J z x))
  (hreg : ∀ x : ω.periodicOrbitsIn H B, ∀ u ∈ ω.negativePSSPlanes J H B x,
    Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregEnd : ∀ y₀ y₁ v,
    ω.IsConnectingTrajectory (fun t x ↦ -H (-t) x) (fun t ↦ Je (-t)) B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) →
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w x ↦ -H (-w.2) x) v))
  {hH₂ : ContDiff ℝ 2 (uncurry H)}

include hω hH hHs hB hJeq hnd hJ hJc hreg hregEnd in
/-- **The unit chain counts finite sets.** Suppose that the linearized operators of the negative PSS
planes in `B` are surjective (`hreg`), and so are those of the nonstationary connecting trajectories
in `B` for the reversed data `(-H(-t, x), J_e(-t, x))` (`hregEnd`), which are the maps
`(s, t) ↦ v(-s, -t)` for the connecting trajectories `v` of `(H, J_e)`. Then there are finitely many
negative PSS planes in `B` ending at an orbit of degree equal to the complex dimension of `F`. No
energy bound is needed, since `H` is bounded on the compact set `[0, 1] × B`. -/
theorem finite_negativePSSPlanes_of_floerDegree_eq {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hH₂ x = Module.finrank ℂ F) :
    (ω.negativePSSPlanes J H B x).Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hindex := intCast_floerDegree hH₂ hL x (hnd _ (periodicOrbitsIn.periodic x)
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x))
  rw [hx, Int.cast_natCast] at hindex
  -- On the compact set `B` the Hamiltonian is bounded, and so is the energy.
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn
    (f := uncurry H) (s := Icc (0 : ℝ) 1 ×ˢ B) hHs.continuous.continuousOn
  refine (finite_floerPlanes_perturbation_negative_of_orbitConleyZehnderIndex_eq hω hH hHs hB hJeq
    hL hnd hJ hJc (E := (∫ _ in (0 : ℝ)..1, C) - ω.hamiltonianAction H x) (fun b u hu ↦ ?_) hregEnd
    (periodicOrbitsIn.hasDerivAt x) hindex.symm).subset fun u hu ↦ ⟨mem_floerPlanes.2 ?_,
      (mem_negativePSSPlanes_iff_exists_mem_floerPlanes.1 hu).2⟩
  · obtain ⟨y, hy⟩ := exists_mem_negativePSSPlanes_of_floer_plane hH hHs hB hJeq
      (fun t y _ ↦ by rw [← hJeq (-T₀, t) le_rfl]; exact (hJc _ y).tames)
      hL hnd hJ (contDiff_one_of_mem_floerPlanes hu) (apply_mem_of_mem_floerPlanes hu)
      (isComplexLinearMap_of_mem_floerPlanes hu) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (lintegral_floerEnergyDensity_le_of_mem_floerPlanes hu))
    exact hreg y u hy
  · obtain ⟨⟨E, hE⟩, -⟩ := mem_negativePSSPlanes_iff_exists_mem_floerPlanes.1 hu
    exact ⟨contDiff_one_of_mem_floerPlanes hE, apply_mem_of_mem_floerPlanes hE,
      isComplexLinearMap_of_mem_floerPlanes hE,
      lintegral_floerEnergyDensity_le_of_mem_negativePSSPlanes hH (hHs.of_le (hle (n := 3)))
        (hJ.of_le (hle (n := 2))) (fun z y _ ↦ (hJc z y).tames) intervalIntegrable_const
        (fun t ht y hy ↦ (le_abs_self _).trans (hC (t, y) ⟨ht, hy⟩)) hu,
      tendsto_hamiltonianAction_of_mem_floerPlanes hE⟩

include hω hH hJeq hnd hJ hJc hregEnd hHs in
/-- The degree increases by at least one along the connecting trajectories of `(H, J_e)` between
different orbits, when the trajectories of the reversed data are regular. This is
`TauCeti.SymplecticForm.IsConnectingTrajectory.orbitConleyZehnderIndex_add_one_le` for the reflected
trajectory. -/
private theorem floerDegree_add_one_le_of_reversed {x y : ω.periodicOrbitsIn H B} (hxy : x ≠ y)
    [Nonempty (ω.ConnectingModuliSpace H Je B x y)] :
    floerDegree hH₂ x + 1 ≤ floerDegree hH₂ y := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨⟨u⟩⟩ := ‹Nonempty (ω.ConnectingModuliSpace H Je B x y)›
  have hu := (isConnectingTrajectory_val u).comp_neg hH
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hH₂ hH
    hnd
  have hneg (w : ω.periodicOrbitsIn H B) (t : ℝ) :=
    ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_reverse
      (H := fun t y ↦ -H (-t) y) (by simpa using periodicOrbitsIn.hasDerivAt w) t
  have hndw (w : ω.periodicOrbitsIn H B) := hnd' _
    (Periodic.comp_neg (periodicOrbitsIn.periodic w)) (hneg w)
    fun t ↦ periodicOrbitsIn.apply_mem w (-t)
  have hns := hu.exists_apply_ne_apply_zero fun h ↦ hxy <| Subtype.ext <| funext fun t ↦ by
    simpa using (congrFun h (-t)).symm
  -- The reversed structures `J_e(-t)` are those on the end of the plane read as a positive end.
  have hJeq' (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :
      J (realChart positive.cylindricalEndLift ζ) = Je (-ζ.2) :=
    apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ
  have h := hu.orbitConleyZehnderIndex_add_one_le hns hω
    (hHs.of_le (hle (n := 3))).uncurry_neg_comp_neg hH'
    (contDiff_uncurry_endStructure_of_eq (Je := fun t ↦ Je (-t)) (fun ζ hζ ↦ hJeq' ζ hζ.le)
      (hJ.of_le (hle (n := 2)))) (periodic_endStructure_of_eq hJeq')
    (fun t y ↦ compatible_endStructure_of_eq (Je := fun t ↦ Je (-t)) (hJc · y) hJeq' t) hL'
    (hneg y) (hndw y) (hneg x) (hndw x) (hregEnd _ _ _ hu hns)
  have hrev (w : ω.periodicOrbitsIn H B) := (ω.orbitConleyZehnderIndex_comp_neg hH₂ hH
    (periodicOrbitsIn.continuous w) (periodicOrbitsIn.periodic w)).trans <| congrArg Neg.neg
      (intCast_floerDegree hH₂ hL w (hnd _ (periodicOrbitsIn.periodic w)
        (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w))).symm
  have h' : -(floerDegree hH₂ y : ℝ) + 1 ≤ -(floerDegree hH₂ x : ℝ) := by
    rw [← hrev x, ← hrev y]
    exact h
  have h'' : -floerDegree hH₂ y + 1 ≤ -floerDegree hH₂ x := mod_cast h'
  omega

variable {z : ω.periodicOrbitsIn H B}

include hω hH hHs hB hJeq hnd hJ hJc hreg hregEnd in
/-- **The boundary of the unit chain counts broken planes.** For regular data, as in
`TauCeti.SymplecticForm.finite_negativePSSPlanes_of_floerDegree_eq`, let `z` be an orbit in `B` of
degree `n - 1`, for `n` the complex dimension of `F`. The boundary `M c` of the unit chain `c`, for
the matrix `M` of the Floer differential, takes at `z` the value modulo two of the number of
once-broken negative planes in `B` with end `z`: the sum, over the orbits `y` in `B` different from
`z`, of the numbers of pairs of a connecting trajectory from `z` to `y`, up to translation, and a
negative PSS plane ending at `y`. The orbit `y = z` is excluded, since the stationary cylinder over
`z` connects it to itself. -/
theorem floerMatrix_mulVec_pssUnitChain_apply [Fintype (ω.periodicOrbitsIn H B)]
    [DecidableEq (ω.periodicOrbitsIn H B)] (hz : floerDegree hH₂ z + 1 = Module.finrank ℂ F) :
    (ω.floerMatrix Je B hH₂ *ᵥ ω.pssUnitChain J B hH₂) z =
      ((∑ y with y ≠ z, Nat.card (ω.ConnectingModuliSpace H Je B z y) *
        (ω.negativePSSPlanes J H B y).ncard : ℕ) : ZMod 2) := by
  have hfin : Module.finrank ℝ F / 2 = Module.finrank ℂ F := by
    rw [finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]
  rw [mulVec, dotProduct, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hyz : y = z
  · simp [hyz]
  rw [ite_eq_left hyz, Nat.cast_mul]
  by_cases hy : floerDegree hH₂ y = Module.finrank ℂ F
  · rw [floerMatrix_apply_of_floerDegree_eq (hy.trans hz.symm),
      pssUnitChain_apply_of_floerDegree_eq (by rw [hy, hfin])]
  · rw [pssUnitChain_apply_of_floerDegree_ne (by rwa [hfin]), mul_zero]
    -- Otherwise there are no trajectories or no planes.
    rcases isEmpty_or_nonempty (ω.ConnectingModuliSpace H Je B z y) with _ | _
    · simp
    rcases (ω.negativePSSPlanes J H B y).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · simp [h]
    have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
    have h₁ := floerDegree_add_one_le_of_reversed (hH₂ := hH₂) hω hH hHs hJeq hL hnd hJ hJc
      hregEnd (Ne.symm hyz)
    have h₂ := floerDegree_le_finrank_of_mem_negativePSSPlanes (hH₂ := hH₂) hω hH
      (hHs.of_le (hle (n := 4))) hB hJeq hL hnd (hJ.of_le (hle (n := 3))) hJc hu (hreg y u hu)
    omega

include hω hH hHs hB hJeq hnd hJ hJc hreg hregEnd in
/-- **The cycle condition reduces to a parity of broken planes.** For regular data, the unit chain
is a cycle, `M c = 0`, exactly when for every orbit `z` in `B` of degree one less than the complex
dimension of `F` the number of once-broken negative PSS planes in `B` with end `z` is even. For an
arbitrary compact set `B` these numbers need not be even, since planes may leave `B`; see
`TauCeti.SymplecticForm.pssUnitChain`. -/
theorem floerMatrix_mulVec_pssUnitChain_eq_zero_iff [Fintype (ω.periodicOrbitsIn H B)]
    [DecidableEq (ω.periodicOrbitsIn H B)] :
    ω.floerMatrix Je B hH₂ *ᵥ ω.pssUnitChain J B hH₂ = 0 ↔
      ∀ z : ω.periodicOrbitsIn H B, floerDegree hH₂ z + 1 = Module.finrank ℂ F →
        Even (∑ y with y ≠ z, Nat.card (ω.ConnectingModuliSpace H Je B z y) *
          (ω.negativePSSPlanes J H B y).ncard) := by
  simp_rw [← ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h0 z hz ↦ ?_, fun h0 ↦ funext fun z ↦ ?_⟩
  · rw [← floerMatrix_mulVec_pssUnitChain_apply hω hH hHs hB hJeq hL hnd hJ hJc hreg hregEnd hz,
      h0, Pi.zero_apply]
  · by_cases hz : floerDegree hH₂ z + 1 = Module.finrank ℂ F
    · rw [floerMatrix_mulVec_pssUnitChain_apply hω hH hHs hB hJeq hL hnd hJ hJc hreg hregEnd hz,
        h0 z hz, Pi.zero_apply]
    · exact floerMatrix_mulVec_pssUnitChain_apply_of_ne (by
        rwa [finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos])

end TauCeti.SymplecticForm
