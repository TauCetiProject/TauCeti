/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Plane.EnergyBound
import TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Sobolev.Reflection
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The mod-two unit chain of Floer homology in a symplectic vector space

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. On the plane `ℂ`, fix a perturbation `K` which is `H(t) dt` far out on the end, in
the end lift `φ(s, t) = exp (-2π (s + i t))` of the negative PSS plane, for a one-periodic
Hamiltonian `H`, compatible almost complex structures `J(z, x)` which far out on the end are
`J_e(t, x)`, and a compact set `B` in which all one-periodic orbits of `H` are nondegenerate. The
end is an output: its longitudinal coordinate `s` goes to `-∞`. This file counts, modulo two, the
solutions `u : ℂ → F` in `B` of the Floer equation `(du - X_K)^{0,1} = 0` whose loops along the end
converge to an orbit `x`, organises the counts into a chain on the orbits of `H`, the *unit chain*,
and proves what they give without a gluing theorem. The data are called *regular* below if the
linearized operators of all these solutions, and of all nonstationary connecting trajectories in
`B` of `(H, J_e)`, are surjective.

If `K` is the perturbation of the negative PSS plane given by `H`, the unit chain is meant to be the
cycle which represents the unit of the pair-of-pants product.

**Standing assumptions.** The results on the index, on finiteness, on the action and on the
differential assume moreover that `K` and `J` are smooth, and that the suspended Hamiltonian vector
field `(t, x) ↦ (1, X_{H(t)}(x))` is globally Lipschitz, so that the evolution of `H` is defined for
all times.

**The role of `B`.** Only solutions with values in `B` are counted. As for the Floer differential
(`TauCeti.SymplecticForm.floerMatrix`), the counts are meant for data satisfying an a priori bound:
every finite-energy solution on the plane, and every finite-energy Floer trajectory of the end data,
whose ends are orbits in `B`, has all its values in `B`. For an arbitrary compact set `B`, a
one-dimensional family of planes may leave `B`, so without the bound the numbers of once-broken
planes below need not be even, and the unit chain need not be a cycle. No result of this file
assumes the bound.

**Orientation of the end.** The space `TauCeti.SymplecticForm.floerPlaneSpace` reads the end through
the lift `exp (2π (s + i t))` of the positive plane, in which the loops of these solutions converge
to `t ↦ x(-t)` as `s → ∞`. So the planes with output `x` are the elements of
`ω.floerPlaneSpace K J B fun t ↦ x (-t)` (`TauCeti.SymplecticForm.mem_floerPlaneSpace_comp_neg`).

* **Index.** The linearized operator of a solution with output `x` is Fredholm of index `n - deg x`,
  for the degree `TauCeti.SymplecticForm.floerDegree`
  (`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`).
* **Finiteness.** For regular data there are finitely many solutions with output `x` if `deg x = n`
  (`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`). No bound on the energy is
  needed, since solutions in `B` have bounded energy.
* **Unit chain.** The coefficient of `TauCeti.SymplecticForm.pssUnitChain` at `x` is the number of
  these solutions modulo two if `deg x = n`, and zero otherwise.
* **Action.** The energy of a solution is `-A_H(x) - ∫ R_K(u)`
  (`TauCeti.SymplecticForm.`
  `integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg`). So if the integrated
  curvature is at least `-C` along the solutions, the unit chain is supported on orbits of action at
  most `C` (`TauCeti.SymplecticForm.pssUnitChain_apply_eq_zero`).
* **Differential.** For regular data and `deg x = n - 1`, the coefficient at `x` of the differential
  of the unit chain is the number modulo two of once-broken planes with output `x`: pairs of a
  connecting trajectory modulo translation from `x` to an orbit `y ≠ x` and a solution with output
  `y` (`TauCeti.SymplecticForm.floerMatrix_mulVec_pssUnitChain_apply`). There are finitely many of
  them (`TauCeti.SymplecticForm.finite_brokenPlaneSpace`). So the unit chain is a cycle exactly when
  all these numbers are even (`TauCeti.SymplecticForm.floerMatrix_mulVec_pssUnitChain_eq_zero_iff`).
  That they are even if `B` satisfies the a priori bound above is a statement about the ends of the
  one-dimensional moduli spaces, and is not proved here.

The differential is `∂a = M *ᵥ a`, for the matrix `M` of `TauCeti.SymplecticForm.floerMatrix`, as
for the pair-of-pants product in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product`. It lowers
the degree by one and lowers the action.

The unit chain of the Hamiltonian `(c / 2) ‖y‖²` with `-2π < c < 0` is computed in
`TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Quadratic`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes, their index and their counts.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the unit of the pair-of-pants product.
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

/-- **Floer planes with an output end.** The Floer planes in `B` asymptotic to the reversed loop
`t ↦ x(-t)` along the positive end lift `exp (2π (s + i t))` are the solutions of the Floer equation
in `B` whose loops along the end lift `exp (-2π (s + i t))` of the negative PSS plane converge
uniformly to `x` as `s → -∞`. -/
theorem mem_floerPlaneSpace_comp_neg {x : ℝ → V} {u : C(ℝ × ℝ, V)} :
    u ∈ ω.floerPlaneSpace K J B (fun t ↦ x (-t)) ↔ ContDiff ℝ 1 u ∧ (∀ z, u z ∈ B) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      TendstoUniformly (fun s t ↦ (u ∘ realChart negative.cylindricalEndLift) (s, t)) x atBot := by
  rw [mem_floerPlaneSpace, tendstoUniformly_comp_realChart_negative_iff]
  exact ⟨fun h ↦ ⟨h.contDiff, h.mem, h.isComplexLinearMap, h.tendstoUniformly⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

variable (ω K J B) in
/-- **The mod-two unit chain** on the one-periodic orbits in `B` of the end Hamiltonian `H`. For
`2n` the dimension of `V`, its coefficient at an orbit `x` of degree `n` is the number modulo two of
Floer planes in `B` with output `x`: the solutions of the Floer equation whose loops along the end
of the negative PSS plane converge to `x` as `s → -∞`
(`TauCeti.SymplecticForm.mem_floerPlaneSpace_comp_neg`). At the orbits of other degrees it is zero.
Under the condition on the degree the solutions have index zero.

Solutions which leave `B` are not counted. For regular data, the chain is meant as a cycle of the
Floer complex when `B` satisfies an a priori bound: every finite-energy solution, and every
finite-energy Floer trajectory of the end data, whose ends are orbits in `B`, has all its values in
`B`.

The number is `Nat.card`, which is zero for an infinite moduli space; for smooth regular data the
moduli spaces counted here are finite, by
`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`. -/
noncomputable def pssUnitChain (hH : ContDiff ℝ 2 (uncurry H)) :
    ω.periodicOrbitsIn H B → ZMod 2 :=
  fun x ↦ if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) then
    (Nat.card (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) : ZMod 2) else 0

variable {hH : ContDiff ℝ 2 (uncurry H)} {x : ω.periodicOrbitsIn H B}

/-- The coefficient of the unit chain at an orbit of any degree. -/
theorem pssUnitChain_apply : ω.pssUnitChain K J B hH x =
    if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) then
      (Nat.card (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) : ZMod 2) else 0 :=
  (rfl)

/-- At an orbit of degree `n`, the coefficient of the unit chain is the number of Floer planes with
that output, modulo two. -/
theorem pssUnitChain_apply_of_floerDegree_eq
    (h : floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ)) : ω.pssUnitChain K J B hH x =
      (Nat.card (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) : ZMod 2) := by
  rw [pssUnitChain_apply, ite_eq_left h]

/-- The coefficient of the unit chain vanishes at the orbits of degree other than `n`. -/
theorem pssUnitChain_apply_of_floerDegree_ne
    (h : floerDegree hH x ≠ (Module.finrank ℝ V / 2 : ℕ)) : ω.pssUnitChain K J B hH x = 0 := by
  rw [pssUnitChain_apply, ite_eq_right h]

/-- **The unit chain has degree `n`**, half the dimension of `V`. -/
theorem floerDegree_eq_of_pssUnitChain_ne_zero (h : ω.pssUnitChain K J B hH x ≠ 0) :
    floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) :=
  not_imp_comm.1 pssUnitChain_apply_of_floerDegree_ne h

/-- If the coefficient of the unit chain at `x` is nonzero, there is a Floer plane with output
`x`. -/
theorem nonempty_floerPlaneSpace_of_pssUnitChain_ne_zero (h : ω.pssUnitChain K J B hH x ≠ 0) :
    (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)).Nonempty := by
  rw [pssUnitChain_apply_of_floerDegree_eq (floerDegree_eq_of_pssUnitChain_ne_zero h)] at h
  exact nonempty_coe_sort.1 (Nat.card_ne_zero.1 fun h0 ↦ h (by rw [h0, Nat.cast_zero])).1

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

end Defs

/-! ### The end of the negative plane, read as a positive end -/

section Reverse

/-- A perturbation which is `H(t) dt` on the end of the negative plane is `-H(-t) dt` on the end of
the positive plane. -/
private theorem eq_smul_endAngularForm_positive_of_negative {X : Type*}
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (w : ℂ) (x : X) (hw : w ≠ 0) (hT : T₀ ≤ (positive.endCoord w).re) :
    K w x = -H (-(positive.endCoord w).im) x • positive.endAngularForm w := by
  have hre : (negative.endCoord w).re = -(positive.endCoord w).re := by
    simp only [re_endCoord, endSign_negative, endSign_positive]
    ring
  have hform : negative.endAngularForm w = -positive.endAngularForm w := by
    ext v
    simp [endAngularForm_apply]
  rw [hKH w x hw (hre ▸ neg_le_neg hT), im_endCoord_negative, hform, smul_neg]
  exact (neg_smul _ _).symm

/-- Structures which are `J_e(t)` on the end of the negative plane are `J_e(-t)` on the end of the
positive plane. -/
private theorem eq_endStructure_positive_of_negative {X : Type*} {J : ℝ × ℝ → X} {Je : ℝ → X}
    {T₀ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : J (realChart positive.cylindricalEndLift ζ) = Je (-ζ.2) := by
  rw [← hJeq (-ζ.1, -ζ.2) (neg_le_neg hζ), realChart_negative_cylindricalEndLift_neg]

/-- **The end data of a plane with an output end.** If the perturbation `K` and the structures `J`
are smooth, are `H(t) dt` and `J_e(t)` on the end of the negative plane, and `J` is compatible with
`ω`, then `H` and `J_e` are smooth, and `J_e` has period one and is compatible with `ω`. -/
private theorem contDiff_and_periodic_and_compatible_endData_negative {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V}
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) :
    ContDiff ℝ (⊤ : ℕ∞) (uncurry H) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic Je 1 ∧ ∀ t x, ω.Compatible (Je t x) := by
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hJeq' := eq_endStructure_positive_of_negative hJeq
  obtain ⟨hHs, hJe, hJp⟩ := contDiff_and_periodic_endData (Je := fun t ↦ Je (-t))
    (eq_smul_endAngularForm_positive_of_negative hKH) hH' hJeq' hKs hKt hJ
  have hneg : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × V ↦ (-p.1, p.2) :=
    contDiff_fst.neg.prodMk contDiff_snd
  refine ⟨?_, ?_, fun t ↦ ?_, fun t x ↦ ?_⟩
  · simpa [comp_def, uncurry_def] using (hHs.comp hneg).neg
  · simpa [comp_def] using hJe.comp hneg
  · simpa [add_comm] using hJp.sub_eq (-t)
  · simpa using compatible_endStructure_of_eq (Je := fun t ↦ Je (-t)) (hJc · x) hJeq' (-t)

end Reverse

/-! ### The action of the output -/

section Action

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {L : ℝ≥0}
  (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) (hB : IsCompact B)
  (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))

include hKH hH hHs hB hJt hJeq hnd hKs hKt hJ

/-- **The energy of a Floer plane with an output end.** Let `K` be smooth and equal to `H(t) dt` on
the part `s ≤ -T₀` of the end of the negative plane, and let `J(z, x)` be smooth, tamed by `ω` for
`x` in the compact set `B`, and equal to `J_e(t, x)` there. Suppose that the suspended Hamiltonian
vector field of `H` is globally Lipschitz and that the one-periodic orbits of `H` in `B` are
nondegenerate. Then the energy density of a Floer plane `u` in `B` with output `x` is integrable,
and the energy is `-A_H(x) - ∫ R_K(u)`: minus the action of the output, minus the integrated
curvature. -/
theorem integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg
    {x : ω.periodicOrbitsIn H B} {u : ℝ × ℝ → V}
    (hu : ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u) :
    Integrable (ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∧
      ∫ z, ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
        -ω.hamiltonianAction H x -
          ∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hKH' := eq_smul_endAngularForm_positive_of_negative hKH
  have hA := (hu.hasDerivAt_and_tendsto_hamiltonianAction hKH' hH' hB hJt
    (Je := fun t ↦ Je (-t)) (eq_endStructure_positive_of_negative hJeq) hL'
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH hnd)
    hKs hKt hJ).2
  rw [ω.hamiltonianAction_comp_neg hH (periodicOrbitsIn.periodic x)] at hA
  simpa using ω.integrable_and_integral_floerEnergyDensity_eq_endSign_mul_sub
    (p := positive) (H := fun t x ↦ -H (-t) x) (T₀ := T₀) (J := fun z ↦ J z (u z))
    (by simpa using hKH') hH' (hKs.of_le (hle (n := 1))) (hKt.of_le (hle (n := 1)))
    ((hu.contDiff_of_contDiff (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ).of_le (hle (n := 2)))
    (fun z ↦ hJt z _ (hu.mem z)) hu.isComplexLinearMap (by simpa using hA)

/-- **The action of the output.** Under the assumptions of
`integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg`, if the integrated
curvature along a Floer plane `u` in `B` is at least `-C`, then the action of the output of `u` is
at most `C`, since the energy of `u` is nonnegative. -/
theorem hamiltonianAction_le_of_isFloerPlane_comp_neg {C : ℝ} {x : ω.periodicOrbitsIn H B}
    {u : ℝ × ℝ → V} (hu : ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u)
    (hC : -C ≤ ∫ z, ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    ω.hamiltonianAction H x ≤ C := by
  have hen := (integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg hKH hH hHs hB
    hJt hJeq hL hnd hKs hKt hJ hu).2
  have hnn : 0 ≤ ∫ z, ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z :=
    integral_nonneg fun z ↦
      ω.floerEnergyDensity_nonneg (hJt z _ (hu.mem z)) (hu.isComplexLinearMap z)
  rw [hen] at hnn
  linarith

/-- **The unit chain is supported on orbits of small action.** Under the assumptions of
`integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg`, if the integrated
curvature of `K` is at least `-C` along every Floer plane in `B` whose output is an orbit, then the
unit chain vanishes at the orbits of action greater than `C`. For the perturbation of the negative
PSS plane given by `H`, one can take `C = 0` if `H ≤ 0`, by
`TauCeti.SymplecticForm.hamiltonianCurvature_pssPlanePerturbation_nonneg`, and a bound for `|H|` in
general, by `TauCeti.SymplecticForm.abs_integral_hamiltonianCurvature_pssPlanePerturbation_le`. -/
theorem pssUnitChain_apply_eq_zero {C : ℝ}
    (hC : ∀ x : ω.periodicOrbitsIn H B, ∀ u, ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u →
      -C ≤ ∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {x : ω.periodicOrbitsIn H B} (hx : C < ω.hamiltonianAction H x) :
    ω.pssUnitChain K J B hHs x = 0 := by
  by_contra h
  obtain ⟨u, hu⟩ := nonempty_floerPlaneSpace_of_pssUnitChain_ne_zero h
  rw [mem_floerPlaneSpace] at hu
  exact hx.not_ge (hamiltonianAction_le_of_isFloerPlane_comp_neg hKH hH hHs hB hJt hJeq hL hnd hKs
    hKt hJ hu (hC x u hu))

end Action

/-! ### Index and finiteness -/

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

/-- The Conley–Zehnder index of the reversed orbit is minus the degree. -/
private theorem orbitConleyZehnderIndex_reverse_eq_neg_floerDegree
    (hH : Periodic H 1)
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (x : ω.periodicOrbitsIn H B) :
    ω.orbitConleyZehnderIndex (H := fun t y ↦ -H (-t) y) hHs.uncurry_neg_comp_neg
      ((periodicOrbitsIn.continuous x).comp continuous_neg) = -(floerDegree hHs x : ℝ) := by
  rw [ω.orbitConleyZehnderIndex_comp_neg hHs hH (periodicOrbitsIn.continuous x)
    (periodicOrbitsIn.periodic x), intCast_floerDegree hHs hL x (hnd _ (periodicOrbitsIn.periodic x)
      (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x))]

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc

/-- **The index of a Floer plane with output `x` is `n - deg x`.** Let `K` be smooth and equal to
`H(t) dt` on the part `s ≤ -T₀` of the end of the negative plane, and let `J(z, x)` be smooth,
compatible with `ω = Im ⟪·, ·⟫`, and equal to `J_e(t, x)` there. Suppose that `B` is compact, that
the suspended Hamiltonian vector field of `H` is globally Lipschitz (`hL`), and that the
one-periodic orbits of `H` in `B` are nondegenerate. Then the linearized operator on `W^{1,2}` of a
Floer plane in `B` with output `x` is Fredholm of index `dim_ℂ F - deg x`. -/
theorem isFredholm_and_index_eq_of_isFloerPlane_comp_neg {x : ω.periodicOrbitsIn H B}
    {u : ℝ × ℝ → F} (hu : ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index =
      Module.finrank ℂ F - floerDegree hHs x := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH
    hnd
  have hKH' := eq_smul_endAngularForm_positive_of_negative hKH
  have hJeq' := eq_endStructure_positive_of_negative hJeq
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes (ω := ω)
    (H := fun t x ↦ -H (-t) x) (Je := fun t ↦ Je (-t)) hKH' hH' hB (fun z x _ ↦ (hJc z x).tames)
    hJeq' hL' hnd' hKs hKt hJ
  obtain ⟨hf, hi⟩ :=
    isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes hω hKH' hH'
      hHs.uncurry_neg_comp_neg hB (Je := fun t ↦ Je (-t)) hJeq' hL' hnd'
      (hKs.of_le (hle (n := 4))) (hKt.of_le (hle (n := 4))) (hJ.of_le (hle (n := 3))) hJc
      (hE _ _ hu) ((periodicOrbitsIn.continuous x).comp continuous_neg)
      hu.tendstoUniformly.tendsto_at
  have hi := hi.trans (congrArg _
    (orbitConleyZehnderIndex_reverse_eq_neg_floerDegree (hHs := hHs) hL hH hnd x))
  refine ⟨hf, ?_⟩
  rw [← sub_eq_add_neg] at hi
  exact_mod_cast hi

/-- **The degree of the output of a regular plane.** Under the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`, if the linearized
operator of a Floer plane with output `x` is surjective, then its index is nonnegative:
`deg x ≤ dim_ℂ F`. -/
theorem floerDegree_le_finrank_of_isFloerPlane_comp_neg {x : ω.periodicOrbitsIn H B}
    {u : ℝ × ℝ → F} (hu : ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u)
    (hsurj : Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    floerDegree hHs x ≤ Module.finrank ℂ F := by
  have h := (isFredholm_and_index_eq_of_isFloerPlane_comp_neg (hHs := hHs) hω hKH hH hB hJeq hL hnd
    hKs hKt hJ hJc hu).2
  rw [ContinuousLinearMap.index_of_surjective _ hsurj] at h
  omega

variable
  (hreg : ∀ y u, ω.IsFloerPlane K J B y u → Surjective
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))

include hreg hregEnd

/-- **Rigid Floer planes with a given output are finite in number**, without a bound on the energy.
In addition to the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`, suppose that the data are
regular: the linearized operator of every Floer plane in `B` is surjective (`hreg`), and so is that
of every nonstationary connecting trajectory in `B` for `(H, J_e)` (`hregEnd`). If
`deg x = dim_ℂ F`, there are only finitely many Floer planes in `B` with output `x`. So the
coefficients of `TauCeti.SymplecticForm.pssUnitChain` are true counts for regular data. -/
theorem finite_floerPlaneSpace_of_floerDegree_eq {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x = Module.finrank ℂ F) :
    Finite (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) := by
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH
    hnd
  have hKH' := eq_smul_endAngularForm_positive_of_negative hKH
  have hJeq' := eq_endStructure_positive_of_negative hJeq
  have hJt (z x) (_ : x ∈ B) := (hJc z x).tames
  have hJeper := (contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ
    hJc).2.2.1
  -- All the planes have energy at most `E`, so they are finite in number by their index.
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes (ω := ω)
    (H := fun t x ↦ -H (-t) x) (Je := fun t ↦ Je (-t)) hKH' hH' hB hJt hJeq' hL' hnd' hKs hKt hJ
  refine ((finite_floerPlanes_of_orbitConleyZehnderIndex_eq hω hKH' hH' hHs.uncurry_neg_comp_neg hB
    (Je := fun t ↦ Je (-t)) hJeq' hL' hnd' hKs hKt hJ hJc (E := E) (fun b u hu ↦ ?_)
    (fun _ _ _ hv hns ↦ hv.surjective_floerSobolevOperator_of_neg_comp_neg hns hH hJeper hregEnd)
    (x := fun t ↦ x.val (-t)) (fun t ↦ ?_) ?_).preimage
      (f := fun u : C(ℝ × ℝ, F) ↦ (u : ℝ × ℝ → F)) DFunLike.coe_injective.injOn).subset
        fun u hu ↦ ⟨hE _ _ (mem_floerPlaneSpace.1 hu), (mem_floerPlaneSpace.1 hu).tendstoUniformly⟩
  · -- A plane of finite energy is asymptotic to an orbit, so its operator is onto.
    obtain ⟨y, -, hy, -⟩ := exists_isFloerPlane_and_tendsto_hamiltonianAction hKH' hH' hB hJt
      (Je := fun t ↦ Je (-t)) hJeq' hL' hnd' hKs hKt hJ (contDiff_one_of_mem_floerPlanes hu)
      (apply_mem_of_mem_floerPlanes hu) (isComplexLinearMap_of_mem_floerPlanes hu)
    exact hreg y u hy
  · exact ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_neg
      (G := fun y ↦ -H (-t) y) (y := x.val)
      (by simpa only [Pi.neg_def, neg_neg] using periodicOrbitsIn.hasDerivAt x (-t))
  · refine (orbitConleyZehnderIndex_reverse_eq_neg_floerDegree (hHs := hHs) hL hH hnd x).trans ?_
    rw [hx, Int.cast_natCast]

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
  by_cases hy : floerDegree hHs y = Module.finrank ℂ F
  · have := finite_floerPlaneSpace_of_floerDegree_eq hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg
      hregEnd hy
    have := finite_connectingModuliSpace_of_floerDegree_eq_add_one (hH₂ := hHs) hω hH hJp hB hJec hL
      hnd hregEnd hHt hJe (hy.trans hx.symm)
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_eq (hy.trans hx.symm),
        pssUnitChain_apply_of_floerDegree_eq (by
          rw [hy, finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]), Nat.card_prod,
        Nat.cast_mul]⟩
  · -- Otherwise there is no trajectory from `x` to `y` or no plane with output `y`.
    have : IsEmpty (ω.ConnectingModuliSpace H Je B x y ×
        ω.floerPlaneSpace K J B fun t ↦ y.val (-t)) := by
      refine ⟨fun p ↦ hy ?_⟩
      have : Nonempty (ω.ConnectingModuliSpace H Je B x y) := ⟨p.1⟩
      have h₁ := floerDegree_add_one_le (hH₂ := hHs) hω hH hJp hB hJec hL hnd hregEnd
        (hHt.of_le (by simp)) (hJe.of_le (by simp)) hyx.symm
      have h₂ := floerDegree_le_finrank_of_isFloerPlane_comp_neg (hHs := hHs) hω hKH hH hB hJeq hL
        hnd hKs hKt hJ hJc (isFloerPlane_val p.2) (hreg _ _ (isFloerPlane_val p.2))
      omega
    exact ⟨inferInstance, by
      rw [pssUnitChain_apply_of_floerDegree_ne (by
        rwa [finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]), mul_zero,
        Nat.card_of_isEmpty, Nat.cast_zero]⟩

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
  rw [mulVec, dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ x, floerMatrix_apply_self, zero_mul,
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
  · -- The differential lowers the degree by one, and the unit chain has degree `n`.
    refine Finset.sum_eq_zero fun y _ ↦ by_contra fun hne ↦ h ?_
    rw [← floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hne),
      floerDegree_eq_of_pssUnitChain_ne_zero (right_ne_zero_of_mul hne), finrank_real_of_complex,
      Nat.mul_div_cancel_left _ two_pos]

end Regular

end TauCeti.SymplecticForm
