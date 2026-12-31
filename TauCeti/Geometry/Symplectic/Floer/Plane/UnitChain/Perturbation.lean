/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Output
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data

/-!
# The mod-two unit chain for a perturbation with an output end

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

If `K` is the perturbation of the negative PSS plane given by `H`, this is the unit chain
`TauCeti.SymplecticForm.pssUnitChain` of `H`
(`TauCeti.SymplecticForm.pssUnitChain_eq_planeUnitChain`), which is meant to be the cycle that
represents the unit of the pair-of-pants product. It is computed at a maximum of `H` in
`TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Maximum`. The results here allow any `K` which is
`H(t) dt` far out on the end, and assume the regularity of the trajectories of `(H, J_e)` itself.

**Standing assumptions.** The results on finiteness and on the differential assume moreover that `K`
and `J` are smooth, and that the suspended Hamiltonian vector field `(t, x) ↦ (1, X_{H(t)}(x))` is
globally Lipschitz, so that the evolution of `H` is defined for all times. The result on the action
needs neither this nor nondegenerate orbits, and holds for `K` of class `C³` and `J` of class `C²`.

**The role of `B`.** Only solutions with values in `B` are counted. As for the Floer differential
(`TauCeti.SymplecticForm.floerMatrix`), the counts are meant for data satisfying an a priori bound:
every finite-energy solution on the plane, and every finite-energy Floer trajectory of the end data,
whose ends are orbits in `B`, has all its values in `B`. For an arbitrary compact set `B`, a
one-dimensional family of planes may leave `B`, so without the bound the numbers of once-broken
planes below need not be even, and the unit chain need not be a cycle. No result of this file
assumes the bound.

The solutions with output `x` are the elements of `ω.floerPlaneSpace K J B fun t ↦ x (-t)`
(`TauCeti.SymplecticForm.mem_floerPlaneSpace_comp_neg`). Their energy, their index `n - deg x` and
their finiteness for regular data and `deg x = n` are in
`TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Output`.

* **Unit chain.** The coefficient of `TauCeti.SymplecticForm.planeUnitChain` at `x` is the number of
  these solutions modulo two if `deg x = n`, and zero otherwise.
* **Action.** If the integrated curvature is at least `-C` along the solutions, the unit chain is
  supported on orbits of action at most `C` (`TauCeti.SymplecticForm.planeUnitChain_apply_eq_zero`).
* **Differential.** For regular data and `deg x = n - 1`, the coefficient at `x` of the differential
  of the unit chain is the number modulo two of once-broken planes with output `x`: pairs of a
  connecting trajectory modulo translation from `x` to an orbit `y ≠ x` and a solution with output
  `y` (`TauCeti.SymplecticForm.floerMatrix_mulVec_planeUnitChain_apply`). There are finitely many of
  them (`TauCeti.SymplecticForm.finite_brokenPlaneSpace`). So the unit chain is a cycle exactly when
  all these numbers are even
  (`TauCeti.SymplecticForm.floerMatrix_mulVec_planeUnitChain_eq_zero_iff`). For the perturbation of
  the negative PSS plane given by `H`, they are even if the planes and trajectories involved satisfy
  an a priori bound (`TauCeti.SymplecticForm.even_natCard_brokenPlaneSpace`, in
  `TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Gluing`).

The differential is `∂a = M *ᵥ a`, for the matrix `M` of `TauCeti.SymplecticForm.floerMatrix`, as
for the pair-of-pants product in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic`. It
lowers the degree by one and lowers the action.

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

variable (ω K J B) in
/-- **The mod-two unit chain of a perturbation `K` with an output end**, on the
one-periodic orbits in `B` of the end Hamiltonian `H`. For `2n` the dimension of `V`, its
coefficient at an orbit `x` of degree `n` is the number modulo two of Floer planes in `B` with
output `x`: the solutions of the Floer equation whose loops along the end of the negative PSS plane
converge to `x` as `s → -∞`
(`TauCeti.SymplecticForm.mem_floerPlaneSpace_comp_neg`). At the orbits of other degrees it is zero.
If `V` is a complex inner product space with `ω = Im ⟪·, ·⟫`, the solutions counted have index zero
under the assumptions of `TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`,
among them that `J` is compatible with `ω`, that `B` is compact and that the orbits in `B` are
nondegenerate.

Solutions which leave `B` are not counted. For regular data, the chain is meant as a cycle of the
Floer complex when `B` satisfies an a priori bound: every finite-energy solution, and every
finite-energy Floer trajectory of the end data, whose ends are orbits in `B`, has all its values in
`B`.

The number is `Nat.card`, which is zero for an infinite moduli space; for smooth regular data the
moduli spaces counted here are finite, by
`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`. For the perturbation of the
negative PSS plane given by `H` this is `TauCeti.SymplecticForm.pssUnitChain`, by
`TauCeti.SymplecticForm.pssUnitChain_eq_planeUnitChain`. -/
noncomputable def planeUnitChain (hH : ContDiff ℝ 2 (uncurry H)) :
    ω.periodicOrbitsIn H B → ZMod 2 :=
  fun x ↦ if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) then
    (Nat.card (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) : ZMod 2) else 0

variable {hH : ContDiff ℝ 2 (uncurry H)} {x : ω.periodicOrbitsIn H B}

/-- The coefficient of the unit chain at an orbit of any degree. -/
theorem planeUnitChain_apply : ω.planeUnitChain K J B hH x =
    if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) then
      (Nat.card (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) : ZMod 2) else 0 :=
  (rfl)

/-- At an orbit of degree `n`, the coefficient of the unit chain is the number of Floer planes with
that output, modulo two. -/
theorem planeUnitChain_apply_of_floerDegree_eq
    (h : floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ)) : ω.planeUnitChain K J B hH x =
      (Nat.card (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) : ZMod 2) := by
  rw [planeUnitChain_apply, ite_eq_left h]

/-- The coefficient of the unit chain vanishes at the orbits of degree other than `n`. -/
theorem planeUnitChain_apply_of_floerDegree_ne
    (h : floerDegree hH x ≠ (Module.finrank ℝ V / 2 : ℕ)) : ω.planeUnitChain K J B hH x = 0 := by
  rw [planeUnitChain_apply, ite_eq_right h]

/-- **The unit chain has degree `n`**, half the dimension of `V`. -/
theorem floerDegree_eq_of_planeUnitChain_ne_zero (h : ω.planeUnitChain K J B hH x ≠ 0) :
    floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) :=
  not_imp_comm.1 planeUnitChain_apply_of_floerDegree_ne h

/-- If the coefficient of the unit chain at `x` is nonzero, there is a Floer plane with output
`x`. -/
theorem nonempty_floerPlaneSpace_of_planeUnitChain_ne_zero (h : ω.planeUnitChain K J B hH x ≠ 0) :
    (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)).Nonempty := by
  rw [planeUnitChain_apply_of_floerDegree_eq (floerDegree_eq_of_planeUnitChain_ne_zero h)] at h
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

/-! ### The action filtration and the comparison with negative PSS planes -/

section Action

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **The unit chain is supported on orbits of small action.** Under the assumptions of
`integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg`, if the integrated
curvature of `K` is at least `-C` along every Floer plane in `B` with output `x`, and the action of
`x` is greater than `C`, then the unit chain vanishes at `x`. For the perturbation of the negative
PSS plane given by `H`, one can take `C = 0` if `H ≤ 0`, by
`TauCeti.SymplecticForm.hamiltonianCurvature_pssPlanePerturbation_nonneg`, and `C = b` if `|H| ≤ b`
everywhere, by
`TauCeti.SymplecticForm.abs_integral_hamiltonianCurvature_pssPlanePerturbation_le`. -/
theorem planeUnitChain_apply_eq_zero
    (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hHs : ContDiff ℝ 2 (uncurry H)) {C : ℝ} {x : ω.periodicOrbitsIn H B}
    (hC : ∀ u, ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u →
      -C ≤ ∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    (hx : C < ω.hamiltonianAction H x) :
    ω.planeUnitChain K J B hHs x = 0 := by
  by_contra h
  obtain ⟨u, hu⟩ := nonempty_floerPlaneSpace_of_planeUnitChain_ne_zero h
  rw [mem_floerPlaneSpace] at hu
  exact hx.not_ge (hamiltonianAction_le_of_isFloerPlane_comp_neg hKH hH hB hJt hJeq hKs hKt hJ hu
    (hC u hu))

/-! ### The unit chain of the negative PSS plane -/

/-- **Negative PSS planes as Floer planes with an output end.** Let `H` be a one-periodic `C³`
Hamiltonian, and let `J(z, x)` be `C²` almost complex structures, tamed by `ω` for `x` in the
compact set `B`, which on the part `s ≤ -T₀` of the end are `J_e(t, x)`. For the perturbation of the
negative PSS plane given by `H`, the Floer planes in `B` with output `x` are the negative PSS planes
in `B` ending at `x`: their energy is finite, and the actions of their loops converge. -/
theorem image_coe_floerPlaneSpace_perturbation_negative (hH : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H)) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (x : ℝ → V) :
    (fun u : C(ℝ × ℝ, V) ↦ (u : ℝ × ℝ → V)) ''
        ω.floerPlaneSpace (negative.perturbation H) J B (fun t ↦ x (-t)) =
      ω.negativePSSPlanes J H B x := by
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes (ω := ω) (T₀ := max T₀ 2)
    (H := fun t x ↦ -H (-t) x) (Je := fun t ↦ Je (-t))
    (fun w x _ hw ↦ perturbation_negative_eq_smul_endAngularForm_positive
      ((le_max_right _ _).trans hw) x) hH' hB hJt
    (fun ζ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq
      ((le_max_left _ _).trans hζ))
    (contDiff_uncurry_perturbation (n := 3) hH hHs 1)
    (contDiff_uncurry_perturbation (n := 3) hH hHs Complex.I) hJ
  refine Subset.antisymm (image_subset_iff.2 fun u hu ↦ ?_) fun u hu ↦ ?_
  · have h := hE _ _ (mem_floerPlaneSpace.1 hu)
    rw [ω.hamiltonianAction_comp_neg hH
      (by simpa using Periodic.comp_neg (mem_floerPlaneSpace.1 hu).periodic)] at h
    exact mem_negativePSSPlanes_iff_exists_mem_floerPlanes.2
      ⟨⟨E, h⟩, (mem_floerPlaneSpace_comp_neg.1 hu).2.2.2⟩
  · obtain ⟨hu₁, huB, hfl, -, -, hux⟩ := (mem_negativePSSPlanes hH).1 hu
    exact ⟨⟨u, hu₁.continuous⟩, mem_floerPlaneSpace_comp_neg.2 ⟨hu₁, huB, hfl, hux⟩, rfl⟩

/-- **The unit chain of `H` is that of its negative PSS plane.** Under the assumptions of
`TauCeti.SymplecticForm.image_coe_floerPlaneSpace_perturbation_negative`, the unit chain which
counts negative PSS planes of `H` is the unit chain of the perturbation of the negative PSS plane
given by `H`. No regularity of the linearized operators is needed. -/
theorem pssUnitChain_eq_planeUnitChain (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {hH₂ : ContDiff ℝ 2 (uncurry H)} :
    ω.pssUnitChain J B hH₂ = ω.planeUnitChain (negative.perturbation H) J B hH₂ := by
  funext x
  rw [pssUnitChain_apply, planeUnitChain_apply, Nat.card_coe_set_eq,
    ← image_coe_floerPlaneSpace_perturbation_negative hH hHs hB hJt hJeq hJ,
    ncard_image_of_injective _ DFunLike.coe_injective]

end Action

/-! ### The differential of the unit chain -/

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

/-- At an orbit of degree `dim_ℂ F`, the coefficient of the unit chain is the number of Floer planes
with that output, modulo two. -/
theorem planeUnitChain_apply_of_floerDegree_eq_finrank {x : ω.periodicOrbitsIn H B}
    (h : floerDegree hHs x = Module.finrank ℂ F) : ω.planeUnitChain K J B hHs x =
      (Nat.card (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) : ZMod 2) :=
  planeUnitChain_apply_of_floerDegree_eq <| by
    rw [h, finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]

/-- The coefficient of the unit chain vanishes at the orbits of degree other than `dim_ℂ F`. -/
theorem planeUnitChain_apply_of_floerDegree_ne_finrank {x : ω.periodicOrbitsIn H B}
    (h : floerDegree hHs x ≠ Module.finrank ℂ F) : ω.planeUnitChain K J B hHs x = 0 :=
  planeUnitChain_apply_of_floerDegree_ne <| by
    rwa [finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]

/-- **The unit chain has degree `dim_ℂ F`.** -/
theorem floerDegree_eq_finrank_of_planeUnitChain_ne_zero {x : ω.periodicOrbitsIn H B}
    (h : ω.planeUnitChain K J B hHs x ≠ 0) : floerDegree hHs x = Module.finrank ℂ F :=
  not_imp_comm.1 planeUnitChain_apply_of_floerDegree_ne_finrank h

variable
  (hreg : ∀ y u, ω.IsFloerPlane K J B y u → Surjective
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))

include hω hKH hH hB hJeq hnd hKs hKt hJ hJc hreg hregEnd

/-- **The plane of a once-broken plane of index one is rigid.** For regular data as in
`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`, if `deg x + 1 = dim_ℂ F`, then
the intermediate orbit of a once-broken plane with output `x` has degree `dim_ℂ F`: the degree
increases along the trajectory, and the output of a regular plane has degree at most `dim_ℂ F`. -/
theorem floerDegree_eq_finrank_of_brokenPlaneSpace {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F) (b : ω.BrokenPlaneSpace K J Je x) :
    floerDegree hHs b.1.val = Module.finrank ℂ F := by
  obtain ⟨hHt, hJe, hJp, hJec⟩ :=
    contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ hJc
  have : Nonempty (ω.ConnectingModuliSpace H Je B x b.1.val) := ⟨b.2.1⟩
  have h₁ := floerDegree_add_one_le (hH₂ := hHs) hω hH hJp hJec hL hnd hregEnd
    (hHt.of_le (by simp)) (hJe.of_le (by simp)) b.1.property.symm
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have h₂ := floerDegree_le_finrank_of_isFloerPlane_comp_neg (hHs := hHs) hω hKH hH hB hJeq hL
    hnd hJc (hKs.of_le (hle (n := 4))) (hKt.of_le (hle (n := 4))) (hJ.of_le (hle (n := 3)))
    (isFloerPlane_val b.2.2) (hreg _ _ (isFloerPlane_val b.2.2))
  omega

/-- For regular data and an orbit `x` of degree `n - 1`, the planes broken at an orbit `y ≠ x` are
finite in number, and the product of the entry of the Floer matrix at `(x, y)` and the coefficient
of the unit chain at `y` counts them. -/
private theorem finite_and_floerMatrix_mul_planeUnitChain {x y : ω.periodicOrbitsIn H B}
    (hyx : y ≠ x) (hx : floerDegree hHs x + 1 = Module.finrank ℂ F) :
    Finite (ω.ConnectingModuliSpace H Je B x y ×
        ω.floerPlaneSpace K J B fun t ↦ y.val (-t)) ∧
      ω.floerMatrix Je B hHs x y * ω.planeUnitChain K J B hHs y =
        (Nat.card (ω.ConnectingModuliSpace H Je B x y ×
          ω.floerPlaneSpace K J B fun t ↦ y.val (-t)) : ZMod 2) := by
  obtain ⟨hHt, hJe, hJp, hJec⟩ :=
    contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ hJc
  by_cases hy : floerDegree hHs y = Module.finrank ℂ F
  · have := finite_floerPlaneSpace_of_floerDegree_eq hω hKH hH hB hJeq hL hnd hJc hKs hKt hJ hreg
      hregEnd hy
    have := finite_connectingModuliSpace_of_floerDegree_eq_add_one (hH₂ := hHs) hω hH hJp hJec hL
      hnd hregEnd hB hHt hJe (hy.trans hx.symm)
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_eq (hy.trans hx.symm),
        planeUnitChain_apply_of_floerDegree_eq_finrank hy, Nat.card_prod, Nat.cast_mul]⟩
  · -- Otherwise there is no trajectory from `x` to `y` or no plane with output `y`.
    have : IsEmpty (ω.ConnectingModuliSpace H Je B x y ×
        ω.floerPlaneSpace K J B fun t ↦ y.val (-t)) :=
      ⟨fun p ↦ hy (floerDegree_eq_finrank_of_brokenPlaneSpace hω hKH hH hB hJeq hL hnd hKs hKt hJ
        hJc hreg hregEnd hx ⟨⟨y, hyx⟩, p⟩)⟩
    exact ⟨inferInstance, by
      rw [planeUnitChain_apply_of_floerDegree_ne_finrank hy, mul_zero, Nat.card_of_isEmpty,
        Nat.cast_zero]⟩

/-- **Finiteness of the once-broken planes of index one.** For regular data as in
`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`, if `deg x + 1 = dim_ℂ F`, then
there are only finitely many once-broken Floer planes in `B` with output `x`. -/
theorem finite_brokenPlaneSpace {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F) :
    Finite (ω.BrokenPlaneSpace K J Je x) := by
  have := (ω.finite_periodicOrbitsIn hL hB hnd).to_subtype
  have (y : {y : ω.periodicOrbitsIn H B // y ≠ x}) :=
    (finite_and_floerMatrix_mul_planeUnitChain hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg hregEnd
      y.property hx).1
  infer_instance

variable [Fintype (ω.periodicOrbitsIn H B)]

/-- **The differential of the unit chain counts once-broken planes.** For regular data as in
`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`, if `deg x + 1 = dim_ℂ F`, then
the coefficient at `x` of the Floer differential of the unit chain is the number modulo two of
once-broken Floer planes in `B` with output `x`. -/
theorem floerMatrix_mulVec_planeUnitChain_apply {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F) :
    (ω.floerMatrix Je B hHs *ᵥ ω.planeUnitChain K J B hHs) x =
      (Nat.card (ω.BrokenPlaneSpace K J Je x) : ZMod 2) := by
  classical
  have h (y : {y : ω.periodicOrbitsIn H B // y ≠ x}) :=
    finite_and_floerMatrix_mul_planeUnitChain hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg hregEnd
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
`TauCeti.SymplecticForm.planeUnitChain`. -/
theorem floerMatrix_mulVec_planeUnitChain_eq_zero_iff :
    ω.floerMatrix Je B hHs *ᵥ ω.planeUnitChain K J B hHs = 0 ↔
      ∀ x : ω.periodicOrbitsIn H B, floerDegree hHs x + 1 = Module.finrank ℂ F →
        Even (Nat.card (ω.BrokenPlaneSpace K J Je x)) := by
  have hcount {x} (h : floerDegree hHs x + 1 = Module.finrank ℂ F) :=
    floerMatrix_mulVec_planeUnitChain_apply hω hKH hH hB hJeq hL hnd hKs hKt hJ hJc hreg hregEnd h
  simp_rw [← ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h0 x h ↦ by rw [← hcount h, h0, Pi.zero_apply], fun h0 ↦ funext fun x ↦ ?_⟩
  by_cases h : floerDegree hHs x + 1 = Module.finrank ℂ F
  · rw [hcount h, h0 x h, Pi.zero_apply]
  · -- The differential lowers the degree by one, and the unit chain has degree `n`.
    rw [mulVec_apply_eq_sum, Pi.zero_apply]
    refine Finset.sum_eq_zero fun y _ ↦ by_contra fun hne ↦ h ?_
    rw [← floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hne),
      floerDegree_eq_finrank_of_planeUnitChain_ne_zero (right_ne_zero_of_mul hne)]

end Regular

end TauCeti.SymplecticForm
