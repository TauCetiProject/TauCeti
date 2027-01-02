/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.AsymptoticMap.Orientation
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Perturbation
public import TauCeti.LinearAlgebra.Determinant.Sign
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# The integral unit chain of a perturbation with an output end

The mod-two unit chain (`TauCeti.SymplecticForm.planeUnitChain`) of a perturbation `K` of the plane
which is `H(t) dt` far out on an output end counts, at an orbit `x` of `H` of degree `n`, the
solutions of the Floer equation on the plane with values in a set `B` and output `x`, for `2n` the
dimension. This file lifts the count to the integers. The datum needed is, for every orbit `x`, a
continuous orientation of the linearized Floer operators along the maps of the plane with output `x`
(`TauCeti.SymplecticForm.PlaneOrientations`). When the linearized operator `D_u` of a solution `u`
is bijective, its determinant line has a preferred orientation, and the sign of `u` is `1` if the
chosen orientation agrees with it at `u` and `-1` if not (`Module.Ray.detLineSign`). The coefficient
at `x` of the *integral unit chain* `TauCeti.SymplecticForm.signedPlaneUnitChain` is the sum of the
signs of the solutions with output `x`.

As in `TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Perturbation`, a solution with output `x`
is read in the end lift of the positive PSS plane, in which it is asymptotic to the reversed loop
`t ↦ x(-t)`. Only solutions with values in `B` are counted, and the counts are meant for data which
satisfy an a priori bound.

**Standing assumptions.** The chain is defined for any data on a symplectic vector space. The
results on the solutions assume that `K` and `J` are smooth and cylindrical on the end, that `B` is
compact, that the one-periodic orbits of `H` in `B` are nondegenerate, and that the suspended
Hamiltonian vector field `(t, x) ↦ (1, X_{H(t)}(x))` is globally Lipschitz. The existence of
orientations and the reduction modulo two assume moreover that the vector space is a complex inner
product space with `ω = Im ⟪·, ·⟫` and that `J` is compatible with `ω`.

* Orientations exist (`TauCeti.SymplecticForm.nonempty_planeOrientations`).
* Two choices of orientations give the same coefficients up to sign
  (`TauCeti.SymplecticForm.signedPlaneUnitChain_apply_eq_or_eq_neg`), and reversing the orientations
  at the orbits where a sign `σ` is `-1` multiplies the chain by `σ`
  (`TauCeti.SymplecticForm.signedPlaneUnitChain_apply_eq_mul`), as a change of the signs of the
  basis vectors of the chain group does.
* Every solution is a map of the space over which the operators are oriented, since its derivatives
  converge along the end (`TauCeti.SymplecticForm.IsFloerPlane.exists_coe_planeAsymptoticMap_eq`).
* The chain vanishes at the orbits whose action exceeds a bound given by the curvature of `K`
  (`TauCeti.SymplecticForm.signedPlaneUnitChain_apply_eq_zero`).
* If the linearized operators of the solutions are surjective, each solution counted has sign `1` or
  `-1`, so the integral unit chain reduces modulo two to the mod-two one
  (`TauCeti.SymplecticForm.intCast_signedPlaneUnitChain_apply`). If those of the connecting
  trajectories at the end are surjective too, the sums are finite
  (`TauCeti.SymplecticForm.finite_setOf_isFloerPlane`).

For an arbitrary choice of orientations the integral unit chain need not be a cycle of the integral
Floer complex. That needs the orientations to be compatible with the gluing of cylinders to the end,
which is not assumed here.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  counts of PSS planes.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the unit of the pair-of-pants product with integral coefficients.

## Provenance

The signed count, its dependence on the orientations and its reduction modulo two are adapted from
the signed count of pairs of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Signed`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {y : ℝ → V}

variable (ω K H J B) in
/-- A choice of **orientations for the planes with an output end**: for every one-periodic orbit `x`
of `H` in `B`, a continuous orientation of the linearized Floer operators along the maps of the
plane with output `x`. In the end lift of the positive PSS plane these maps are asymptotic to
`t ↦ x(-t)`. -/
abbrev PlaneOrientations : Type _ :=
  ∀ x : ω.periodicOrbitsIn H B, PlaneAsymptoticMap.FloerOrientation ω K J fun t ↦ x.val (-t)

variable (B) in
/-- **The signed number of Floer planes** in `B` asymptotic to a loop `y`, for a continuous
orientation `o` of the linearized Floer operators along the maps asymptotic to `y`: the sum of the
signs `Module.Ray.detLineSign` of `o` at the solutions. A solution whose linearized operator is not
bijective has sign zero. The sum is a `finsum`, which is zero if infinitely many solutions have a
nonzero sign; for regular data and solutions of index zero there are finitely many solutions
(`TauCeti.SymplecticForm.finite_setOf_isFloerPlane`). -/
def signedFloerPlaneCount (o : PlaneAsymptoticMap.FloerOrientation ω K J y) : ℤ :=
  ∑ᶠ u : {u : PlaneAsymptoticMap y // ω.IsFloerPlane K J B y u}, ((o u.val).detLineSign : ℤ)

/-- The signed number of Floer planes is the sum of the signs of the solutions. -/
theorem signedFloerPlaneCount_def (o : PlaneAsymptoticMap.FloerOrientation ω K J y) :
    signedFloerPlaneCount B o =
      ∑ᶠ u : {u : PlaneAsymptoticMap y // ω.IsFloerPlane K J B y u}, ((o u.val).detLineSign : ℤ) :=
  (rfl)

/-- The opposite orientation gives the opposite signed number. -/
@[simp]
theorem signedFloerPlaneCount_neg (o : PlaneAsymptoticMap.FloerOrientation ω K J y) :
    signedFloerPlaneCount B (-o) = -signedFloerPlaneCount B o := by
  simp only [signedFloerPlaneCount_def, DetLineFamilyOrientation.neg_apply,
    Module.Ray.detLineSign_neg, SignType.coe_neg, finsum_neg_distrib]

/-- If the signed number of Floer planes asymptotic to `y` is not zero, there is one. -/
theorem nonempty_floerPlaneSpace_of_signedFloerPlaneCount_ne_zero
    {o : PlaneAsymptoticMap.FloerOrientation ω K J y} (h : signedFloerPlaneCount B o ≠ 0) :
    (ω.floerPlaneSpace K J B y).Nonempty := by
  obtain ⟨u, -⟩ := exists_ne_zero_of_finsum_ne_zero h
  exact ⟨⟨u.val, u.property.contDiff.continuous⟩, mem_floerPlaneSpace.2 u.property⟩

/-- **The integral unit chain of a perturbation `K` with an output end**, for a choice of
orientations `o`, on the one-periodic orbits in `B` of the end Hamiltonian `H`. For `2n` the
dimension of `V`, its coefficient at an orbit `x` of degree `n` is the signed number of Floer planes
in `B` with output `x`, and at the orbits of other degrees it is zero. Solutions which leave `B` are
not counted. As for the mod-two chain `TauCeti.SymplecticForm.planeUnitChain`, the counts are meant
for regular data which satisfy an a priori bound. -/
def signedPlaneUnitChain (hH : ContDiff ℝ 2 (uncurry H)) (o : ω.PlaneOrientations K H J B) :
    ω.periodicOrbitsIn H B → ℤ :=
  fun x ↦ if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) then
    signedFloerPlaneCount B (o x) else 0

variable {hH : ContDiff ℝ 2 (uncurry H)} {o o' : ω.PlaneOrientations K H J B}
  {x : ω.periodicOrbitsIn H B}

/-- The coefficient of the integral unit chain at an orbit of any degree. -/
theorem signedPlaneUnitChain_apply : ω.signedPlaneUnitChain hH o x =
    if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) then
      signedFloerPlaneCount B (o x) else 0 :=
  (rfl)

/-- At an orbit of degree `n`, the coefficient of the integral unit chain is the signed number of
Floer planes with that output. -/
theorem signedPlaneUnitChain_apply_of_floerDegree_eq
    (h : floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ)) :
    ω.signedPlaneUnitChain hH o x = signedFloerPlaneCount B (o x) := by
  rw [signedPlaneUnitChain_apply, ite_eq_left h]

/-- The coefficient of the integral unit chain vanishes at the orbits of degree other than `n`. -/
theorem signedPlaneUnitChain_apply_of_floerDegree_ne
    (h : floerDegree hH x ≠ (Module.finrank ℝ V / 2 : ℕ)) : ω.signedPlaneUnitChain hH o x = 0 := by
  rw [signedPlaneUnitChain_apply, ite_eq_right h]

/-- **The integral unit chain has degree `n`**, half the dimension of `V`. -/
theorem floerDegree_eq_of_signedPlaneUnitChain_ne_zero (h : ω.signedPlaneUnitChain hH o x ≠ 0) :
    floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) :=
  not_imp_comm.1 signedPlaneUnitChain_apply_of_floerDegree_ne h

/-- If the coefficient of the integral unit chain at `x` is nonzero, there is a Floer plane with
output `x`. -/
theorem nonempty_floerPlaneSpace_of_signedPlaneUnitChain_ne_zero
    (h : ω.signedPlaneUnitChain hH o x ≠ 0) :
    (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)).Nonempty := by
  rw [signedPlaneUnitChain_apply_of_floerDegree_eq
    (floerDegree_eq_of_signedPlaneUnitChain_ne_zero h)] at h
  exact nonempty_floerPlaneSpace_of_signedFloerPlaneCount_ne_zero h

/-! ### The dependence on the orientations -/

/-- Replacing the orientation at `x` by its opposite negates the coefficient of the integral unit
chain at `x`. -/
theorem signedPlaneUnitChain_apply_of_eq_neg (ho : o' x = -o x) :
    ω.signedPlaneUnitChain hH o' x = -ω.signedPlaneUnitChain hH o x := by
  rw [signedPlaneUnitChain_apply, signedPlaneUnitChain_apply, ho, signedFloerPlaneCount_neg]
  split_ifs <;> simp

/-- **A sign change of the orientations** multiplies the integral unit chain by the same signs. Let
`σ` be a choice of a sign for every orbit of `H` in `B`. Reversing the orientations at the orbits
`x` with `σ x = -1` multiplies the coefficient at `x` by `σ x`. -/
theorem signedPlaneUnitChain_apply_eq_mul (σ : ω.periodicOrbitsIn H B → ℤˣ)
    (ho : ∀ x, o' x = if σ x = 1 then o x else -o x) (x : ω.periodicOrbitsIn H B) :
    ω.signedPlaneUnitChain hH o' x = σ x * ω.signedPlaneUnitChain hH o x := by
  have ho' := ho x
  split_ifs at ho' with h
  · rw [h, Units.val_one, one_mul, signedPlaneUnitChain_apply, signedPlaneUnitChain_apply, ho']
  · rw [(Int.units_eq_one_or _).resolve_left h, signedPlaneUnitChain_apply_of_eq_neg ho',
      Units.val_neg, Units.val_one, neg_one_mul]

/-- **The coefficients do not depend on the orientations, up to sign.** If far out on the output end
the perturbation `K` is `H(t) dt`, for a Hamiltonian `H` of period one, and the structures `J` are
`J_e(t, x)`, then the coefficients at `x` of the integral unit chains of two choices of orientations
are equal or opposite. -/
theorem signedPlaneUnitChain_apply_eq_or_eq_neg {T₀ : ℝ} {Je : ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hHp : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (o o' : ω.PlaneOrientations K H J B) (x : ω.periodicOrbitsIn H B) :
    ω.signedPlaneUnitChain hH o' x = ω.signedPlaneUnitChain hH o x ∨
      ω.signedPlaneUnitChain hH o' x = -ω.signedPlaneUnitChain hH o x := by
  refine (PlaneAsymptoticMap.FloerOrientation.eq_or_eq_neg (H := fun t x ↦ -H (-t) x)
    (Je := fun t ↦ Je (-t)) (eq_smul_endAngularForm_positive_of_negative hKH)
    (by simpa using negative.periodic_endSign_mul hHp)
    (fun _ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ) hKs hKt hJ
    (o' x) (o x)).imp (fun ho ↦ ?_) signedPlaneUnitChain_apply_of_eq_neg
  rw [signedPlaneUnitChain_apply, signedPlaneUnitChain_apply, ho]

end Defs

/-! ### The action filtration and solutions as asymptotic maps -/

section Solutions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {L : ℝ≥0} {y : ℝ → V}

/-- **The integral unit chain is supported on orbits of small action.** Under the assumptions of
`TauCeti.SymplecticForm.planeUnitChain_apply_eq_zero`, if the integrated curvature of `K` is at
least `-C` along every Floer plane in `B` with output `x`, and the action of `x` is greater than
`C`, then the integral unit chain vanishes at `x`, for every choice of orientations. -/
theorem signedPlaneUnitChain_apply_eq_zero
    (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {hHs : ContDiff ℝ 2 (uncurry H)} {o : ω.PlaneOrientations K H J B} {C : ℝ}
    {x : ω.periodicOrbitsIn H B}
    (hC : ∀ u, ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u →
      -C ≤ ∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    (hx : C < ω.hamiltonianAction H x) :
    ω.signedPlaneUnitChain hHs o x = 0 := by
  by_contra h
  obtain ⟨u, hu⟩ := nonempty_floerPlaneSpace_of_signedPlaneUnitChain_ne_zero h
  rw [mem_floerPlaneSpace] at hu
  exact hx.not_ge (hamiltonianAction_le_of_isFloerPlane_comp_neg hKH hH hB hJt hJeq hKs hKt hJ hu
    (hC u hu))

/-- **Floer planes are asymptotic maps.** Let `K` and `J` be smooth, and on the end of the positive
plane equal to `H(t) dt` and `J_e(t, x)`, with `J` tamed by `ω` over a compact set `B`. Suppose that
the suspended Hamiltonian vector field of `H` is globally Lipschitz and that the one-periodic orbits
of `H` in `B` are nondegenerate. Then a Floer plane in `B` asymptotic to `y` is a map of the space
`TauCeti.Floer.PlaneAsymptoticMap y`: its first derivatives converge uniformly along the end, by
exponential decay. -/
theorem IsFloerPlane.exists_coe_planeAsymptoticMap_eq
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {u : ℝ × ℝ → V} (hu : ω.IsFloerPlane K J B y u) : ∃ w : PlaneAsymptoticMap y, ⇑w = u := by
  obtain ⟨E, hE⟩ := exists_forall_mem_floerPlanes hKH hH hB hJt hJeq (hKs.of_le (by simp))
    (hKt.of_le (by simp)) (hJ.of_le (by simp))
  obtain ⟨x, -, hx, -, -, κ, hκ, C, hC⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_floer_plane hKH hH hB
      (fun t x hx ↦ ω.tames_endStructure_of_eq (fun z ↦ hJt z x hx) hJeq t) hJeq hL hnd hKs hKt hJ
      hu.contDiff hu.mem hu.isComplexLinearMap
      (((lintegral_floerEnergyDensity_le_of_mem_floerPlanes (hE y u hu)).trans_lt
        ENNReal.ofReal_lt_top).ne)
  have hlim := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  obtain rfl : x = y := funext fun t ↦ tendsto_nhds_unique
    ((tendstoUniformly_of_eventually_norm_sub_le hlim (hC.mono fun s hs t ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t))).tendsto_at t)
    (hu.tendstoUniformly.tendsto_at t)
  exact ⟨⟨u, hu.contDiff, hu.tendstoUniformly, tendstoUniformly_of_eventually_norm_sub_le hlim
    (hC.mono fun s hs t ↦ by
      rw [(hx t).deriv]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t))⟩, rfl⟩

end Solutions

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
  (hH : Periodic H 1)
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hJc : ∀ z x, ω.Compatible (J z x))
  {hHs : ContDiff ℝ 2 (uncurry H)}

include hω hKH hH hJeq hnd hJc

/-- **Orientations exist.** Let `K` be `C⁴` and `J` be `C³`, equal to `H(t) dt` and `J_e(t, x)` far
out on the output end, with `J` compatible with `ω = Im ⟪·, ·⟫`. If the suspended Hamiltonian vector
field of `H` is globally Lipschitz and the one-periodic orbits of `H` in `B` are nondegenerate, then
for every such orbit `x` the linearized Floer operators along the maps of the plane with output `x`
have a continuous orientation. The set `B` need not be compact. -/
theorem nonempty_planeOrientations
    (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    Nonempty (ω.PlaneOrientations K H J B) := by
  have hHs : ContDiff ℝ 2 (uncurry H) :=
    (contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ
      hJc).1.of_le (by norm_num)
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH
    hnd
  exact ⟨fun x ↦ (PlaneAsymptoticMap.FloerOrientation.nonempty hω (H := fun t x ↦ -H (-t) x)
    (Je := fun t ↦ Je (-t)) (eq_smul_endAngularForm_positive_of_negative hKH)
    (by simpa using negative.periodic_endSign_mul hH)
    (fun _ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ) hKs hKt hJ hJc
    hL' (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField
      (periodicOrbitsIn.hasDerivAt x))
    (fun y hyp hy hyx ↦ hnd' y hyp hy fun t ↦ by
      obtain ⟨s, hs⟩ := hyx t
      exact hs ▸ periodicOrbitsIn.apply_mem x (-s)) hHs.uncurry_neg_comp_neg).some⟩

variable (hB : IsCompact B)
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))

include hB hKs hKt hJ

omit hω in
/-- The Floer planes with output `x`, as asymptotic maps, are the elements of the moduli space
`TauCeti.SymplecticForm.floerPlaneSpace`. -/
private theorem bijective_toContinuousMap (x : ω.periodicOrbitsIn H B) :
    Bijective fun u : {u : PlaneAsymptoticMap fun t ↦ x.val (-t) //
        ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u} ↦
      (⟨⟨u.val, u.val.contDiff.continuous⟩, mem_floerPlaneSpace.2 u.property⟩ :
        ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) := by
  refine ⟨fun u v h ↦ Subtype.ext (DFunLike.coe_injective
    (congrArg (fun w : C(ℝ × ℝ, F) ↦ ⇑w) (Subtype.ext_iff.1 h))), fun v ↦ ?_⟩
  have hHs := (contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ hJc).1
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  obtain ⟨w, hw⟩ := (isFloerPlane_val v).exists_coe_planeAsymptoticMap_eq
    (H := fun t x ↦ -H (-t) x) (Je := fun t ↦ Je (-t))
    (eq_smul_endAngularForm_positive_of_negative hKH)
    (by simpa using negative.periodic_endSign_mul hH) hB (fun z x _ ↦ (hJc z x).tames)
    (fun _ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ) hL'
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL'
      (hHs.of_le (by simp)) hH hnd) hKs hKt hJ
  exact ⟨⟨w, hw ▸ isFloerPlane_val v⟩, Subtype.ext (DFunLike.coe_injective hw)⟩

variable
  (hreg : ∀ y u, ω.IsFloerPlane K J B y u → Surjective
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))

include hreg

/-- **The signed sums are finite.** For regular data as in
`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`, if `deg x = dim_ℂ F`, there are
finitely many solutions in the sum `TauCeti.SymplecticForm.signedFloerPlaneCount` which is the
coefficient of the integral unit chain at `x`. -/
theorem finite_setOf_isFloerPlane
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    {x : ω.periodicOrbitsIn H B} (hx : floerDegree hHs x = Module.finrank ℂ F) :
    {u : PlaneAsymptoticMap fun t ↦ x.val (-t) |
      ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u}.Finite :=
  have := finite_floerPlaneSpace_of_floerDegree_eq hω hKH hH hB hJeq hL hnd hJc hKs hKt hJ hreg
    hregEnd hx
  finite_coe_iff.1 <| Finite.of_injective _
    (bijective_toContinuousMap hKH hH hJeq hL hnd hJc hB hKs hKt hJ x).injective

/-- **The signed number of planes reduces modulo two to their number**, for every orientation, at an
orbit `x` of degree `dim_ℂ F`. The linearized operators of the Floer planes in `B` are assumed to be
surjective, but not those of the connecting trajectories at the end. -/
theorem intCast_signedFloerPlaneCount {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x = Module.finrank ℂ F)
    (o : PlaneAsymptoticMap.FloerOrientation ω K J fun t ↦ x.val (-t)) :
    (signedFloerPlaneCount B o : ZMod 2) =
      Nat.card (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) := by
  -- Every solution has a nonzero sign, since its linearized operator is bijective.
  have hsign (u : {u : PlaneAsymptoticMap fun t ↦ x.val (-t) //
      ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u}) :
      ∃ s : ℤˣ, ((o u.val).detLineSign : ℤ) = s := by
    obtain ⟨hF, hi⟩ := isFredholm_and_index_eq_of_isFloerPlane_comp_neg (hHs := hHs) hω hKH hH hB
      hJeq hL hnd hJc (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp)) u.property
    have h0 : (o u.val).detLineSign ≠ 0 := fun h ↦ (Module.Ray.detLineSign_eq_zero_iff _).1 h
      (ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hF.finite_ker
        (hreg _ _ u.property) (by rw [hi, hx, sub_self]))
    rcases SignType.trichotomy (o u.val).detLineSign with h | h | h
    · exact ⟨-1, by simp [h]⟩
    · exact absurd h h0
    · exact ⟨1, by simp [h]⟩
  choose s hs using hsign
  rw [signedFloerPlaneCount_def, finsum_congr hs, Int.cast_finsum_units_eq_natCard,
    Nat.card_congr (Equiv.ofBijective _
      (bijective_toContinuousMap hKH hH hJeq hL hnd hJc hB hKs hKt hJ x))]

/-- **The integral unit chain reduces modulo two to the mod-two unit chain**, for every choice of
orientations. Let `K` and `J` be smooth, equal to `H(t) dt` and `J_e(t, x)` far out on the output
end, with `J` compatible with `ω = Im ⟪·, ·⟫`, let `B` be compact, and let the one-periodic orbits
of `H` in `B` be nondegenerate, where the suspended Hamiltonian vector field of `H` is globally
Lipschitz. The linearized operators of the Floer planes in `B` are assumed to be surjective
(`hreg`). -/
theorem intCast_signedPlaneUnitChain_apply (o : ω.PlaneOrientations K H J B)
    (x : ω.periodicOrbitsIn H B) :
    (ω.signedPlaneUnitChain hHs o x : ZMod 2) = ω.planeUnitChain K J B hHs x := by
  rw [signedPlaneUnitChain_apply, planeUnitChain_apply]
  split_ifs with h
  · rw [finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos] at h
    exact intCast_signedFloerPlaneCount hω hKH hH hJeq hL hnd hJc hB hKs hKt hJ hreg h _
  · exact Int.cast_zero

end Regular

end TauCeti.SymplecticForm
