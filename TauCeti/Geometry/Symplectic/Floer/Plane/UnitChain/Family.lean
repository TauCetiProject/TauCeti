/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Family
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Perturbation
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data

/-!
# The mod-two chain of a family of Floer planes

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. Let the perturbations `K_p` and the compatible almost complex structures
`J_p(z, x)` on the plane `ℂ` depend on a parameter `p` in a finite-dimensional space `P`, with data
`H(t) dt` and `J_e(t, x)` on the end of the negative PSS plane which do not depend on `p`, and let
`C ⊆ P` and `B ⊆ F` be compact. The unit chain `TauCeti.SymplecticForm.planeUnitChain` counts the
rigid solutions with values in `B` for a single datum. This file counts the rigid solutions of the
family: the pairs `(p, u)` of a parameter `p ∈ C` and a Floer plane `u` in `B` for `(K_p, J_p)` with
output `x`, for the orbits `x` with `deg x = n + dim P`. For a path of data, `P = ℝ` and
`C = [0, 1]`, this is the candidate for a chain homotopy between the unit chains at the two ends,
studied in `TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Homotopy`.

The family is called *regular* over `C` if the extended operators
`TauCeti.SymplecticForm.floerPlaneExtendedOperator` at all pairs `(p, u)` with `p ∈ C`, and the
linearized operators of all nonstationary connecting trajectories in `B` of `(H, J_e)`, are onto.

* **The chain.** `TauCeti.SymplecticForm.planeFamilyUnitChain` has degree `n + dim P`. For a single
  datum, seen as a family over a point, it is the unit chain
  (`TauCeti.SymplecticForm.planeFamilyUnitChain_singleton`).
* **Exceptional solutions.** If every datum over `C` is itself regular and `dim P > 0`, then the
  chain is zero, since a regular plane has an output of degree at most `n`
  (`TauCeti.SymplecticForm.planeFamilyUnitChain_eq_zero`). So the chain counts solutions at the
  parameters where the single data fail to be regular.
* **The differential.** For a family which is smooth over a neighbourhood of `C` and regular over
  `C`, and `deg x + 1 = n + dim P`, there are finitely many pairs of a connecting trajectory from
  `x` to an orbit `y ≠ x` and a solution of the family with output `y`
  (`TauCeti.SymplecticForm.finite_brokenPlaneFamilySpace`), and the coefficient at `x` of the Floer
  differential of the chain is their number modulo two
  (`TauCeti.SymplecticForm.floerMatrix_mulVec_planeFamilyUnitChain_apply`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit and the independence of the auxiliary data.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

/-! ### The chain -/

section Defs

/-- The space of **once-broken solutions of a family of Floer planes** in `B` with output `x`. An
element consists of an orbit `y ≠ x` of `H` in `B`, the class modulo translation of a connecting
trajectory of `(H, J_e)` from `x` to `y`, and a pair of a parameter `p ∈ C` and a Floer plane of
`(K_p, J_p)` with output `y`. For a single datum this is
`TauCeti.SymplecticForm.BrokenPlaneSpace`. -/
abbrev BrokenPlaneFamilySpace {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (K : P → ℂ → V → ℂ →L[ℝ] ℝ)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (Je : ℝ → V → AlmostComplexStructure V)
    (C : Set P) {H : ℝ → V → ℝ} {B : Set V} (x : ω.periodicOrbitsIn H B) : Type _ :=
  Σ y : {y : ω.periodicOrbitsIn H B // y ≠ x},
    ω.ConnectingModuliSpace H Je B x y.val × ω.floerPlaneFamilySpace K J B C fun t ↦ y.val.val (-t)

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {C : Set P}

variable (ω K J B C) in
/-- **The mod-two chain of a family of Floer planes** `(K_p, J_p)`, `p ∈ C`, with an output end, on
the one-periodic orbits in `B` of the end Hamiltonian `H`. For `2n` the dimension of `V`, its
coefficient at an orbit `x` of degree `n + dim P` is the number modulo two of pairs `(p, u)` of a
parameter `p ∈ C` and a Floer plane `u` in `B` for `(K_p, J_p)` with output `x`
(`TauCeti.SymplecticForm.floerPlaneFamilySpace`). At the orbits of other degrees it is zero.

The number is `Nat.card`, which is zero for an infinite set; for a family which is smooth over a
neighbourhood of the compact set `C` and regular over `C`, the sets counted here are finite, by
`TauCeti.SymplecticForm.finite_floerPlaneFamilySpace_of_floerDegree_eq`. Solutions which leave `B`
are not counted. -/
noncomputable def planeFamilyUnitChain (hH : ContDiff ℝ 2 (uncurry H)) :
    ω.periodicOrbitsIn H B → ZMod 2 :=
  fun x ↦ if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) + Module.finrank ℝ P then
    (Nat.card (ω.floerPlaneFamilySpace K J B C fun t ↦ x.val (-t)) : ZMod 2) else 0

variable {hH : ContDiff ℝ 2 (uncurry H)} {x : ω.periodicOrbitsIn H B}

/-- The coefficient of the chain of a family at an orbit of any degree. -/
theorem planeFamilyUnitChain_apply : ω.planeFamilyUnitChain K J B C hH x =
    if floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) + Module.finrank ℝ P then
      (Nat.card (ω.floerPlaneFamilySpace K J B C fun t ↦ x.val (-t)) : ZMod 2) else 0 :=
  (rfl)

/-- At an orbit of degree `n + dim P`, the coefficient of the chain of a family is the number of
solutions of the family with that output, modulo two. -/
theorem planeFamilyUnitChain_apply_of_floerDegree_eq
    (h : floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) + Module.finrank ℝ P) :
    ω.planeFamilyUnitChain K J B C hH x =
      (Nat.card (ω.floerPlaneFamilySpace K J B C fun t ↦ x.val (-t)) : ZMod 2) := by
  rw [planeFamilyUnitChain_apply, ite_eq_left h]

/-- The coefficient of the chain of a family vanishes at the orbits of degree other than
`n + dim P`. -/
theorem planeFamilyUnitChain_apply_of_floerDegree_ne
    (h : floerDegree hH x ≠ (Module.finrank ℝ V / 2 : ℕ) + Module.finrank ℝ P) :
    ω.planeFamilyUnitChain K J B C hH x = 0 := by
  rw [planeFamilyUnitChain_apply, ite_eq_right h]

/-- **The chain of a family has degree `n + dim P`**, for `n` half the dimension of `V`. -/
theorem floerDegree_eq_of_planeFamilyUnitChain_ne_zero
    (h : ω.planeFamilyUnitChain K J B C hH x ≠ 0) :
    floerDegree hH x = (Module.finrank ℝ V / 2 : ℕ) + Module.finrank ℝ P :=
  not_imp_comm.1 planeFamilyUnitChain_apply_of_floerDegree_ne h

/-- If the coefficient of the chain of a family at `x` is nonzero, the family has a solution with
output `x`. -/
theorem nonempty_floerPlaneFamilySpace_of_planeFamilyUnitChain_ne_zero
    (h : ω.planeFamilyUnitChain K J B C hH x ≠ 0) :
    (ω.floerPlaneFamilySpace K J B C fun t ↦ x.val (-t)).Nonempty := by
  rw [planeFamilyUnitChain_apply_of_floerDegree_eq
    (floerDegree_eq_of_planeFamilyUnitChain_ne_zero h)] at h
  exact nonempty_coe_sort.1 (Nat.card_ne_zero.1 fun h0 ↦ h (by rw [h0, Nat.cast_zero])).1

/-- The chain of a family over no parameters is zero. -/
@[simp]
theorem planeFamilyUnitChain_empty : ω.planeFamilyUnitChain K J B ∅ hH = 0 :=
  funext fun _ ↦ by_contra fun h ↦ by
    simpa using nonempty_floerPlaneFamilySpace_of_planeFamilyUnitChain_ne_zero h

/-- **The chain of a family over a point is the unit chain.** If the space of parameters is zero,
the chain of the family over `{p}` is the unit chain of the datum `(K_p, J_p)`. -/
theorem planeFamilyUnitChain_singleton [Subsingleton P] (p : P) :
    ω.planeFamilyUnitChain K J B {p} hH = ω.planeUnitChain (K p) (J p) B hH := by
  funext x
  rw [planeFamilyUnitChain_apply, planeUnitChain_apply,
    Module.finrank_zero_of_subsingleton (M := P), Nat.cast_zero, add_zero,
    floerPlaneFamilySpace_singleton, Nat.card_coe_set_eq, ncard_prod, ncard_singleton, one_mul,
    Nat.card_coe_set_eq]

end Defs

section Complex

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {B : Set F} {L : ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

section Degree

variable {C : Set P} {hHs : ContDiff ℝ 2 (uncurry H)} {x : ω.periodicOrbitsIn H B}

/-- At an orbit of degree `dim_ℂ F + dim P`, the coefficient of the chain of a family is the number
of solutions of the family with that output, modulo two. -/
theorem planeFamilyUnitChain_apply_of_floerDegree_eq_finrank
    (h : floerDegree hHs x = Module.finrank ℂ F + Module.finrank ℝ P) :
    ω.planeFamilyUnitChain K J B C hHs x =
      (Nat.card (ω.floerPlaneFamilySpace K J B C fun t ↦ x.val (-t)) : ZMod 2) :=
  planeFamilyUnitChain_apply_of_floerDegree_eq <| by
    rw [h, finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]

/-- **The chain of a family has degree `dim_ℂ F + dim P`.** -/
theorem floerDegree_eq_finrank_of_planeFamilyUnitChain_ne_zero
    (h : ω.planeFamilyUnitChain K J B C hHs x ≠ 0) :
    floerDegree hHs x = Module.finrank ℂ F + Module.finrank ℝ P := by
  rw [floerDegree_eq_of_planeFamilyUnitChain_ne_zero h, finrank_real_of_complex,
    Nat.mul_div_cancel_left _ two_pos]

end Degree

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hH : Periodic H 1) (hB : IsCompact B)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  {hHs : ContDiff ℝ 2 (uncurry H)}

include hω hH hB hnd

/-- **The chain of a family of regular data is zero.** Let every datum `(K_p, J_p)`, `p ∈ C`,
satisfy the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`, and let the linearized
operator `D_{p,u}` of every Floer plane `u` in `B` for it be onto. If `dim P > 0`, then the chain of
the family vanishes: the output of such a plane has degree at most `dim_ℂ F`. -/
theorem planeFamilyUnitChain_eq_zero [FiniteDimensional ℝ P] [Nontrivial P] {C : Set P}
    (hKH : ∀ p ∈ C, ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K p w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hJeq : ∀ p ∈ C, ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ →
      J p (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJc : ∀ p ∈ C, ∀ z x, ω.Compatible (J p z x))
    (hKs : ∀ p ∈ C,
      ContDiff ℝ 4 (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ∀ p ∈ C,
      ContDiff ℝ 4 (uncurry fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ∀ p ∈ C, ContDiff ℝ 3
      (fun q : (ℝ × ℝ) × F ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap))
    (hreg : ∀ p ∈ C, ∀ y u, ω.IsFloerPlane (K p) (J p) B y u → Surjective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    ω.planeFamilyUnitChain K J B C hHs = 0 := by
  refine funext fun x ↦ by_contra fun h ↦ ?_
  obtain ⟨⟨p, u⟩, hq⟩ := nonempty_floerPlaneFamilySpace_of_planeFamilyUnitChain_ne_zero h
  obtain ⟨hp, hu⟩ := mem_floerPlaneFamilySpace.1 hq
  rw [mem_floerPlaneSpace] at hu
  have h₁ := floerDegree_le_finrank_of_isFloerPlane_comp_neg (hHs := hHs) hω (hKH p hp) hH hB
    (hJeq p hp) hL hnd (hJc p hp) (hKs p hp) (hKt p hp) (hJ p hp) hu (hreg p hp _ _ hu)
  have h₂ := floerDegree_eq_finrank_of_planeFamilyUnitChain_ne_zero h
  have h₃ : 0 < Module.finrank ℝ P := Module.finrank_pos
  omega

/-! ### The differential -/

variable [FiniteDimensional ℝ P] {O C : Set P} (hO : IsOpen O)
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
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hC : IsCompact C) (hCO : C ⊆ O)
  (hreg : ∀ p ∈ C, ∀ y u, ω.IsFloerPlane (K p) (J p) B y u →
    Surjective (ω.floerPlaneExtendedOperator K J p u))
  (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))

include hO hKH hJeq hJc hKs hKt hJ hC hCO hreg hregEnd

/-- For a regular family and an orbit `x` of degree `n + dim P - 1`, the once-broken solutions of
the family with output `x` are finite in number, and the coefficient at `x` of the differential of
the chain of the family counts them. -/
private theorem finite_brokenPlaneFamilySpace_and_floerMatrix_mulVec_apply
    [Fintype (ω.periodicOrbitsIn H B)] {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F + Module.finrank ℝ P) :
    Finite (ω.BrokenPlaneFamilySpace K J Je C x) ∧
      (ω.floerMatrix Je B hHs *ᵥ ω.planeFamilyUnitChain K J B C hHs) x =
        (Nat.card (ω.BrokenPlaneFamilySpace K J Je C x) : ZMod 2) := by
  obtain rfl | ⟨p₀, hp₀⟩ := C.eq_empty_or_nonempty
  · have : IsEmpty (ω.BrokenPlaneFamilySpace K J Je ∅ x) :=
      ⟨fun b ↦ (mem_floerPlaneFamilySpace.1 b.2.2.property).1⟩
    exact ⟨inferInstance, by simp⟩
  have hO₀ := hCO hp₀
  obtain ⟨hHt, hJe, hJp, hJec⟩ := contDiff_and_periodic_and_compatible_endData_negative
    (hKH p₀ hO₀) hH (hJeq p₀ hO₀) (hKs.contDiff_slice hO₀) (hKt.contDiff_slice hO₀)
    (hJ.contDiff_slice hO₀) (hJc p₀ hO₀)
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  refine finite_sigma_and_floerMatrix_mulVec_apply hω hH hJp hJec hL hnd hregEnd hB hHt hJe
    (fun y hy ↦ ⟨finite_floerPlaneFamilySpace_of_floerDegree_eq hω hH hB hL hnd hO hKH hJeq hJc hKs
      hKt hJ hC hCO hreg hregEnd (hy.trans hx),
      planeFamilyUnitChain_apply_of_floerDegree_eq_finrank (hy.trans hx)⟩) fun y ⟨q⟩ ↦ ?_
  obtain ⟨hp, hu⟩ := mem_floerPlaneFamilySpace.1 q.property
  rw [mem_floerPlaneSpace] at hu
  have hp' := hCO hp
  exact hx ▸ floerDegree_le_finrank_add_finrank_of_isFloerPlane_comp_neg hω hH hB hL hnd
    (hKH _ hp') (hJeq _ hp') (hJc _ hp') ((hKs.contDiff_slice hp').of_le (hle (n := 4)))
    ((hKt.contDiff_slice hp').of_le (hle (n := 4)))
    ((hJ.contDiff_slice hp').of_le (hle (n := 3))) hu (hreg _ hp _ _ hu)

/-- **Finiteness of the once-broken solutions of a family.** For a regular family as in
`TauCeti.SymplecticForm.finite_floerPlaneFamilySpace_of_floerDegree_eq`, if
`deg x + 1 = dim_ℂ F + dim P`, then the family has only finitely many once-broken solutions in `B`
over `C` with output `x`. -/
theorem finite_brokenPlaneFamilySpace {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F + Module.finrank ℝ P) :
    Finite (ω.BrokenPlaneFamilySpace K J Je C x) := by
  have := (ω.finite_periodicOrbitsIn hL hB hnd).fintype
  exact (finite_brokenPlaneFamilySpace_and_floerMatrix_mulVec_apply hω hH hB hL hnd hO hKH hJeq hJc
    hKs hKt hJ hC hCO hreg hregEnd hx).1

/-- **The differential of the chain of a family counts once-broken solutions.** For a regular family
as in `TauCeti.SymplecticForm.finite_floerPlaneFamilySpace_of_floerDegree_eq`, if
`deg x + 1 = dim_ℂ F + dim P`, then the coefficient at `x` of the Floer differential of the chain of
the family is the number modulo two of its once-broken solutions in `B` over `C` with output
`x`. -/
theorem floerMatrix_mulVec_planeFamilyUnitChain_apply [Fintype (ω.periodicOrbitsIn H B)]
    {x : ω.periodicOrbitsIn H B}
    (hx : floerDegree hHs x + 1 = Module.finrank ℂ F + Module.finrank ℝ P) :
    (ω.floerMatrix Je B hHs *ᵥ ω.planeFamilyUnitChain K J B C hHs) x =
      (Nat.card (ω.BrokenPlaneFamilySpace K J Je C x) : ZMod 2) :=
  (finite_brokenPlaneFamilySpace_and_floerMatrix_mulVec_apply hω hH hB hL hnd hO hKH hJeq hJc hKs
    hKt hJ hC hCO hreg hregEnd hx).2

end Complex

end TauCeti.SymplecticForm
