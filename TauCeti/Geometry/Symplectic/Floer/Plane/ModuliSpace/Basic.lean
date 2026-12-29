/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Plane.EnergyBound
import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# The moduli space of Floer planes asymptotic to an orbit

Let `(V, ω)` be a finite-dimensional symplectic vector space, `K` a Hamiltonian perturbation and
`J(z, x)` a family of almost complex structures on the plane `ℂ`, and `B ⊆ V`. The planes
`u : ℂ → V` in `B` that solve the Floer equation `(du - X_K)^{0,1} = 0` and converge at the
cylindrical end to a one-periodic orbit `x` are counted by the Piunikhin–Salamon–Schwarz map and the
unit of Floer homology. This file defines the space of these planes, and shows that for confined
planes the conditions at the end are stable.

* `TauCeti.SymplecticForm.IsFloerPlane` is the condition on a map, and
  `TauCeti.SymplecticForm.floerPlaneSpace` the space of the solutions, a subspace of `C(ℝ × ℝ, V)`
  with the compact-open topology. It is Hausdorff and second countable as such a subspace. The
  planes whose loops along the end of the negative PSS plane converge to `x` form the space for the
  reversed loop `t ↦ x(-t)` (`TauCeti.SymplecticForm.mem_floerPlaneSpace_comp_neg`).
* **Every confined solution is asymptotic to an orbit.** Suppose that far out on the end `K` is
  `H(t) dt`, that `B` is compact and `ω` tames `J` on `B`, and that the one-periodic orbits of `H`
  in `B` are nondegenerate. Then every solution with values in `B` is a Floer plane asymptotic to
  one of these orbits (`TauCeti.SymplecticForm.exists_isFloerPlane_and_tendsto_hamiltonianAction`).
* **The asymptotic orbit is locally constant.** A solution in `B` whose loops far out on the end
  stay close to a nondegenerate orbit is asymptotic to it
  (`TauCeti.SymplecticForm.exists_pos_forall_isFloerPlane_of_eventually_norm_sub_le`), so solutions
  in `B` uniformly close to a Floer plane have the same asymptotic orbit
  (`TauCeti.SymplecticForm.IsFloerPlane.exists_pos_forall_isFloerPlane_of_norm_sub_le`).
* **Action and energy.** Floer planes asymptotic to `x` have uniformly bounded energy, the loop `x`
  is an orbit, and the actions of their loops tend to that of `x`
  (`TauCeti.SymplecticForm.IsFloerPlane.hasDerivAt_and_tendsto_hamiltonianAction` and
  `TauCeti.SymplecticForm.IsFloerPlane.exists_forall_mem_floerPlanes`). No nondegeneracy is needed
  here, as the asymptotic loop is part of the condition on the plane. So the results on
  `TauCeti.SymplecticForm.floerPlanes`, where the energy bound and the limit of the actions are
  prescribed instead of the orbit, apply to them.
* **Convergence.** Pointwise convergence of Floer planes to a `C¹` map gives locally uniform
  convergence of their derivatives
  (`TauCeti.SymplecticForm.IsFloerPlane.tendstoLocallyUniformly_fderiv`). The same holds for
  planes with a common asymptotic loop, read in the end lift at heights tending to infinity
  (`TauCeti.SymplecticForm.IsFloerPlane.tendstoLocallyUniformly_fderiv_comp_realChart_add`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lectures 1 and 3.
-/

public section

open Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart realChart_mk)
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Floer planes asymptotic to a loop.** For a perturbation `K` and almost complex structures
`J(z, x)` on the plane, in the real coordinates `ℝ × ℝ ≃ ℂ`, a set `B ⊆ V` and a map `x : ℝ → V`,
a map `u` of the plane is a Floer plane in `B` asymptotic to `x` when it is `C¹`, has values in `B`,
solves the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, and its loops `t ↦ u(φ(s, t))`
converge to `x` uniformly as `s → ∞`, for the end lift `φ(s, t) = exp (2π (s + i t))` of the
positive PSS plane. -/
structure IsFloerPlane (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (B : Set V) (x : ℝ → V) (u : ℝ × ℝ → V) :
    Prop where
  /-- A Floer plane is of class `C¹`. -/
  contDiff : ContDiff ℝ 1 u
  /-- The values of a Floer plane in `B` lie in `B`. -/
  mem : ∀ z, u z ∈ B
  /-- A Floer plane solves the Floer equation. -/
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)
  /-- The loops of a Floer plane converge uniformly to the asymptotic loop. -/
  tendstoUniformly : TendstoUniformly
    (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop

/-- The **moduli space of Floer planes** in `B` asymptotic to `x`: the set of the solutions, in the
space `C(ℝ × ℝ, V)` of continuous maps with the compact-open topology. Unlike the equation on the
cylinder, the Floer equation on the plane is not invariant under translations along the end, so no
quotient is taken. -/
def floerPlaneSpace (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (B : Set V) (x : ℝ → V) : Set C(ℝ × ℝ, V) :=
  {u | ω.IsFloerPlane K J B x u}

variable {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {x : ℝ → V}

@[simp]
theorem mem_floerPlaneSpace {u : C(ℝ × ℝ, V)} :
    u ∈ ω.floerPlaneSpace K J B x ↔ ω.IsFloerPlane K J B x u :=
  Iff.rfl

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

/-- An element of the moduli space of Floer planes is a Floer plane. -/
theorem isFloerPlane_val (u : ω.floerPlaneSpace K J B x) : ω.IsFloerPlane K J B x u.val :=
  mem_floerPlaneSpace.1 u.property

namespace IsFloerPlane

variable {u : ℝ × ℝ → V}

/-- A Floer plane in `B` is a Floer plane in every larger set. -/
theorem mono {B' : Set V} (hu : ω.IsFloerPlane K J B x u) (hB : B ⊆ B') :
    ω.IsFloerPlane K J B' x u :=
  { hu with mem := fun z ↦ hB (hu.mem z) }

/-- The asymptotic loop of a Floer plane has period one. -/
theorem periodic (hu : ω.IsFloerPlane K J B x u) : Periodic x 1 := fun t ↦
  tendsto_nhds_unique (hu.tendstoUniformly.tendsto_at (t + 1)) <|
    (hu.tendstoUniformly.tendsto_at t).congr fun s ↦
      (periodic_comp_realChart_cylindricalEndLift positive u s t).symm

/-- The asymptotic loop of a Floer plane in a closed set `B` lies in `B`. -/
theorem asymptotic_mem (hu : ω.IsFloerPlane K J B x u) (hB : IsClosed B) (t : ℝ) : x t ∈ B :=
  hB.mem_of_tendsto (hu.tendstoUniformly.tendsto_at t) (.of_forall fun _ ↦ hu.mem _)

/-- The asymptotic loop of a Floer plane is unique. -/
theorem asymptotic_unique {x' : ℝ → V} (hu : ω.IsFloerPlane K J B x u)
    (hu' : ω.IsFloerPlane K J B x' u) : x = x' :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendstoUniformly.tendsto_at t)
    (hu'.tendstoUniformly.tendsto_at t)

/-- **Floer planes are as regular as the data.** If `J(z, x)` is of class `C^ℓ` and the perturbation
of class `C^{ℓ + 1}`, `ℓ ≤ ∞`, then every Floer plane is of class `C^ℓ`. -/
theorem contDiff_of_contDiff {ℓ : ℕ∞}
    (hKs : ContDiff ℝ (ℓ + 1) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (ℓ + 1)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ ℓ
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hu : ω.IsFloerPlane K J B x u) : ContDiff ℝ ℓ u :=
  ω.contDiff_of_isComplexLinearMap_perturbedFDeriv hJ hKs hKt hu.contDiff hu.isComplexLinearMap

end IsFloerPlane

end Defs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {x : ℝ → V} {L : ℝ≥0}

/-- **Solutions on the plane in a compact set are Floer planes asymptotic to an orbit.** Let `K` be
equal to `H(t) dt` beyond the height `T₀` of the end, for a `1`-periodic Hamiltonian `H` whose
suspended vector field is globally Lipschitz, so that its evolution is defined. Let the perturbation
and `J(z, x)` be smooth, with `J(z, x)` tamed by `ω` for `x` in a compact set `B`, and suppose that
beyond `T₀` the structures `J(z, x)` read in the end lift are `J_e(t, x)`, and that every
one-periodic orbit of `H` in `B` is nondegenerate.

Then every `C¹` solution of the Floer equation on the plane with values in `B` is asymptotic to a
one-periodic orbit of `H` in `B`, and the actions of its loops tend to that of the orbit. Finite
energy is not assumed: it follows from the compactness of `B`, by
`TauCeti.SymplecticForm.exists_forall_lintegral_floerEnergyDensity_le_of_isCompact`. -/
theorem exists_isFloerPlane_and_tendsto_hamiltonianAction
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
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (huB : ∀ z, u z ∈ B)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ∃ y : ℝ → V, (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) ∧
      ω.IsFloerPlane K J B y u ∧ Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction H y)) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJet (t : ℝ) (x : V) (hx : x ∈ B) : ω.Tames (Je t x) :=
    ω.tames_endStructure_of_eq (fun z ↦ hJt z x hx) hJeq t
  obtain ⟨E, hE⟩ := ω.exists_forall_lintegral_floerEnergyDensity_le_of_isCompact hKH hH hB hJt hJeq
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
  obtain ⟨y, -, hy, -, hA, κ, hκ, C, h⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_floer_plane hKH hH hB hJet hJeq hL
      hnd hKs hKt hJ hu huB hfl (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE u hu huB hfl))
  exact ⟨y, hy, ⟨hu, huB, hfl, tendstoUniformlyOn_univ.1 <| tendstoUniformlyOn_of_dist_le
    (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) (h.mono fun s hs t _ ↦
      (dist_eq_norm _ _).trans_le ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t)))⟩, hA⟩

/-- **Nondegenerate orbits are isolated asymptotic orbits.** For data as in
`TauCeti.SymplecticForm.exists_isFloerPlane_and_tendsto_hamiltonianAction`, let `x` be a
one-periodic orbit of `H` in `B`. There is `ε > 0` such that a `C¹` solution `u` with values in
`B` is a Floer plane asymptotic to `x` as soon as, along some path `γ` with `γ(s) → x(0)`, its
values `(u ∘ φ)(s, 0)` in the end lift `φ` eventually stay within `ε` of `γ(s)`. -/
theorem exists_pos_forall_isFloerPlane_of_eventually_norm_sub_le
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
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxB : ∀ t, x t ∈ B) :
    ∃ ε > 0, ∀ u : ℝ × ℝ → V, ContDiff ℝ 1 u → (∀ z, u z ∈ B) →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      ∀ γ : ℝ → V, Tendsto γ atTop (𝓝 (x 0)) →
      (∀ᶠ s in atTop, ‖(u ∘ realChart positive.cylindricalEndLift) (s, 0) - γ s‖ ≤ ε) →
      ω.IsFloerPlane K J B x u := by
  obtain ⟨ε, hε, hiso⟩ :=
    ω.exists_pos_forall_eq_of_isNondegenerateFixedPt hL hx (hnd x hxper hx hxB)
  refine ⟨ε / 2, half_pos hε, fun u hu huB hfl γ hγ huγ ↦ ?_⟩
  obtain ⟨y, hy, huy, -⟩ := exists_isFloerPlane_and_tendsto_hamiltonianAction hKH hH hB hJt hJeq hL
    hnd hKs hKt hJ hu huB hfl
  have hyx : dist (y 0) (x 0) ≤ ε / 2 := by
    rw [dist_eq_norm]
    exact le_of_tendsto ((huy.tendstoUniformly.tendsto_at 0).sub hγ).norm huγ
  exact hiso y huy.periodic hy (hyx.trans_lt (half_lt_self hε)) ▸ huy

namespace IsFloerPlane

/-- **The asymptotic loop of a Floer plane is an orbit**, and the actions of the loops of the plane
tend to the action of the orbit. Let `K` be `C³` and equal to `H(t) dt` beyond the height `T₀` of
the end, for a `1`-periodic Hamiltonian `H`. Let `J(z, x)` be `C²`, tamed by `ω` for `x` in a
compact set `B`, and equal to `J_e(t, x)` beyond `T₀` in the end lift. The orbits of `H` may be
degenerate, and finite energy is not assumed. -/
theorem hasDerivAt_and_tendsto_hamiltonianAction
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {u : ℝ × ℝ → V} (hu : ω.IsFloerPlane K J B x u) :
    (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction H x)) := by
  have hKH' : ∀ w x, w ≠ 0 → T₀ ≤ positive.endSign * (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w := by simpa using hKH
  obtain ⟨hHs, hJe, hJeper⟩ := contDiff_and_periodic_endData hKH hH hJeq hKs hKt hJ
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le (ω := ω) hB
    hJe.continuous.continuousOn hJeper fun t x hx ↦
      ω.tames_endStructure_of_eq (fun z ↦ hJt z x hx) hJeq t
  obtain ⟨E, hE⟩ := ω.exists_forall_lintegral_floerEnergyDensity_le_of_isCompact hKH hH hB hJt hJeq
    hKs hKt hJ
  -- The bounds on `Je` are bounds on `J` along `u` at the points of the end of height above `T₀`.
  have hJu (z : ℝ × ℝ) (hz : Real.exp (2 * Real.pi * T₀) < ‖Complex.equivRealProdCLM.symm z‖)
      (v : V) : c * ‖v‖ ^ 2 ≤ ω v (J z (u z) v) ∧ ‖J z (u z) v‖ ≤ M * ‖v‖ := by
    obtain ⟨ζ, hζ, -, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
    rw [hJeq ζ (by simpa using hζ.le)]
    exact hcM ζ.2 _ (hu.mem _) v
  -- The energy of `u` is finite, so its loops converge to an orbit along a sequence of heights, and
  -- their actions converge. That orbit is the uniform limit `x` of the loops.
  obtain ⟨y, -, hy, ⟨σ, hσ, hσy⟩, hA⟩ :=
    exists_periodic_hasDerivAt_tendsto_hamiltonianAction_cylindricalEndLift_of_floer (ω := ω)
      (p := positive) (J := fun z ↦ J z (u z)) hKH' hH (hHs.of_le (by norm_num))
      (contDiff_of_contDiff (ℓ := 2) hKs hKt hJ hu).contDiffOn hB (fun z _ ↦ hu.mem z) hc
      (fun z hz v ↦ (hJu z hz v).1) (fun z hz v ↦ (hJu z hz v).2)
      (fun z _ ↦ hu.isComplexLinearMap z)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((setLIntegral_le_lintegral _ _).trans
        (hE u hu.contDiff hu.mem hu.isComplexLinearMap)))
  simp only [endSign_positive, one_mul, ← realChart_mk] at hσy hA
  obtain rfl : x = y := funext fun t ↦
    tendsto_nhds_unique ((hu.tendstoUniformly.tendsto_at t).comp hσ) (hσy.tendsto_at t)
  exact ⟨hy, hA⟩

/-- **Solutions near a Floer plane have the same asymptotic orbit.** Let `w` be a Floer plane in `B`
asymptotic to `x`, for data as in
`TauCeti.SymplecticForm.exists_isFloerPlane_and_tendsto_hamiltonianAction`. Then every solution of
the Floer equation in `B` that is uniformly close enough to `w` is asymptotic to `x`, because
nondegenerate orbits are isolated. -/
theorem exists_pos_forall_isFloerPlane_of_norm_sub_le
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
    {w : ℝ × ℝ → V} (hw : ω.IsFloerPlane K J B x w) :
    ∃ ε > 0, ∀ u : ℝ × ℝ → V, ContDiff ℝ 1 u → (∀ z, u z ∈ B) →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z, ‖u z - w z‖ ≤ ε) → ω.IsFloerPlane K J B x u := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hx := (hw.hasDerivAt_and_tendsto_hamiltonianAction hKH hH hB hJt hJeq
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))).1
  obtain ⟨ε, hε, hiso⟩ := exists_pos_forall_isFloerPlane_of_eventually_norm_sub_le hKH hH hB hJt
    hJeq hL hnd hKs hKt hJ hw.periodic hx (hw.asymptotic_mem hB.isClosed)
  exact ⟨ε, hε, fun u hu huB hfl huw ↦ hiso u hu huB hfl _ (hw.tendstoUniformly.tendsto_at 0)
    (.of_forall fun s ↦ huw _)⟩

/-- **Floer planes asymptotic to an orbit have its action and bounded energy.** For data as in
`TauCeti.SymplecticForm.IsFloerPlane.hasDerivAt_and_tendsto_hamiltonianAction`, there is a constant
`E` such that every Floer plane in `B`, asymptotic to any loop `x`, belongs to the set
`TauCeti.SymplecticForm.floerPlanes` of Floer planes of energy at most `E` whose loops have actions
tending to that of `x`. -/
theorem exists_forall_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    ∃ E : ℝ, ∀ (x : ℝ → V) (u : ℝ × ℝ → V), ω.IsFloerPlane K J B x u →
      u ∈ ω.floerPlanes K J H B E (ω.hamiltonianAction H x) := by
  obtain ⟨E, hE⟩ := ω.exists_forall_lintegral_floerEnergyDensity_le_of_isCompact hKH hH hB hJt hJeq
    hKs hKt hJ
  exact ⟨E, fun x u hu ↦ mem_floerPlanes.2 ⟨hu.contDiff, hu.mem, hu.isComplexLinearMap,
    hE u hu.contDiff hu.mem hu.isComplexLinearMap,
    (hu.hasDerivAt_and_tendsto_hamiltonianAction hKH hH hB hJt hJeq hKs hKt hJ).2⟩⟩

/-- **Pointwise convergence of Floer planes to a `C¹` map gives convergence of the derivatives.** If
Floer planes `w_k` in the compact set `B`, asymptotic to loops `x_k`, converge pointwise to a `C¹`
map `f` along a countably generated filter, then their derivatives converge to that of `f`, locally
uniformly. Nothing is said here about the asymptotics of `f`: it need not be asymptotic to the limit
of the `x_k`, as energy can be lost at the end. -/
theorem tendstoLocallyUniformly_fderiv
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {y : ι → ℝ → V} {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, ω.IsFloerPlane K J B (y k) (w k)) {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f)
    (hlim : ∀ z, Tendsto (fun k ↦ w k z) l (𝓝 (f z))) :
    TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ f) l := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨E, hE⟩ := ω.exists_forall_lintegral_floerEnergyDensity_le_of_isCompact hKH hH hB hJt hJeq
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
  have hs (k : ι) : ContDiff ℝ (⊤ : ℕ∞) (w k) := (hw k).contDiff_of_contDiff (hKs.of_le (by simp))
    (hKt.of_le (by simp)) hJ
  -- Convergence in the compact-open topology is detected by sequences.
  let F (k : ι) : C(ℝ × ℝ, ℝ × ℝ →L[ℝ] V) :=
    ⟨fderiv ℝ (w k), (hw k).contDiff.continuous_fderiv one_ne_zero⟩
  let F' : C(ℝ × ℝ, ℝ × ℝ →L[ℝ] V) := ⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩
  have hF : Tendsto F l (𝓝 F') → TendstoLocallyUniformly (fun k ↦ ⇑(F k)) F' l :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
  refine hF (tendsto_of_seq_tendsto fun k hk ↦ ?_)
  refine ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (tendstoLocallyUniformlyOn_univ.1 ?_)
  refine (ω.tendstoLocallyUniformlyOn_fderiv_of_floer isOpen_univ
    (hKs.of_le (hle (n := 2))).contDiffOn (hKt.of_le (hle (n := 2))).contDiffOn
    (hJ.of_le (hle (n := 1))).contDiffOn isOpen_univ (fun _ _ ↦ mem_univ _)
    (fun n ↦ (hs (k n)).contDiffOn) (fun n z _ ↦ (hw (k n)).isComplexLinearMap z)
    (fun D hD _ ↦ ?_) fun z _ ↦ (hlim z).comp hk).2.1
  obtain ⟨M, hM⟩ :=
    ω.exists_forall_norm_fderiv_le_of_isCompact_of_setLIntegral_floerEnergyDensity_le
      isOpen_univ hD (subset_univ D) hB (hKs.of_le (hle (n := 2))).contDiffOn
      (hKt.of_le (hle (n := 2))).contDiffOn (hJ.of_le (hle (n := 2))).contDiffOn
      (fun z _ ↦ hJt z) E
  exact ⟨M, fun n z hz ↦ hM (hs (k n)).contDiffOn (fun z _ ↦ (hw (k n)).mem z)
    (fun z _ ↦ (hw (k n)).isComplexLinearMap z)
    ((setLIntegral_univ _).trans_le (hE _ (hw (k n)).contDiff (hw (k n)).mem
      (hw (k n)).isComplexLinearMap)) z hz⟩

/-- **Convergence of the derivatives far out on the end.** Let `w_k` be, for large `k` along a
countably generated filter, Floer planes in the compact set `B` with the same asymptotic loop `x`,
for data as in `TauCeti.SymplecticForm.exists_isFloerPlane_and_tendsto_hamiltonianAction`, and let
`σ_k → ∞`. If the `w_k`, read in the end lift `φ` and translated by `σ_k`, converge pointwise to a
map `v` of the cylinder, then their derivatives converge to that of `v`, locally uniformly. The
orbits of `H` may be degenerate, and its evolution need not be defined for all times. -/
theorem tendstoLocallyUniformly_fderiv_comp_realChart_add
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V}
    (hw : ∀ᶠ k in l, ω.IsFloerPlane K J B x (w k)) {σ : ι → ℝ} (hσ : Tendsto σ l atTop)
    {v : ℝ × ℝ → V} (hlim : ∀ z, Tendsto
      (fun k ↦ (w k ∘ realChart positive.cylindricalEndLift) (z + (σ k, 0))) l (𝓝 (v z))) :
    TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (z + (σ k, 0)))
      (fderiv ℝ v) l := by
  obtain ⟨hHs, hJe, -⟩ := contDiff_and_periodic_endData hKH hH hJeq hKs hKt hJ
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨E, hE⟩ := exists_forall_mem_floerPlanes hKH hH hB hJt hJeq
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
  exact IsFloerHalfCylinder.tendstoLocallyUniformly_fderiv_comp_add hHs hH hJe hB
    (fun t y hy ↦ ω.tames_endStructure_of_eq (fun z ↦ hJt z y hy) hJeq t)
    (hw.mono fun k hk ↦ isFloerHalfCylinder_comp_realChart_of_mem_floerPlanes hKH hH hJeq hKs hKt
      hJ (hE x _ hk) hk.tendstoUniformly) hσ hlim

end IsFloerPlane

end TauCeti.SymplecticForm
