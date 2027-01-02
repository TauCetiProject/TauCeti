/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Output
public import TauCeti.Geometry.Symplectic.Floer.Plane.Transversality.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Plane.End.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data

/-!
# Existence of regular data for Floer planes

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the plane `ℂ` let `K` be a perturbation which is `H(t) dt` far out on the end,
and `J(z, x)` compatible almost complex structures which there depend only on `t` and `x`. The unit
chain of Floer homology (`TauCeti.SymplecticForm.planeUnitChain`) counts Floer planes in a compact
set `B` whose end is an output. Its coefficients are true counts if the linearized operators of all
Floer planes in `B`, and of all nonstationary connecting trajectories in `B` at the end, are onto.
This file achieves the first condition by perturbing `K` over a compact part of the plane, for
smooth data, an end whose Hamiltonian vector field is globally Lipschitz, and nondegenerate
one-periodic orbits in `B`. The second condition is a hypothesis on the end, which the perturbation
does not change.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `frequently_nhds_zero_forall_surjective_floerConformalSobolevOperator_plane`: density. Let
  `C ⊆ ℂ × F` be a compact set whose interior contains `{z₀} × B` for some `z₀`. Arbitrarily close
  to `0` in the `C^∞` topology there are functions `h` supported in `C` such that the linearized
  operators of all Floer planes in `B` for `(J, K + h ds)` are onto. Here the end is an input, and
  one `h` serves for solutions with all end orbits, all energies and all indices.
* `exists_perturbation_forall_surjective_floerConformalSobolevOperator_plane_negative`: existence,
  for an output end. For any nonempty open set `O ⊆ ℂ` there are regular data `(J, K')` with the
  same end, where `K' - K` is smooth with compact support in `O × F`.
* `exists_perturbation_forall_finite_floerPlaneSpace`: if the end satisfies the second condition,
  then for such a `K'` there are finitely many Floer planes in `B` with output `x`, for every orbit
  `x` of degree `dim_ℂ F`.

The corresponding results for the pair of pants are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Existence`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on generic regularity by Hamiltonian perturbations.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Section 8.3.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes and their counts.
-/

public section

noncomputable section

open Filter Set Function Topology TopologicalSpace
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold Distributions

namespace TauCeti.SymplecticForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {B : Set F} {L : ℝ≥0}

section Existence

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : Periodic H 1) (hB : IsCompact B)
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

include hω hH hB hnd hKs hKt hJ hJc

/-- **Data that are regular for Floer planes exist arbitrarily close to given data.** Let `K` be a
perturbation on the plane which is `H(t) dt` beyond the height `T₀` of the end, for a one-periodic
Hamiltonian `H` on a complex inner product space `F` with `ω = Im ⟪·, ·⟫`, and let `J(z, x)` be
almost complex structures compatible with `ω` which beyond `T₀`, read in the end lift of the
positive plane, are `J_e(t, x)`; both are smooth on `ℂ × F`. Suppose that the suspended Hamiltonian
vector field of `H` is globally Lipschitz, and that the one-periodic orbits of `H` in the compact
set `B` are nondegenerate.

Let `C ⊆ ℂ × F` be a compact set whose interior contains `{z₀} × B` for a point `z₀`. Then every
neighbourhood of `0` in the space of smooth functions supported in `C`, for the `C^∞` topology,
contains an `h` such that for every Floer plane `u` in `B` for the data `(J, K + h ds)`, of any
energy, with any action at the end and of any index, the linearized operator `D_u` on `W^{1,2}` is
onto. -/
theorem frequently_nhds_zero_forall_surjective_floerConformalSobolevOperator_plane
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {C : Compacts ((ℝ × ℝ) × F)} {z₀ : ℝ × ℝ}
    (hC : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F))) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ E a, ∀ u ∈ ω.floerPlanes
      (fun w x ↦ K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x) J H B E a,
        Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1 + h (z, x))
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  -- The constant family over `ℝ` is regular at a parameter if and only if the datum is regular.
  refine (frequently_nhds_zero_forall_surjective_floerPlaneExtendedOperator (P := ℝ)
    (K := fun _ ↦ K) (J := fun _ ↦ J) (χ := fun _ ↦ 1) hω isOpen_univ (fun _ _ ↦ hKH) hH hB
    (fun _ _ ↦ hJeq) hL hnd (hKs.contDiffOn.comp_prodMap_snd univ)
    (hKt.contDiffOn.comp_prodMap_snd univ) (hJ.contDiffOn.comp_prodMap_snd univ) (fun _ _ ↦ hJc)
    contDiffOn_const hC (by simp)).mono fun h hh E a u hu ↦ ?_
  have h' := hh 0 (mem_univ _) E a u (by simpa only [one_mul] using hu)
  rw [floerPlaneExtendedOperator_def, floerConformalSobolevExtendedOperator_const,
    ContinuousLinearMap.coe_comp] at h'
  simpa using h'.of_comp

/-! ### Planes with an output end -/

variable
  (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
include hKH hJeq

/-- **Data that are regular for Floer planes with an output exist.** Let the data `K`, `H`, `J`,
`J_e` and `B` be as for the unit chain of Floer homology: on the part `s ≤ -T₀` of the end of the
negative plane `K` is `H(t) dt` and `J(z, x)` is `J_e(t, x)`, both are smooth on `ℂ × F`, `J` is
compatible with `ω = Im ⟪·, ·⟫`, the suspended Hamiltonian vector field of `H` is globally
Lipschitz, and the one-periodic orbits of `H` in the compact set `B` are nondegenerate. Then for
every nonempty open set `O ⊆ ℂ` there is a perturbation `K' = K + h ds`, for a smooth function `h`
with compact support in `O × F`, which satisfies the same assumptions, with the same `H` and a
larger height `T₁`, and for which the linearized operator on `W^{1,2}` of every Floer plane in `B`
for `(J, K')` is onto. -/
theorem exists_perturbation_forall_surjective_floerConformalSobolevOperator_plane_negative
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ (K' : ℂ → F → ℂ →L[ℝ] ℝ) (h : (ℝ × ℝ) × F → ℝ) (T₁ : ℝ),
      (∀ w x, K' w x = K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x) ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ O ×ˢ univ ∧ T₀ ≤ T₁ ∧
      (∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₁ →
        K' w x = H (negative.endCoord w).im x • negative.endAngularForm w) ∧
      ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I) ∧
      ∀ y u, ω.IsFloerPlane K' J B y u →
        Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  obtain ⟨z₀, hz₀⟩ := hOne
  obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀)
  obtain ⟨R, hR⟩ := hB.isBounded.subset_ball 0
  let C : Compacts ((ℝ × ℝ) × F) :=
    ⟨Metric.closedBall z₀ ε ×ˢ Metric.closedBall 0 R,
      (isCompact_closedBall z₀ ε).prod (isCompact_closedBall 0 R)⟩
  have hCO : (C : Set ((ℝ × ℝ) × F)) ⊆ O ×ˢ univ := prod_mono hεO (subset_univ _)
  have hCi (y : F) (hy : y ∈ B) : (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F)) := by
    rw [Compacts.coe_mk, interior_prod_eq]
    exact ⟨Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hε),
      Metric.ball_subset_interior_closedBall (hR hy)⟩
  have hJt (z x) (_ : x ∈ B) := (hJc z x).tames
  -- Reversing time turns the output into an input, for the Hamiltonian `-H(-t, x)`.
  have hHs := (contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ hJc).1
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  obtain ⟨hH', hKH', hJeq', -⟩ := endData_comp_neg_and_exists_forall_mem_floerPlanes hKH hH hB hJt
    hJeq (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp))
  obtain ⟨h, hh⟩ := (frequently_nhds_zero_forall_surjective_floerConformalSobolevOperator_plane hω
    hH' hB hL' (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL'
      (hHs.of_le (by simp)) hH hnd) hKs hKt hJ hJc hKH' (Je := fun t ↦ Je (-t)) hJeq' hCi).exists
  obtain ⟨T₁, hT, hT₁⟩ :=
    negative.exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn
      (O := (univ : Set ℝ)) (K := fun _ ↦ K) (H := H) (T₀ := T₀) (χ := fun _ ↦ 1)
      (fun _ _ w x hw hs ↦ hKH w x hw (by simpa [le_neg] using hs))
      (hKs.contDiffOn.comp_prodMap_snd univ) (hKt.contDiffOn.comp_prodMap_snd univ)
      contDiffOn_const C
  obtain ⟨hKH₁, hKs₁, hKt₁⟩ := hT₁ h
    (fun _ w x ↦ K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x) (by simp)
  have hKH₁' (w x) (hw : w ≠ 0) (hs : (negative.endCoord w).re ≤ -T₁) :=
    hKH₁ 0 (mem_univ _) w x hw (by simpa [le_neg] using hs)
  have hKs₁' := hKs₁.contDiff_slice (mem_univ 0)
  have hKt₁' := hKt₁.contDiff_slice (mem_univ 0)
  -- The planes asymptotic to loops have bounded energy, so they are regular.
  obtain ⟨-, -, -, -, E, hE⟩ := endData_comp_neg_and_exists_forall_mem_floerPlanes hKH₁' hH hB hJt
    (fun ζ hζ ↦ hJeq ζ (hζ.trans (neg_le_neg hT))) (hKs₁'.of_le (by simp)) (hKt₁'.of_le (by simp))
    (hJ.of_le (by simp))
  exact ⟨_, h, T₁, fun _ _ ↦ rfl, h.contDiff, h.hasCompactSupport, h.tsupport_subset.trans hCO, hT,
    hKH₁', hKs₁', hKt₁', fun y u hu ↦ by simpa using hh E _ u (hE y u hu)⟩

/-- **The coefficients of the unit chain are counts after a perturbation.** Let the data be as in
`exists_perturbation_forall_surjective_floerConformalSobolevOperator_plane_negative`, and suppose
that the end is regular: the linearized operator of every nonstationary connecting trajectory in `B`
for `(H, J_e)` is surjective. Then for every nonempty open set `O ⊆ ℂ` there is a perturbation `K'`,
equal to `K` over the complement of a compact subset of `O`, for which there are only finitely many
Floer planes in `B` with output `x`, for every orbit `x` in `B` of degree `dim_ℂ F`. -/
theorem exists_perturbation_forall_finite_floerPlaneSpace
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v))
    {hHs : ContDiff ℝ 2 (uncurry H)} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ K' : ℂ → F → ℂ →L[ℝ] ℝ,
      (∃ C ⊆ O, IsCompact C ∧ ∀ z ∉ C, K' (Complex.equivRealProdCLM.symm z) =
        K (Complex.equivRealProdCLM.symm z)) ∧
      ∀ x : ω.periodicOrbitsIn H B, floerDegree hHs x = Module.finrank ℂ F →
        Finite (ω.floerPlaneSpace K' J B fun t ↦ x.val (-t)) := by
  obtain ⟨K', h, T₁, hK', -, hhc, hhO, hT, hKH', hKs', hKt', hreg⟩ :=
    exists_perturbation_forall_surjective_floerConformalSobolevOperator_plane_negative hω hH hB hL
      hnd hKs hKt hJ hJc hKH hJeq hO hOne
  refine ⟨K', ⟨Prod.fst '' tsupport h, ?_, hhc.isCompact.image continuous_fst, fun z hz ↦ ?_⟩,
    fun x hx ↦ finite_floerPlaneSpace_of_floerDegree_eq (hHs := hHs) hω hKH' hH hB
      (fun ζ hζ ↦ hJeq ζ (hζ.trans (neg_le_neg hT))) hL hnd hJc hKs' hKt' hJ hreg hregEnd hx⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hhO hp).1
  · ext1 x
    have h0 : h (z, x) = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hz ⟨_, h', rfl⟩
    rw [hK', perturbationOfComponents_eq (L := 0) (by simpa using h0) (by simp), add_zero]

end Existence

end TauCeti.SymplecticForm
