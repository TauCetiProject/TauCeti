/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Transversality.Residual
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm

/-!
# Regular continuation data exist

The continuation map between the Floer complexes of two time-dependent Hamiltonians `H₋` and `H₊` on
a finite-dimensional complex inner product space `F` is defined from a homotopy whose Floer
cylinders in a given compact set `B` are regular, that is, have surjective linearized operators. By
`TauCeti.SymplecticForm.mem_residual_setOf_forall_surjective_floerSobolevOperator` a generic
homotopy is of this kind. This file draws the conclusions about existence, for the symplectic form
`ω = Im ⟪·, ·⟫`. The standing assumptions are that the suspended vector fields of `H₋` and `H₊`
(`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are globally Lipschitz, which
restricts the growth of `H₋` and `H₊`, and that their one-periodic orbits in `B` are nondegenerate:

* `TauCeti.SymplecticForm.frequently_nhds_zero_forall_surjective_floerSobolevOperator`: the
  perturbation that makes a homotopy regular can be taken supported in a prescribed compact set, and
  arbitrarily small with all its derivatives;
* `TauCeti.SymplecticForm.exists_abs_sub_le_and_forall_surjective_floerSobolevOperator`: every
  homotopy is a uniform limit of regular ones with the same ends;
* `TauCeti.SymplecticForm.exists_isCylindricalNearEnds_and_forall_surjective_floerSobolevOperator`:
  any two sets of data `(H₋, J₋)` and `(H₊, J₊)` are joined by regular continuation data.

Regularity is stated for all Floer cylinders in `B` of finite energy, which is the hypothesis on the
homotopy in the construction of the continuation matrix
(`TauCeti.SymplecticForm.finite_connectingCylinderSet_of_floerDegree_eq`). The data of the ends are
not perturbed, and nothing is claimed about the regularity of their connecting trajectories.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Distributions NNReal Manifold Topology

namespace TauCeti.SymplecticForm

open Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {J : ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {B : Set F}
  {u₀ : ℝ × ℝ → F} {Lm Lp : ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hB : IsCompact B)
  (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
include hω hB hndm hndp

section Perturbation

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJc : ∀ z x, ω.Compatible (J z x))
include hcyl hH hHper hJ hJper hJc

/-- **Arbitrarily small perturbations make a homotopy regular.** Let `ω = Im ⟪·, ·⟫`, let `H` be a
smooth homotopy and `J` a smooth family of `ω`-compatible almost complex structures, of period one
in `t` and cylindrical near the ends with radius `R`. Let the suspended vector fields of the ends
`H₋` and `H₊` be globally Lipschitz, and let their one-periodic orbits in the compact set `B` be
nondegenerate. Let `C` be a compact set over
`(-R, R) × (0, 1)` whose interior contains `{z₀} × B` for some `z₀`. Then every neighbourhood of
zero in the space of smooth functions supported in `C`, with the topology of uniform convergence of
all derivatives, contains an `h` such that all Floer cylinders of finite energy in `B` of the
homotopy `H` perturbed by `h` are regular. -/
theorem frequently_nhds_zero_forall_surjective_floerSobolevOperator {C : Compacts ((ℝ × ℝ) × F)}
    (hC : (C : Set ((ℝ × ℝ) × F)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ)
    {z₀ : ℝ × ℝ} (hz₀ : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F))) :
    Filter.Frequently (fun h : 𝓓_{C}((ℝ × ℝ) × F, ℝ) ↦
      ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) (perturbHomotopy H h) B E,
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (perturbHomotopy H h) u)) (𝓝 0) :=
  frequently_nhds_of_mem_residual_supportedInCarrier
    (mem_residual_setOf_forall_surjective_floerSobolevOperator hω hcyl hH hHper hJ hJper hB hJc hLm
      hLp hndm hndp hC hz₀)

/-- **Every homotopy is a uniform limit of regular ones.** Let `ω = Im ⟪·, ·⟫`, let `H` be a smooth
homotopy and `J` a smooth family of `ω`-compatible almost complex structures, of period one in `t`
and cylindrical near the ends with radius `R > 0`. Let the suspended vector fields of the ends `H₋`
and `H₊` be globally Lipschitz, and let their one-periodic orbits in the compact set `B` be
nondegenerate. For every `ε > 0` there is a smooth homotopy `H'`
of period one in `t`, with `|H' - H| ≤ ε` and with the same ends and radius, all of whose Floer
cylinders of finite energy in `B` are regular. -/
theorem exists_abs_sub_le_and_forall_surjective_floerSobolevOperator (hR : 0 < R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ H' : ℝ × ℝ → F → ℝ, ContDiff ℝ (⊤ : ℕ∞) (uncurry H') ∧
      (∀ s t, H' (s, t + 1) = H' (s, t)) ∧
      IsCylindricalNearEnds J (fun _ _ ↦ 0) H' Jm Jp Hm Hp R u₀ ∧
      (∀ z y, |H' z y - H z y| ≤ ε) ∧
      ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H' B E,
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H' u) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : ProperSpace F := FiniteDimensional.proper_real F
  obtain ⟨r, hr⟩ := hB.isBounded.subset_ball 0
  -- Perturb over a compact box around the point `(0, 1/2)`.
  let C : Compacts ((ℝ × ℝ) × F) :=
    ⟨(Icc (-(R / 2)) (R / 2) ×ˢ Icc (1 / 4) (3 / 4)) ×ˢ Metric.closedBall 0 r,
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)⟩
  have hC : (C : Set ((ℝ × ℝ) × F)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ :=
    Set.prod_mono (Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      (Icc_subset_Ioo (by norm_num) (by norm_num))) (subset_univ _)
  have hz₀ : ∀ y ∈ B, (((0 : ℝ), (1 / 2 : ℝ)), y) ∈ interior (C : Set ((ℝ × ℝ) × F)) := by
    intro y hy
    exact interior_maximal (Set.prod_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      Metric.ball_subset_closedBall) ((isOpen_Ioo.prod isOpen_Ioo).prod Metric.isOpen_ball)
      ⟨⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩, hr hy⟩
  have hsmall : ∀ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)),
      ContDiffMapSupportedIn.seminorm ℝ _ ℝ ⊤ C 0 h < ε :=
    ((ContDiffMapSupportedIn.withSeminorms ℝ _ ℝ ⊤ C).continuous_seminorm 0).continuousAt.eventually
      (gt_mem_nhds (by rwa [map_zero]))
  obtain ⟨h, hreg, hlt⟩ := ((frequently_nhds_zero_forall_surjective_floerSobolevOperator hω hB hLm
    hLp hndm hndp hcyl hH hHper hJ hJper hJc hC hz₀).and_eventually hsmall).exists
  obtain ⟨hHh, hcylh⟩ := hcyl.contDiff_and_isCylindricalNearEnds_perturbHomotopy le_top hH hC h
  refine ⟨perturbHomotopy H h, hHh, perturbHomotopy_add_one hHper, hcylh, fun z y ↦ ?_, hreg⟩
  rw [perturbHomotopy_apply, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact (ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ).trans hlt.le

end Perturbation

/-- **Existence of regular continuation data.** Let `F` be a finite-dimensional complex inner
product space with symplectic form `ω = Im ⟪·, ·⟫`. Let `H₋` and `H₊` be smooth Hamiltonians of
period one in time with globally Lipschitz suspended vector fields, whose one-periodic orbits in the
compact set `B` are nondegenerate, and let `J₋` and `J₊` be smooth families of `ω`-compatible almost
complex structures of period one in time. Then there are a smooth homotopy `H` and a smooth family
`J` of `ω`-compatible almost complex structures, of period one in `t`, equal to `(H₋, J₋)` for
`s ≤ -1` and to `(H₊, J₊)` for `s ≥ 1`, for which every Floer cylinder of finite energy in `B` is
regular: the linearized operator `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` is onto. -/
theorem exists_isCylindricalNearEnds_and_forall_surjective_floerSobolevOperator
    (hHm : ContDiff ℝ (⊤ : ℕ∞) (uncurry Hm)) (hHp : ContDiff ℝ (⊤ : ℕ∞) (uncurry Hp))
    (hHmper : Periodic Hm 1) (hHpper : Periodic Hp 1)
    (hJm : ContDiff ℝ (⊤ : ℕ∞)
      fun p : ℝ × F ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ (⊤ : ℕ∞)
      fun p : ℝ × F ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJmper : Periodic Jm 1) (hJpper : Periodic Jp 1) (hJmc : ∀ t x, ω.Compatible (Jm t x))
    (hJpc : ∀ t x, ω.Compatible (Jp t x)) :
    ∃ (J : ℝ × ℝ → F → AlmostComplexStructure F) (H : ℝ × ℝ → F → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (uncurry H) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      (∀ s t, H (s, t + 1) = H (s, t)) ∧ (∀ s t, J (s, t + 1) = J (s, t)) ∧
      (∀ z x, ω.Compatible (J z x)) ∧
      (∀ u, IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp 1 u) ∧
      ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E,
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have h₀ := ω.compatible_ofComplexModule_of_forall_eq_im_inner hω
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  let J := continuationAlmostComplex h₀ Jm Jp (fun t x ↦ (hJmc t x).tames)
    fun t x ↦ (hJpc t x).tames
  have hJ := contDiff_continuationAlmostComplex h₀ (hJ₁ := fun t x ↦ (hJmc t x).tames)
    (hJ₂ := fun t x ↦ (hJpc t x).tames) hJm hJp
  have hJper (s t : ℝ) : J (s, t + 1) = J (s, t) :=
    funext fun x ↦ periodic_continuationAlmostComplex h₀ hJmper hJpper s x t
  have hJc (z : ℝ × ℝ) (x : F) : ω.Compatible (J z x) :=
    compatible_continuationAlmostComplex h₀ (hJmc _ _) (hJpc _ _)
  obtain ⟨H, hH, hHper, hcyl, -, hreg⟩ :=
    exists_abs_sub_le_and_forall_surjective_floerSobolevOperator hω hB hLm hLp hndm hndp
      (isCylindricalNearEnds_continuationHomotopy h₀ (hJm.of_le (hle (n := 1)))
        (hJp.of_le (hle (n := 1))) (hHm.of_le (hle (n := 2))) (hHp.of_le (hle (n := 2))) 0)
      (contDiff_uncurry_continuationHomotopy hHm hHp) (continuationHomotopy_add_one hHmper hHpper)
      hJ hJper hJc one_pos one_pos
  exact ⟨J, H, hH, hJ, hHper, hJper, hJc, isCylindricalNearEnds_of_contDiff hcyl
    (hJ.of_le (hle (n := 1))) contDiff_const (hH.of_le (hle (n := 2))), hreg⟩

end TauCeti.SymplecticForm
