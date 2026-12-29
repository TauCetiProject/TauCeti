/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Chain
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Floer planes of index one break at most once

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫`. On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a
smooth perturbation `K` which is `H(t) dt` far out on the end, in the end lift `φ` of the positive
PSS plane, and smooth almost complex structures `J(z, x)`, compatible with `ω`, which far out on the
end depend only on `t` and `x`. Let `B` be a compact set in which all one-periodic orbits of `H` are
nondegenerate, and suppose that the suspended Hamiltonian vector field of `H` is globally Lipschitz,
so that its evolution is defined.

Suppose that the data are regular: the linearized operators of all Floer planes in `B`, and of all
nonstationary connecting trajectories in `B` of the end data, are surjective. Let `w_n` be solutions
of the Floer equation `(du - X_K)^{0,1} = 0` in `B`, of energy at most `E`, with the same end orbit
`x`. This file describes their limits by the Conley–Zehnder index of `x`.

* **Breaking costs index.** A subsequence converges in `C¹`, locally uniformly on `ℂ`, to a solution
  `v` with some end `y`, and `y = x` or `CZ(y) + 1 ≤ CZ(x)`, since the operators of the trajectories
  broken off are surjective with nonzero kernel. The operator of `v` is surjective of index
  `n + CZ(y)`, so `-n ≤ CZ(y)`
  (`TauCeti.SymplecticForm.exists_subseq_tendsto_floerPlanes_and_orbitConleyZehnderIndex_le`). If
  the solutions `w_n` have index zero, the end cannot break; this is the first step in the proof of
  their finiteness, in `TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Index`.
* **Index one.** If `CZ(x) = 1 - n`, then either `v` has the end `x`, or the end breaks exactly
  once: `CZ(y) = -n`, the operator of `v` is bijective, and the translates of `w_n` along the end
  converge in `C¹` to a connecting trajectory from `y` to `x`, whose operator has a one-dimensional
  kernel (`TauCeti.SymplecticForm.exists_subseq_tendsto_floerPlanes_or_broken`).

So the one-dimensional spaces of Floer planes are compact up to pairs `(v, g)` of a rigid plane and
a trajectory of index one broken off its end. For the negative PSS plane of `H` the index condition
is `CZ(H, x) = n - 1`, and the trajectory runs from `x` to an orbit `y` with `CZ(H, y) = n`. These
pairs are the terms of the Floer differential of the chain that counts the rigid negative planes,
whose class is the unit of the pair-of-pants product. The converse, that a regular pair `(v, g)` is
the end of a one-parameter family of Floer planes which contains all planes near the pair, is proved
under bounds on the data in
`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.OneParameter.Surjectivity`.

The corresponding results for pairs of pants are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Index`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_subseq_tendsto_floerPlanes_and_orbitConleyZehnderIndex_le`: limits of regular Floer planes
  of any index.
* `exists_subseq_tendsto_floerPlanes_or_broken`: Floer planes of index one break at most once.
* `exists_subseq_tendsto_floerPlanes_perturbation_positive_or_broken` and
  `exists_subseq_tendsto_floerPlanes_perturbation_negative_or_broken`: the same for the PSS planes.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes, their index and their compactness up to breaking at the end.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the index of broken
  trajectories.
-/

public section

open Filter Set Function Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **Breaking costs index.** Let `F` be a finite-dimensional complex inner product space with the
symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H(t) dt` beyond the height `T₀` of the end,
for a `1`-periodic Hamiltonian `H`, and let the perturbation and `J(z, x)` be smooth, with `J(z, x)`
compatible with `ω`. Suppose that beyond `T₀` the structures `J(z, x)` read in the end lift `φ` are
`J_e(t, x)`, that the suspended Hamiltonian vector field of `H` is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit of `H` in the compact set `B` is
nondegenerate. Suppose that the data are regular: the linearized operator on `W^{1,2}` of every
Floer plane in `B` of energy at most `E` is surjective (`hreg`), and so is that of every
nonstationary connecting trajectory in `B` for `(H, J_e)` (`hregEnd`).

Let `w_n` be Floer planes in `B`, of energy at most `E`, whose loops along the end converge
uniformly to the same orbit `x`. Then a subsequence converges in `C¹`, locally uniformly on the
plane, to a Floer plane `v` of energy at most `E` with an end orbit `y`, where `y = x` or
`CZ(y) + 1 ≤ CZ(x)`, and `-dim_ℂ F ≤ CZ(y)`. The hypothesis `hHs` follows from the smoothness of the
perturbation; it is there because the Conley–Zehnder indices in the statement refer to it. -/
theorem exists_subseq_tendsto_floerPlanes_and_orbitConleyZehnderIndex_le
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {E : ℝ}
    (hreg : ∀ b, ∀ u ∈ ω.floerPlanes K J H B E b, Surjective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v))
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    {w : ℕ → ℝ × ℝ → F} (hw : ∀ n, w n ∈ ω.floerPlanes K J H B E (ω.hamiltonianAction H x))
    (hwx : ∀ n, TendstoUniformly
      (fun s t ↦ (w n ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → F) (y : ℝ → F)
        (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t), StrictMono φ ∧
      v ∈ ω.floerPlanes K J H B E (ω.hamiltonianAction H y) ∧
      TendstoUniformly (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop ∧
      TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop ∧
      (y = x ∨
        ω.orbitConleyZehnderIndex hHs
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 ≤
        ω.orbitConleyZehnderIndex hHs
          (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)) ∧
      -(Module.finrank ℂ F : ℝ) ≤
        ω.orbitConleyZehnderIndex hHs
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJec (t : ℝ) (x : F) := compatible_endStructure_of_eq (hJc · x) hJeq t
  have hJet (t : ℝ) (x : F) (_ : x ∈ B) : ω.Tames (Je t x) := (hJec t x).tames
  obtain ⟨φ, hφ, b, -, v, hv, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes hKH hH hB hJeq hL hnd hKs hKt hJ
      (fun z x _ ↦ (hJc z x).tames) (le_max_right E 0) fun n ↦ floerPlanes_max_zero.superset (hw n)
  rw [floerPlanes_max_zero] at hv
  obtain ⟨y, -, hy, -, rfl, κ, hκ, C, hexp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes hKH hH hB hJet hJeq
      hL hnd hKs hKt hJ hv
  have hvy : TendstoUniformly
      (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop :=
    tendstoUniformly_of_eventually_norm_sub_le (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ)
      (hexp.mono fun s hs t ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t))
  obtain ⟨hHs₃, hJe, hJeper⟩ := contDiff_and_periodic_endData hKH hH hJeq
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
  refine ⟨φ, v, y, hy, hφ, hv, hvy, hconv, hdconv,
    eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hHs₃ hH hJe hJeper hB
      hJec hL hnd hregEnd hx hy
      (reflTransGen_isActionIncreasingConnection_of_mem_floerPlanes hKH hH hB hJet hJeq hL hnd hKs
        hKt hJ (fun n ↦ hw (φ n)) hv hconv hdconv (fun n ↦ hwx (φ n)) hvy), ?_⟩
  -- The limit is regular, so its index is nonnegative.
  obtain ⟨-, hind⟩ :=
    isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes hω hKH hH hHs hB
      hJeq hL hnd (hKs.of_le (hle (n := 4))) (hKt.of_le (hle (n := 4))) (hJ.of_le (hle (n := 3)))
      hJc hv (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) hvy.tendsto_at
  rw [ContinuousLinearMap.index_of_surjective _ (hreg _ v hv), Int.cast_natCast] at hind
  exact neg_le_iff_add_nonneg'.2 (hind ▸ Nat.cast_nonneg _)

/-- **Floer planes of index one break at most once.** Let the data on the plane, the compact set `B`
and the energy bound `E` be as in
`TauCeti.SymplecticForm.exists_subseq_tendsto_floerPlanes_and_orbitConleyZehnderIndex_le`; in
particular the data are regular. Let `x` be an orbit of `H` with `CZ(H, x) = 1 - dim_ℂ F`, so that
the Floer planes with end `x` have index one, and let `w_n` be Floer planes in `B`, of energy at
most `E`, whose loops along the end converge uniformly to `x`. Then a subsequence converges in `C¹`,
locally uniformly on the plane, to a Floer plane `v` in `B` of energy at most `E`, and one of the
following holds.

* The loops of `v` along the end converge uniformly to `x`.
* There is an orbit `y` of `H` with `CZ(H, y) + 1 = CZ(H, x)` such that the loops of `v` converge to
  `y`, and the linearized operator of `v` is bijective. Moreover there are a connecting trajectory
  `g` in `B` for `(H, J_e)` from `y` to `x`, whose linearized operator is surjective with
  one-dimensional kernel, and heights `σ_n → ∞` such that the maps `w_n ∘ φ` translated by
  `(σ_n, 0)` converge to `g` in `C¹`, locally uniformly on the plane, along the same subsequence. -/
theorem exists_subseq_tendsto_floerPlanes_or_broken
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {E : ℝ}
    (hreg : ∀ b, ∀ u ∈ ω.floerPlanes K J H B E b, Surjective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v))
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hindex : ω.orbitConleyZehnderIndex hHs
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) = 1 - Module.finrank ℂ F)
    {w : ℕ → ℝ × ℝ → F} (hw : ∀ n, w n ∈ ω.floerPlanes K J H B E (ω.hamiltonianAction H x))
    (hwx : ∀ n, TendstoUniformly
      (fun s t ↦ (w n ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → F), StrictMono φ ∧
      TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop ∧
      ((v ∈ ω.floerPlanes K J H B E (ω.hamiltonianAction H x) ∧
        TendstoUniformly (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop) ∨
      ∃ (y : ℝ → F) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
          (g : ℝ × ℝ → F) (σ : ℕ → ℝ),
        ω.orbitConleyZehnderIndex hHs
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 =
          ω.orbitConleyZehnderIndex hHs
            (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) ∧
        v ∈ ω.floerPlanes K J H B E (ω.hamiltonianAction H y) ∧
        TendstoUniformly (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop ∧
        Bijective (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) ∧
        ω.IsConnectingTrajectory H Je B y x g ∧
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) g) ∧
        Module.finrank ℝ (ω.floerSobolevOperator 2
          (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) g).ker = 1 ∧
        Tendsto σ atTop atTop ∧
        TendstoLocallyUniformly
          (fun n z ↦ (w (φ n) ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0))) g atTop ∧
        TendstoLocallyUniformly
          (fun n z ↦ fderiv ℝ (w (φ n) ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0)))
          (fderiv ℝ g) atTop) := by
  obtain ⟨φ, v, y, hy, hφ, hv, hvy, hconv, hdconv, hdrop, hge⟩ :=
    exists_subseq_tendsto_floerPlanes_and_orbitConleyZehnderIndex_le hω hKH hH hHs hB hJeq hL hnd
      hKs hKt hJ hJc hreg hregEnd hx hw hwx
  by_cases hyx : y = x
  · subst hyx
    exact ⟨φ, v, hφ, hconv, hdconv, .inl ⟨hv, hvy⟩⟩
  -- The end breaks, so the index drops there by exactly one.
  have hCZ := (hdrop.resolve_left hyx).antisymm (by linarith)
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJec (t : ℝ) (x : F) := compatible_endStructure_of_eq (hJc · x) hJeq t
  obtain ⟨hHs₃, hJe, hJeper⟩ := contDiff_and_periodic_endData hKH hH hJeq
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
  -- The first trajectory broken off already ends at `x`, for reasons of index.
  obtain ⟨ψ, σ, y₁, g, hψ, hσ, hy₁, hg, hA, hgconv, hgdconv, hchain⟩ :=
    exists_subseq_tendstoLocallyUniformly_comp_realChart_add_of_ne hKH hH hB
      (fun t x _ ↦ (hJec t x).tames) hJeq hL hnd hKs hKt hJ (fun n ↦ hw (φ n)) hv hconv hdconv
      (fun n ↦ hwx (φ n)) hvy hyx
  have hns := hg.exists_apply_ne_apply_zero fun h ↦ hA.ne (by rw [h])
  obtain ⟨rfl, hker⟩ := hg.eq_and_finrank_ker_floerSobolevOperator_eq_one_of_reflTransGen hns hω
    hHs₃ hH hJe hJeper hB hJec hL hnd hregEnd hx hy hy₁ hchain hCZ.ge
  -- The limit is regular of index zero.
  obtain ⟨hfred, hind⟩ :=
    isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes hω hKH hH hHs hB
      hJeq hL hnd (hKs.of_le (hle (n := 4))) (hKt.of_le (hle (n := 4))) (hJ.of_le (hle (n := 3)))
      hJc hv (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) hvy.tendsto_at
  have hbij := ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
    (hreg _ v hv) (Int.cast_eq_zero.1 (hind.trans (by linarith)))
  exact ⟨φ ∘ ψ, v, hφ.comp hψ, hconv.comp_tendsto hψ.tendsto_atTop,
    hdconv.comp_tendsto hψ.tendsto_atTop, .inr ⟨y, hy, g, σ, hCZ, hv, hvy, hbij, hg,
      hregEnd _ _ g hg hns, hker, hσ, hgconv, hgdconv⟩⟩

/-! ### PSS planes -/

/-- **Positive PSS planes of index one break at most once.** Let `F` be a finite-dimensional complex
inner product space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `H` be a smooth `1`-periodic
Hamiltonian with globally Lipschitz suspended vector field whose `1`-periodic orbits in a compact
set `B` are nondegenerate. Let `J(z, x)` be smooth almost complex structures, compatible with `ω`,
which beyond the height `T₀` of the end are `J_e(t, x)` in the end lift `φ`. Suppose that the
linearized operators of the positive PSS planes of `H` in `B` of energy at most `E`, and of the
nonstationary connecting trajectories in `B` for `(H, J_e)`, are surjective.

Let `x` be an orbit of `H` with `CZ(H, x) = 1 - dim_ℂ F`, and let `w_n` be positive PSS planes of
`H` in `B`, of energy at most `E`, whose loops along the end converge uniformly to `x`. Then the
conclusion of `TauCeti.SymplecticForm.exists_subseq_tendsto_floerPlanes_or_broken` holds: a
subsequence converges in `C¹`, locally uniformly on the plane, to a positive PSS plane, which has
the end `x` or is rigid and breaks off a single connecting trajectory of index one ending
at `x`. -/
theorem exists_subseq_tendsto_floerPlanes_perturbation_positive_or_broken
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {E : ℝ}
    (hreg : ∀ b, ∀ u ∈ ω.floerPlanes (positive.perturbation H) J H B E b, Surjective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v))
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hindex : ω.orbitConleyZehnderIndex (hHs.of_le (by simp))
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) = 1 - Module.finrank ℂ F)
    {w : ℕ → ℝ × ℝ → F} (hw : ∀ n,
      w n ∈ ω.floerPlanes (positive.perturbation H) J H B E (ω.hamiltonianAction H x))
    (hwx : ∀ n, TendstoUniformly
      (fun s t ↦ (w n ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → F), StrictMono φ ∧
      TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop ∧
      ((v ∈ ω.floerPlanes (positive.perturbation H) J H B E (ω.hamiltonianAction H x) ∧
        TendstoUniformly (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop) ∨
      ∃ (y : ℝ → F) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
          (g : ℝ × ℝ → F) (σ : ℕ → ℝ),
        ω.orbitConleyZehnderIndex (hHs.of_le (by simp))
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 =
          ω.orbitConleyZehnderIndex (hHs.of_le (by simp))
            (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) ∧
        v ∈ ω.floerPlanes (positive.perturbation H) J H B E (ω.hamiltonianAction H y) ∧
        TendstoUniformly (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop ∧
        Bijective (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v) ∧
        ω.IsConnectingTrajectory H Je B y x g ∧
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) g) ∧
        Module.finrank ℝ (ω.floerSobolevOperator 2
          (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) g).ker = 1 ∧
        Tendsto σ atTop atTop ∧
        TendstoLocallyUniformly
          (fun n z ↦ (w (φ n) ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0))) g atTop ∧
        TendstoLocallyUniformly
          (fun n z ↦ fderiv ℝ (w (φ n) ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0)))
          (fderiv ℝ g) atTop) :=
  -- The perturbation is `H(t) dt` beyond the height `2`.
  exists_subseq_tendsto_floerPlanes_or_broken (T₀ := max T₀ 2) hω
    (fun w x _ hw ↦ positive.perturbation_eq_smul_endAngularForm
      (by simpa using (le_max_right _ _).trans hw) x) hH _ hB
    (fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ)) hL hnd
    (contDiff_uncurry_perturbation (p := positive) hH hHs 1)
    (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I) hJ hJc hreg hregEnd hx hindex
    hw hwx

omit [FiniteDimensional ℂ F] in
/-- Maps read in the end lift of the positive plane and translated by `(σ_n, 0)` converge to `g` in
`C¹`, locally uniformly. Then, read in the end lift of the negative plane and translated by
`(-σ_n, 0)`, they converge to the reflected map `z ↦ g(-z)` in the same sense. -/
private theorem tendstoLocallyUniformly_comp_realChart_negative_add {w : ℕ → ℝ × ℝ → F}
    {g : ℝ × ℝ → F} {σ : ℕ → ℝ}
    (h : TendstoLocallyUniformly
      (fun n z ↦ (w n ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0))) g atTop)
    (hd : TendstoLocallyUniformly
      (fun n z ↦ fderiv ℝ (w n ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0)))
      (fderiv ℝ g) atTop) :
    TendstoLocallyUniformly
        (fun n z ↦ (w n ∘ realChart negative.cylindricalEndLift) (z + (-σ n, 0)))
        (fun z ↦ g (-z)) atTop ∧
      TendstoLocallyUniformly
        (fun n z ↦ fderiv ℝ (w n ∘ realChart negative.cylindricalEndLift) (z + (-σ n, 0)))
        (fderiv ℝ fun z ↦ g (-z)) atTop := by
  have hadd (z : ℝ × ℝ) (s : ℝ) : -(z + (-s, 0)) = -z + (s, 0) := by
    rw [neg_add, Prod.neg_mk (-s), neg_neg, neg_zero]
  refine ⟨(h.comp _ continuous_neg).congr fun n z ↦ ?_, ?_⟩
  · rw [comp_realChart_negative_cylindricalEndLift]
    simp only [comp_apply, hadd]
  · rw [funext (fderiv_comp_neg g)]
    exact (hd.comp _ continuous_neg).neg.congr fun n z ↦ by
      rw [comp_realChart_negative_cylindricalEndLift, fderiv_comp_neg, hadd, Pi.neg_apply,
        Pi.neg_apply, comp_apply]

/-- **Negative PSS planes of index one break at most once.** Let `F` be a finite-dimensional complex
inner product space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `H` be a smooth `1`-periodic
Hamiltonian with globally Lipschitz suspended vector field whose `1`-periodic orbits in a compact
set `B` are nondegenerate. Let `J(z, x)` be smooth almost complex structures, compatible with `ω`,
which on the part `s ≤ -T₀` of the end are `J_e(t, x)` in the end lift
`φ⁻(s, t) = exp (-2π (s + i t))` of the negative plane.

Suppose that the linearized operators of the negative PSS planes of `H` in `B` of energy at most `E`
are surjective (`hreg`), and so are those of the nonstationary connecting trajectories in `B` for
the reversed data `(-H(-t, x), J_e(-t, x))` (`hregEnd`). These are the maps `z ↦ g(-z)` for the
connecting trajectories `g` of `(H, J_e)`: the end of the negative plane is read as a positive end,
and `TauCeti.SymplecticForm.floerPlanes` is indexed by the action for the reversed Hamiltonian,
which is the negative of the `H`-action.

Let `x` be an orbit of `H` with `CZ(H, x) = dim_ℂ F - 1`, and let `w_n` be negative PSS planes of
`H` in `B`, of energy at most `E`, whose loops along the end converge uniformly to `x` as
`s → -∞`. Then a subsequence converges in `C¹`, locally uniformly on the plane, to a negative PSS
plane `v` in `B` of energy at most `E`, and one of the following holds.

* The loops of `v` along the end converge uniformly to `x`.
* There is an orbit `y` of `H` with `CZ(H, x) + 1 = CZ(H, y)` such that the loops of `v` converge to
  `y`, and the linearized operator of `v` is bijective. Moreover there are a connecting trajectory
  `g` in `B` for `(H, J_e)` from `x` to `y`, for which the linearized operator of `z ↦ g(-z)` is
  surjective with one-dimensional kernel, and heights `σ_n → ∞` such that the maps `w_n ∘ φ⁻`
  translated by `(-σ_n, 0)` converge to `g` in `C¹`, locally uniformly on the plane, along the same
  subsequence.

The pairs `(v, g)` are the terms of the coefficient at `x` of the Floer differential of the chain
that counts the rigid negative PSS planes, the unit cycle of Floer homology. -/
theorem exists_subseq_tendsto_floerPlanes_perturbation_negative_or_broken
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {E : ℝ}
    (hreg : ∀ b, ∀ u ∈ ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E b,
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
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hindex : ω.orbitConleyZehnderIndex (hHs.of_le (by simp))
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) = Module.finrank ℂ F - 1)
    {w : ℕ → ℝ × ℝ → F}
    (hw : ∀ n, w n ∈ ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E
      (-ω.hamiltonianAction H x))
    (hwx : ∀ n, TendstoUniformly
      (fun s t ↦ (w n ∘ realChart negative.cylindricalEndLift) (s, t)) x atBot) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → F), StrictMono φ ∧
      TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop ∧
      ((v ∈ ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E
          (-ω.hamiltonianAction H x) ∧
        TendstoUniformly (fun s t ↦ (v ∘ realChart negative.cylindricalEndLift) (s, t)) x atBot) ∨
      ∃ (y : ℝ → F) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
          (g : ℝ × ℝ → F) (σ : ℕ → ℝ),
        ω.orbitConleyZehnderIndex (hHs.of_le (by simp))
          (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) + 1 =
          ω.orbitConleyZehnderIndex (hHs.of_le (by simp))
            (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) ∧
        v ∈ ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E
          (-ω.hamiltonianAction H y) ∧
        TendstoUniformly (fun s t ↦ (v ∘ realChart negative.cylindricalEndLift) (s, t)) y atBot ∧
        Bijective (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v) ∧
        ω.IsConnectingTrajectory H Je B x y g ∧
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (Je (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w x ↦ -H (-w.2) x) fun z ↦ g (-z)) ∧
        Module.finrank ℝ (ω.floerSobolevOperator 2
          (fun w y ↦ (Je (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w x ↦ -H (-w.2) x) fun z ↦ g (-z)).ker = 1 ∧
        Tendsto σ atTop atTop ∧
        TendstoLocallyUniformly
          (fun n z ↦ (w (φ n) ∘ realChart negative.cylindricalEndLift) (z + (-σ n, 0))) g atTop ∧
        TendstoLocallyUniformly
          (fun n z ↦ fderiv ℝ (w (φ n) ∘ realChart negative.cylindricalEndLift) (z + (-σ n, 0)))
          (fderiv ℝ g) atTop) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  -- As the limit of periodic loops, `x` is periodic.
  have hxp : Periodic x 1 := fun t ↦ tendsto_nhds_unique ((hwx 0).tendsto_at (t + 1)) <|
    ((hwx 0).tendsto_at t).congr fun s ↦
      (periodic_comp_realChart_cylindricalEndLift negative (w 0) s t).symm
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hx' (t : ℝ) : HasDerivAt (fun t ↦ x (-t))
      (ω.hamiltonianVectorField (fun y ↦ -H (-t) y) (x (-t))) t :=
    ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_reverse
      (H := fun t y ↦ -H (-t) y) (by simpa using hx) t
  -- Reversing time negates the Conley–Zehnder index and the action.
  have hCZ {z : ℝ → F} (hz : Continuous z) (hzp : Periodic z 1) :=
    ω.orbitConleyZehnderIndex_comp_neg (hHs.of_le (hle (n := 2))) hH hz hzp
  have hxc := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  rw [← ω.hamiltonianAction_comp_neg hH hxp] at hw ⊢
  rw [perturbation_negative] at hreg hw ⊢
  -- So the planes are positive PSS planes of index one for the reversed data.
  obtain ⟨φ, v, hφ, hconv, hdconv, h⟩ :=
    exists_subseq_tendsto_floerPlanes_perturbation_positive_or_broken (T₀ := T₀)
      (Je := fun t ↦ Je (-t)) hω hH' hHs.uncurry_neg_comp_neg hB (fun ζ hζ ↦ by
        rw [← hJeq (-ζ.1, -ζ.2) (neg_le_neg hζ), realChart_negative_cylindricalEndLift_neg]) hL'
      (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL'
        (hHs.of_le (hle (n := 2))) hH hnd) hJ hJc hreg hregEnd (x := fun t ↦ x (-t)) hx'
      ((hCZ hxc hxp).trans (by rw [hindex, neg_sub])) hw
      fun n ↦ tendstoUniformly_comp_realChart_negative_iff.1 (hwx n)
  refine ⟨φ, v, hφ, hconv, hdconv,
    h.imp (.imp_right tendstoUniformly_comp_realChart_negative_iff.2) ?_⟩
  -- Run the orbit and the trajectory broken off backwards.
  rintro ⟨y, hy, g, σ, hyx, hv, hvy, hbij, hg, hgsurj, hgker, hσ, hgconv, hgdconv⟩
  have hy' := ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_reverse hy
  have hyp : Periodic (fun t ↦ y (-t)) 1 := Periodic.comp_neg hg.left_periodic
  have hyc := continuous_iff_continuousAt.2 fun t ↦ (hy' t).continuousAt
  have hyy : (fun t ↦ y (- -t)) = y := by simp
  have hgg : (fun z ↦ g (- -z)) = g := by simp
  refine ⟨fun t ↦ y (-t), hy', fun z ↦ g (-z), σ, ?_, ?_, ?_, hbij, ?_, by rwa [hgg], by rwa [hgg],
    hσ, tendstoLocallyUniformly_comp_realChart_negative_add hgconv hgdconv⟩
  · have h := hCZ hyc hyp
    simp only [comp_def, neg_neg] at h
    linarith [hCZ hxc hxp]
  · rw [← ω.hamiltonianAction_comp_neg hH hyp, hyy]
    exact hv
  · rw [tendstoUniformly_comp_realChart_negative_iff, hyy]
    exact hvy
  · simpa using hg.comp_neg hH'

end TauCeti.SymplecticForm
