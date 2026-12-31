/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.TrajectoryIndex
import TauCeti.Geometry.Symplectic.Floer.Sobolev.W1pFredholm
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Finiteness of the continuation cylinders of index zero

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, with smooth Floer data that are of period one in `t` and cylindrical near the ends,
with end data `(J₋, H₋)` and `(J₊, H₊)`, and with `J` compatible with `ω`. Let `B` be a compact set.
The standing assumptions are that the suspended Hamiltonian vector fields of `H₋` and `H₊`
(`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are globally Lipschitz, and that the
one-periodic orbits of `H₋` and `H₊` in `B` are nondegenerate.

This file proves that, for regular data, the Floer cylinders in `B` of energy at most `E` from an
orbit `x₋` of `H₋` to an orbit `x₊` of `H₊` with the same Conley–Zehnder index are finite in number
(`finite_setOf_mem_floerCylinderSet_and_tendsto_of_orbitConleyZehnderIndex_eq`, in the namespace
`TauCeti.SymplecticForm`). These are the cylinders counted by the continuation map of Floer
homology. Regular means that the linearized operators of all Floer cylinders in `B` of energy at
most `E`, and of the nonstationary connecting trajectories in `B` for `(H₋, J₋)` and `(H₊, J₊)`, are
surjective.

* **Index.** The linearized operator `D_u` of a cylinder `u` in `B` from `y₋` to `y₊` is Fredholm of
  index `CZ(y₊) - CZ(y₋)`
  (`isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet`, in the namespace
  `TauCeti.SymplecticForm`). So if `D_u` is surjective, `CZ(y₋) ≤ CZ(y₊)`
  (`TauCeti.SymplecticForm.orbitConleyZehnderIndex_le_of_mem_floerCylinderSet`), and `D_u` is
  bijective in the case of equality
  (`TauCeti.SymplecticForm.bijective_floerSobolevOperator_of_mem_floerCylinderSet`). If `J` has
  period one in `t`, then for `2 ≤ q < ∞` the operator `D_u` on `W^{1,q}` is Fredholm of the same
  index, and surjective exactly when it is on `W^{1,2}` (`TauCeti.SymplecticForm.`
  `isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_and_surjective_iff_of_two_le`), so it is
  bijective in the case of equality as well
  (`TauCeti.SymplecticForm.bijective_floerSobolevOperator_of_mem_floerCylinderSet_of_two_le`).
* **Breaking.** A sequence of cylinders from `x₋` to `x₊` has a subsequence that converges to a
  cylinder `v` from `y₋` to `y₊`, where finite chains of connecting trajectories run from `x₋` to
  `y₋` and from `y₊` to `x₊`
  (`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain`). Each member of a
  chain raises the index by at least one, and `D_v` is surjective, so its index is not negative. If
  `CZ(x₋) = CZ(x₊)`, then no chain has a member. This holds more generally when `D_v` is surjective
  only after an extension by a finite-dimensional space `S₀`, if `CZ(x₊) - CZ(x₋) + dim S₀ = 0`
  (`eq_and_eq_and_injective_coprod_of_reflTransGen`, in the namespace `TauCeti.SymplecticForm`), as
  for families of data.
* **Isolation.** A surjective operator of index zero is injective, so the finiteness theorem of
  `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid` applies.

There finiteness is proved below a gap in the action, which bounds the energy `E` for which it holds
by the actions of the orbits. Here the energy bound is arbitrary.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the continuation maps and the finiteness of the moduli spaces
  of index zero.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Filter Function Set
open scoped ENNReal Topology NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {J : ℝ × ℝ → F → AlmostComplexStructure F}
  {Ks Kt : ℝ × ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ}
  {B : Set F} {E : ℝ} {u₀ : ℝ × ℝ → F} {Lm Lp : ℝ≥0} {xm xp : ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The linearized operator of a continuation cylinder is Fredholm, and its index is a difference
of Conley–Zehnder indices.** Let `ω = Im ⟪·, ·⟫`, and let the Floer data be smooth, of period one in
`t` and cylindrical near the ends, with `J` compatible with `ω`. Let the suspended vector fields of
`H₋` and `H₊` be globally Lipschitz, and let `x₋` and `x₊` be nondegenerate one-periodic orbits of
`H₋` and `H₊`. Let `u` be a Floer cylinder with values in the compact set `B` and finite energy
whose loops converge uniformly to `x₋` at `-∞` and to `x₊` at `+∞`. Then
`D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` is Fredholm of index `CZ(x₊) - CZ(x₋)`. -/
theorem isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).IsFredholm ∧
      ((ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          u).index : ℝ) =
        ω.orbitConleyZehnderIndex hHp
            (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
          ω.orbitConleyZehnderIndex hHm
            (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  have hJ₁ := hJ.of_le (hle (n := 1))
  have hKs₂ := hKs.of_le (hle (n := 2))
  have hKt₂ := hKt.of_le (hle (n := 2))
  have hHm₃ := (hcyl.contDiff_endData_neg hJ (hKt.of_le (hle (n := 3)))).2
  have hHp₃ := (hcyl.contDiff_endData_pos hJ (hKt.of_le (hle (n := 3)))).2
  have hcu := isCylindricalNearEnds_of_contDiff hcyl hJ₁ hKs₂ hKt₂ u
  have hδm := tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper
    hKtper hB hJt hu hxm hum
  have hδp := tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper
    hKtper hB hJt hu hxp hup
  have hxmper := periodic_of_tendsto_of_mem_floerCylinderSet hu hum.tendsto_at
  have hxpper := periodic_of_tendsto_of_mem_floerCylinderSet hu hup.tendsto_at
  have hHmper := hcyl.periodic_hamiltonian_neg hKtper
  have hHpper := hcyl.periodic_hamiltonian_pos hKtper
  exact ⟨ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible hω hcu hJ₁ hKs₂ hKt₂ hJc
      (contDiff_of_mem_floerCylinderSet hu) hLm hHm₃ hHmper hxm hxmper hndm hum.tendstoUniformlyOn
      hδm hLp hHp₃ hHpper hxp hxpper hndp hup.tendstoUniformlyOn hδp,
    ω.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub hω hcu hJ₁ hKs₂ hKt₂ hJc
      (contDiff_of_mem_floerCylinderSet hu) hLm hHm₃ hHmper hxm hxmper hndm hum.tendstoUniformlyOn
      hδm hLp hHp₃ hHpper hxp hxpper hndp hup.tendstoUniformlyOn hδp⟩

/-- **The index inequality for a cylinder with surjective stabilization.** Under the hypotheses of
`TauCeti.SymplecticForm.`
`isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet`, if the extension
`(ξ, η) ↦ D_u ξ + S η` of the linearized operator of a Floer cylinder from the orbit `x₋` of `H₋` to
the orbit `x₊` of `H₊` by a finite-dimensional space `S₀` is surjective, then
`CZ(x₋) ≤ CZ(x₊) + dim S₀`. -/
theorem orbitConleyZehnderIndex_le_add_finrank_of_mem_floerCylinderSet
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop)
    {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {S : S₀ →L[ℝ] MeasureTheory.Lp F 2 StripSobolev.stripMeasure}
    (hsurj : Surjective ((ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).coprod S)) :
    ω.orbitConleyZehnderIndex hHm (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) ≤
      ω.orbitConleyZehnderIndex hHp (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) +
        Module.finrank ℝ S₀ := by
  obtain ⟨hfred, hidx⟩ :=
    isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet hω hcyl hKs hKt hJ
      hKsper hKtper hHm hHp hB hJc hLm hLp hxm hxp hndm hndp hu hum hup
  have := hfred.finite_ker
  have := hfred.finite_coker
  have hnonneg : (0 : ℝ) ≤ ((ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) +
        Module.finrank ℝ S₀ := mod_cast (Int.natCast_nonneg _).trans_eq
    (ContinuousLinearMap.finrank_ker_coprod_eq_index_add_of_surjective _ S hsurj)
  rw [hidx] at hnonneg
  linarith

/-- **A regular continuation cylinder does not lower the Conley–Zehnder index.** Under the
hypotheses of `TauCeti.SymplecticForm.`
`isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet`, if the linearized
operator of a Floer cylinder from the orbit `x₋` of `H₋` to the orbit `x₊` of `H₊` is surjective,
then the Conley–Zehnder index of `x₋` is at most that of `x₊`. -/
theorem orbitConleyZehnderIndex_le_of_mem_floerCylinderSet
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop)
    (hsurj : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u)) :
    ω.orbitConleyZehnderIndex hHm (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) ≤
      ω.orbitConleyZehnderIndex hHp
        (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) := by
  -- This is the case of the stabilization by the zero space.
  have := orbitConleyZehnderIndex_le_add_finrank_of_mem_floerCylinderSet hω hcyl hKs hKt hJ
    hKsper hKtper hHm hHp hB hJc hLm hLp hxm hxp hndm hndp hu hum hup
    (S := (0 : Unit →L[ℝ] MeasureTheory.Lp F 2 StripSobolev.stripMeasure))
    fun y ↦ (hsurj y).elim fun ξ hξ ↦ ⟨(ξ, ()), by simpa using hξ⟩
  rwa [Module.finrank_zero_of_subsingleton, Nat.cast_zero, add_zero] at this

/-- **A regular continuation cylinder of index zero has a bijective linearized operator.** Under the
hypotheses of `TauCeti.SymplecticForm.`
`isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet`, if the linearized
operator of a Floer cylinder between orbits of the same Conley–Zehnder index is surjective, then it
is bijective. -/
theorem bijective_floerSobolevOperator_of_mem_floerCylinderSet
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop)
    (hsurj : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hindex : ω.orbitConleyZehnderIndex hHm
        (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) =
      ω.orbitConleyZehnderIndex hHp
        (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt)) :
    Bijective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) := by
  obtain ⟨hfred, hidx⟩ :=
    isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet hω hcyl hKs hKt hJ
      hKsper hKtper hHm hHp hB hJc hLm hLp hxm hxp hndm hndp hu hum hup
  rw [hindex, sub_self, Int.cast_eq_zero] at hidx
  exact ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker hsurj hidx

/-- **The linearized operator of a continuation cylinder on `W^{1,q}`.** Under the hypotheses of
`TauCeti.SymplecticForm.`
`isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet`, let `J` have period
one in `t`, and let `2 ≤ q < ∞`. Then `D_u : W^{1,q}(ℝ × S¹, F) → L^q(ℝ × S¹, F)` is Fredholm of
index `CZ(x₊) - CZ(x₋)`, and it is surjective exactly when `D_u` on `W^{1,2}` is. -/
theorem isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_and_surjective_iff_of_two_le
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) :
    (ω.floerSobolevOperator q (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).IsFredholm ∧
      ((ω.floerSobolevOperator q (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          u).index : ℝ) =
        ω.orbitConleyZehnderIndex hHp
            (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
          ω.orbitConleyZehnderIndex hHm
            (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) ∧
      (Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) ↔
        Surjective (ω.floerSobolevOperator q
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u)) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  have hu₂ := contDiff_of_mem_floerCylinderSet (n := 2) hu
  have hJ₂ := hJ.of_le (hle (n := 2))
  have hKs₂ := hKs.of_le (hle (n := 2))
  have hKt₂ := hKt.of_le (hle (n := 2))
  have hHm₃ := (hcyl.contDiff_endData_neg hJ (hKt.of_le (hle (n := 3)))).2
  have hHp₃ := (hcyl.contDiff_endData_pos hJ (hKt.of_le (hle (n := 3)))).2
  have hcu := isCylindricalNearEnds_of_contDiff hcyl (hJ.of_le (hle (n := 1))) hKs₂ hKt₂ u
  have hδm := tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper
    hKtper hB hJt hu hxm hum
  have hδp := tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper
    hKtper hB hJt hu hxp hup
  have hxmper := periodic_of_tendsto_of_mem_floerCylinderSet hu hum.tendsto_at
  have hxpper := periodic_of_tendsto_of_mem_floerCylinderSet hu hup.tendsto_at
  have hHmper := hcyl.periodic_hamiltonian_neg hKtper
  have hHpper := hcyl.periodic_hamiltonian_pos hKtper
  have huper := periodic_of_mem_floerCylinderSet hu
  exact ⟨ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le hω hcu hJ₂
      hJper hJc hu₂ huper hLm hHm₃ hHmper hxm hxmper hndm hum.tendstoUniformlyOn hδm hLp hHp₃
      hHpper hxp hxpper hndp hup.tendstoUniformlyOn hδp hq hqt,
    ω.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le hω hcu hJ₂ hJper hJc
      hu₂ huper hLm hHm₃ hHmper hxm hxmper hndm hum.tendstoUniformlyOn hδm hLp hHp₃ hHpper hxp
      hxpper hndp hup.tendstoUniformlyOn hδp hq hqt hKs₂ hKt₂,
    ω.surjective_floerSobolevOperator_iff hω hcu hJ₂ hJper hJc hu₂ huper hLm hHm₃ hHmper hxm
      hxmper hndm hum.tendstoUniformlyOn hδm hLp hHp₃ hHpper hxp hxpper hndp
      hup.tendstoUniformlyOn hδp le_rfl ENNReal.ofNat_ne_top hq hqt⟩

/-- **A regular continuation cylinder of index zero has a bijective linearized operator on
`W^{1,q}`.** Under the hypotheses of
`TauCeti.SymplecticForm.bijective_floerSobolevOperator_of_mem_floerCylinderSet`, among them that the
linearized operator on `W^{1,2}` is surjective, let `J` have period one in `t`. Then the linearized
operator is bijective on `W^{1,q}` for every `2 ≤ q < ∞`. -/
theorem bijective_floerSobolevOperator_of_mem_floerCylinderSet_of_two_le
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E)
    (hum : TendstoUniformly (fun s t ↦ u (s, t)) xm atBot)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) xp atTop)
    (hsurj : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hindex : ω.orbitConleyZehnderIndex hHm
        (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) =
      ω.orbitConleyZehnderIndex hHp
        (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) :
    Bijective (ω.floerSobolevOperator q
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) := by
  obtain ⟨hfred, hidx, hsurj'⟩ :=
    isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_and_surjective_iff_of_two_le hω hcyl hKs
      hKt hJ hKsper hKtper hJper hHm hHp hB hJc hLm hLp hxm hxp hndm hndp hu hum hup hq hqt
  rw [hindex, sub_self, Int.cast_eq_zero] at hidx
  exact ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
    (hsurj'.1 hsurj) hidx

/-- **Neither breaking nor kernel for a cylinder with surjective stabilization of index zero.** Let
`ω = Im ⟪·, ·⟫`, and let the Floer data be smooth, of period one in `t` and cylindrical near the
ends, with `J` compatible with `ω`. Let the suspended vector fields of `H₋` and `H₊` be globally
Lipschitz, and let the one-periodic orbits of `H₋` and `H₊` in the compact set `B` be nondegenerate.
Let the end data be regular: the linearized operator on `W^{1,2}` of every nonstationary connecting
trajectory in `B` for `(H₋, J₋)` (`hregm`) and for `(H₊, J₊)` (`hregp`) is surjective.

Let `v` be a Floer cylinder with values in `B` and finite energy whose loops converge uniformly to
an orbit `y₋` of `H₋` at `-∞` and to an orbit `y₊` of `H₊` at `+∞`. Let `x₋` and `x₊` be orbits of
`H₋` and `H₊`, and let finite, possibly empty, chains of connecting trajectories in `B`, along each
of which the action increases strictly, run from `x₋` to `y₋` for `(H₋, J₋)` and from `y₊` to `x₊`
for `(H₊, J₊)`. If the extension `(ξ, η) ↦ D_v ξ + S η` of `D_v` by a finite-dimensional space `S₀`
is onto (`hsurj`), and `CZ(x₊) - CZ(x₋) + dim S₀ = 0`, then `y₋ = x₋`, `y₊ = x₊` and the extension
is injective. The hypotheses `hHm` and `hHp` follow from the smoothness of the data; they are there
because the Conley–Zehnder indices in the statement refer to them. -/
theorem eq_and_eq_and_injective_coprod_of_reflTransGen
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp)) (hB : IsCompact B)
    (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) {ym yp : ℝ → F}
    (hym : ∀ t, HasDerivAt ym (ω.hamiltonianVectorField (Hm t) (ym t)) t)
    (hyp : ∀ t, HasDerivAt yp (ω.hamiltonianVectorField (Hp t) (yp t)) t) {v : ℝ × ℝ → F}
    (hv : v ∈ ω.floerCylinderSet J Ks Kt B E)
    (hvm : TendstoUniformly (fun s t ↦ v (s, t)) ym atBot)
    (hvp : TendstoUniformly (fun s t ↦ v (s, t)) yp atTop)
    (hcm : Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) xm ym)
    (hcp : Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) yp xp)
    {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {S : S₀ →L[ℝ] MeasureTheory.Lp F 2 StripSobolev.stripMeasure}
    (hsurj : Surjective ((ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v).coprod S))
    (hindex : ω.orbitConleyZehnderIndex hHp
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex hHm
          (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) +
      Module.finrank ℝ S₀ = 0) :
    ym = xm ∧ yp = xp ∧ Injective ((ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v).coprod S) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨hJm₂, hHm₃⟩ := hcyl.contDiff_endData_neg (hJ.of_le (hle (n := 2)))
    (hKt.of_le (hle (n := 3)))
  obtain ⟨hJp₂, hHp₃⟩ := hcyl.contDiff_endData_pos (hJ.of_le (hle (n := 2)))
    (hKt.of_le (hle (n := 3)))
  have hndym := hndm ym (periodic_of_tendsto_of_mem_floerCylinderSet hv hvm.tendsto_at) hym
    (mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvm.tendsto_at)
  have hndyp := hndp yp (periodic_of_tendsto_of_mem_floerCylinderSet hv hvp.tendsto_at) hyp
    (mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hv hvp.tendsto_at)
  obtain ⟨hfred, hidx⟩ :=
    isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet hω hcyl hKs hKt hJ
      hKsper hKtper hHm hHp hB hJc hLm hLp hym hyp hndym hndyp hv hvm hvp
  have := hfred.finite_ker
  have := hfred.finite_coker
  have hle' := orbitConleyZehnderIndex_le_add_finrank_of_mem_floerCylinderSet hω hcyl hKs hKt hJ
    hKsper hKtper hHm hHp hB hJc hLm hLp hym hyp hndym hndyp hv hvm hvp hsurj
  -- The chains raise the index, and the index of the extension is not negative.
  have hm := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hHm₃
    (hcyl.periodic_hamiltonian_neg hKtper) hJm₂ (hcyl.periodic_almostComplex_neg hJper)
    hB.isClosed (fun t x ↦ hcyl.compatible_almostComplex_neg (B := univ) (fun z x _ ↦ hJc z x) t x
      (mem_univ x)) hLm hndm hregm hym hxm hcm
  have hp := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hHp₃
    (hcyl.periodic_hamiltonian_pos hKtper) hJp₂ (hcyl.periodic_almostComplex_pos hJper)
    hB.isClosed (fun t x ↦ hcyl.compatible_almostComplex_pos (B := univ) (fun z x _ ↦ hJc z x) t x
      (mem_univ x)) hLp hndp hregp hxp hyp hcp
  rcases hm with rfl | hm <;> rcases hp with rfl | hp
  · refine ⟨rfl, rfl, (ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _
      (ContinuousLinearMap.finiteDimensional_ker_coprod _ S) hsurj ?_).injective⟩
    rw [ContinuousLinearMap.index_coprod, ← Int.cast_inj (α := ℝ)]
    push_cast
    rw [hidx]
    exact_mod_cast hindex
  all_goals linarith

/-- **Finiteness of the continuation cylinders of index zero.** Let `ω = Im ⟪·, ·⟫`, and let the
Floer data be smooth, of period one in `t` and cylindrical near the ends, with `J` compatible with
`ω`. Let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let the
one-periodic orbits of `H₋` and `H₊` in the compact set `B` be nondegenerate.

Suppose that the data are regular: the linearized operator on `W^{1,2}` of every Floer cylinder in
`B` of energy at most `E` is surjective (`hreg`), and so is that of every nonstationary connecting
trajectory in `B` for `(H₋, J₋)` (`hregm`) and for `(H₊, J₊)` (`hregp`).

Let `x₋` and `x₊` be orbits of `H₋` and `H₊` with the same Conley–Zehnder index. Then there are only
finitely many Floer cylinders in `B` of energy at most `E` from `x₋` to `x₊`. The hypotheses `hHm`
and `hHp` follow from the smoothness of the data; they are there because the Conley–Zehnder indices
in the statement refer to them. -/
theorem finite_setOf_mem_floerCylinderSet_and_tendsto_of_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hreg : ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hindex : ω.orbitConleyZehnderIndex hHm
        (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) =
      ω.orbitConleyZehnderIndex hHp
        (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt)) :
    {u ∈ ω.floerCylinderSet J Ks Kt B E | Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)) ∧
      Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (xp 0))}.Finite := by
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  -- No stabilization is needed here, so it is by the zero space.
  have key {v : ℝ × ℝ → F} (hv : v ∈ ω.floerCylinderSet J Ks Kt B E) {ym yp : ℝ → F}
      (hym : ∀ t, HasDerivAt ym (ω.hamiltonianVectorField (Hm t) (ym t)) t)
      (hyp : ∀ t, HasDerivAt yp (ω.hamiltonianVectorField (Hp t) (yp t)) t)
      (hvm : TendstoUniformly (fun s t ↦ v (s, t)) ym atBot)
      (hvp : TendstoUniformly (fun s t ↦ v (s, t)) yp atTop)
      (hcm : Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) xm ym)
      (hcp : Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) yp xp) :=
    eq_and_eq_and_injective_coprod_of_reflTransGen hω hcyl hKs hKt hJ hKsper hKtper hJper hHm hHp hB
      hJc hLm hLp hndm hndp hregm hregp hxm hxp hym hyp hv hvm hvp hcm hcp (S₀ := Unit) (S := 0)
      (fun η ↦ (hreg v hv η).imp' (fun ξ ↦ (ξ, 0)) fun ξ hξ ↦ by simpa using hξ)
      (by simp [hindex, Module.finrank_zero_of_subsingleton])
  refine finite_setOf_mem_floerCylinderSet_and_tendsto hcyl hKs hKt hJ hKsper hKtper hJper hB
    (fun z x _ ↦ hJc z x) hLm hLp hndm hndp hxm hxp (fun u hu hum hup ξ η h ↦ ?_)
    fun v hv ym yp _ hym _ hyp hvm hvp _ _ hcm hcp ↦ ?_
  · obtain ⟨-, -, hinj⟩ := key hu hxm hxp
      (tendstoUniformly_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hJper hB hJt hLm
        hu hxm hum)
      (tendstoUniformly_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hJper hB hJt hLp
        hu hxp hup) .refl .refl
    exact congrArg Prod.fst (@hinj (ξ, 0) (η, 0) (by simpa using h))
  · obtain ⟨rfl, rfl, -⟩ := key hv hym hyp hvm hvp hcm hcp
    exact ⟨rfl, rfl⟩

end TauCeti.SymplecticForm
