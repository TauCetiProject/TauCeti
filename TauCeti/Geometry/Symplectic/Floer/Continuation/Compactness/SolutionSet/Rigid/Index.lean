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
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.TrajectoryIndex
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
  `TauCeti.SymplecticForm`).
* **Breaking.** A sequence of cylinders from `x₋` to `x₊` has a subsequence that converges to a
  cylinder `v` from `y₋` to `y₊`, where finite chains of connecting trajectories run from `x₋` to
  `y₋` and from `y₊` to `x₊`
  (`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain`). Each member of a
  chain raises the index by at least one, and `D_v` is surjective, so its index is not negative. If
  `CZ(x₋) = CZ(x₊)`, then no chain has a member.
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
open scoped Topology NNReal Manifold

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
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  obtain ⟨hJm₂, hHm₃⟩ := hcyl.contDiff_endData_neg (hJ.of_le (hle (n := 2)))
    (hKt.of_le (hle (n := 3)))
  obtain ⟨hJp₂, hHp₃⟩ := hcyl.contDiff_endData_pos (hJ.of_le (hle (n := 2)))
    (hKt.of_le (hle (n := 3)))
  -- The index formula for a cylinder in `B` between two orbits.
  have hind {u : ℝ × ℝ → F} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) {ym yp : ℝ → F}
      (hym : ∀ t, HasDerivAt ym (ω.hamiltonianVectorField (Hm t) (ym t)) t)
      (hyp : ∀ t, HasDerivAt yp (ω.hamiltonianVectorField (Hp t) (yp t)) t)
      (hum : TendstoUniformly (fun s t ↦ u (s, t)) ym atBot)
      (hup : TendstoUniformly (fun s t ↦ u (s, t)) yp atTop) :=
    isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_of_mem_floerCylinderSet hω hcyl hKs hKt hJ
      hKsper hKtper hHm hHp hB hJc hLm hLp hym hyp
      (hndm ym (periodic_of_tendsto_of_mem_floerCylinderSet hu hum.tendsto_at) hym
        (mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hu hum.tendsto_at))
      (hndp yp (periodic_of_tendsto_of_mem_floerCylinderSet hu hup.tendsto_at) hyp
        (mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hu hup.tendsto_at)) hu hum hup
  refine finite_setOf_mem_floerCylinderSet_and_tendsto hcyl hKs hKt hJ hKsper hKtper hJper hB
    (fun z x _ ↦ hJc z x) hLm hLp hndm hndp hxm hxp (fun u hu hum hup ↦ ?_)
    fun v hv ym yp _ hym _ hyp hvm hvp _ _ hcm hcp ↦ ?_
  · -- A surjective operator of index zero is injective.
    obtain ⟨hfred, hidx⟩ := hind hu hxm hxp
      (tendstoUniformly_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hJper hB hJt hLm
        hu hxm hum)
      (tendstoUniformly_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hJper hB hJt hLp
        hu hxp hup)
    rw [hindex, sub_self, Int.cast_eq_zero] at hidx
    exact (ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
      (hreg u hu) hidx).injective
  · -- The chains raise the index, and the index of the limit is not negative.
    have hm := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hHm₃
      (hcyl.periodic_hamiltonian_neg hKtper) hJm₂ (hcyl.periodic_almostComplex_neg hJper)
      hB.isClosed (fun t x ↦ hcyl.compatible_almostComplex_neg (B := univ) (fun z x _ ↦ hJc z x) t x
        (mem_univ x)) hLm hndm hregm hym hxm hcm
    have hp := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hHp₃
      (hcyl.periodic_hamiltonian_pos hKtper) hJp₂ (hcyl.periodic_almostComplex_pos hJper)
      hB.isClosed (fun t x ↦ hcyl.compatible_almostComplex_pos (B := univ) (fun z x _ ↦ hJc z x) t x
        (mem_univ x)) hLp hndp hregp hxp hyp hcp
    have hidx := (hind hv hym hyp hvm hvp).2
    rw [ContinuousLinearMap.index_of_surjective _ (hreg v hv), Int.cast_natCast] at hidx
    have hnonneg := hidx.symm ▸ Nat.cast_nonneg (α := ℝ) _
    rcases hm with rfl | hm <;> rcases hp with rfl | hp
    · exact ⟨rfl, rfl⟩
    all_goals linarith

end TauCeti.SymplecticForm
