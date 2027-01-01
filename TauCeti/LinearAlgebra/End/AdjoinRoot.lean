/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.MonicSpan
import TauCeti.Algebra.Module.Torsion.Domain
import TauCeti.LinearAlgebra.End.Aeval

/-!
# The cyclic subspace of a vector as a quotient of the polynomial ring

Let `g` be an endomorphism of a module `V` over a commutative ring `K`. A linear map
`φ : K[X]/(m) → V` that intertwines multiplication by the root with `g` is determined by the vector
`v = φ 1`, through `φ [f] = f(g) v`. Conversely, a vector `v` for which the polynomials `f` with
`f(g) v = 0` are the multiples of `m` defines an injective map of this kind. Over a field, every
vector of a finite-dimensional space has such an `m`, and it can be chosen monic.

## Main results

* `TauCeti.apply_mk_eq_aeval_apply`: the formula `φ [f] = f(g) (φ 1)`.
* `Module.End.exists_monic_aeval_apply_eq_zero_iff`: the polynomials `f` with `f(g) v = 0` are the
  multiples of a monic polynomial.
* `TauCeti.exists_linearMap_adjoinRoot`: the injective intertwining map `K[X]/(m) → V` with
  `1 ↦ v`.
-/

public section

open Module Polynomial

namespace TauCeti

section CommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- A linear map from `K[X]/(m)` that intertwines multiplication by the root with `g` sends the
class of `f` to `f(g) v`, with `v` the image of `1`. -/
theorem apply_mk_eq_aeval_apply {m : K[X]} {φ : AdjoinRoot m →ₗ[K] V} {g : Module.End K V}
    (h : g ∘ₗ φ = φ ∘ₗ Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m)) (f : K[X]) :
    φ (AdjoinRoot.mk m f) = aeval g f (φ 1) := by
  have h' := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq h f) 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h'
  rw [h', ← AdjoinRoot.aeval_eq, Polynomial.aeval_algHom_apply]
  simp

/-- If the polynomials `f` with `f(g) v = 0` are the multiples of `m`, then `f ↦ f(g) v` induces an
injective linear map `K[X]/(m) → V` that intertwines multiplication by the root with `g` and sends
`1` to `v`. -/
theorem exists_linearMap_adjoinRoot {g : Module.End K V} {v : V} {m : K[X]}
    (hmv : ∀ f : K[X], aeval g f v = 0 ↔ m ∣ f) :
    ∃ φ : AdjoinRoot m →ₗ[K] V, Function.Injective φ ∧
      g ∘ₗ φ = φ ∘ₗ Algebra.lmul K (AdjoinRoot m) (AdjoinRoot.root m) ∧ φ 1 = v := by
  let π : K[X] →ₗ[K] AdjoinRoot m := (AdjoinRoot.mkₐ m).toLinearMap
  have hπ : Function.Surjective π := AdjoinRoot.mk_surjective
  have hker : LinearMap.ker π ≤ LinearMap.ker (LinearMap.applyₗ v ∘ₗ (aeval g).toLinearMap) :=
    fun f hf ↦ (hmv f).mpr (AdjoinRoot.mk_eq_zero.mp hf)
  let φ : AdjoinRoot m →ₗ[K] V := π.liftOfSurjective hπ ⟨_, hker⟩
  have hφ (f : K[X]) : φ (AdjoinRoot.mk m f) = aeval g f v :=
    LinearMap.equivOfSurjective_apply hπ hker
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rwa [AdjoinRoot.mk_eq_zero, ← hmv, ← hφ]
  refine ⟨φ, hinj, LinearMap.ext fun x ↦ ?_, by simpa using hφ 1⟩
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  have h := (hφ (X * f)).symm
  rw [map_mul, map_mul, aeval_X, AdjoinRoot.mk_X, mul_apply_eq_comp] at h
  simpa [hφ f] using h

end CommRing

/-- The polynomials `f` with `f(g) v = 0` are the multiples of a monic polynomial. -/
theorem _root_.Module.End.exists_monic_aeval_apply_eq_zero_iff {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (g : Module.End K V) (v : V) :
    ∃ m : K[X], m.Monic ∧ ∀ f : K[X], aeval g f v = 0 ↔ m ∣ f := by
  let I : Ideal K[X] := Ideal.torsionOf K[X] (AEval' g) (AEval'.of g v)
  have hI (f : K[X]) : f ∈ I ↔ aeval g f v = 0 := by
    rw [Ideal.mem_torsionOf_iff, ← AEval.of_aeval_smul, Module.End.smul_def, map_eq_zero_iff]
    exact (AEval'.of g).injective
  have htors : IsTorsion K[X] (AEval' g) := AEval.isTorsion_of_finiteDimensional K V g
  have hne : I ≠ ⊥ :=
    Ideal.torsionOf_ne_bot_iff_mem_torsion.mpr ((Submodule.mem_torsion_iff _).mpr (@htors _))
  obtain ⟨m, hm, hIm⟩ := exists_monic_span I hne
  exact ⟨m, hm, fun f ↦ by rw [← hI, hIm, Ideal.mem_span_singleton]⟩

end TauCeti
