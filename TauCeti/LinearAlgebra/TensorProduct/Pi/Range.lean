/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# The image of scalar extension on products

For an infinite product, the coordinates of a tuple in the image of
`TensorProduct.piScalarRightHom` must all lie in a *single* finitely generated submodule.
This condition is also sufficient. Over a Noetherian base it gives an integrality test
for a sequence of powers, hence an obstruction to surjectivity for transcendental extensions.
-/

public section

open scoped TensorProduct

namespace TensorProduct

/-- A tuple comes from tensoring with a product of copies of the base semiring precisely
when all its coordinates lie in a common finitely generated submodule. -/
theorem mem_range_piScalarRightHom_iff {R S N ι : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    {f : ι → N} :
    f ∈ LinearMap.range (piScalarRightHom R S N ι) ↔
      ∃ P : Submodule R N, P.FG ∧ ∀ i, f i ∈ P := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul x g =>
      refine ⟨Submodule.span R {x}, Submodule.fg_span_singleton x, fun i ↦ ?_⟩
      rw [piScalarRightHom_tmul]
      exact Submodule.mem_span_singleton.mpr ⟨g i, rfl⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨P, hP, hp⟩ := h₁
      obtain ⟨Q, hQ, hq⟩ := h₂
      refine ⟨P ⊔ Q, hP.sup hQ, fun i ↦ ?_⟩
      rw [map_add, Pi.add_apply]
      exact Submodule.add_mem_sup (hp i) (hq i)
  · rintro ⟨P, hP, hf⟩
    obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hP
    simp_rw [Submodule.mem_span_range_iff_exists_fun] at hf
    choose c hc using hf
    refine ⟨∑ j, x j ⊗ₜ[R] (fun i ↦ c i j), ?_⟩
    ext i
    simpa only [map_sum, piScalarRightHom_tmul, Finset.sum_apply] using hc i

/-- All powers of an integral element can be assembled into one tensor, even over
a non-Noetherian base. -/
theorem _root_.IsIntegral.pow_mem_range_piScalarRightHom {R S A : Type*} [CommRing R]
    [CommSemiring S] [Algebra R S] [Ring A] [Algebra R A] [Module S A] [IsScalarTower R S A]
    {x : A} (hx : IsIntegral R x) :
    (fun n : ℕ ↦ x ^ n) ∈ LinearMap.range (piScalarRightHom R S A ℕ) :=
  mem_range_piScalarRightHom_iff.mpr ⟨_, hx.fg_adjoin_singleton,
    fun n ↦ (Algebra.adjoin R {x}).pow_mem (Algebra.self_mem_adjoin_singleton R x) n⟩

/-- Over a Noetherian ring, the sequence of powers comes from a tensor precisely when
the element is integral. -/
theorem pow_mem_range_piScalarRightHom_iff {R S A : Type*} [CommRing R] [IsNoetherianRing R]
    [CommSemiring S] [Algebra R S] [Ring A] [Algebra R A] [Module S A] [IsScalarTower R S A]
    {x : A} :
    (fun n : ℕ ↦ x ^ n) ∈ LinearMap.range (piScalarRightHom R S A ℕ) ↔ IsIntegral R x := by
  refine ⟨fun h ↦ ?_, IsIntegral.pow_mem_range_piScalarRightHom⟩
  obtain ⟨P, hP, hx⟩ := mem_range_piScalarRightHom_iff.mp h
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin R {x}) (hP.of_le ?_) x
    (Algebra.self_mem_adjoin_singleton R x)
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact hx n

/-- If even one sequence fails to lift, scalar extension on products is surjective
exactly for finite products. -/
theorem piScalarRightHom_surjective_iff_finite_of_notMem_range
    {R S N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    {f : ℕ → N} (hf : f ∉ LinearMap.range (piScalarRightHom R S N ℕ)) (ι : Type*) :
    Function.Surjective (piScalarRightHom R S N ι) ↔ Finite ι := by
  classical
  constructor
  · intro h
    by_contra! hi
    let e := Infinite.natEmbedding ι
    obtain ⟨P, hP, hg⟩ := mem_range_piScalarRightHom_iff.mp
      (LinearMap.mem_range.mpr (h (Function.extend e f 0)))
    apply hf
    refine mem_range_piScalarRightHom_iff.mpr ⟨P, hP, fun n ↦ ?_⟩
    simpa only [e.injective.extend_apply] using hg (e n)
  · intro h
    let := Fintype.ofFinite ι
    simpa only [Function.Surjective, piScalarRight_apply] using
      (piScalarRight R S N ι).surjective

end TensorProduct
