/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# The image of scalar extension on products

For an infinite product, the coordinates of a tuple in the image of
`TensorProduct.piScalarRightHom` must all lie in a *single* finitely generated submodule.
This condition is also sufficient. Over a Noetherian base it gives an integrality test
for a sequence of powers, hence an obstruction to surjectivity for transcendental extensions.

For a finite product, the image of a tensor product of linear maps, one of which acts on each
component of a family, is described by the components:
`TensorProduct.mem_range_map_iff_forall_lTensor_proj` and, for the other order of the factors,
`TensorProduct.mem_range_map_iff_forall_rTensor_proj`.
-/

public section

open TensorProduct

namespace TauCeti

/-- A tuple comes from tensoring with a product of copies of the base semiring precisely
when all its coordinates lie in a common finitely generated submodule. -/
theorem mem_range_piScalarRightHom_iff {R S N ι : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    {f : ι → N} :
    f ∈ LinearMap.range (piScalarRightHom R S N ι) ↔
      ∃ P : Submodule R N, P.FG ∧ ∀ i, f i ∈ P := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨P, hP, ht⟩ := exists_fg_forall_comm_lTensor_mem R t
    refine ⟨_, hP.map (TensorProduct.lid R N).toLinearMap, fun i ↦ ?_⟩
    let π : (ι → R) →ₗ[R] R := LinearMap.proj i
    have heval : (TensorProduct.lid R N).toLinearMap ∘ₗ
        (TensorProduct.comm R N R).toLinearMap ∘ₗ π.lTensor N =
        (LinearMap.proj i) ∘ₗ (piScalarRightHom R S N ι).restrictScalars R := by
      apply TensorProduct.ext'
      intro x g
      simp [π]
    exact ⟨_, ht π, LinearMap.congr_fun heval t⟩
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
@[simp high]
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

end TauCeti

namespace TensorProduct

variable {R M M' N N' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']

/-- Exchanging the factors maps the image of `f ⊗ g` onto the image of `g ⊗ f`. -/
@[simp]
theorem comm_mem_range_map_iff (f : M →ₗ[R] M') (g : N →ₗ[R] N') {t : M' ⊗[R] N'} :
    TensorProduct.comm R M' N' t ∈ LinearMap.range (map g f) ↔ t ∈ LinearMap.range (map f g) := by
  rw [LinearMap.mem_range, LinearMap.mem_range, (TensorProduct.comm R M N).surjective.exists]
  simp only [map_comm, EmbeddingLike.apply_eq_iff_eq]

variable {ι : Type*} [Finite ι] {P P' : ι → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
  [∀ i, AddCommMonoid (P' i)] [∀ i, Module R (P' i)]

/-- **The image of a tensor product of linear maps, componentwise.** Let `e` and `e'` identify `N`
and `N'` with finite products, such that `f : N → N'` applies `g i` to the component at `i`. An
element of `M' ⊗ N'` lies in the image of `p ⊗ f`, for a linear map `p : M → M'`, if and only if its
components lie in the images of the `p ⊗ g i`. -/
theorem mem_range_map_iff_forall_lTensor_proj (e : N ≃ₗ[R] ∀ i, P i) (e' : N' ≃ₗ[R] ∀ i, P' i)
    {f : N →ₗ[R] N'} {g : ∀ i, P i →ₗ[R] P' i} (h : ∀ x i, e' (f x) i = g i (e x i))
    (p : M →ₗ[R] M') {t : M' ⊗[R] N'} :
    t ∈ LinearMap.range (map p f) ↔
      ∀ i, (LinearMap.proj i ∘ₗ e'.toLinearMap).lTensor M' t ∈ LinearMap.range (map p (g i)) := by
  classical
  let := Fintype.ofFinite ι
  let E := e.lTensor M ≪≫ₗ piRight R R M P
  let E' := e'.lTensor M' ≪≫ₗ piRight R R M' P'
  have hE : E'.toLinearMap ∘ₗ map p f = LinearMap.piMap (fun i ↦ map p (g i)) ∘ₗ E.toLinearMap :=
    TensorProduct.ext' fun m x ↦ funext fun i ↦ by simp [E, E', h]
  have hE' (i : ι) : E' t i = (LinearMap.proj i ∘ₗ e'.toLinearMap).lTensor M' t := by
    rw [LinearMap.lTensor_comp_apply, ← LinearEquiv.coe_lTensor, LinearEquiv.coe_toLinearMap,
      ← piRightHom_apply_eq_lTensor_proj R]
    simp [E']
  calc
    _ ↔ E' t ∈ LinearMap.range (E'.toLinearMap ∘ₗ map p f) := by simp
    _ ↔ _ := by
      rw [hE, LinearMap.range_comp_of_range_eq_top _ E.range, LinearMap.range_piMap,
        Submodule.mem_pi]
      simp only [Set.mem_univ, true_imp_iff, hE']

/-- The image of a tensor product of linear maps, componentwise, for the other order of the
factors, see `TensorProduct.mem_range_map_iff_forall_lTensor_proj`: an element of `N' ⊗ M'` lies in
the image of `f ⊗ p` if and only if its components lie in the images of the `g i ⊗ p`. -/
theorem mem_range_map_iff_forall_rTensor_proj (e : N ≃ₗ[R] ∀ i, P i) (e' : N' ≃ₗ[R] ∀ i, P' i)
    {f : N →ₗ[R] N'} {g : ∀ i, P i →ₗ[R] P' i} (h : ∀ x i, e' (f x) i = g i (e x i))
    (p : M →ₗ[R] M') {t : N' ⊗[R] M'} :
    t ∈ LinearMap.range (map f p) ↔
      ∀ i, (LinearMap.proj i ∘ₗ e'.toLinearMap).rTensor M' t ∈ LinearMap.range (map (g i) p) := by
  rw [← comm_mem_range_map_iff, mem_range_map_iff_forall_lTensor_proj e e' h]
  refine forall_congr' fun i ↦ ?_
  rw [← comm_mem_range_map_iff (g i), LinearMap.lTensor_def, map_comm, LinearMap.rTensor_def]

end TensorProduct
