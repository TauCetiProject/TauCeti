/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.FiniteType

/-!
# Straightening a split coordinate kernel

A linear map sending a chosen family of coordinate vectors onto the standard basis has a
kernel carried to a coordinate subspace by an automorphism. This is the linear algebra used
to lift standard-chart Grassmannian points to invertible matrices.
-/

public section

namespace LinearMap

variable {B : Type*} [CommRing B] {N q : ℕ}

/-- The automorphism behind `exists_linearEquiv_forall_eq_zero_iff`, built from bijections
`τ : Sᶜ ≃ Fin q` and `ρ : S ≃ Tᶜ`, where `T` contains the coordinates `σ i`. With the section
`s u = ∑ uᵢ e_(σ i)` of `ψ` and the projection `π = 1 - s ψ` onto `ker ψ`, the automorphism has
coordinates `ψ v (τ i)` for `i ∉ S` and `π v (ρ i)` for `i ∈ S`. -/
private theorem exists_linearEquiv_forall_eq_zero_iff_of_equiv {S T : Finset (Fin N)}
    (σ : Fin q → Fin N) (hσ : ∀ l, σ l ∈ T) (τ : {i // i ∉ S} ≃ Fin q)
    (ρ : {i // i ∈ S} ≃ {t // t ∉ T}) (ψ : (Fin N → B) →ₗ[B] (Fin q → B))
    (hψ : ∀ i, ψ (Pi.single (σ i) 1) = Pi.single i 1) :
    ∃ k : (Fin N → B) ≃ₗ[B] (Fin N → B), ∀ v, (∀ i ∉ S, k v i = 0) ↔ ψ v = 0 := by
  classical
  let s : (Fin q → B) →ₗ[B] (Fin N → B) := Fintype.linearCombination B fun i ↦ Pi.single (σ i) 1
  have hψs (u : Fin q → B) : ψ (s u) = u := by
    funext l
    simp [s, Fintype.linearCombination_apply, hψ, Pi.single_apply]
  have hs (u : Fin q → B) (t : Fin N) (ht : t ∉ T) : s u t = 0 := by
    simp only [s, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ (ht (h ▸ hσ l)).elim
  let π : (Fin N → B) →ₗ[B] (Fin N → B) := LinearMap.id - s ∘ₗ ψ
  let k : (Fin N → B) →ₗ[B] (Fin N → B) := LinearMap.pi fun i ↦
    if h : i ∈ S then LinearMap.proj (ρ ⟨i, h⟩).val ∘ₗ π else LinearMap.proj (τ ⟨i, h⟩) ∘ₗ ψ
  have hk (v : Fin N → B) (i : Fin N) :
      k v i = if h : i ∈ S then π v (ρ ⟨i, h⟩).val else ψ v (τ ⟨i, h⟩) := by
    simp only [k, LinearMap.pi_apply]
    split_ifs <;> rfl
  -- `k` is onto: `y` is the image of `π v₀ + s (y ∘ τ⁻¹)`, with `v₀` the `ρ`-transport of `y|_S`
  have hsurj : Function.Surjective k := by
    intro y
    let v₀ : Fin N → B := fun t ↦ if h : t ∈ T then 0 else y (ρ.symm ⟨t, h⟩).val
    refine ⟨π v₀ + s fun l ↦ y (τ.symm l).val, funext fun i ↦ ?_⟩
    rw [hk]
    split_ifs with h
    · have ht := (ρ ⟨i, h⟩).property
      simp [π, hψs, hs _ _ ht, v₀, ht]
    · simp [π, hψs]
  let e := LinearEquiv.ofBijective k
    ⟨OrzechProperty.injective_of_surjective_endomorphism k hsurj, hsurj⟩
  have he (v : Fin N → B) : e v = k v := rfl
  refine ⟨e, fun v ↦ ⟨fun h ↦ funext fun l ↦ ?_, fun h i hi ↦ ?_⟩⟩
  · have := h (τ.symm l) (τ.symm l).property
    rw [he, hk] at this
    simpa [(τ.symm l).property] using this
  · simp [he, hk, hi, h]

/-- **The linear algebra of a chart.** Let `ψ : Bᴺ → B^q` be a linear map sending the standard
basis vectors `e_(σ i)` to the standard basis vectors `e_i`, and let `S` be a set of coordinates
whose complement has `q` elements. Then some automorphism `k` of `Bᴺ` carries the kernel of `ψ`
onto the coordinate subspace of the vectors supported on `S`. -/
theorem exists_linearEquiv_forall_eq_zero_iff (S : Finset (Fin N)) (hq : Sᶜ.card = q)
    (σ : Fin q → Fin N) (ψ : (Fin N → B) →ₗ[B] (Fin q → B))
    (hψ : ∀ i, ψ (Pi.single (σ i) 1) = Pi.single i 1) :
    ∃ k : (Fin N → B) ≃ₗ[B] (Fin N → B), ∀ v, (∀ i ∉ S, k v i = 0) ↔ ψ v = 0 := by
  classical
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨LinearEquiv.refl _ _, fun v ↦ iff_of_true (fun _ _ ↦ Subsingleton.elim _ _)
      (Subsingleton.elim _ _)⟩
  -- over a nontrivial ring the `e_(σ i)` are distinct, so `T = σ(Fin q)` has `q` elements
  have hσ : Function.Injective σ := fun i j hij ↦ by
    by_contra hne
    have h := congrFun ((hψ i).symm.trans (hij ▸ hψ j)) i
    simp [hne] at h
  let T : Finset (Fin N) := Finset.univ.image σ
  have hT : T.card = q := by simp [T, Finset.card_image_of_injective _ hσ]
  have hS := S.card_le_univ
  rw [Fintype.card_fin] at hS
  refine exists_linearEquiv_forall_eq_zero_iff_of_equiv (T := T) σ (fun l ↦ by simp [T])
    (Fintype.equivFinOfCardEq ?_) (Fintype.equivOfCardEq ?_) ψ hψ
  · rw [Fintype.card_subtype_compl, Fintype.card_coe, ← hq, Finset.card_compl, Fintype.card_fin]
  · rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, hT, ← hq,
      Finset.card_compl, Fintype.card_fin]
    omega

end LinearMap

