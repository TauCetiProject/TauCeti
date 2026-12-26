/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration

/-!
# Graded criteria for maps of completions

Let a semilinear map preserve two decreasing filtrations. Injectivity on the initial
quotient and on each successive quotient implies injectivity after completion.
Surjectivity passes to completions under the corresponding surjectivity hypotheses.
In particular, an endomorphism bijective on the initial quotient and acting by
a unit scalar on each graded piece induces a canonical automorphism of the completion.

The criteria use representatives, so they apply even if the original modules are
neither separated nor complete. For example, a polynomial in a filtration-raising
endomorphism acts on each successive quotient by its constant term.

## References

* Atiyah and Macdonald, *Introduction to Commutative Algebra*, Lemma 10.23.
* For adic filtrations see Mathlib's `AdicCompletion.map_surjective_of_mkQ_comp_surjective`.
-/

public section

namespace TauCeti.ModuleTower

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S}
  {F : ℕ → Submodule R M} {G : ℕ → Submodule S N}
  (hF : Antitone F) (hG : Antitone G) (f : M →ₛₗ[σ] N)
  (hf : ∀ n, F n ≤ (G n).comap f)

private theorem limπ_eq_of_graded
    (h0 : (G 0).comap f ≤ F 0)
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
    {n : ℕ} {x : (quotients F hF).lim} {b : M}
    (hb : quotientsπ G hG n (f b) = (quotients G hG).limπ n
      (limQuotientsMap hF hG f (fun m ↦ ⟨m, hf m⟩) x)) :
    (quotients F hF).limπ n x = quotientsπ F hF n b := by
  obtain ⟨u, hu⟩ := quotientsπ_surjective F hF n ((quotients F hF).limπ n x)
  have he := limπ_limQuotientsMap hF hG f (fun m ↦ ⟨m, hf m⟩) (hf n) hu
  rw [← hu, quotientsπ_eq_quotientsπ_iff]
  apply hG.comap_le_of_graded f h0 n (fun i _ ↦ hi i)
  rw [Submodule.mem_comap, map_sub]
  exact (quotientsπ_eq_quotientsπ_iff G hG).mp (hb.trans he).symm

/-- A semilinear map injective on the initial quotient and each graded piece
induces an injection on the inverse limits of the quotients. -/
theorem limQuotientsMap_injective_of_graded
    (h0 : (G 0).comap f ≤ F 0)
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1)) :
    Function.Injective (limQuotientsMap hF hG f (fun n ↦ ⟨n, hf n⟩)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply lim_ext
  intro n
  rw [map_zero, ← map_zero (quotientsπ F hF n)]
  apply limπ_eq_of_graded hF hG f hf h0 hi
  rw [hx, map_zero, map_zero, map_zero]

/-- A semilinear map surjective on the initial quotient and each graded piece
induces a surjection on completions. No injectivity on graded pieces is needed. -/
theorem limQuotientsMap_surjective_of_graded
    (h0 : ∀ y, ∃ x, f x - y ∈ G 0)
    (hs : ∀ n, ∀ y ∈ G n, ∃ x ∈ F n, f x - y ∈ G (n + 1)) :
    Function.Surjective (limQuotientsMap hF hG f (fun n ↦ ⟨n, hf n⟩)) := by
  have hc : ∀ n, ∃ m, F m ≤ (G n).comap f := fun n ↦ ⟨n, hf n⟩
  have preserve (n : ℕ) : (quotients F hF).limFiltration n ≤
      ((quotients G hG).limFiltration n).comap (limQuotientsMap hF hG f hc) := by
    cases n with
    | zero => simp
    | succ k => exact limFiltration_le_comap_limQuotientsMap F hF hG f hc (hf k)
  intro y
  suffices Set.SurjOn (limQuotientsMap hF hG f hc) ((quotients F hF).limFiltration 0)
      ((quotients G hG).limFiltration 0) by
    obtain ⟨x, _, hx⟩ := this (by simp : y ∈ (quotients G hG).limFiltration 0)
    exact ⟨x, hx⟩
  apply (quotients F hF).isCompleteFiltration_lim.surjOn
    (quotients G hG).isCompleteFiltration_lim.eq_zero_of_forall_mem
    (limQuotientsMap hF hG f hc) preserve
  intro n z hz
  obtain ⟨v, hv⟩ := quotientsπ_surjective G hG n ((quotients G hG).limπ n z)
  have lift : ∃ u, toLimQuotients F hF u ∈ (quotients F hF).limFiltration n ∧
      f u - v ∈ G n := by
    cases n with
    | zero => simpa using h0 v
    | succ k =>
      rw [limFiltration_succ, LinearMap.mem_ker] at hz
      have h := (quotientsπ_eq_limπ_of_le (Nat.le_succ k) hv).trans hz
      obtain ⟨u, hu, he⟩ := hs k v ((quotientsπ_eq_zero_iff G hG).mp h)
      exact ⟨u, by rw [limFiltration_succ, LinearMap.mem_ker, limπ_apply,
        coe_toLimQuotients_apply, quotientsπ_eq_zero_iff]; exact hu, he⟩
  obtain ⟨u, hu, he⟩ := lift
  refine ⟨_, hu, ?_⟩
  rw [limFiltration_succ, LinearMap.mem_ker, map_sub, sub_eq_zero,
    limQuotientsMap_toLimQuotients hF hG f hc u,
    ← LinearMap.comp_apply, limπ_comp_toLimQuotients]
  exact hv.symm.trans ((quotientsπ_eq_quotientsπ_iff G hG).mpr he).symm

section Equiv

variable (hi0 : (G 0).comap f ≤ F 0)
  (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
  (hs0 : ∀ y, ∃ x, f x - y ∈ G 0)
  (hs : ∀ n, ∀ y ∈ G n, ∃ x ∈ F n, f x - y ∈ G (n + 1))

include hi0 hi hs0 hs in
/-- Bijectivity on the initial and successive quotients gives bijectivity on completions. -/
theorem limQuotientsMap_bijective_of_graded :
    Function.Bijective (limQuotientsMap hF hG f (fun n ↦ ⟨n, hf n⟩)) :=
  ⟨limQuotientsMap_injective_of_graded hF hG f hf hi0 hi,
    limQuotientsMap_surjective_of_graded hF hG f hf hs0 hs⟩

variable {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- The semilinear equivalence of completions induced by a filtration-preserving map
that is bijective on the initial quotient and on every successive quotient. -/
noncomputable def limQuotientsEquivOfGraded
    (hi0 : (G 0).comap f ≤ F 0)
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1))
    (hs0 : ∀ y, ∃ x, f x - y ∈ G 0)
    (hs : ∀ n, ∀ y ∈ G n, ∃ x ∈ F n, f x - y ∈ G (n + 1)) :
    (quotients F hF).lim ≃ₛₗ[σ] (quotients G hG).lim :=
  LinearEquiv.ofBijective _ (limQuotientsMap_bijective_of_graded hF hG f hf hi0 hi hs0 hs)

@[simp] theorem limQuotientsEquivOfGraded_apply (x : (quotients F hF).lim) :
    limQuotientsEquivOfGraded hF hG f hf hi0 hi hs0 hs x =
      limQuotientsMap hF hG f (fun n ↦ ⟨n, hf n⟩) x := by
  rfl

@[simp] theorem limQuotientsEquivOfGraded_symm_limQuotientsMap (x : (quotients F hF).lim) :
    (limQuotientsEquivOfGraded hF hG f hf hi0 hi hs0 hs).symm
      (limQuotientsMap hF hG f (fun n ↦ ⟨n, hf n⟩) x) = x :=
  LinearEquiv.symm_apply_apply _ x

@[simp] theorem limQuotientsMap_limQuotientsEquivOfGraded_symm (y : (quotients G hG).lim) :
    limQuotientsMap hF hG f (fun n ↦ ⟨n, hf n⟩)
      ((limQuotientsEquivOfGraded hF hG f hf hi0 hi hs0 hs).symm y) = y :=
  (limQuotientsEquivOfGraded hF hG f hf hi0 hi hs0 hs).apply_symm_apply y

@[simp] theorem limQuotientsEquivOfGraded_symm_toLimQuotients (v : M) :
    (limQuotientsEquivOfGraded hF hG f hf hi0 hi hs0 hs).symm (toLimQuotients G hG (f v)) =
      toLimQuotients F hF v := by
  rw [LinearEquiv.symm_apply_eq, limQuotientsEquivOfGraded_apply, limQuotientsMap_toLimQuotients]

/-- A representative of the image at level n determines the inverse coordinate there. -/
theorem limπ_limQuotientsEquivOfGraded_symm {n : ℕ} {y : (quotients G hG).lim} {b : M}
    (hb : quotientsπ G hG n (f b) = (quotients G hG).limπ n y) :
    (quotients F hF).limπ n ((limQuotientsEquivOfGraded hF hG f hf hi0 hi hs0 hs).symm y) =
      quotientsπ F hF n b := by
  apply limπ_eq_of_graded hF hG f hf hi0 hi
  rwa [limQuotientsMap_limQuotientsEquivOfGraded_symm]

end Equiv

section Scalar

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
  {J : ℕ → Submodule A V} (hJ : Antitone J)
  (B : Module.End A V)

variable (c : ℕ → Aˣ) (hB : ∀ n, ∀ x ∈ J n, B x - (c n : A) • x ∈ J (n + 1))

variable (hi0 : (J 0).comap B ≤ J 0) (hs0 : ∀ y, ∃ x, B x - y ∈ J 0)

/-- The completion automorphism for an endomorphism bijective on the initial quotient
and acting by a unit scalar on each successive quotient. -/
noncomputable def limQuotientsEquivOfUnitScalar :
    (quotients J hJ).lim ≃ₗ[A] (quotients J hJ).lim :=
  limQuotientsEquivOfGraded hJ hJ B
    (fun n ↦ B.le_comap_of_scalar (hJ (Nat.le_succ n)) (c n) (hB n))
    hi0 (fun n ↦ B.mem_of_apply_mem_of_unit_scalar (c n) (hB n)) hs0
    (fun n ↦ B.exists_sub_mem_of_unit_scalar (c n) (hB n))

@[simp] theorem limQuotientsEquivOfUnitScalar_apply (x : (quotients J hJ).lim) :
    limQuotientsEquivOfUnitScalar hJ B c hB hi0 hs0 x =
      limQuotientsMap hJ hJ B
        (fun n ↦ ⟨n, B.le_comap_of_scalar (hJ (Nat.le_succ n)) (c n) (hB n)⟩) x := by
  rfl

@[simp] theorem limQuotientsEquivOfUnitScalar_symm_limQuotientsMap
    (x : (quotients J hJ).lim) :
    (limQuotientsEquivOfUnitScalar hJ B c hB hi0 hs0).symm
      (limQuotientsMap hJ hJ B
        (fun n ↦ ⟨n, B.le_comap_of_scalar (hJ (Nat.le_succ n)) (c n) (hB n)⟩) x) = x :=
  LinearEquiv.symm_apply_apply _ x

@[simp] theorem limQuotientsMap_limQuotientsEquivOfUnitScalar_symm
    (y : (quotients J hJ).lim) :
    limQuotientsMap hJ hJ B
      (fun n ↦ ⟨n, B.le_comap_of_scalar (hJ (Nat.le_succ n)) (c n) (hB n)⟩)
      ((limQuotientsEquivOfUnitScalar hJ B c hB hi0 hs0).symm y) = y :=
  (limQuotientsEquivOfUnitScalar hJ B c hB hi0 hs0).apply_symm_apply y

@[simp] theorem limQuotientsEquivOfUnitScalar_symm_toLimQuotients (v : V) :
    (limQuotientsEquivOfUnitScalar hJ B c hB hi0 hs0).symm (toLimQuotients J hJ (B v)) =
      toLimQuotients J hJ v := by
  rw [LinearEquiv.symm_apply_eq, limQuotientsEquivOfUnitScalar_apply,
    limQuotientsMap_toLimQuotients]

/-- If `B b` represents the `n`th coordinate of `y`, then `b` represents the `n`th coordinate
of its inverse image. -/
theorem limπ_limQuotientsEquivOfUnitScalar_symm {n : ℕ} {y : (quotients J hJ).lim} {b : V}
    (hb : quotientsπ J hJ n (B b) = (quotients J hJ).limπ n y) :
    (quotients J hJ).limπ n ((limQuotientsEquivOfUnitScalar hJ B c hB hi0 hs0).symm y) =
      quotientsπ J hJ n b :=
  limπ_limQuotientsEquivOfGraded_symm hJ hJ B
    (fun n ↦ B.le_comap_of_scalar (hJ (Nat.le_succ n)) (c n) (hB n))
    hi0 (fun n ↦ B.mem_of_apply_mem_of_unit_scalar (c n) (hB n)) hs0
    (fun n ↦ B.exists_sub_mem_of_unit_scalar (c n) (hB n)) hb

end Scalar

end TauCeti.ModuleTower
