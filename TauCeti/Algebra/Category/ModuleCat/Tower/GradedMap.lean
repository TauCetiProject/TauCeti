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
-/

public section

namespace TauCeti.ModuleTower

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S}
  {F : ℕ → Submodule R M} {G : ℕ → Submodule S N}
  (hF : Antitone F) (hG : Antitone G) (f : M →ₛₗ[σ] N)
  (hf : ∀ n, F n ≤ (G n).comap f)

/-- A semilinear map injective on the initial quotient and each graded piece
induces an injection on the inverse limits of the quotients. -/
theorem limQuotientsMap_injective_of_graded
    (h0 : (G 0).comap f ≤ F 0)
    (hi : ∀ n, ∀ x ∈ F n, f x ∈ G (n + 1) → x ∈ F (n + 1)) :
    Function.Injective (limQuotientsMap hF hG f (fun n ↦ ⟨n, hf n⟩)) := by
  have detect (n : ℕ) (x : M) (hx : f x ∈ G n) : x ∈ F n := by
    induction n with
    | zero => exact h0 hx
    | succ n ih => exact hi n x (ih (hG (Nat.le_succ n) hx)) hx
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply lim_ext
  intro n
  obtain ⟨u, hu⟩ := quotientsπ_surjective F hF n ((quotients F hF).limπ n x)
  have he := limπ_limQuotientsMap hF hG f (fun m ↦ ⟨m, hf m⟩) (hf n) hu
  rw [hx, map_zero, eq_comm, quotientsπ_eq_zero_iff] at he
  rw [map_zero, ← hu, quotientsπ_eq_zero_iff]
  exact detect n u he

/-- A semilinear map surjective on the initial quotient and each graded piece
induces a surjection on completions. No injectivity on graded pieces is needed. -/
theorem limQuotientsMap_surjective_of_graded
    (h0 : ∀ y, ∃ x, f x - y ∈ G 0)
    (hs : ∀ n, ∀ y ∈ G n, ∃ x ∈ F n, f x - y ∈ G (n + 1)) :
    Function.Surjective (limQuotientsMap hF hG f (fun n ↦ ⟨n, hf n⟩)) := by
  let hc : ∀ n, ∃ m, F m ≤ (G n).comap f := fun n ↦ ⟨n, hf n⟩
  let g := limQuotientsMap hF hG f hc
  have preserve (n : ℕ) : (quotients F hF).limFiltration n ≤
      ((quotients G hG).limFiltration n).comap g := by
    cases n with
    | zero => simp
    | succ k => exact limFiltration_le_comap_limQuotientsMap F hF hG f hc (hf k)
  intro y
  suffices Set.SurjOn g ((quotients F hF).limFiltration 0)
      ((quotients G hG).limFiltration 0) by
    obtain ⟨x, _, hx⟩ := this (by simp : y ∈ (quotients G hG).limFiltration 0)
    exact ⟨x, hx⟩
  apply (quotients F hF).isCompleteFiltration_lim.surjOn_semilinear
    (quotients G hG).isCompleteFiltration_lim.eq_zero_of_forall_mem g preserve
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
    show g _ = _ from limQuotientsMap_toLimQuotients hF hG f hc u,
    ← LinearMap.comp_apply, limπ_comp_toLimQuotients]
  exact hv.symm.trans ((quotientsπ_eq_quotientsπ_iff G hG).mpr he).symm

section Scalar

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
  {J : ℕ → Submodule A V} (hJ : Antitone J)
  (B : Module.End A V) (c : ℕ → Aˣ)
  (hB : ∀ n, ∀ x ∈ J n, B x - (c n : A) • x ∈ J (n + 1))

include hJ hB in
/-- Acting by scalars on the successive quotients preserves the filtration. -/
theorem le_comap_of_unit_scalar (n : ℕ) : J n ≤ (J n).comap B := by
  intro x hx
  have h := hJ (Nat.le_succ n) (hB n x hx)
  exact (Submodule.sub_mem_iff_left _ ((J n).smul_mem (c n : A) hx)).mp h

variable (hi0 : (J 0).comap B ≤ J 0) (hs0 : ∀ y, ∃ x, B x - y ∈ J 0)

include hi0 hs0 in
/-- Bijectivity on the initial quotient and unit scalars on successive quotients
imply bijectivity after completion. -/
theorem limQuotientsMap_bijective_of_unit_scalar :
    Function.Bijective (limQuotientsMap hJ hJ B
      (fun n ↦ ⟨n, le_comap_of_unit_scalar hJ B c hB n⟩)) := by
  have hi (n : ℕ) (x : V) (hx : x ∈ J n) (he : B x ∈ J (n + 1)) : x ∈ J (n + 1) := by
    have h := (Submodule.sub_mem_iff_right _ he).mp (hB n x hx)
    simpa [smul_smul] using (J (n + 1)).smul_mem (↑(c n)⁻¹ : A) h
  have hs (n : ℕ) (y : V) (hy : y ∈ J n) : ∃ x ∈ J n, B x - y ∈ J (n + 1) := by
    have h := (J n).smul_mem (↑(c n)⁻¹ : A) hy
    exact ⟨_, h, by simpa [smul_smul] using hB n _ h⟩
  have hb := le_comap_of_unit_scalar hJ B c hB
  exact ⟨limQuotientsMap_injective_of_graded hJ hJ B hb hi0 hi,
    limQuotientsMap_surjective_of_graded hJ hJ B hb hs0 hs⟩

/-- The completion automorphism for an endomorphism bijective on the initial quotient
and acting by a unit scalar on each successive quotient. -/
noncomputable def limQuotientsEquivOfUnitScalar (hi0 : (J 0).comap B ≤ J 0)
    (hs0 : ∀ y, ∃ x, B x - y ∈ J 0) :
    (quotients J hJ).lim ≃ₗ[A] (quotients J hJ).lim :=
  LinearEquiv.ofBijective _ (limQuotientsMap_bijective_of_unit_scalar hJ B c hB hi0 hs0)

@[simp] theorem limQuotientsEquivOfUnitScalar_apply (x : (quotients J hJ).lim) :
    limQuotientsEquivOfUnitScalar hJ B c hB hi0 hs0 x =
      limQuotientsMap hJ hJ B (fun n ↦ ⟨n, le_comap_of_unit_scalar hJ B c hB n⟩) x := by rfl

end Scalar

end TauCeti.ModuleTower
