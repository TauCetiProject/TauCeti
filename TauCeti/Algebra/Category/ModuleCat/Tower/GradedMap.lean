/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

/-!
# Graded criteria for maps of completions

Let a semilinear map preserve two decreasing filtrations. Injectivity on the initial
quotient and on each successive quotient implies injectivity after completion.
Surjectivity passes to completions under the corresponding surjectivity hypotheses.
The latter statement uses successive corrections to construct compatible lifts.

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
  intro y
  let L (n : ℕ) := {x : M // quotientsπ G hG n (f x) = (quotients G hG).limπ n y}
  have start : Nonempty (L 0) := by
    obtain ⟨z, hz⟩ := quotientsπ_surjective G hG 0 ((quotients G hG).limπ 0 y)
    obtain ⟨u, hu⟩ := h0 z
    exact ⟨u, ((quotientsπ_eq_quotientsπ_iff G hG).mpr hu).trans hz⟩
  have step (n : ℕ) (x : L n) : ∃ w : L (n + 1), w.val - x.val ∈ F n := by
    obtain ⟨z, hz⟩ := quotientsπ_surjective G hG (n + 1) ((quotients G hG).limπ (n + 1) y)
    have h := (quotientsπ_eq_limπ_of_le (Nat.le_succ n) hz).trans x.property.symm
    obtain ⟨u, hu, he⟩ := hs n _ ((quotientsπ_eq_quotientsπ_iff G hG).mp h)
    refine ⟨⟨u + x.val, ?_⟩, by simpa using hu⟩
    rw [← hz, quotientsπ_eq_quotientsπ_iff, map_add, ← sub_sub_eq_add_sub]
    exact he
  let x : ∀ n, L n := Nat.rec (motive := L) start.some fun n u ↦ (step n u).choose
  let v : (quotients F hF).Product := fun n ↦ quotientsπ F hF n (x n).val
  have hv : v ∈ (quotients F hF).lim := by
    apply (quotients F hF).mem_lim.mpr
    intro n
    dsimp only [v]
    rw [transition_quotientsπ, quotientsπ_eq_quotientsπ_iff]
    exact (step n (x n)).choose_spec
  refine ⟨⟨v, hv⟩, lim_ext _ fun n ↦ ?_⟩
  exact (limπ_limQuotientsMap hF hG f (fun m ↦ ⟨m, hf m⟩) (hf n)
    (b := (x n).val) ((quotients F hF).limπ_apply n ⟨v, hv⟩).symm).trans (x n).property

section Scalar

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  {J : ℕ → Submodule A V}

/-- An endomorphism acting by a unit scalar on each graded piece becomes an
automorphism after completion. The unit may depend on the filtration step. -/
theorem exists_equiv_limQuotients_of_unit_scalar (hJ : Antitone J) (h0 : J 0 = ⊤)
    (B : Module.End A V) (c : ℕ → Aˣ)
    (hB : ∀ n, ∀ x ∈ J n, B x - (c n : A) • x ∈ J (n + 1)) :
    ∃ e : (quotients J hJ).lim ≃ₗ[A] (quotients J hJ).lim,
      (∀ x, e (toLimQuotients J hJ x) = toLimQuotients J hJ (B x)) ∧
      ∀ n x y, quotientsπ J hJ n y = (quotients J hJ).limπ n x →
        (quotients J hJ).limπ n (e x) = quotientsπ J hJ n (B y) := by
  have hb (n : ℕ) : J n ≤ (J n).comap B := by
    intro x hx
    have h := hJ (Nat.le_succ n) (hB n x hx)
    exact (Submodule.sub_mem_iff_left _ ((J n).smul_mem (c n : A) hx)).mp h
  have hi (n : ℕ) (x : V) (hx : x ∈ J n) (he : B x ∈ J (n + 1)) : x ∈ J (n + 1) := by
    have h := (Submodule.sub_mem_iff_right _ he).mp (hB n x hx)
    simpa [smul_smul] using (J (n + 1)).smul_mem (↑(c n)⁻¹ : A) h
  have hs (n : ℕ) (y : V) (hy : y ∈ J n) : ∃ x ∈ J n, B x - y ∈ J (n + 1) := by
    have h := (J n).smul_mem (↑(c n)⁻¹ : A) hy
    exact ⟨_, h, by simpa [smul_smul] using hB n _ h⟩
  let hc : ∀ n, ∃ m, J m ≤ (J n).comap B := fun n ↦ ⟨n, hb n⟩
  refine ⟨LinearEquiv.ofBijective (limQuotientsMap hJ hJ B hc)
    ⟨limQuotientsMap_injective_of_graded hJ hJ B hb (by simp [h0]) hi,
      limQuotientsMap_surjective_of_graded hJ hJ B hb (fun _ ↦ ⟨0, by simp [h0]⟩) hs⟩,
    limQuotientsMap_toLimQuotients hJ hJ B hc, ?_⟩
  exact fun n _ _ hy ↦ limπ_limQuotientsMap hJ hJ B hc (hb n) hy

end Scalar

end TauCeti.ModuleTower
