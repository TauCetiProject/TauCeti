/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Order.SupIndep
public import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Products of submodules

Products of submodules commute with indexed suprema, and a family of products is independent
exactly when both families of factors are.

## Main declarations

* `Submodule.fg_prod_iff`: a product is finitely generated exactly when both factors are.
* `TauCeti.iSup_prod_submodule`: products commute with indexed suprema.
* `TauCeti.iSupIndep_prod_iff`, `iSupIndep.prod`: a family of products is independent exactly
  when both families of factors are.
* `Submodule.map_top_prod_sup_eq_top_of_map_top_prod_sup_eq_top`: transversality of a family of
  linear maps passes to a family inverse to it at each parameter.
* `Submodule.map_prod_sup_prod_map_eq_top_iff`: for bijective `e₁` and `e₂`, the map `(e₁, e₂)` on
  `A` is transverse to `e₁ B × e₂ C` exactly when `A ⊔ B = ⊤` and `A ⊓ B ⊔ C = ⊤`.
-/

public section

namespace Submodule

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N]

/-- A product submodule is finitely generated exactly when both factors are. -/
@[simp] theorem fg_prod_iff {P : Submodule R M} {Q : Submodule R N} :
    (P.prod Q).FG ↔ P.FG ∧ Q.FG := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hP, hQ⟩ ↦ hP.prod hQ⟩
  · simpa only [prod_map_fst] using h.map (LinearMap.fst R M N)
  · simpa only [prod_map_snd] using h.map (LinearMap.snd R M N)

/-- **Reversing a transverse family of linear maps.** Let `D : P × N → N'` and `D' : P × N' → N`
be linear maps with `D' (μ, D (μ, v)) = v`, as for the derivatives of two families of maps that
are inverse to each other at each parameter `μ`. If the vectors `D (μ, a)`, `a ∈ A`, span `N'`
together with `B`, then the vectors `D' (μ, b)`, `b ∈ B`, span `N` together with `A`. -/
theorem map_top_prod_sup_eq_top_of_map_top_prod_sup_eq_top {R P N N' : Type*} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    {D : P × N →ₗ[R] N'} {D' : P × N' →ₗ[R] N}
    (hD : ∀ μ v, D' (μ, D (μ, v)) = v) {A : Submodule R N} {B : Submodule R N'}
    (h : ((⊤ : Submodule R P).prod A).map D ⊔ B = ⊤) :
    ((⊤ : Submodule R P).prod B).map D' ⊔ A = ⊤ := by
  refine eq_top_iff.2 fun u _ ↦ ?_
  -- Write `D (0, u) = D (ν, α) + β`; then `β = D (-ν, u - α)`, so `u = D' (-ν, β) + α`.
  obtain ⟨_, ⟨⟨ν, α⟩, ⟨-, hα⟩, rfl⟩, β, hβ, hsum⟩ :=
    mem_sup.1 (h ▸ mem_top : D (0, u) ∈ ((⊤ : Submodule R P).prod A).map D ⊔ B)
  have hβD : β = D (-ν, u - α) := by
    rw [show ((-ν, u - α) : P × N) = (0, u) - (ν, α) by simp, map_sub, ← hsum,
      add_sub_cancel_left]
  exact mem_sup.2 ⟨D' (-ν, β), mem_map_of_mem (mem_prod.2 ⟨mem_top, hβ⟩), α, hα, by
    rw [hβD, hD, sub_add_cancel]⟩

/-- **Transversality of a pair map.** For bijective linear maps `e₁` and `e₂`, the image of `A`
under `w ↦ (e₁ w, e₂ w)` spans the product together with `e₁ B × e₂ C` exactly when `A`, `B` and `C`
are in general position: `A ⊔ B = ⊤` and `A ⊓ B ⊔ C = ⊤`. -/
theorem map_prod_sup_prod_map_eq_top_iff {R M N N' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] {e₁ : M →ₗ[R] N}
    {e₂ : M →ₗ[R] N'} (h₁ : Function.Bijective e₁) (h₂ : Function.Bijective e₂)
    {A B C : Submodule R M} :
    A.map (e₁.prod e₂) ⊔ (B.map e₁).prod (C.map e₂) = ⊤ ↔ A ⊔ B = ⊤ ∧ A ⊓ B ⊔ C = ⊤ := by
  refine ⟨fun h ↦ ?_, fun ⟨hB, hC⟩ ↦ eq_top_iff.2 ?_⟩
  · have key (b c : M) : ∃ w ∈ A, ∃ z₁ ∈ B, ∃ z₂ ∈ C, w + z₁ = b ∧ w + z₂ = c := by
      obtain ⟨_, ⟨w, hw, rfl⟩, ⟨_, _⟩, ⟨⟨z₁, hz₁, rfl⟩, z₂, hz₂, rfl⟩, hsum⟩ :=
        mem_sup.1 (h.ge (mem_top (x := (e₁ b, e₂ c))))
      simp only [LinearMap.prod_apply, Function.prod, Prod.mk_add_mk, ← map_add, Prod.mk.injEq,
        h₁.injective.eq_iff, h₂.injective.eq_iff] at hsum
      exact ⟨w, hw, z₁, hz₁, z₂, hz₂, hsum⟩
    refine ⟨eq_top_iff.2 fun b _ ↦ ?_, eq_top_iff.2 fun c _ ↦ ?_⟩
    · obtain ⟨w, hw, z₁, hz₁, -, -, hb, -⟩ := key b 0
      exact hb ▸ add_mem_sup hw hz₁
    · obtain ⟨w, hw, z₁, hz₁, z₂, hz₂, hb, hc⟩ := key 0 c
      obtain rfl : w = -z₁ := eq_neg_iff_add_eq_zero.2 hb
      exact hc ▸ add_mem_sup (mem_inf.2 ⟨hw, neg_mem hz₁⟩) hz₂
  · rintro ⟨p, q⟩ -
    obtain ⟨b, rfl⟩ := h₁.surjective p
    obtain ⟨c, rfl⟩ := h₂.surjective q
    -- Write `b = a + z` in `A + B`, then `c - a = x + y` in `A ⊓ B + C`; use `a + x` in `A`.
    obtain ⟨a, ha, z, hz, rfl⟩ := mem_sup.1 (hB.ge (mem_top (x := b)))
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_sup.1 (hC.ge (mem_top (x := c - a)))
    obtain rfl : c = a + (x + y) := by rw [hxy, add_sub_cancel]
    refine mem_sup.2 ⟨_, mem_map_of_mem (add_mem ha (mem_inf.1 hx).1), (e₁ (z - x), e₂ y),
      ⟨mem_map_of_mem (sub_mem hz (mem_inf.1 hx).2), mem_map_of_mem hy⟩, ?_⟩
    simp [add_assoc]

end Submodule

namespace TauCeti

/-- Taking products of submodules commutes with indexed suprema, including the empty one. -/
@[simp]
theorem iSup_prod_submodule {R M N : Type*} {ι : Sort*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (P : ι → Submodule R M) (Q : ι → Submodule R N) :
    (⨆ i, (P i).prod (Q i)) = (⨆ i, P i).prod (⨆ i, Q i) := by
  simp only [LinearMap.prod_eq_sup_map, Submodule.map_iSup, iSup_sup_eq]

/-- A family of componentwise products of submodules is independent exactly when both families
of factors are independent. -/
@[simp] theorem iSupIndep_prod_iff {R M N : Type*} {ι : Sort*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {P : ι → Submodule R M} {Q : ι → Submodule R N} :
    iSupIndep (fun i ↦ (P i).prod (Q i)) ↔ iSupIndep P ∧ iSupIndep Q := by
  simp only [iSupIndep, disjoint_iff, iSup_prod_submodule, Submodule.prod_inf_prod,
    Submodule.prod_eq_bot_iff, forall_and]

/-- Componentwise products of independent families of submodules are independent. -/
theorem _root_.iSupIndep.prod {R M N : Type*} {ι : Sort*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {P : ι → Submodule R M} {Q : ι → Submodule R N}
    (hP : iSupIndep P) (hQ : iSupIndep Q) : iSupIndep (fun i ↦ (P i).prod (Q i)) :=
  iSupIndep_prod_iff.2 ⟨hP, hQ⟩

end TauCeti
