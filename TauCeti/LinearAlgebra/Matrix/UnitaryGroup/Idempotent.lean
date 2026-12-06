/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Cutting matrix isometries along idempotents

Patching a matrix isometry with the identity along a self-adjoint scalar idempotent preserves
both the isometry equation and any prescribed identity entries. Thus, when a family of ring maps
sees separate self-adjoint idempotents, the simultaneous image of a subgroup defined by such
entries is the product of its individual images. In particular, this criterion does not require
that any single image be the full general linear group.
-/

public section

open Matrix

/-- Cutting an isometry of `A` along a self-adjoint idempotent leaves it an isometry of `A`.
The Gram matrix need not be invertible. -/
theorem IsIdempotentElem.cutGL_mem_unitaryGroupOf {R n : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {e : R} (he : IsIdempotentElem e) (he' : Star.star e = e)
    {A : Matrix n n R} {g : GL n R} (hg : g ∈ unitaryGroupOf A) :
    he.cutGL g ∈ unitaryGroupOf A := by
  rw [mem_unitaryGroupOf_iff] at hg ⊢
  rw [← Units.coe_star, he.star_cutGL, he.val_cutGL, he.star.val_cutGL, he', Units.coe_star]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, one_mul,
    he.eq, he.one_sub.eq, he.mul_one_sub_self, he.one_sub_mul_self, zero_smul, add_zero, zero_add,
    hg]
  rw [← add_smul, add_sub_cancel, one_smul]

/-- If a subgroup of matrix isometries is defined by prescribed identity entries, its simultaneous
image under a finite family of coefficient maps is the product of its local images, provided
self-adjoint idempotents separate the maps. The targets of the maps need no involution. -/
theorem Subgroup.map_matrix_pi_eq_pi_of_isIdempotentElem {R n J : Type*}
    [CommRing R] [StarRing R] [Fintype n] [DecidableEq n] [Finite J] {A : Matrix n n R}
    (H : Subgroup (unitaryGroupOf A)) {r : n → n → Prop}
    (hH : ∀ g : unitaryGroupOf A, g ∈ H ↔ ∀ i j, r i j →
      ((g : GL n R) : Matrix n n R) i j = (1 : Matrix n n R) i j)
    {S : J → Type*} [∀ j, CommRing (S j)] (f : ∀ j, R →+* S j) (e : J → R)
    (he : ∀ j, IsIdempotentElem (e j)) (he' : ∀ j, star (e j) = e j)
    (h₁ : ∀ j, f j (e j) = 1) (h₀ : ∀ i j, i ≠ j → f i (e j) = 0) :
    let ρ := fun j ↦ (GeneralLinearGroup.map (f j)).comp (unitaryGroupOf A).subtype
    H.map (MonoidHom.pi ρ) = Subgroup.pi Set.univ (fun j ↦ H.map (ρ j)) := by
  classical
  ext s
  rw [Subgroup.mem_pi]
  refine ⟨?_, fun hs ↦ Subgroup.pi_mem_of_mulSingle_mem s fun j ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩ j _
    exact ⟨g, hg, rfl⟩
  obtain ⟨g, hg, hgj⟩ := hs j (Set.mem_univ j)
  let g' : unitaryGroupOf A := ⟨(he j).cutGL g, (he j).cutGL_mem_unitaryGroupOf (he' j) g.property⟩
  refine ⟨g', (hH _).2 fun a b hab ↦ ?_, ?_⟩
  · have hab' := (hH g).1 hg a b hab
    simp [g', hab', ← add_mul]
  funext i
  have hcut := (he j).val_map_mul_cutGL_inv_mul (f i) 1 (g : GL n R)
  simp only [inv_one, one_mul, map_one, Units.val_one] at hcut
  by_cases hij : i = j
  · subst i
    rw [h₁, sub_self, one_smul, zero_smul, add_zero] at hcut
    rw [Pi.mulSingle_eq_same, ← hgj]
    exact Units.ext hcut
  · rw [h₀ i j hij, sub_zero, zero_smul, one_smul, zero_add] at hcut
    rw [Pi.mulSingle_eq_of_ne hij]
    exact Units.ext hcut
