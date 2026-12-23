/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Lifting maps of subspaces and quotients

Over a division ring, a map `B → A` between subspaces together with a map `W ⧸ B → V ⧸ A` between
the quotients is induced by a single linear map `W → V` taking `B` into `A`
(`Submodule.exists_restrict_eq_and_mapQ_eq`): extend the first map to `W`, lift the second
through `V → V ⧸ A`, and add.

Over a ring, `LinearMap.exists_sub_mem_of_mapsTo_sup` uses a projective
quotient to correct a map by a term in a second submodule.

## References

* Adapted from `New.Hall.exists_restrict_eq_and_mapQ_eq` of `src/Lib/LocalGL/Green/HallAlgebra.lean`
  in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- Any maps `B → A` and `W ⧸ B → V ⧸ A` are induced by one map `W → V` that takes `B` into
`A`. -/
theorem Submodule.exists_restrict_eq_and_mapQ_eq {A : Submodule K V} {B : Submodule K W}
    (α : B →ₗ[K] A) (β : W ⧸ B →ₗ[K] V ⧸ A) :
    ∃ (y : W →ₗ[K] V) (hy : B ≤ A.comap y), y.restrict hy = α ∧ B.mapQ A y hy = β := by
  -- Extend `α` to `c : W → A`, lift `β` to `r : W ⧸ B → V`, and add.
  obtain ⟨c, rfl⟩ : ∃ c : W →ₗ[K] A, c ∘ₗ B.subtype = α := α.exists_extend
  obtain ⟨r, rfl⟩ := Module.projective_lifting_property _ β A.mkQ_surjective
  refine ⟨A.subtype ∘ₗ c + r ∘ₗ B.mkQ, fun w hw ↦ ?_, ?_, ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero B).2 hw]
  · ext w
    simp [(Submodule.Quotient.mk_eq_zero B).2 w.prop]
  · ext w
    simp [(Submodule.Quotient.mk_eq_zero A).2 (c w).prop]

namespace LinearMap

variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] {D Z : Submodule 𝕜 E}

/-- If `B` maps `D` into `D ⊔ Z` and maps `D ⊓ Z` into `D`, it agrees modulo `Z`
on `D` with an endomorphism of `D` that agrees exactly on `D ⊓ Z`. The correction
lifts the map from the quotient of `D` to the image of `Z` in `E ⧸ D`. -/
theorem exists_sub_mem_of_mapsTo_sup [Module.Projective 𝕜 (D ⧸ Z.comap D.subtype)]
    {B : Module.End 𝕜 E} (hb : ∀ x ∈ D, B x ∈ D ⊔ Z) (ht : ∀ x ∈ D ⊓ Z, B x ∈ D) :
    ∃ F : Module.End 𝕜 D, (∀ x : D, B x - (F x).val ∈ Z) ∧
      ∀ x : D, x.val ∈ Z → B x = (F x).val := by
  let T := Z.comap D.subtype
  let f := D.mkQ.comp Z.subtype
  let g := T.mapQ D (B.comp D.subtype) (fun x hx ↦ ht x ⟨x.property, hx⟩)
  have h (v) : g v ∈ f.range := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T v
    obtain ⟨a, ha, z, hz, he⟩ := Submodule.mem_sup.mp (hb x x.property)
    refine ⟨⟨z, hz⟩, ?_⟩
    change D.mkQ z = D.mkQ (B x)
    rw [← he, map_add, Submodule.mkQ_apply D a, (Submodule.Quotient.mk_eq_zero D).mpr ha, zero_add]
  obtain ⟨L, hL⟩ := Module.projective_lifting_property f.rangeRestrict (g.codRestrict _ h)
    f.surjective_rangeRestrict
  let M := B.comp D.subtype - Z.subtype.comp (L.comp T.mkQ)
  have hm (x : D) : M x ∈ D := by
    rw [← Submodule.Quotient.mk_eq_zero D]
    change D.mkQ (B x - (L (T.mkQ x)).val) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hL (T.mkQ x)).symm
  refine ⟨M.codRestrict D hm, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · change B x - (B x - (L (T.mkQ x)).val) ∈ Z
    rw [sub_sub_cancel]
    exact (L _).property
  · change B x = B x - (L (T.mkQ x)).val
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr (show x ∈ T from hx),
      map_zero, Submodule.coe_zero, sub_zero]

end LinearMap
