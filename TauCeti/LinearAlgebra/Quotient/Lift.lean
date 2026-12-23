/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Module.Projective.Schanuel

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

/-- Suppose that `M ⧸ T` is projective, `f` takes values in `D ⊔ Z`, and `f` maps `T`
into `D`. Then a linear map into `D` agrees with `f` on `T` and modulo `Z` on all of `M`. -/
theorem exists_sub_mem_of_mapsTo_sup {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    {T : Submodule 𝕜 M} [Module.Projective 𝕜 (M ⧸ T)] {f : M →ₗ[𝕜] E}
    (hf : ∀ x, f x ∈ D ⊔ Z) (ht : ∀ x ∈ T, f x ∈ D) :
    ∃ F : M →ₗ[𝕜] D, (∀ x, f x - (F x).val ∈ Z) ∧ ∀ x ∈ T, f x = (F x).val := by
  let p := D.mkQ.comp Z.subtype
  let g := T.mapQ D f (fun x hx ↦ ht x hx)
  have h : g.range ≤ p.range := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T v
    obtain ⟨a, ha, z, hz, he⟩ := Submodule.mem_sup.mp (hf x)
    refine ⟨⟨z, hz⟩, ?_⟩
    simp only [p, g, comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [← he, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero D).mpr ha, zero_add]
  obtain ⟨L, hL⟩ := TauCeti.exists_comp_eq_of_range_le h
  let F := f - Z.subtype.comp (L.comp T.mkQ)
  have hF (x : M) : F x = f x - (L (T.mkQ x)).val := by
    simp only [F, LinearMap.sub_apply, comp_apply, Submodule.subtype_apply]
  have hm (x : M) : F x ∈ D := by
    rw [hF, ← Submodule.Quotient.mk_eq_zero D, Submodule.Quotient.mk_sub, sub_eq_zero]
    simpa only [p, g, comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply] using (LinearMap.congr_fun hL (T.mkQ x)).symm
  refine ⟨F.codRestrict D hm, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [codRestrict_apply, hF, sub_sub_cancel]
    exact (L _).property
  · rw [codRestrict_apply, hF, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr hx,
      map_zero, Submodule.coe_zero, sub_zero]

end LinearMap
