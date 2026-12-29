/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Lifting maps of subspaces and quotients

Over a division ring, a map `B → A` between subspaces together with a map `W ⧸ B → V ⧸ A` between
the quotients is induced by a single linear map `W → V` taking `B` into `A`
(`Submodule.exists_restrict_eq_and_mapQ_eq`): extend the first map to `W`, lift the second
through `V → V ⧸ A`, and add.

If a semilinear map restricts to a bijection on a pair of submodules, each solution of an
equation on their quotients lifts uniquely to a solution of the original equation
(`Set.BijOn.mkQ_fiber`).

Over a ring, a linear map factors through a surjection if and only if it vanishes on the kernel of
the surjection, and then the factorization is unique (`LinearMap.existsUnique_comp_eq_iff_ker_le`).

Over any rings, a bilinear map which vanishes on the kernels of two surjections, one in each
variable, descends uniquely along them (`LinearMap.liftOfSurjective₂`). This is the bilinear form
of Mathlib's `LinearMap.liftOfSurjective`, and the way products of cocycles pass to cohomology.

Over a ring, `LinearMap.exists_sub_mem_of_mapsTo_sup` uses a projective
quotient to correct a map by a term in a second submodule.

## References

* Adapted from `New.Hall.exists_restrict_eq_and_mapQ_eq` of `src/Lib/LocalGL/Green/HallAlgebra.lean`
  in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace LinearMap

variable {R S M N M' N' P : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module S N']
  [AddCommGroup P] [Module R P] [Module S P] [SMulCommClass S R P]

/-- A linear map `g` factors uniquely through a surjective linear map `f` if and only if it vanishes
on the kernel of `f`. -/
theorem existsUnique_comp_eq_iff_ker_le (g : M →ₗ[R] P) (f : M →ₗ[R] M')
    (hf : Function.Surjective f) : (∃! h : M' →ₗ[R] P, h ∘ₗ f = g) ↔ ker f ≤ ker g := by
  refine ⟨fun ⟨h, hh, _⟩ ↦ hh ▸ ker_le_ker_comp f h, fun hg ↦ ?_⟩
  have h : f.liftOfSurjective hf ⟨g, hg⟩ ∘ₗ f = g := by ext; simp
  exact ⟨_, h, fun h' hh' ↦ (cancel_right hf).1 (hh'.trans h.symm)⟩

attribute [local instance] SMulCommClass.symm

/-- **Descent of a bilinear map along two surjections.** If `B : M → N → P` vanishes on the kernels
of the surjections `f : M → M'` and `g : N → N'`, this is the bilinear map `M' → N' → P` with value
`B m n` at `(f m, g n)` (`LinearMap.liftOfSurjective₂_apply`). -/
noncomputable def liftOfSurjective₂ (f : M →ₗ[R] M') (hf : Function.Surjective f) (g : N →ₗ[S] N')
    (hg : Function.Surjective g) (B : M →ₗ[R] N →ₗ[S] P) (hfB : ker f ≤ ker B)
    (hgB : ker g ≤ ker B.flip) : M' →ₗ[R] N' →ₗ[S] P :=
  (B.liftQ₂ _ _ hfB hgB).compl₁₂ (f.quotKerEquivOfSurjective hf).symm.toLinearMap
    (g.quotKerEquivOfSurjective hg).symm.toLinearMap

variable (f : M →ₗ[R] M') (hf : Function.Surjective f) (g : N →ₗ[S] N')
  (hg : Function.Surjective g) (B : M →ₗ[R] N →ₗ[S] P) (hfB : ker f ≤ ker B)
  (hgB : ker g ≤ ker B.flip)

/-- The descended bilinear map has value `B m n` at the images of `m` and `n`. -/
@[simp]
theorem liftOfSurjective₂_apply (m : M) (n : N) :
    liftOfSurjective₂ f hf g hg B hfB hgB (f m) (g n) = B m n := by
  simp only [liftOfSurjective₂, compl₁₂_apply, LinearEquiv.coe_toLinearMap,
    quotKerEquivOfSurjective_symm_apply, liftQ₂_mk]

/-- Precomposing the descended bilinear map with the two surjections gives back `B`. -/
@[simp]
theorem liftOfSurjective₂_compl₁₂ : (liftOfSurjective₂ f hf g hg B hfB hgB).compl₁₂ f g = B := by
  ext m n
  simp

/-- The descended bilinear map is the only one which gives back `B` on precomposing with the two
surjections. -/
theorem eq_liftOfSurjective₂ {C : M' →ₗ[R] N' →ₗ[S] P} (hC : C.compl₁₂ f g = B) :
    C = liftOfSurjective₂ f hf g hg B hfB hgB := by
  ext m' n'
  obtain ⟨m, rfl⟩ := hf m'
  obtain ⟨n, rfl⟩ := hg n'
  rw [liftOfSurjective₂_apply, ← hC, compl₁₂_apply]

end LinearMap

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

section
variable {R R₂ M N : Type*} [Ring R] [Ring R₂] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R₂ N] {σ : R →+* R₂} {S : Submodule R M} {P : Submodule R₂ N}
  {f : M →ₛₗ[σ] N}

/-- If a semilinear map restricts to a bijection on the two submodules, each solution of
the quotient equation lifts uniquely to a solution with the prescribed right hand side. -/
theorem Set.BijOn.mkQ_fiber (h : Set.BijOn f S P) (y : N) :
    Set.BijOn S.mkQ {x | f x = y} {x | S.mapQ P f h.mapsTo x = P.mkQ y} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [S.mkQ_apply, Submodule.mapQ_apply S P f (h := h.mapsTo) x, P.mkQ_apply, hx]
  · intro x hx z hz he
    rw [S.mkQ_apply, S.mkQ_apply] at he
    have hs : x - z ∈ S := (Submodule.Quotient.eq S).mp he
    rw [Set.mem_ofPred_eq] at hx hz
    exact sub_eq_zero.mp (h.injOn hs S.zero_mem (by rw [map_sub, hx, hz, sub_self, map_zero]))
  · intro z hz
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    rw [Set.mem_ofPred_eq, S.mkQ_apply, Submodule.mapQ_apply S P f (h := h.mapsTo) x,
      P.mkQ_apply] at hz
    have hp : f x - y ∈ P := (Submodule.Quotient.eq P).mp hz
    obtain ⟨d, hd, he⟩ := h.surjOn hp
    refine ⟨x - d, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, map_sub, he, sub_sub_cancel]
    · rw [map_sub, S.mkQ_apply, S.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hd, sub_zero]

end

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
