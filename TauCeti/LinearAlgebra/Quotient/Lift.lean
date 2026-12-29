/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Lifting maps of subspaces and quotients

Over a ring, when `W ⧸ B` is projective (for instance over a division ring), a map `B → A`
between submodules together with a map `W ⧸ B → V ⧸ A` between the quotients is induced by a
single linear map `W → V` taking `B` into `A` (`Submodule.exists_restrict_eq_and_mapQ_eq`): extend
the first map to `W` along a complement of `B`, lift the second through `V → V ⧸ A`, and
add.

If a semilinear map restricts to a bijection on a pair of submodules, each solution of an
equation on their quotients lifts uniquely to a solution of the original equation
(`Set.BijOn.mkQ_fiber`). For a difference operator, `Module.End.bijOn_mkQ_sub_one` expresses
the quotient equation in terms of the induced endomorphism.

Over a ring, a linear map factors through a surjection if and only if it vanishes on the kernel of
the surjection, and then the factorization is unique (`LinearMap.existsUnique_comp_eq_iff_ker_le`).
This is automatic for maps to a module with no nonzero submodule `Q` such that `Q ≤ I • Q`, when the
kernel satisfies `I • ker f = ker f` (`LinearMap.existsUnique_comp_eq_of_smul_ker_eq`).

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

/-- **Factorization through a surjection whose kernel is `I`-divisible.** Let `I` be an ideal, and
let `P` be a module whose only submodule `Q` with `Q ≤ I • Q` is zero. If `f` is surjective and
`I • ker f = ker f`, then every linear map `g` to `P` factors uniquely through `f`. -/
theorem existsUnique_comp_eq_of_smul_ker_eq (I : Ideal R)
    (hP : ∀ Q : Submodule R P, Q ≤ I • Q → Q = ⊥) (g : M →ₗ[R] P) (f : M →ₗ[R] M')
    (hf : Function.Surjective f) (hfI : I • ker f = ker f) : ∃! h : M' →ₗ[R] P, h ∘ₗ f = g := by
  rw [existsUnique_comp_eq_iff_ker_le g f hf, le_ker_iff_map]
  refine hP _ ?_
  rw [← Submodule.map_smul'', hfI]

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

variable {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If `W ⧸ B` is projective (for instance over a division ring), any maps `B → A` and
`W ⧸ B → V ⧸ A` are induced by one map `W → V` that takes `B` into `A`. -/
theorem Submodule.exists_restrict_eq_and_mapQ_eq {A : Submodule K V} {B : Submodule K W}
    [Module.Projective K (W ⧸ B)] (α : B →ₗ[K] A) (β : W ⧸ B →ₗ[K] V ⧸ A) :
    ∃ (y : W →ₗ[K] V) (hy : B ≤ A.comap y), y.restrict hy = α ∧ B.mapQ A y hy = β := by
  -- Extend `α` to `c : W → A` along a complement of `B`, lift `β` to `r : W ⧸ B → V`, and add.
  obtain ⟨c, rfl⟩ : ∃ c : W →ₗ[K] A, c ∘ₗ B.subtype = α :=
    LinearMap.surjective_comp_subtype_of_isComplemented B.isComplemented_of_projective_quotient α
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

/-- If `T - 1` is bijective on an invariant submodule, projection identifies its solution
fibers with those of the induced endomorphism minus the identity on the quotient. -/
theorem Module.End.bijOn_mkQ_sub_one (T : Module.End R M) (hS : S ≤ S.comap T)
    (h : Set.BijOn ⇑(T - 1) (S : Set M) S) (y : M) :
    Set.BijOn S.mkQ {x | (T - 1) x = y} {x | (S.mapQ S T hS - 1) x = S.mkQ y} := by
  have he : S.mapQ S (T - 1) h.mapsTo = S.mapQ S T hS - 1 :=
    Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
      simp [Submodule.mapQ_apply S S (T - 1) (h := h.mapsTo) x]
  rw [← he]
  exact h.mkQ_fiber y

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
