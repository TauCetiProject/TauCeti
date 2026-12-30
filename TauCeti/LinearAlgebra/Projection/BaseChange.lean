/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Scalar extension of a decomposition into complementary submodules

Let `A` be an `R`-algebra and let `M = p ⊕ q` be a decomposition of an `R`-module into
complementary submodules. Write `N_A = A ⊗[R] N`. Extending scalars along the inclusions and the
projections (Mathlib's `Submodule.projectionOnto`) gives the decomposition `M_A = p_A ⊕ q_A`: the
base change of the projection onto `p` is the identity on `p_A` and zero on `q_A`, and every
`x ∈ M_A` is the sum of its two projections. For bases `u₁` of `p` and `u₂` of `q`, the point of
`M_A` with coordinates `(a, z)` in the base change of the basis `(u₁, u₂)` of `M` is the sum of the
points of `p_A` and `q_A` with coordinates `a` and `z`.

More generally let `f` be a projection of a module over a commutative semiring onto a submodule `p`
(`LinearMap.IsProj p f`). If the scalar extension of `f` is a projection onto `q`, then `q` is
canonically the scalar extension of `p`. This needs no complement, no flatness and no finiteness.

Conversely, a projection of `B ⊗[A] M` onto the scalar extension of `p` descends to a projection of
`M` onto `p`, if some `A`-linear form on `B` takes the value `1` at `1`.

## Main definitions

* `LinearMap.IsProj.baseChangeEquiv`: the equivalence `B ⊗[A] p ≃ₗ[B] q` for a projection `f` onto
  `p` such that `f.baseChange B` is a projection onto `q`.

## Main results

* `LinearMap.IsProj.coe_baseChangeEquiv_apply`, `LinearMap.IsProj.baseChangeEquiv_symm_apply`: the
  two maps of that equivalence are the scalar extensions of the inclusion of `p` and of the
  corestriction of `f` to `p`.
* `LinearMap.IsProj.exists_isProj_of_baseChange`: a projection onto the scalar extension of `p`
  descends to a projection onto `p` that commutes with every endomorphism of `M` whose scalar
  extension commutes with the given projection.
* `Submodule.baseChange_projectionOnto_baseChange_subtype`,
  `Submodule.baseChange_projectionOnto_baseChange_subtype_eq_zero`: the base change of the
  projection onto `p` along `q` is the identity on `p_A` and zero on `q_A` (simp lemmas, the base
  changes of Mathlib's `projectionOnto_apply_left` and `projectionOnto_apply_right`).
* `Submodule.baseChange_projectionOnto_eq_zero_iff`: the kernel of the base change of the projection
  onto `p` along `q` is `q.baseChange A` (the base change of Mathlib's
  `projectionOnto_apply_eq_zero_iff`).
* `Submodule.baseChange_subtype_projectionOnto_add_eq_self`: every point of `M_A` is the sum of its
  projections to `p_A` and `q_A`.
* `Module.Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim`: points of `M_A`
  in the coordinates of a basis adapted to `M = p ⊕ q`.
-/

public section

namespace LinearMap.IsProj

open scoped TensorProduct

variable {A M B : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M] [Semiring B] [Algebra A B]
  {p : Submodule A M} {f : M →ₗ[A] M} {q : Submodule B (B ⊗[A] M)}

/-- Let `f` be a projection onto `p`, and let its scalar extension be a projection onto `q`. Then
`q` is the scalar extension of `p`: the inclusion of `p` induces the equivalence
`B ⊗[A] p ≃ₗ[B] q`, and its inverse is induced by `f`. -/
noncomputable def baseChangeEquiv (hf : IsProj p f) (hq : IsProj q (f.baseChange B)) :
    B ⊗[A] p ≃ₗ[B] q :=
  have hfix (x : B ⊗[A] p) :
      f.baseChange B (p.subtype.baseChange B x) = p.subtype.baseChange B x := by
    rw [← comp_apply, ← baseChange_comp, show f ∘ₗ p.subtype = p.subtype from
      LinearMap.ext fun y ↦ hf.map_id y y.property]
  .ofLinearMap
    ((p.subtype.baseChange B).codRestrict q fun x ↦ hfix x ▸ hq.map_mem _)
    (hf.codRestrict.baseChange B ∘ₗ q.subtype)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [comp_apply, LinearMap.codRestrict_apply, comp_apply, ← comp_apply, ← baseChange_comp,
        hf.subtype_comp_codRestrict]
      exact hq.map_id x x.property)
    (LinearMap.ext fun x ↦ by
      rw [comp_apply, comp_apply, Submodule.subtype_apply, LinearMap.codRestrict_apply,
        ← comp_apply, ← baseChange_comp, show hf.codRestrict ∘ₗ p.subtype = id from
          LinearMap.ext hf.codRestrict_apply_cod, baseChange_id])

/-- The forward map of `LinearMap.IsProj.baseChangeEquiv` is the scalar extension of the inclusion
of the submodule. -/
@[simp]
theorem coe_baseChangeEquiv_apply (hf : IsProj p f) (hq : IsProj q (f.baseChange B))
    (x : B ⊗[A] p) : (hf.baseChangeEquiv hq x : B ⊗[A] M) = p.subtype.baseChange B x :=
  (rfl)

/-- The inverse map of `LinearMap.IsProj.baseChangeEquiv` is the scalar extension of the
corestriction of the projection. -/
@[simp]
theorem baseChangeEquiv_symm_apply (hf : IsProj p f) (hq : IsProj q (f.baseChange B)) (x : q) :
    (hf.baseChangeEquiv hq).symm x = hf.codRestrict.baseChange B x :=
  (rfl)

/-- **Projections descend from an extension of scalars.** Let `Q` be a projection of `B ⊗[A] M` onto
the scalar extension of `p`, and let `l` be an `A`-linear form on `B` with `l 1 = 1`. Then
`x ↦ (l ⊗ id) (Q (1 ⊗ x))` is a projection of `M` onto `p`. It commutes with every endomorphism of
`M` whose scalar extension commutes with `Q`. -/
theorem exists_isProj_of_baseChange {Q : Module.End B (B ⊗[A] M)}
    (hQ : IsProj (p.baseChange B) Q) (l : B →ₗ[A] A) (hl : l 1 = 1) :
    ∃ P : Module.End A M, IsProj p P ∧
      ∀ g : Module.End A M, Commute Q (g.baseChange B) → Commute P g := by
  refine ⟨TensorProduct.lid A M ∘ₗ l.rTensor M ∘ₗ Q.restrictScalars A ∘ₗ TensorProduct.mk A B M 1,
    ⟨fun x ↦ p.lid_rTensor_mem_of_mem_baseChange l (hQ.map_mem _), fun x hx ↦ ?_⟩,
    fun g hg ↦ (commute_iff_eq _ _).mpr (LinearMap.ext fun x ↦ ?_)⟩
  · simp [hQ.map_id _ (Submodule.tmul_mem_baseChange_of_mem 1 hx), hl]
  · have hlg (y : B ⊗[A] M) : TensorProduct.lid A M (l.rTensor M (g.baseChange B y)) =
        g (TensorProduct.lid A M (l.rTensor M y)) := by
      induction y with
      | tmul b m => simp
      | add y z hy hz => simp only [map_add, hy, hz]
    simpa [hlg] using congr(TensorProduct.lid A M (l.rTensor M ($hg.eq (1 ⊗ₜ x))))

end LinearMap.IsProj

open Module TensorProduct

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {p q : Submodule R M}

namespace Submodule

/-- The base change of the projection onto `p` along `q` is the identity on `p_A`. -/
@[simp]
theorem baseChange_projectionOnto_baseChange_subtype (h : IsCompl p q) (a : A ⊗[R] p) :
    (p.projectionOnto q h).baseChange A (p.subtype.baseChange A a) = a := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, projectionOnto_comp_subtype,
    LinearMap.baseChange_id, LinearMap.id_apply]

/-- The base change of the projection onto `p` along `q` is zero on `q_A`. -/
@[simp]
theorem baseChange_projectionOnto_baseChange_subtype_eq_zero (h : IsCompl p q) (z : A ⊗[R] q) :
    (p.projectionOnto q h).baseChange A (q.subtype.baseChange A z) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, projectionOnto_comp_subtype_eq_zero,
    LinearMap.baseChange_zero, LinearMap.zero_apply]

/-- Every point of `M_A` is the sum of its projections to `p_A` along `q_A` and to `q_A` along
`p_A`. -/
theorem baseChange_subtype_projectionOnto_add_eq_self (h : IsCompl p q) (x : A ⊗[R] M) :
    p.subtype.baseChange A ((p.projectionOnto q h).baseChange A x) +
      q.subtype.baseChange A ((q.projectionOnto p h.symm).baseChange A x) = x := by
  have := congrArg (LinearMap.baseChange A) (subtype_comp_projectionOnto_add_eq_id h)
  rw [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
    LinearMap.baseChange_id] at this
  exact LinearMap.congr_fun this x

/-- The base change of the projection onto `p` along `q` vanishes exactly on `q.baseChange A`. -/
@[simp]
theorem baseChange_projectionOnto_eq_zero_iff (h : IsCompl p q) {x : A ⊗[R] M} :
    (p.projectionOnto q h).baseChange A x = 0 ↔ x ∈ q.baseChange A := by
  rw [baseChange, LinearMap.mem_range]
  refine ⟨fun hx ↦ ⟨(q.projectionOnto p h.symm).baseChange A x, ?_⟩, ?_⟩
  · simpa only [hx, map_zero, zero_add] using baseChange_subtype_projectionOnto_add_eq_self h x
  · rintro ⟨z, rfl⟩
    exact baseChange_projectionOnto_baseChange_subtype_eq_zero h z

end Submodule

namespace Module.Basis

/-- For bases `u₁` of `p` and `u₂` of `q`, the point of `M_A` with coordinates `(a, z)` in the base
change of the basis `(u₁, u₂)` of `M = p ⊕ q` is the sum of the points of `p_A` and `q_A` with
coordinates `a` and `z`. -/
theorem prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim {ι κ : Type*} [Finite ι]
    [Finite κ] (h : IsCompl p q) (u₁ : Basis ι R p) (u₂ : Basis κ R q) (a : ι → A) (z : κ → A) :
    (((u₁.prod u₂).map (p.prodEquivOfIsCompl q h)).baseChange A).equivFun.symm (Sum.elim a z) =
      p.subtype.baseChange A ((u₁.baseChange A).equivFun.symm a) +
        q.subtype.baseChange A ((u₂.baseChange A).equivFun.symm z) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [Basis.equivFun_symm_apply, map_sum, map_smul, LinearMap.baseChange_tmul]

end Module.Basis
