/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Module.Projective

/-!
# The determinant of an endomorphism induced on a quotient

An endomorphism `f` of a module `M` that preserves a submodule `p` induces an endomorphism
`Submodule.mapQ p p f _` of `M ⧸ p`. Given a complement `q` of `p`, the determinant of that
induced endomorphism equals the determinant of the **compression** of `f` to `q`: inclusion into
`M`, then `f`, then projection onto `q` along `p`. This gives a basis-free handle on the quotient
determinant inside `M` itself, where it can be computed and varies continuously with `f`.

The same block-triangular computation, Mathlib's `LinearMap.det_eq_det_mul_det`, is restated for
a short exact sequence `0 → M' → M → M'' → 0` of free modules and compatible endomorphisms of its
three terms: the determinant on `M` is the product of the determinants on `M'` and `M''`. This is
the form in which it is applied to sequences of modules with an action, where the submodule and
the quotient are given as modules in their own right rather than as `range i` and `M ⧸ range i`.

If a submodule and its quotient are free, then two endomorphisms that preserve
the submodule and agree on both terms have equal determinants.

## Main results

* `LinearMap.det_mapQ_of_isCompl`: the determinant of the endomorphism induced on `M ⧸ p` is the
  determinant of the compression to a complement of `p`.
* `LinearMap.det_mapQ_eq_of_map_eq`: an equivalence intertwining two endomorphisms and carrying one
  invariant submodule to another identifies the determinants on the quotients.
* `LinearMap.det_eq_det_mul_det_of_exact`: the determinant is multiplicative along a short exact
  sequence of free modules.
* `LinearMap.det_add_eq_det_mapQ`: adding a projection onto a submodule `p` to an endomorphism that
  vanishes on `p` gives an endomorphism whose determinant is that of the induced map on `M ⧸ p`.
* `LinearMap.det_eq_of_eqOn_of_sub_mem` compares determinants when the two maps
  agree on a free invariant submodule and its free quotient.
-/

public section

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The determinant of a quotient endomorphism is that of its compression to a complement.** -/
theorem det_mapQ_of_isCompl {p q : Submodule R M} (hpq : IsCompl p q) (f : M →ₗ[R] M)
    (hf : p ≤ p.comap f) :
    LinearMap.det (Submodule.mapQ p p f hf) =
      LinearMap.det (q.projectionOnto p hpq.symm ∘ₗ f ∘ₗ q.subtype) := by
  rw [← LinearMap.det_conj (Submodule.mapQ p p f hf) (Submodule.quotientEquivOfIsCompl p q hpq)]
  refine congrArg LinearMap.det (LinearMap.ext fun x => ?_)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Submodule.coe_subtype,
    Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.mapQ_apply,
    Submodule.quotientEquivOfIsCompl_apply_mk]

/-- An equivalence that intertwines two endomorphisms and carries an invariant submodule onto
another identifies the determinants of the induced maps of the quotients. -/
theorem det_mapQ_eq_of_map_eq {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] (e : M ≃ₗ[R] M₂)
    {p : Submodule R M} {q : Submodule R M₂} (hpq : p.map e.toLinearMap = q) {f : M →ₗ[R] M}
    {g : M₂ →ₗ[R] M₂} (h : ∀ x, g (e x) = e (f x)) (hf : p ≤ p.comap f) (hg : q ≤ q.comap g) :
    LinearMap.det (q.mapQ q g hg) = LinearMap.det (p.mapQ p f hf) := by
  rw [← LinearMap.det_conj _ (Submodule.Quotient.equiv p q e hpq)]
  refine congrArg _ (LinearMap.ext fun y ↦ ?_)
  obtain ⟨y, rfl⟩ := (Submodule.Quotient.equiv p q e hpq).surjective y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp [h]

section Exact

variable {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

/-- **The determinant is multiplicative along a short exact sequence.** Let
`0 → M' → M → M'' → 0` be a short exact sequence, given by an injective `i`, a surjective `p` and
`Function.Exact i p`, with `M` finite and `M'`, `M''` free. If endomorphisms `f'`, `f` and `f''`
of the three terms are intertwined by `i` and `p`, then `det f = det f' * det f''`. -/
theorem det_eq_det_mul_det_of_exact [Module.Finite R M] [Module.Free R M'] [Module.Free R M'']
    {i : M' →ₗ[R] M} {p : M →ₗ[R] M''} (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) {f : M →ₗ[R] M} {f' : M' →ₗ[R] M'} {f'' : M'' →ₗ[R] M''}
    (hf' : f ∘ₗ i = i ∘ₗ f') (hf'' : p ∘ₗ f = f'' ∘ₗ p) :
    f.det = f'.det * f''.det := by
  -- The sequence splits because `M''` is projective, so `M'` is a quotient of the finite `M`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have e := (hip.splitSurjectiveEquiv hi ⟨s, hs⟩).val
  have : Module.Finite R M' := .of_surjective (fst R M' M'' ∘ₗ e.toLinearMap)
    (Prod.fst_surjective.comp e.surjective)
  -- Identify `M'` with `range i` and `M''` with `M ⧸ range i`, and apply Mathlib's block form.
  let W := LinearMap.range i
  have hW : W ≤ W.comap f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f' x, (congr($hf' x)).symm⟩
  let e' : M' ≃ₗ[R] W := LinearEquiv.ofInjective i hi
  let e'' : (M ⧸ W) ≃ₗ[R] M'' :=
    (Submodule.quotEquivOfEq _ _ hip.linearMap_ker_eq.symm).trans (p.quotKerEquivOfSurjective hp)
  have : Module.Free R W := .of_equiv e'
  have : Module.Finite R W := .equiv e'
  have : Module.Free R (M ⧸ W) := .of_equiv e''.symm
  rw [LinearMap.det_eq_det_mul_det W f hW, ← LinearMap.det_conj f' e',
    ← LinearMap.det_conj f'' e''.symm]
  congr 2
  · ext x
    obtain ⟨y, rfl⟩ := e'.surjective x
    simp only [restrict_apply, coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.symm_apply_apply, Submodule.coe_mk, e']
    exact congr($hf' y)
  · ext x
    apply e''.injective
    simpa [e''] using congr($hf'' x)

end Exact

/-- Suppose that `T` and `M ⧸ T` are free. Two endomorphisms that preserve `T`,
agree on `T` and induce the same map on `M ⧸ T` have the same determinant. -/
theorem det_eq_of_eqOn_of_sub_mem {T : Submodule R M}
    [Module.Free R T] [Module.Free R (M ⧸ T)]
    {A B : Module.End R M} (ha : ∀ x ∈ T, A x ∈ T)
    (he : Set.EqOn A B (T : Set M)) (hq : ∀ x, A x - B x ∈ T) :
    A.det = B.det := by
  by_cases h : Module.Finite R M
  case neg => rw [det_eq_one_of_not_module_finite h, det_eq_one_of_not_module_finite h]
  have hT : T.subtype ∘ₗ A.restrict ha = A ∘ₗ T.subtype :=
    subtype_comp_restrict ha
  have hQ : T.mapQ T A ha ∘ₗ T.mkQ = T.mkQ ∘ₗ A :=
    T.mapQ_mkQ T A
  refine (det_eq_det_mul_det_of_exact T.injective_subtype (exact_subtype_mkQ T)
    T.mkQ_surjective hT.symm hQ.symm).trans ?_
  symm
  apply det_eq_det_mul_det_of_exact T.injective_subtype (exact_subtype_mkQ T) T.mkQ_surjective
  · rw [hT]
    exact LinearMap.ext fun x ↦ (he x.property).symm
  · rw [hQ]
    exact LinearMap.ext fun x ↦ ((Submodule.Quotient.eq T).mpr (hq x)).symm

/-- **The determinant on a quotient as a determinant on the whole module.** Suppose that `f`
vanishes on a free submodule `p` with free quotient, and that `P` is a projection onto `p`. Then the
determinant of the endomorphism of `M ⧸ p` induced by `f` is that of `f + P`. -/
theorem det_add_eq_det_mapQ [Module.Finite R M] {p : Submodule R M} [Module.Free R p]
    [Module.Free R (M ⧸ p)] {f P : M →ₗ[R] M} (hf : ∀ x ∈ p, f x = 0) (hP : ∀ x, P x ∈ p)
    (hPp : ∀ x ∈ p, P x = x) (hfp : p ≤ p.comap f) :
    (f + P).det = (p.mapQ p f hfp).det := by
  have hid (x : M) (hx : x ∈ p) : (f + P) x = x := by
    rw [LinearMap.add_apply, hf x hx, hPp x hx, zero_add]
  rw [det_eq_det_mul_det_of_exact (f' := LinearMap.id) (f'' := p.mapQ p f hfp) p.injective_subtype
    (exact_subtype_mkQ p) p.mkQ_surjective, det_id, one_mul]
  · exact LinearMap.ext fun x ↦ hid x x.property
  · refine LinearMap.ext fun x ↦ (Submodule.Quotient.eq p).2 ?_
    simpa using hP x

end LinearMap
