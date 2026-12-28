/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# Weight spaces of group-like and trivial comodules, and of the trivial homomorphism

A group-like element `g` of a coalgebra `C` gives every module `V` the coaction `v ↦ v ⊗ g`. Let
`π : C → R[X]` be a coalgebra morphism that maps `g` to an element `x` of `X`. Then every vector of
`V` has weight `x` after corestriction along `π`, so the `x`-weight space is `V` and the others
vanish. When `C` is the coordinate ring of an affine group, `g` is a character of the group, and
this is the representation on which the group acts through that character. If `π` is moreover a
bialgebra morphism and `g = 1`, this is the trivial representation, which has weight `1`.

On the other hand, every representation has weight `1` only exactly when `π` is the coordinate map
`c ↦ ε(c)` of the trivial homomorphism `D(X) → G`. The regular representation detects this. If `X`
has no torsion and `G` is finite, then every homomorphism `D(X) → G` is trivial.

## Main results

* `TauCeti.DiagonalizableGroup.weightSpace_groupLike`: the weight spaces of the comodule with
  coaction `v ↦ v ⊗ g`, for a coalgebra morphism `π` with `π g = x`.
* `TauCeti.DiagonalizableGroup.weightSpace_trivial`: the weight spaces of the trivial comodule, for
  a bialgebra morphism `π`.
* `TauCeti.DiagonalizableGroup.weightSpace_unitBialgHom_comp_counitBialgHom`: the weight spaces for
  the trivial homomorphism.
* `TauCeti.DiagonalizableGroup.weightSpace_self_one_eq_top_iff`: a homomorphism for which every
  vector of the regular representation has weight `1` is trivial.
* `TauCeti.DiagonalizableGroup.eq_unitBialgHom_comp_counitBialgHom_of_finite`: for torsion-free `X`,
  every homomorphism from `D(X)` to a finite group scheme is trivial.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §2.11.
* `TauCeti.Comodule.formalCharacter_groupLike` and `TauCeti.Comodule.formalCharacter_trivial` are
  the formal precedents: they give the formal characters of these comodules over `k[X]`, for a
  field `k`.
-/

public section

namespace TauCeti.DiagonalizableGroup

variable {R : Type*} [CommSemiring R] {X : Type*} [DecidableEq X] {C : Type*}
variable (V : Type*) [AddCommMonoid V] [Module R V]

/-- If `π` maps the group-like element `g` to `x`, then every vector of the comodule with coaction
`v ↦ v ⊗ g` has weight `x`, and the other weight spaces vanish. -/
theorem weightSpace_groupLike [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (π : C →ₗc[R] MonoidAlgebra R X) (g : GroupLike R C) {x : X}
    (hg : π g = MonoidAlgebra.single x 1) (y : X) :
    letI : Comodule R C V := Comodule.groupLike g
    weightSpace V π y = if y = x then ⊤ else ⊥ := by
  let : Comodule R C V := Comodule.groupLike g
  have h (v : V) : v ∈ weightSpace V π x := by
    rw [mem_weightSpace, Comodule.groupLike_coact_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, CoalgHom.coe_toLinearMap, hg]
  split_ifs with hy
  · exact hy ▸ top_unique fun v _ ↦ h v
  · refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
    rw [← convolutionAction_convPrecomp_monoidCoeff_of_mem hv]
    exact convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne hy (h v)

/-- A trivial representation, in particular the tensor unit `R`, has weight `1` only. -/
@[simp]
theorem weightSpace_trivial [Semiring C] [Bialgebra R C] [Monoid X]
    (π : C →ₐc[R] MonoidAlgebra R X) (x : X) :
    letI : Comodule R C V := Comodule.trivial
    weightSpace V π.toCoalgHom x = if x = 1 then ⊤ else ⊥ :=
  weightSpace_groupLike V π.toCoalgHom 1 (map_one π) x

section TrivialHom

variable [Semiring C] [Bialgebra R C] [Monoid X]

/-- For the trivial homomorphism, every vector of every representation has weight `1`, and the other
weight spaces vanish. -/
@[simp↓]
theorem weightSpace_unitBialgHom_comp_counitBialgHom [Comodule R C V] (x : X) :
    weightSpace V ((Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp
      (Bialgebra.counitBialgHom R C)).toCoalgHom x = if x = 1 then ⊤ else ⊥ := by
  have h₁ : weightSpace V ((Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp
      (Bialgebra.counitBialgHom R C)).toCoalgHom 1 = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v ↦ mem_weightSpace.2 ?_
    have h := congrArg (TensorProduct.map (LinearMap.id (M := V))
      (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).toCoalgHom.toLinearMap)
      (Comodule.lTensor_counit_coact (R := R) (C := C) v)
    rw [LinearMap.lTensor, ← LinearMap.comp_apply, ← TensorProduct.map_comp] at h
    simpa [MonoidAlgebra.one_def] using h
  split_ifs with hx
  · rw [hx, h₁]
  · exact weightSpace_eq_bot_of_eq_top h₁ hx

omit [DecidableEq X] in
/-- A homomorphism `D(X) → Spec C` is trivial exactly when every vector of the regular
representation has weight `1`. -/
theorem weightSpace_self_one_eq_top_iff {π : C →ₐc[R] MonoidAlgebra R X} :
    weightSpace C π.toCoalgHom 1 = ⊤ ↔
      π = (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R C) := by
  classical
  refine ⟨fun h ↦ BialgHom.ext fun c ↦ ?_,
    fun h ↦ by rw [h, weightSpace_unitBialgHom_comp_counitBialgHom, ite_eq_left rfl]⟩
  have hc : c ∈ weightSpace C π.toCoalgHom 1 := h ▸ Submodule.mem_top
  rw [← BialgHom.toCoalgHom_apply, map_eq_counit_smul_single_of_mem_weightSpace _ hc]
  simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]

end TrivialHom

omit [DecidableEq X] in
/-- **Homomorphisms to finite group schemes.** If `X` is cancellative and has no torsion, and `C` is
a finite module over the reduced ring `R`, then every homomorphism `D(X) → Spec C` is trivial. -/
theorem eq_unitBialgHom_comp_counitBialgHom_of_finite [IsReduced R] [Semiring C]
    [Bialgebra R C] [Module.Finite R C] [LeftCancelMonoid X] [IsMulTorsionFree X]
    (π : C →ₐc[R] MonoidAlgebra R X) :
    π = (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R C) := by
  classical
  refine BialgHom.ext fun c ↦ ?_
  have hc : c ∈ ⨆ x, weightSpace C π.toCoalgHom x :=
    (isInternal_weightSpace C π.toCoalgHom).submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hc using Submodule.iSup_induction' with
  | zero => rw [map_zero, map_zero]
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]
  | mem x v hv =>
  have hπ : π v = MonoidAlgebra.single x (Coalgebra.counit (R := R) v) := by
    simpa using map_eq_counit_smul_single_of_mem_weightSpace _ hv
  obtain rfl | hx := eq_or_ne x 1
  · simp [hπ, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
  suffices h : Coalgebra.counit (R := R) v = 0 by simp [hπ, h]
  by_contra h
  -- Every `x ^ n` is a weight, because `π (v ^ n)` is a nonzero multiple of it. But the weights of
  -- the regular representation are finite in number.
  refine Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2
    (not_isOfFinOrder_of_isMulTorsionFree hx))
    ((finite_setOf_weightSpace_ne_bot C π.toCoalgHom).subset ?_)
  rintro _ ⟨n, rfl⟩ hn
  have hmem := map_matrixCoefficient_mem_span_single π.toCoalgHom (Coalgebra.counit (R := R))
    (v ^ n)
  rw [Comodule.matrixCoefficient_counit_self, BialgHom.toCoalgHom_apply, map_pow, hπ,
    MonoidAlgebra.single_pow, ← MonoidAlgebra.supported_eq_span_single,
    MonoidAlgebra.mem_supported] at hmem
  simp [pow_ne_zero n h, hn] at hmem

end TauCeti.DiagonalizableGroup
