/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.GroupTheory.Index.Comap
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Submodule intervals and quotients

This file records the generic order correspondence between a submodule interval and submodules of
the associated quotient, and the identifications of *subquotients* `↥B ⧸ A` that a linear map
induces when it is injective or surjective.  The submodule-map facts behind these,
`Submodule.mapIic_symm_apply` and `LinearMap.map_equivMapOfInjective_comap_subtype`, live in
`TauCeti.Algebra.Module.Submodule.Map`.

## Main declarations

* `Submodule.subquotientEquivOfEqTop`: a subquotient `↥P ⧸ Q` with `P = ⊤` is `M ⧸ Q`.
* `LinearEquiv.quotientSMulTopCongr`: a linear equivalence `M ≃ N` induces
  `M ⧸ J M ≃ N ⧸ J N` for every ideal `J`.
* `Submodule.iccOrderIsoQuotientOfMapEq`: the interval/quotient correspondence for a
  specified copy of the lower endpoint inside the upper endpoint.
* `Submodule.map_subtype_comap_mkQ_map_mkQ_comap_subtype`: the image of a submodule `N` in the
  quotient of `q` by `p`, pulled back to `q`, is `q ⊓ p ⊔ q ⊓ N`; so a submodule between `p` and
  `q` is recovered from its image
  (`Submodule.map_subtype_comap_mkQ_map_mkQ_comap_subtype_of_le`).
* `Submodule.natCard_comap_mkQ`: the preimage in `M` of a submodule `K` of `M ⧸ N` has `#N · #K`
  elements.
* `LinearMap.mapSubquotientEquivOfInjective`: an injective linear map identifies the subquotient of
  the images of two submodules with the subquotient of the two submodules themselves.
* `LinearMap.comapSubquotientEquivOfSurjective`: a surjective linear map identifies the subquotient
  of the preimages of two submodules with the subquotient of the two submodules themselves.
* `LinearMap.quotientEquivRangeQuotientMap`: a linear map whose kernel lies below a submodule
  identifies the quotient by that submodule with the corresponding quotient of its range, and
  `LinearMap.ker_mkQ_comp_rangeRestrict` is the kernel computation behind it.
* `Module.Basis.mem_span_range_smul_iff`: rescaling the vectors of a basis `b` by scalars `a i`,
  a vector lies in the span of the `a i • b i` exactly when its `i`-th coordinate is divisible by
  `a i`; `Module.Basis.mem_span_range_smul_comp_iff` is the same criterion for rescaled vectors
  selected by an embedding `e`, and `Module.Basis.span_image_inf_span_range_smul` intersects the
  span of the `a i • b i` with that of the `b i` for `i` in a set.
* `Module.Basis.quotientSpanSMulEquiv`: the quotient by the span of the rescaled basis vectors
  `a i • b i` is the product of the quotients of the ring by the principal ideals of the `a i`.
  Unlike the diagonal-basis results below, the scalars may be zero divisors or zero.
* `Submodule.eq_span_of_diagonal_basis`: a submodule with a basis diagonal relative to a family
  of ambient vectors is the span of the rescaled vectors, so the results below are derived from
  the rescaled-basis ones.
* `Submodule.mem_iff_dvd_repr_of_diagonal_basis` and `Submodule.map_equivFun_eq_pi_span`:
  a submodule with a specified diagonal basis consists of the vectors whose ambient coordinates
  are divisible by the diagonal coefficients, so the ambient coordinate isomorphism carries it
  onto the product of the principal ideals of those coefficients.
* `Submodule.quotientEquivPiSpanOfBasis`: a quotient by a submodule with a specified diagonal
  basis is a product of quotients of the ring by the principal ideals of the diagonal
  coefficients.
* `Submodule.quotientEquivPiZModOfBasis`: over `ℤ`, such a quotient is a product of cyclic groups
  with the specified diagonal orders.

## References

The diagonal quotient construction follows Mathlib's
`Submodule.quotientEquivPiSpan` and `Submodule.quotientEquivPiZMod`, with the bases and diagonal
coefficients made explicit so an externally normalized Smith form can be retained.
-/

public section

namespace Submodule

/-- A quotient of a divisible module by any submodule is additively divisible. -/
instance {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsDivisibleBy M ℕ]
    (N : Submodule R M) : IsDivisibleBy (M ⧸ N) ℕ :=
  QuotientAddGroup.isDivisibleBy N.toAddSubgroup

/-- Transport a subquotient across equalities of its ambient and denominator submodules. -/
noncomputable def subquotientEquivOfEq
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A B A' B' : Submodule R M) (hA : A = A') (hB : B = B') :
    (↥B ⧸ Submodule.comap B.subtype A) ≃ₗ[R]
      (↥B' ⧸ Submodule.comap B'.subtype A') := by
  subst hA hB
  exact LinearEquiv.refl R _

/-- Forward transport preserves the ambient representative. -/
@[simp] theorem subquotientEquivOfEq_mk
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A B A' B' : Submodule R M) (hA : A = A') (hB : B = B') (x : B) :
    subquotientEquivOfEq A B A' B' hA hB (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨x, hB ▸ x.property⟩ : B') := by
  subst hA hB
  rfl

/-- The inverse transport takes quotient representatives to the same ambient vector. -/
@[simp] theorem subquotientEquivOfEq_symm_mk
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A B A' B' : Submodule R M) (hA : A = A') (hB : B = B') (x : B') :
    (subquotientEquivOfEq A B A' B' hA hB).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨x, hB ▸ x.property⟩ : B) := by
  subst hA hB
  rfl

/-- A subquotient `↥P ⧸ Q` whose ambient submodule `P` is `⊤` is the quotient `M ⧸ Q`. -/
noncomputable def subquotientEquivOfEqTop
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : Submodule R M} (Q : Submodule R M) (hP : P = ⊤) :
    (↥P ⧸ Submodule.comap P.subtype Q) ≃ₗ[R] M ⧸ Q := by
  subst hP
  exact Submodule.Quotient.equiv _ _ Submodule.topEquiv (by ext; simp)

/-- `Submodule.subquotientEquivOfEqTop` sends the class of `x` to the class of `x` in `M ⧸ Q`. -/
@[simp] theorem subquotientEquivOfEqTop_mk
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : Submodule R M} (Q : Submodule R M) (hP : P = ⊤) (x : P) :
    subquotientEquivOfEqTop Q hP (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x : M) := by
  subst hP
  rfl

section QuotientInterval

section Order

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Submodules of `q` containing a submodule whose ambient image is `p` are the same as ambient
submodules in the interval from `p` to `q`. -/
private def iciSubmoduleOrderIsoIcc {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) : Set.Ici r ≃o Set.Icc p q where
  toFun N := ⟨(q.mapIic N.val : Submodule R M), by
    refine ⟨?_, (q.mapIic N.val).property⟩
    rw [coe_mapIic_apply, ← hr]
    exact map_mono N.property⟩
  invFun N := ⟨q.mapIic.symm ⟨N.val, N.property.2⟩, by
    rw [mapIic_symm_apply]
    exact (le_comap_map q.subtype r).trans (comap_mono (hr.le.trans N.property.1))⟩
  left_inv N := Subtype.ext (q.mapIic.symm_apply_apply N.val)
  right_inv N := Subtype.ext <| congrArg (fun P : Set.Iic q ↦ (P : Submodule R M))
    (q.mapIic.apply_symm_apply ⟨N.val, N.property.2⟩)
  map_rel_iff' := Subtype.coe_le_coe.trans q.mapIic.le_iff_le

private theorem coe_iciSubmoduleOrderIsoIcc_symm_apply {p q : Submodule R M}
    (r : Submodule R q) (hr : r.map q.subtype = p) (N : Set.Icc p q) :
    (((iciSubmoduleOrderIsoIcc r hr).symm N).val : Submodule R q) =
      N.val.comap q.subtype :=
  mapIic_symm_apply q ⟨N.val, N.property.2⟩

end Order

section Quotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The interval correspondence for a specified copy `r` of the lower endpoint inside `q`. -/
def iccOrderIsoQuotientOfMapEq {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) : Set.Icc p q ≃o Submodule R (q ⧸ r) :=
  (iciSubmoduleOrderIsoIcc r hr).symm.trans (comapMkQRelIso r).symm

/-- A representative belongs to the quotient submodule in the interval correspondence exactly
when its underlying ambient element belongs to the corresponding interval submodule. -/
@[simp]
theorem mk_mem_iccOrderIsoQuotientOfMapEq_iff {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) (N : Set.Icc p q) (x : q) :
    Submodule.Quotient.mk x ∈ iccOrderIsoQuotientOfMapEq r hr N ↔
      (x : M) ∈ N.val := by
  rw [iccOrderIsoQuotientOfMapEq, OrderIso.trans_apply]
  have hcomap : ((comapMkQRelIso r).symm ((iciSubmoduleOrderIsoIcc r hr).symm N)).comap r.mkQ =
      (((iciSubmoduleOrderIsoIcc r hr).symm N).val : Submodule R q) :=
    congrArg Subtype.val
      ((comapMkQRelIso r).apply_symm_apply ((iciSubmoduleOrderIsoIcc r hr).symm N))
  rw [← r.mkQ_apply, ← mem_comap, hcomap, coe_iciSubmoduleOrderIsoIcc_symm_apply, mem_comap,
    subtype_apply]

/-- An ambient representative belongs to the interval submodule corresponding to `Q` exactly
when its quotient class belongs to `Q`. -/
@[simp]
theorem mem_iccOrderIsoQuotientOfMapEq_symm_apply_iff {p q : Submodule R M}
    (r : Submodule R q)
    (hr : r.map q.subtype = p) (Q : Submodule R (q ⧸ r)) (x : q) :
    (x : M) ∈ ((iccOrderIsoQuotientOfMapEq r hr).symm Q).val ↔
      Submodule.Quotient.mk x ∈ Q := by
  simpa only [OrderIso.apply_symm_apply] using
    (mk_mem_iccOrderIsoQuotientOfMapEq_iff r hr
      ((iccOrderIsoQuotientOfMapEq r hr).symm Q) x).symm

/-- For submodules `p`, `N` and `q` of `M`, the preimage in `q` of the image of `N` in the
quotient of `q` by `p` is `q ⊓ p ⊔ q ⊓ N`, as a submodule of `M`. -/
theorem map_subtype_comap_mkQ_map_mkQ_comap_subtype (p N q : Submodule R M) :
    (((N.comap q.subtype).map (p.comap q.subtype).mkQ).comap (p.comap q.subtype).mkQ).map
      q.subtype = q ⊓ p ⊔ q ⊓ N := by
  rw [comap_map_mkQ, map_sup, map_comap_subtype, map_comap_subtype]

/-- For submodules `p ≤ N ≤ q` of `M`, the preimage in `q` of the image of `N` in the quotient of
`q` by `p` is `N`, as a submodule of `M`. -/
theorem map_subtype_comap_mkQ_map_mkQ_comap_subtype_of_le {p N q : Submodule R M} (hp : p ≤ N)
    (hq : N ≤ q) :
    (((N.comap q.subtype).map (p.comap q.subtype).mkQ).comap (p.comap q.subtype).mkQ).map
      q.subtype = N := by
  rw [map_subtype_comap_mkQ_map_mkQ_comap_subtype, inf_eq_right.mpr (hp.trans hq),
    inf_eq_right.mpr hq, sup_eq_right.mpr hp]

/-- The class of an element `x` of `q` in the quotient of `q` by `p` lies in the image of a
submodule `N` exactly when `x` lies in `q ⊓ N ⊔ p`. -/
theorem mk_mem_map_mkQ_comap_subtype_iff {p N q : Submodule R M} (x : q) :
    (Quotient.mk x : q ⧸ p.comap q.subtype) ∈ (N.comap q.subtype).map (p.comap q.subtype).mkQ ↔
      (x : M) ∈ q ⊓ N ⊔ p := by
  rw [← mkQ_apply, ← mem_comap, ← comap_map_eq_of_injective q.injective_subtype (comap _ _),
    mem_comap, map_subtype_comap_mkQ_map_mkQ_comap_subtype, subtype_apply]
  -- Both sides are `x ∈ q ⊓ p ⊔ q ⊓ N`, by the modular law, as `x ∈ q`.
  rw [sup_comm, inf_comm q p, ← sup_inf_assoc_of_le _ (inf_le_left : q ⊓ N ≤ q), mem_inf]
  exact and_iff_left x.property

/-- The preimage in `M` of a submodule `K` of the quotient `M ⧸ N` has `#N · #K` elements. -/
theorem natCard_comap_mkQ (N : Submodule R M) (K : Submodule R (M ⧸ N)) :
    Nat.card (K.comap N.mkQ) = Nat.card N * Nat.card K :=
  -- This is the group statement for `N.toAddSubgroup`, by definitional unfolding: `M ⧸ N` is
  -- defined as the quotient `M ⧸ N.toAddSubgroup`, `N.mkQ` agrees with `QuotientAddGroup.mk'`
  -- on elements, so `K.comap N.mkQ` and `K.toAddSubgroup.comap (QuotientAddGroup.mk' _)` have
  -- the same carrier, and a submodule has the same elements as its underlying subgroup.
  AddSubgroup.natCard_comap_mk' (H := N.toAddSubgroup) K.toAddSubgroup

end Quotient

end QuotientInterval

end Submodule

namespace LinearEquiv

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear equivalence `e : M ≃ N` induces `M ⧸ J M ≃ N ⧸ J N` for every ideal `J`, since `e`
carries `J • ⊤` onto `J • ⊤`. -/
noncomputable def quotientSMulTopCongr (e : M ≃ₗ[R] N) (J : Ideal R) :
    (M ⧸ (J • ⊤ : Submodule R M)) ≃ₗ[R] N ⧸ (J • ⊤ : Submodule R N) :=
  Submodule.Quotient.equiv _ _ e
    (by rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])

/-- `LinearEquiv.quotientSMulTopCongr` sends the class of `x` to the class of `e x`. -/
@[simp]
theorem quotientSMulTopCongr_mk (e : M ≃ₗ[R] N) (J : Ideal R) (x : M) :
    e.quotientSMulTopCongr J (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) :=
  (rfl)

/-- The inverse of `LinearEquiv.quotientSMulTopCongr` sends the class of `y` to the class of
`e.symm y`. -/
@[simp]
theorem quotientSMulTopCongr_symm_mk (e : M ≃ₗ[R] N) (J : Ideal R) (y : N) :
    (e.quotientSMulTopCongr J).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (e.symm y) :=
  (rfl)

end LinearEquiv

namespace LinearMap

section Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **An injective linear map identifies subquotients.**  For arbitrary submodules `A`, `B` of `M`
the subquotient cut out by the images `A.map f`, `B.map f` is the subquotient cut out by `A` and
`B` themselves; for `A ≤ B` this reads `B.map f ⧸ A.map f ≃ₗ[R] B ⧸ A`. -/
noncomputable def mapSubquotientEquivOfInjective (f : M →ₗ[R] N) (hf : Function.Injective f)
    (A B : Submodule R M) :
    (↥(B.map f) ⧸ Submodule.comap (B.map f).subtype (A.map f)) ≃ₗ[R]
      (↥B ⧸ Submodule.comap B.subtype A) :=
  (Submodule.Quotient.equiv _ _ (Submodule.equivMapOfInjective f hf B)
    (f.map_equivMapOfInjective_comap_subtype hf A B)).symm

/-- `LinearMap.mapSubquotientEquivOfInjective` read on representatives: its inverse is induced by
the restriction `Submodule.equivMapOfInjective` of `f` to `B`. -/
@[simp]
theorem mapSubquotientEquivOfInjective_symm_apply (f : M →ₗ[R] N) (hf : Function.Injective f)
    (A B : Submodule R M) (x : ↥B) :
    (mapSubquotientEquivOfInjective f hf A B).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Submodule.equivMapOfInjective f hf B x) := by
  rw [mapSubquotientEquivOfInjective, LinearEquiv.symm_symm, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]

/-- `LinearMap.mapSubquotientEquivOfInjective` read on representatives, in the forward direction:
it undoes the restriction `Submodule.equivMapOfInjective` of `f` to `B`. -/
@[simp]
theorem mapSubquotientEquivOfInjective_apply (f : M →ₗ[R] N) (hf : Function.Injective f)
    (A B : Submodule R M) (x : ↥B) :
    mapSubquotientEquivOfInjective f hf A B
        (Submodule.Quotient.mk (Submodule.equivMapOfInjective f hf B x)) =
      Submodule.Quotient.mk x := by
  rw [← mapSubquotientEquivOfInjective_symm_apply f hf A B x,
    LinearEquiv.apply_symm_apply]

/-- The kernel of `x ↦ f x mod A`, on the preimage of `B`, is the trace of the preimage of `A`. -/
theorem ker_mkQ_comp_submoduleComap (f : M →ₗ[R] N) (A B : Submodule R N) :
    LinearMap.ker ((Submodule.comap B.subtype A).mkQ ∘ₗ f.submoduleComap B)
      = Submodule.comap (B.comap f).subtype (A.comap f) := by
  ext x
  simp

/-- **A surjective linear map identifies subquotients.**  For arbitrary submodules `A`, `B` of `N`
the subquotient cut out by the preimages `A.comap f`, `B.comap f` is the subquotient cut out by `A`
and `B` themselves; for `A ≤ B` this reads `B.comap f ⧸ A.comap f ≃ₗ[R] B ⧸ A`. -/
noncomputable def comapSubquotientEquivOfSurjective (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (A B : Submodule R N) :
    (↥(B.comap f) ⧸ Submodule.comap (B.comap f).subtype (A.comap f)) ≃ₗ[R]
      (↥B ⧸ Submodule.comap B.subtype A) :=
  (Submodule.quotEquivOfEq _ _ (f.ker_mkQ_comp_submoduleComap A B).symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((Submodule.mkQ_surjective _).comp
        (LinearMap.submoduleComap_surjective_of_surjective f B hf)))

/-- `LinearMap.comapSubquotientEquivOfSurjective` read on representatives: it is induced by the
restriction `LinearMap.submoduleComap` of `f` to the preimage of `B`. -/
@[simp]
theorem comapSubquotientEquivOfSurjective_apply (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (A B : Submodule R N) (x : ↥(B.comap f)) :
    comapSubquotientEquivOfSurjective f hf A B (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f.submoduleComap B x) := by
  rw [comapSubquotientEquivOfSurjective, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply, Submodule.mkQ_apply]

/-- `LinearMap.comapSubquotientEquivOfSurjective` read on representatives, in the inverse direction:
it undoes the restriction `LinearMap.submoduleComap` of `f` to the preimage of `B`. -/
@[simp]
theorem comapSubquotientEquivOfSurjective_symm_apply (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (A B : Submodule R N) (x : ↥(B.comap f)) :
    (comapSubquotientEquivOfSurjective f hf A B).symm
        (Submodule.Quotient.mk (f.submoduleComap B x)) = Submodule.Quotient.mk x := by
  rw [← comapSubquotientEquivOfSurjective_apply f hf A B x,
    LinearEquiv.symm_apply_apply]

/-- The kernel of the map from `M` to the quotient of the range of `f` by the image of `I` is
exactly `I`, provided that `I` contains the kernel of `f`. -/
theorem ker_mkQ_comp_rangeRestrict (f : M →ₗ[R] N) (I : Submodule R M)
    (hker : LinearMap.ker f ≤ I) :
    LinearMap.ker ((I.map f.rangeRestrict).mkQ.comp f.rangeRestrict) = I := by
  rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  exact Submodule.comap_map_eq_self (by simpa using hker)

/-- **A quotient above the kernel is the corresponding quotient of the range.**

If `ker f ≤ I`, the map `x ↦ f x` identifies `M / I` with the range of `f` modulo the
image of `I`. This form of the first isomorphism theorem is useful when `f` is a representation
with a controlled kernel. -/
noncomputable def quotientEquivRangeQuotientMap (f : M →ₗ[R] N)
    (I : Submodule R M)
    (hker : LinearMap.ker f ≤ I) :
    (M ⧸ I) ≃ₗ[R] (LinearMap.range f ⧸ I.map f.rangeRestrict) :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.ker_mkQ_comp_rangeRestrict f I hker).symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((Submodule.mkQ_surjective _).comp f.surjective_rangeRestrict))

/-- `LinearMap.quotientEquivRangeQuotientMap` sends the class of `x` to the class of `f x` in the
range quotient. -/
@[simp]
theorem quotientEquivRangeQuotientMap_apply_mk (f : M →ₗ[R] N)
    (I : Submodule R M) (hker : LinearMap.ker f ≤ I) (x : M) :
    f.quotientEquivRangeQuotientMap I hker (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f.rangeRestrict x) := by
  rw [LinearMap.quotientEquivRangeQuotientMap, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk,
    LinearMap.comp_apply, Submodule.mkQ_apply]

/-- `LinearMap.quotientEquivRangeQuotientMap` read in the inverse direction: the class of
`f.rangeRestrict x` in the range quotient comes from the class of `x`. -/
@[simp]
theorem quotientEquivRangeQuotientMap_symm_apply_mk (f : M →ₗ[R] N)
    (I : Submodule R M) (hker : LinearMap.ker f ≤ I) (x : M) :
    (f.quotientEquivRangeQuotientMap I hker).symm (Submodule.Quotient.mk (f.rangeRestrict x)) =
      Submodule.Quotient.mk x := by
  rw [← LinearMap.quotientEquivRangeQuotientMap_apply_mk f I hker x,
    LinearEquiv.symm_apply_apply]

end Subquotient

end LinearMap

namespace Module.Basis

section DiagonalQuotient

variable {R M ι : Type*}

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A vector lies in the span of the rescaled basis vectors `a i • b i` exactly when, for every
`i`, its `i`-th coordinate in `b` is divisible by `a i`. -/
theorem mem_span_range_smul_iff (b : Basis ι R M) (a : ι → R) {x : M} :
    x ∈ Submodule.span R (Set.range fun i ↦ a i • b i) ↔ ∀ i, a i ∣ b.repr x i := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro i'
      rw [map_smul, b.repr_self, smul_apply]
      rcases eq_or_ne i i' with rfl | h
      · simp
      · simp [Finsupp.single_eq_of_ne' h]
    | zero => simp
    | add y z _ _ hy hz => exact fun i ↦ by simpa using dvd_add (hy i) (hz i)
    | smul c y _ hy => exact fun i ↦ by simpa using (hy i).mul_left c
  · intro h
    choose q hq using h
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    dsimp only
    rw [hq i, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Membership in the span of rescaled selected basis vectors.** A vector lies in the span of
the `a j • b (e j)` exactly when each coordinate along `e j` is divisible by `a j` and every
coordinate off the range of `e` vanishes. -/
theorem mem_span_range_smul_comp_iff {κ : Type*} (b : Basis ι R M) (e : κ ↪ ι) (a : κ → R)
    {x : M} :
    x ∈ Submodule.span R (Set.range fun j ↦ a j • b (e j)) ↔
      (∀ j, a j ∣ b.repr x (e j)) ∧ ∀ i ∉ Set.range e, b.repr x i = 0 := by
  classical
  -- extend the coefficients by zero off the range of `e`, and use the full rescaled-basis criterion
  have hspan : Submodule.span R (Set.range fun i ↦ Function.extend e a 0 i • b i) =
      Submodule.span R (Set.range fun j ↦ a j • b (e j)) := by
    rw [Submodule.span_range_eq_span_range_comp_of_eq_zero e fun i hi ↦ by
      simp [Function.extend_apply' _ _ _ hi]]
    simp only [Function.comp_def, e.injective.extend_apply]
  rw [← hspan, b.mem_span_range_smul_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hdvd, hoff⟩ i ↦ ?_⟩
  · simpa [e.injective.extend_apply] using h (e j)
  · simpa [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hi ⟨j, hj⟩] using h i
  · by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      simpa [e.injective.extend_apply] using hdvd j
    · simp [Function.extend_apply' _ _ _ hi, hoff i fun ⟨j, hj⟩ ↦ hi ⟨j, hj⟩]

/-- The span of the basis vectors indexed by `s` meets the span of all the rescaled basis vectors
`a i • b i` in the span of the rescaled vectors indexed by `s`. -/
theorem span_image_inf_span_range_smul (b : Basis ι R M) (s : Set ι) (a : ι → R) :
    Submodule.span R (b '' s) ⊓ Submodule.span R (Set.range fun i ↦ a i • b i) =
      Submodule.span R ((fun i ↦ a i • b i) '' s) := by
  ext x
  have h := b.mem_span_range_smul_comp_iff (Function.Embedding.subtype (· ∈ s)) (fun i ↦ a i)
    (x := x)
  simp only [Function.Embedding.subtype_apply, Function.Embedding.coe_subtype,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq, Subtype.forall] at h
  rw [Submodule.mem_inf, b.mem_span_image_iff_repr_eq_zero, b.mem_span_range_smul_iff,
    Set.image_eq_range, h]
  refine ⟨fun ⟨h0, hd⟩ ↦ ⟨fun i _ ↦ hd i, h0⟩, fun ⟨hd, h0⟩ ↦ ⟨h0, fun i ↦ ?_⟩⟩
  by_cases hi : i ∈ s
  · exact hd i hi
  · simp [h0 i hi]

/-- The coordinate isomorphism of a basis `b` carries the span of the rescaled basis vectors
`a i • b i` onto the product of the principal ideals generated by the `a i`. -/
theorem map_equivFun_span_range_smul [Finite ι] (b : Basis ι R M) (a : ι → R) :
    Submodule.map (b.equivFun : M →ₗ[R] ι → R) (Submodule.span R (Set.range fun i ↦ a i • b i)) =
      Submodule.pi Set.univ fun i ↦ Ideal.span ({a i} : Set R) := by
  let _ := Fintype.ofFinite ι
  ext x
  simp only [Submodule.mem_map, Submodule.mem_pi, b.mem_span_range_smul_iff, Set.mem_univ,
    Ideal.mem_span_singleton, forall_true_left, LinearEquiv.coe_toLinearMap, Basis.equivFun_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · refine fun hdvd ↦ ⟨∑ i, x i • b i, fun i ↦ ?_, ?_⟩ <;> rw [b.repr_sum_self]
    exact hdvd i

end CommSemiring

variable [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]

/-- **The quotient by a rescaled basis.** Reducing the `i`-th coordinate in `b` modulo `a i`
identifies the quotient of `M` by the span of the vectors `a i • b i` with the product of the
quotients of the ring by the principal ideals generated by the `a i`. -/
noncomputable def quotientSpanSMulEquiv (b : Basis ι R M) (a : ι → R) :
    (M ⧸ Submodule.span R (Set.range fun i ↦ a i • b i)) ≃ₗ[R]
      ∀ i, R ⧸ Ideal.span ({a i} : Set R) :=
  letI : Fintype ι := Fintype.ofFinite ι
  letI : DecidableEq ι := Classical.decEq ι
  (Submodule.Quotient.equiv _ _ b.equivFun (b.map_equivFun_span_range_smul a)).trans
    (Submodule.quotientPi fun i ↦ Ideal.span ({a i} : Set R))

/-- The rescaled-basis quotient equivalence sends a representative to the classes of its
coordinates modulo the corresponding scalars. -/
@[simp]
theorem quotientSpanSMulEquiv_mk_apply (b : Basis ι R M) (a : ι → R) (x : M) (i : ι) :
    b.quotientSpanSMulEquiv a (Submodule.Quotient.mk x) i = Ideal.Quotient.mk _ (b.repr x i) := by
  simp [quotientSpanSMulEquiv]

end DiagonalQuotient

end Module.Basis

namespace Submodule

section DiagonalQuotient

open Module

variable {R M ι : Type*}

/-- A submodule with a basis that is diagonal relative to a family `v` of ambient vectors, with
diagonal coefficients `a i`, is the span of the rescaled vectors `a i • v i`. The family is usually
an ambient basis, or the vectors of an ambient basis selected by an embedding. -/
theorem eq_span_of_diagonal_basis [Semiring R] [AddCommMonoid M] [Module R M] (N : Submodule R M)
    (v : ι → M) (bN : Basis ι R N) {a : ι → R}
    (hdiag : ∀ i, (bN i : M) = a i • v i) :
    N = span R (Set.range fun i ↦ a i • v i) := by
  conv_lhs => rw [← N.range_subtype, ← map_top, ← bN.span_eq, map_span, ← Set.range_comp]
  congr
  exact funext hdiag

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A submodule with a diagonal basis relative to an ambient basis is cut out by divisibility
of the ambient coordinates. -/
theorem mem_iff_dvd_repr_of_diagonal_basis (N : Submodule R M)
    (b : Basis ι R M) (bN : Basis ι R N) {a : ι → R}
    (hdiag : ∀ i, (bN i : M) = a i • b i) (x : M) :
    x ∈ N ↔ ∀ i, a i ∣ b.repr x i := by
  rw [N.eq_span_of_diagonal_basis b bN hdiag, b.mem_span_range_smul_iff]

/-- The coordinate isomorphism of an ambient basis carries a submodule with a diagonal basis onto
the product of the principal ideals generated by the diagonal coefficients. -/
theorem map_equivFun_eq_pi_span [Finite ι] (N : Submodule R M)
    (b : Basis ι R M) (bN : Basis ι R N) (a : ι → R)
    (hdiag : ∀ i, (bN i : M) = a i • b i) :
    map (b.equivFun : M →ₗ[R] ι → R) N = pi Set.univ fun i ↦ Ideal.span ({a i} : Set R) := by
  rw [N.eq_span_of_diagonal_basis b bN hdiag, b.map_equivFun_span_range_smul a]

end CommSemiring

variable [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]

/-- A quotient by a submodule with a specified diagonal basis is a product of quotients of the
ring by the principal ideals generated by the diagonal coefficients.

Unlike `Submodule.quotientEquivPiSpan`, this construction takes both bases and their diagonal
coefficients as input. -/
noncomputable def quotientEquivPiSpanOfBasis (N : Submodule R M)
    (b : Basis ι R M) (bN : Basis ι R N) (a : ι → R)
    (hdiag : ∀ i, (bN i : M) = a i • b i) :
    (M ⧸ N) ≃ₗ[R] ∀ i, R ⧸ Ideal.span ({a i} : Set R) :=
  (quotEquivOfEq _ _ (N.eq_span_of_diagonal_basis b bN hdiag)).trans (b.quotientSpanSMulEquiv a)

/-- The diagonal quotient equivalence sends a representative to the classes of its coordinates
modulo the corresponding diagonal coefficients. -/
@[simp]
theorem quotientEquivPiSpanOfBasis_mk_apply (N : Submodule R M)
    (b : Basis ι R M) (bN : Basis ι R N) (a : ι → R)
    (hdiag : ∀ i, (bN i : M) = a i • b i) (x : M) (i : ι) :
    N.quotientEquivPiSpanOfBasis b bN a hdiag (Quotient.mk x) i =
      Ideal.Quotient.mk _ (b.repr x i) := by
  simp [quotientEquivPiSpanOfBasis]

/-- A quotient by a submodule with a specified diagonal basis is a product of cyclic groups.

Unlike `Submodule.quotientEquivPiZMod`, this construction takes both bases and their diagonal
coefficients as input. This lets a caller retain a normalized choice of Smith invariant factors
rather than using the coefficients selected internally by Mathlib's basis-level Smith form. -/
noncomputable def quotientEquivPiZModOfBasis (N : Submodule ℤ M)
    (b : Basis ι ℤ M) (bN : Basis ι ℤ N) (a : ι → ℤ)
    (hdiag : ∀ i, (bN i : M) = a i • b i) :
    M ⧸ N ≃+ ∀ i, ZMod (a i).natAbs :=
  (N.quotientEquivPiSpanOfBasis b bN a hdiag).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i ↦ (Int.quotientSpanEquivZMod (a i) : _ ≃+ _))

/-- The diagonal quotient equivalence sends a representative to its coordinates modulo the
corresponding diagonal coefficients. -/
@[simp]
theorem quotientEquivPiZModOfBasis_mk_apply (N : Submodule ℤ M)
    (b : Basis ι ℤ M) (bN : Basis ι ℤ N) (a : ι → ℤ)
    (hdiag : ∀ i, (bN i : M) = a i • b i) (x : M) (i : ι) :
    N.quotientEquivPiZModOfBasis b bN a hdiag (Quotient.mk x) i =
      ((b.repr x i : ℤ) : ZMod (a i).natAbs) := by
  -- `simp` rewrites with `quotientEquivPiSpanOfBasis_mk_apply`; then `eq_intCast` identifies
  -- `Ideal.Quotient.mk` on `ℤ` with the integer cast, and `map_intCast` moves the ring
  -- equivalence `Int.quotientSpanEquivZMod` past that cast. Nothing is unfolded.
  simp [quotientEquivPiZModOfBasis]

end DiagonalQuotient

end Submodule
