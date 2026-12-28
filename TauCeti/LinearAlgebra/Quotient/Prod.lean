/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Quotients by products of submodules

The quotient by a product submodule is the product of the two quotients:

`(M × N) ⧸ p.prod q ≃ₗ (M ⧸ p) × (N ⧸ q)`.

Mathlib has the additive-group form of this statement,
`QuotientAddGroup.prodAddEquiv`; `quotientProdEquiv` below records the analogous scalar-compatible
equivalence, which is the form module-theoretic consumers need. There is no submodule form upstream.

## Main declarations

* `Submodule.quotientProdEquiv`: `(M × N) ⧸ p.prod q ≃ₗ (M ⧸ p) × (N ⧸ q)`.
* `Submodule.finrank_quotient_prod`: the ranks of the quotients add.
* `LinearMap.cokerProdMapEquiv`: the cokernel of `f.prodMap g` is the product of the cokernels
  of `f` and `g`.
* `LinearMap.cokerProdMapEquivOfSurjective`: for surjective `f`, the cokernel of `f.prodMap g` is
  the cokernel of `g`.
* `LinearMap.quotientComapProdBotEquivOfSupEqTop`: a linear map `f : M → N × N'` whose range
  spans the target together with `S × 0` induces `M ⧸ f⁻¹(S × 0) ≃ₗ (N ⧸ S) × N'`.
* `LinearMap.prodQuotientEquivOfSupEqTopOfComapEqBot`: if moreover `f⁻¹(S × 0) = 0`, then `f`
  followed by the projection is an isomorphism `M ≃ₗ (N ⧸ S) × N'`.
* `LinearMap.finite_quotient_range_prodMap`, `LinearMap.finrank_quotient_range_prodMap`: the
  cokernel of `f.prodMap g` is finite when those of `f` and `g` are, with the summed rank.

## Implementation notes

`quotientProdEquiv` is assembled from `Submodule.liftQ`, `Submodule.mapQ` and `LinearMap.coprod`,
so its computation rules are stated in the `Submodule.Quotient.mk` API rather than through
`AddEquiv` wrappers.
-/

public section

namespace Submodule

section Quotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module R N]

/-- The quotient by a product of submodules is the product of the quotients.

This is the module analogue of `QuotientAddGroup.prodAddEquiv`. Its action and inverse action on
quotient representatives are recorded by `quotientProdEquiv_apply_mk` and
`quotientProdEquiv_symm_apply_mk`. -/
def quotientProdEquiv (p : Submodule R M) (q : Submodule R N) :
    ((M × N) ⧸ p.prod q) ≃ₗ[R] (M ⧸ p) × (N ⧸ q) :=
  .ofLinearMap ((p.prod q).liftQ (p.mkQ.prodMap q.mkQ) (by simp))
    ((p.mapQ _ (.inl R M N) (prod_comap_inl p q).ge).coprod
      (q.mapQ _ (.inr R M N) (prod_comap_inr p q).ge))
    (by ext <;> simp) (by ext <;> simp)

@[simp]
theorem quotientProdEquiv_apply_mk (p : Submodule R M) (q : Submodule R N) (x : M × N) :
    quotientProdEquiv p q (Quotient.mk x) = (Quotient.mk x.1, Quotient.mk x.2) := by
  simp [quotientProdEquiv]

@[simp]
theorem quotientProdEquiv_symm_apply_mk
    (p : Submodule R M) (q : Submodule R N) (x : M) (y : N) :
    (quotientProdEquiv p q).symm (Quotient.mk x, Quotient.mk y) = Quotient.mk (x, y) := by
  simp [quotientProdEquiv, ← Quotient.mk_add]

/-- The quotient by a product of submodules has rank the sum of the two quotients' ranks. -/
@[simp]
theorem finrank_quotient_prod [StrongRankCondition R] (p : Submodule R M) (q : Submodule R N)
    [Module.Free R (M ⧸ p)] [Module.Free R (N ⧸ q)]
    [Module.Finite R (M ⧸ p)] [Module.Finite R (N ⧸ q)] :
    Module.finrank R ((M × N) ⧸ p.prod q)
      = Module.finrank R (M ⧸ p) + Module.finrank R (N ⧸ q) := by
  rw [(quotientProdEquiv p q).finrank_eq, Module.finrank_prod]

end Quotient

end Submodule

namespace LinearMap

variable {R M N M' N' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  (f : M →ₗ[R] N) (g : M' →ₗ[R] N')

/-- The cokernel of `f.prodMap g` is the product of the cokernels of `f` and `g`. -/
def cokerProdMapEquiv :
    ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[R] (N ⧸ range f) × (N' ⧸ range g) :=
  (Submodule.quotEquivOfEq _ _ (range_prodMap f g)).trans (Submodule.quotientProdEquiv _ _)

@[simp]
theorem cokerProdMapEquiv_mk (x : N × N') :
    cokerProdMapEquiv f g (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2) := by
  simp [cokerProdMapEquiv]

@[simp]
theorem cokerProdMapEquiv_symm_mk (y : N) (y' : N') :
    (cokerProdMapEquiv f g).symm (Submodule.Quotient.mk y, Submodule.Quotient.mk y') =
      Submodule.Quotient.mk (y, y') := by
  simp [cokerProdMapEquiv, LinearEquiv.symm_apply_eq]

variable {f} in
/-- When `f` is surjective, the cokernel of `f.prodMap g` is the cokernel of `g`, through the
second component, with inverse `[y] ↦ [(0, y)]`. -/
def cokerProdMapEquivOfSurjective (hf : Function.Surjective f) :
    ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[R] N' ⧸ range g :=
  haveI : Subsingleton (N ⧸ range f) := Submodule.Quotient.subsingleton_iff.2 (range_eq_top.2 hf)
  letI : Unique (N ⧸ range f) := uniqueOfSubsingleton 0
  (cokerProdMapEquiv f g).trans LinearEquiv.uniqueProd

variable {f} in
@[simp]
theorem cokerProdMapEquivOfSurjective_mk (hf : Function.Surjective f) (y : N × N') :
    cokerProdMapEquivOfSurjective g hf (Submodule.Quotient.mk y) = Submodule.Quotient.mk y.2 := by
  simp [cokerProdMapEquivOfSurjective]

variable {f} in
@[simp]
theorem cokerProdMapEquivOfSurjective_symm_mk (hf : Function.Surjective f) (y : N') :
    (cokerProdMapEquivOfSurjective g hf).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (0, y) := by
  rw [LinearEquiv.symm_apply_eq, cokerProdMapEquivOfSurjective_mk]

variable {f g} in
/-- The cokernel of `f.prodMap g` is the product of the cokernels of `f` and `g`, so it is finite
when they are. -/
instance finite_quotient_range_prodMap [Module.Finite R (N ⧸ range f)]
    [Module.Finite R (N' ⧸ range g)] : Module.Finite R ((N × N') ⧸ range (f.prodMap g)) :=
  .equiv (cokerProdMapEquiv f g).symm

/-- The cokernel of `f.prodMap g` has rank the sum of the ranks of the cokernels of `f` and
`g`. -/
@[simp]
theorem finrank_quotient_range_prodMap [StrongRankCondition R] [Module.Free R (N ⧸ range f)]
    [Module.Free R (N' ⧸ range g)] [Module.Finite R (N ⧸ range f)]
    [Module.Finite R (N' ⧸ range g)] :
    Module.finrank R ((N × N') ⧸ range (f.prodMap g)) =
      Module.finrank R (N ⧸ range f) + Module.finrank R (N' ⧸ range g) := by
  rw [(cokerProdMapEquiv f g).finrank_eq, Module.finrank_prod]

/-- **The normal isomorphism of a linear map transverse to `S × 0`.** A linear map
`f : M → N × N'` whose range spans `N × N'` together with `S × 0` induces an isomorphism from
`M ⧸ f⁻¹(S × 0)` onto the normal space `(N ⧸ S) × N'` of `S × 0`. It is
`LinearMap.quotientComapEquivOfSupEqTop` followed by `Submodule.quotientProdEquiv`. -/
noncomputable def quotientComapProdBotEquivOfSupEqTop (f : M →ₗ[R] N × N') (S : Submodule R N)
    (h : range f ⊔ S.prod ⊥ = ⊤) : (M ⧸ (S.prod ⊥).comap f) ≃ₗ[R] (N ⧸ S) × N' :=
  (quotientComapEquivOfSupEqTop f _ h).trans <|
    (Submodule.quotientProdEquiv S ⊥).trans <|
      .prodCongr (.refl R _) (Submodule.quotEquivOfEqBot ⊥ rfl)

@[simp]
theorem quotientComapProdBotEquivOfSupEqTop_mk (f : M →ₗ[R] N × N') (S : Submodule R N)
    (h : range f ⊔ S.prod ⊥ = ⊤) (x : M) :
    quotientComapProdBotEquivOfSupEqTop f S h (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (f x).1, (f x).2) := by
  simp [quotientComapProdBotEquivOfSupEqTop]

/-- **The normal isomorphism of a linear map meeting `S × 0` only in zero.** A linear map
`f : M → N × N'` whose range spans `N × N'` together with `S × 0`, and which sends only `0` into
`S × 0`, followed by the projection onto `(N ⧸ S) × N'`, is an isomorphism
(`LinearMap.prodQuotientEquivOfSupEqTopOfComapEqBot_apply`). -/
noncomputable def prodQuotientEquivOfSupEqTopOfComapEqBot (f : M →ₗ[R] N × N') (S : Submodule R N)
    (hsup : range f ⊔ S.prod ⊥ = ⊤) (hbot : (S.prod ⊥).comap f = ⊥) :
    M ≃ₗ[R] (N ⧸ S) × N' :=
  (Submodule.quotEquivOfEqBot _ hbot).symm.trans (quotientComapProdBotEquivOfSupEqTop f S hsup)

@[simp]
theorem prodQuotientEquivOfSupEqTopOfComapEqBot_apply (f : M →ₗ[R] N × N') (S : Submodule R N)
    (hsup : range f ⊔ S.prod ⊥ = ⊤) (hbot : (S.prod ⊥).comap f = ⊥) (x : M) :
    prodQuotientEquivOfSupEqTopOfComapEqBot f S hsup hbot x =
      (Submodule.Quotient.mk (f x).1, (f x).2) := by
  simp [prodQuotientEquivOfSupEqTopOfComapEqBot]

end LinearMap
