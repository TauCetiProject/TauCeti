/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Hom

/-!
# The linear Weyl action on the group algebra of a weight space

The Weyl group of a root pairing acts on the integral group algebra `ℤ[M]` of the weight space by
ring automorphisms through the exponents, `w • e^x = e^{w x}`. This is Mathlib's
`AddMonoidAlgebra.comapMulSemiringAction` for the linear action of `P.weylGroup` on `M`, which
Mathlib leaves a definition; this file registers it as an instance, so that
`AddMonoidAlgebra.coeff_comapSMul` and `AddMonoidAlgebra.comapSMul_single` compute it and its
fixed points form the subring `FixedPoints.subring`. The weight map of a morphism of root pairings
induces a map of group algebras, which is compatible with these actions.

## Main definitions

* `RootPairing.weylGroupMulSemiringAction`: the instance
  `MulSemiringAction P.weylGroup (AddMonoidAlgebra ℤ M)`.
* `TauCeti.twistedWeylReindex`: the action twisted by a translation, `f ↦ e^c · (w • f)`, as a
  `ℤ`-linear map. With `c = wρ - ρ` it is the reindexing along the dot action.

## Main results

* `RootPairing.weylGroup_ofIdx_smul_eq_mapDomainRingEquiv`: the reflection at a root index `i`
  acts by the domain reindexing along `P.reflection i`, the form used by the Demazure operators.
* `RootPairing.mapDomainRingEquiv_reflection_mapDomain_smul`: over any coefficient semiring,
  reindexing along `w` and then along the reflection `sᵢ` is reindexing along `sᵢ w`.
* `TauCeti.twistedWeylReindex_mul_of_smul_eq`: the twisted reindexing at `w` is linear over the
  elements fixed by `w`.
* `RootPairing.Hom.mapDomain_weylGroup_smul`: the map of group algebras induced by a morphism of
  root pairings is equivariant for the induced isomorphism of Weyl groups.
* `RootPairing.Hom.coeff_mapDomain_weightMap`: that map preserves the coefficients of an element
  supported in one coset of the root lattice.
-/

public section

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

namespace RootPairing

/-- The Weyl group acts on `ℤ[M]` by ring automorphisms through the exponents,
`w • e^x = e^{w x}`: this is Mathlib's `AddMonoidAlgebra.comapMulSemiringAction` for the linear
action of `P.weylGroup` on `M`, registered here as the global instance.

Mathlib does not make `AddMonoidAlgebra.comapMulSemiringAction` an instance because a group that
also acts on the coefficients would give a second, coefficientwise action on the group algebra. A
competing coefficientwise instance here would need an action of `P.weylGroup` on `ℤ`, which no
instance provides. -/
noncomputable instance weylGroupMulSemiringAction :
    MulSemiringAction P.weylGroup (AddMonoidAlgebra ℤ M) :=
  AddMonoidAlgebra.comapMulSemiringAction

/-- The reflection at a root index `i` (not necessarily simple) acts on `ℤ[M]` by the domain
reindexing along `P.reflection i`, the form used by the Demazure operators. -/
lemma weylGroup_ofIdx_smul_eq_mapDomainRingEquiv (i : ι) (f : AddMonoidAlgebra ℤ M) :
    weylGroup.ofIdx P i • f =
      AddMonoidAlgebra.mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f := by
  rw [AddMonoidAlgebra.comapSMul_eq_mapDomain, AddMonoidAlgebra.mapDomainRingEquiv_eq_mapDomain]
  refine congrArg (AddMonoidAlgebra.mapDomain · f) (funext fun m ↦ ?_)
  rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply]

variable {P} in
/-- Reindexing along `w` and then along `sᵢ` is reindexing along `sᵢ w`, for the domain
reindexings of a group algebra over any coefficient semiring. -/
@[simp]
theorem mapDomainRingEquiv_reflection_mapDomain_smul {S : Type*} [Semiring S]
    (i : ι) (w : P.weylGroup) (f : AddMonoidAlgebra S M) :
    AddMonoidAlgebra.mapDomainRingEquiv S (P.reflection i).toAddEquiv
        (AddMonoidAlgebra.mapDomain (w • ·) f) =
      AddMonoidAlgebra.mapDomain ((weylGroup.ofIdx P i * w) • ·) f := by
  rw [AddMonoidAlgebra.mapDomainRingEquiv_eq_mapDomain, AddMonoidAlgebra.mapDomain_mapDomain]
  refine congrArg (AddMonoidAlgebra.mapDomain · f) (funext fun m ↦ ?_)
  rw [Function.comp_apply, mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul,
    LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply]

end RootPairing

namespace TauCeti

/-- The Weyl action `w •` twisted by the translation `e^c`, `f ↦ e^c · (w • f)`. With
`c = wρ - ρ` it is the reindexing of `ℤ[M]` along the dot action `w ⬝ x = w(x + ρ) - ρ`,
under which the alternating elements transform by the sign. The translation is a parameter so that
the same map serves a root datum, where `ρ` need not be a weight but `ρ - wρ` is. -/
noncomputable def twistedWeylReindex (c : M) (w : P.weylGroup) :
    AddMonoidAlgebra ℤ M →ₗ[ℤ] AddMonoidAlgebra ℤ M :=
  LinearMap.mulLeft ℤ (AddMonoidAlgebra.single c 1) ∘ₗ
    (AddMonoidAlgebra.comapDomAlgAut ℤ M P.weylGroup w).toLinearMap

/-- The defining formula of `TauCeti.twistedWeylReindex`. -/
lemma twistedWeylReindex_apply (c : M) (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) :
    twistedWeylReindex P c w f = AddMonoidAlgebra.single c 1 * (w • f) := by
  simp [twistedWeylReindex, AddMonoidAlgebra.comapSMul_def]

/-- The coefficient of `e^c · (w • f)` at `y` is the coefficient of `f` at `w⁻¹ (y - c)`. -/
@[simp]
lemma coeff_twistedWeylReindex (c : M) (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) (y : M) :
    (twistedWeylReindex P c w f).coeff y = f.coeff (w⁻¹ • (y - c)) := by
  rw [twistedWeylReindex_apply, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    AddMonoidAlgebra.coeff_comapSMul, sub_eq_neg_add]

variable {P} in
/-- **The twisted reindexing at `w` is linear over the elements fixed by `w`**:
`e^c · (w • (g f)) = g · e^c · (w • f)` when `w • g = g`. -/
theorem twistedWeylReindex_mul_of_smul_eq {g : AddMonoidAlgebra ℤ M} {w : P.weylGroup}
    (hg : w • g = g) (c : M) (f : AddMonoidAlgebra ℤ M) :
    twistedWeylReindex P c w (g * f) = g * twistedWeylReindex P c w f := by
  rw [twistedWeylReindex_apply, twistedWeylReindex_apply, smul_mul', hg, mul_left_comm]

end TauCeti

/-! ### Morphisms of root pairings -/

namespace RootPairing.Hom

open AddMonoidAlgebra

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}

/-- **The map `e^x ↦ e^{f x}` of group algebras induced by a morphism of root pairings is
equivariant** for the induced isomorphism of Weyl groups. -/
theorem mapDomain_weylGroup_smul [Fintype ι] [P.IsAnisotropic] (f : P.Hom Q) (w : P.weylGroup)
    (g : AddMonoidAlgebra ℤ M) :
    mapDomain f.weightMap (w • g) = f.weylGroupEquiv w • mapDomain f.weightMap g := by
  simp only [comapSMul_eq_mapDomain, mapDomain_mapDomain, Function.comp_def,
    weylGroupEquiv_smul_weightMap]

/-- **The map `e^x ↦ e^{f x}` induced by a morphism of root pairings preserves the coefficients of
an element supported in one coset of the root lattice**, for a finite crystallographic source over a
domain of characteristic zero. The support condition cannot be dropped, since `f` may identify
weights in different cosets. -/
theorem coeff_mapDomain_weightMap {A : Type*} [Semiring A] [CharZero R] [Finite ι]
    [P.IsCrystallographic] (f : P.Hom Q) {g : AddMonoidAlgebra A M} {ν : M}
    (hg : ∀ x ∈ g.coeff.support, x - ν ∈ P.rootSpan ℤ) :
    (mapDomain f.weightMap g).coeff (f.weightMap ν) = g.coeff ν := by
  refine Finsupp.mapDomain_apply' {x | x - ν ∈ P.rootSpan ℤ} _ hg (fun x hx y hy hxy ↦ ?_) ?_
  · refine f.eq_of_weightMap_eq_of_sub_mem_rootSpan ?_ hxy
    rw [← sub_sub_sub_cancel_right x y ν]
    exact sub_mem hx hy
  · simp

end RootPairing.Hom
