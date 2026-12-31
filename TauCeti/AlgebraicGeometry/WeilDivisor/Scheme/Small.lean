/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Small
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Congr
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal

/-!
# Weil divisors along a surjective small morphism

A surjective small morphism `f : X ⟶ Y` is a bijection on prime divisors
(`AlgebraicGeometry.Scheme.Hom.codimensionOnePointEquivOfIsSmall`), so it identifies the Weil
divisors of `X` and `Y`. If `X` and `Y` are Noetherian and integral, this identification matches the
divisor of `f^* g` with that of `g` for every rational function `g` on `Y`, so it induces an
isomorphism of divisor class groups. Both isomorphisms are compatible with identities and
composition.

When `f` is a modification, they are given by the pushforward and the strict transform of Weil
divisors; see `TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Modification`.

## Main definitions

All in the namespace `AlgebraicGeometry.Scheme.Hom`.

* `weilDivisorEquivOfIsSmall f`: the isomorphism between the Weil divisors of `X` and of `Y`.
* `divisorClassGroupEquivOfIsSmall f`: the isomorphism between divisor class groups, for Noetherian
  integral `X` and `Y`.

## Main results

* `mem_support_weilDivisorEquivOfIsSmall` and `weilDivisorEquivOfIsSmall_le_iff`: the isomorphism
  of Weil divisors identifies components, and it preserves and reflects the order.
* `weilDivisorEquivOfIsSmall_principalDivisor_functionFieldMap`: the divisor of `f^* g` corresponds
  to the divisor of `g`.
* `weilDivisorEquivOfIsSmall_comp` and `divisorClassGroupEquivOfIsSmall_comp`: functoriality.

## References

* B. Bhatt, L. Ma, Z. Patakfalvi, K. Schwede, K. Tucker, J. Waldron, J. Witaszek, *Globally
  +-regular varieties and the minimal model program for threefolds in mixed characteristic*,
  [arXiv:2012.15801](https://arxiv.org/abs/2012.15801), Section 2.
-/

public section

noncomputable section

open CategoryTheory Order TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.SchemeWeilDivisor

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

section WeilDivisor

variable (f : X ⟶ Y) [Surjective f] [IsSmall f]

/-- **A surjective small morphism identifies Weil divisors**, by reindexing along the bijection
`codimensionOnePointEquivOfIsSmall f` of prime divisors. For a small modification this is `f_*`,
with inverse the strict transform (see
`TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Modification`). -/
def weilDivisorEquivOfIsSmall : SchemeWeilDivisor X ≃+ SchemeWeilDivisor Y :=
  Finsupp.domCongr f.codimensionOnePointEquivOfIsSmall

/-- `weilDivisorEquivOfIsSmall f` is reindexing along `codimensionOnePointEquivOfIsSmall f`. -/
theorem weilDivisorEquivOfIsSmall_def :
    f.weilDivisorEquivOfIsSmall = Finsupp.domCongr f.codimensionOnePointEquivOfIsSmall :=
  (rfl)

/-- The coefficient of `weilDivisorEquivOfIsSmall f D` at `y` is that of `D` at the prime divisor
over `y`. -/
@[simp]
theorem coeff_weilDivisorEquivOfIsSmall (D : SchemeWeilDivisor X) (y : CodimensionOnePoint Y) :
    (f.weilDivisorEquivOfIsSmall D).coeff y =
      D.coeff (f.codimensionOnePointEquivOfIsSmall.symm y) := by
  simp [weilDivisorEquivOfIsSmall_def, WeilDivisor.coeff_eq_apply]

/-- The coefficient of `(weilDivisorEquivOfIsSmall f).symm D` at `x` is that of `D` at the image of
`x`. -/
@[simp]
theorem coeff_weilDivisorEquivOfIsSmall_symm (D : SchemeWeilDivisor Y)
    (x : CodimensionOnePoint X) :
    (f.weilDivisorEquivOfIsSmall.symm D).coeff x =
      D.coeff (f.codimensionOnePointEquivOfIsSmall x) := by
  simp [weilDivisorEquivOfIsSmall_def, WeilDivisor.coeff_eq_apply]

/-- The components of `weilDivisorEquivOfIsSmall f D` are the prime divisors over which `D` has a
component. -/
@[simp high, grind =]
theorem mem_support_weilDivisorEquivOfIsSmall {D : SchemeWeilDivisor X}
    {y : CodimensionOnePoint Y} :
    y ∈ (f.weilDivisorEquivOfIsSmall D).support ↔
      f.codimensionOnePointEquivOfIsSmall.symm y ∈ D.support := by
  simp only [WeilDivisor.mem_support_iff, coeff_weilDivisorEquivOfIsSmall]

/-- The components of `(weilDivisorEquivOfIsSmall f).symm D` are the prime divisors whose images are
components of `D`. -/
@[simp high, grind =]
theorem mem_support_weilDivisorEquivOfIsSmall_symm {D : SchemeWeilDivisor Y}
    {x : CodimensionOnePoint X} :
    x ∈ (f.weilDivisorEquivOfIsSmall.symm D).support ↔
      f.codimensionOnePointEquivOfIsSmall x ∈ D.support := by
  simp only [WeilDivisor.mem_support_iff, coeff_weilDivisorEquivOfIsSmall_symm]

/-- `weilDivisorEquivOfIsSmall f` preserves and reflects the order of Weil divisors, in particular
effectivity. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_le_iff {D E : SchemeWeilDivisor X} :
    f.weilDivisorEquivOfIsSmall D ≤ f.weilDivisorEquivOfIsSmall E ↔ D ≤ E := by
  simpa only [weilDivisorEquivOfIsSmall_def, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain] using
    Finsupp.mapDomain_le_mapDomain_iff_le f.codimensionOnePointEquivOfIsSmall.injective D E

/-- The inverse of `weilDivisorEquivOfIsSmall f` preserves and reflects the order of Weil divisors,
in particular effectivity. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_symm_le_iff {D E : SchemeWeilDivisor Y} :
    f.weilDivisorEquivOfIsSmall.symm D ≤ f.weilDivisorEquivOfIsSmall.symm E ↔ D ≤ E := by
  rw [← f.weilDivisorEquivOfIsSmall_le_iff, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- `weilDivisorEquivOfIsSmall f` sends a prime divisor to its image. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_ofPoint (x : CodimensionOnePoint X) :
    f.weilDivisorEquivOfIsSmall (.ofPoint x) = .ofPoint (f.codimensionOnePointEquivOfIsSmall x) :=
  WeilDivisor.domCongr_ofPoint _ x

/-- The inverse of `weilDivisorEquivOfIsSmall f` sends a prime divisor of the target to the prime
divisor over it. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_symm_ofPoint (y : CodimensionOnePoint Y) :
    f.weilDivisorEquivOfIsSmall.symm (.ofPoint y) =
      .ofPoint (f.codimensionOnePointEquivOfIsSmall.symm y) := by
  simp [AddEquiv.symm_apply_eq]

/-- The isomorphism of Weil divisors given by the identity is the identity. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_id : weilDivisorEquivOfIsSmall (𝟙 X) = .refl _ :=
  AddEquiv.ext fun D ↦ WeilDivisor.ext fun x ↦ by simp

/-- The isomorphism of Weil divisors given by a composite is the composite of the isomorphisms. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_comp (g : Y ⟶ Z) [Surjective g] [IsSmall g] :
    (f ≫ g).weilDivisorEquivOfIsSmall =
      f.weilDivisorEquivOfIsSmall.trans g.weilDivisorEquivOfIsSmall :=
  AddEquiv.ext fun D ↦ WeilDivisor.ext fun z ↦ by simp

end WeilDivisor

open WeilDivisor.OrderSystem (ofScheme)

section Principal

variable [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y] (f : X ⟶ Y)
  [Surjective f] [IsSmall f]

/-- A surjective small morphism `f` identifies the divisor of `f^* g` with that of `g`, for every
rational function `g` on the target. -/
theorem weilDivisorEquivOfIsSmall_principalDivisor_functionFieldMap
    (g : Additive Y.functionFieldˣ) :
    f.weilDivisorEquivOfIsSmall ((ofScheme X).principalDivisor
        (.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g.toMul))) =
      (ofScheme Y).principalDivisor g := by
  refine WeilDivisor.ext fun y ↦ ?_
  have := f.isIso_stalkMap_of_mem_isoLocus
    (x := (f.codimensionOnePointEquivOfIsSmall.symm y : X))
    (by simpa using f.mem_isoLocus_of_isSmall_of_coheight_le_one y.property.le)
  -- `f` preserves the order of vanishing at a point where its stalk map is an isomorphism.
  simp

/-- **A surjective small morphism identifies divisor class groups**, by reindexing Weil divisors
along the bijection of prime divisors. -/
def divisorClassGroupEquivOfIsSmall : (ofScheme X).ClassGroup ≃+ (ofScheme Y).ClassGroup :=
  WeilDivisor.OrderSystem.classGroupCongr f.codimensionOnePointEquivOfIsSmall
    (Units.mapEquiv f.functionFieldEquiv.toMulEquiv).toAdditive.symm fun g ↦ by
      obtain ⟨g, rfl⟩ := (Units.mapEquiv f.functionFieldEquiv.toMulEquiv).toAdditive.surjective g
      rw [AddEquiv.symm_apply_apply, ← weilDivisorEquivOfIsSmall_def,
        ← f.weilDivisorEquivOfIsSmall_principalDivisor_functionFieldMap g]
      exact congrArg _ (congrArg _ (Additive.toMul.injective (Units.ext (by simp))))

/-- `divisorClassGroupEquivOfIsSmall f` sends the class of `D` to the class of
`weilDivisorEquivOfIsSmall f D`, which is `f_* D` when `f` is a modification. -/
@[simp]
theorem divisorClassGroupEquivOfIsSmall_divisorClass (D : SchemeWeilDivisor X) :
    f.divisorClassGroupEquivOfIsSmall ((ofScheme X).divisorClass D) =
      (ofScheme Y).divisorClass (f.weilDivisorEquivOfIsSmall D) :=
  WeilDivisor.OrderSystem.classGroupCongr_divisorClass _ _ _ D

/-- The inverse of `divisorClassGroupEquivOfIsSmall f` sends the class of `D` to the class of
`(weilDivisorEquivOfIsSmall f).symm D`, the strict transform of `D` when `f` is a modification. -/
@[simp]
theorem divisorClassGroupEquivOfIsSmall_symm_divisorClass (D : SchemeWeilDivisor Y) :
    f.divisorClassGroupEquivOfIsSmall.symm ((ofScheme Y).divisorClass D) =
      (ofScheme X).divisorClass (f.weilDivisorEquivOfIsSmall.symm D) :=
  WeilDivisor.OrderSystem.classGroupCongr_symm_divisorClass _ _ _ D

/-- The isomorphism of divisor class groups given by the identity is the identity. -/
@[simp]
theorem divisorClassGroupEquivOfIsSmall_id : divisorClassGroupEquivOfIsSmall (𝟙 X) = .refl _ :=
  AddEquiv.ext fun c ↦ by
    obtain ⟨D, rfl⟩ := (ofScheme X).divisorClass_surjective c
    simp

/-- The isomorphism of divisor class groups given by a composite is the composite of the
isomorphisms. -/
@[simp]
theorem divisorClassGroupEquivOfIsSmall_comp [IsIntegral Z] [IsNoetherian Z] (g : Y ⟶ Z)
    [Surjective g] [IsSmall g] :
    (f ≫ g).divisorClassGroupEquivOfIsSmall =
      f.divisorClassGroupEquivOfIsSmall.trans g.divisorClassGroupEquivOfIsSmall :=
  AddEquiv.ext fun c ↦ by
    obtain ⟨D, rfl⟩ := (ofScheme X).divisorClass_surjective c
    simp

end Principal

end AlgebraicGeometry.Scheme.Hom
