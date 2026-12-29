/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.Finiteness

import TauCeti.Data.Finsupp.MapDomain

/-!
# Pushing coefficients of a monoid algebra forward along a map

Functoriality of `MonoidAlgebra.mapDomain`, the map `R[M] → R[N]` induced by a map `M → N` of the
index types, in the form of the corresponding `Finsupp.mapDomain` lemmas: the identity induces the
identity, a composite induces the composite, a surjection induces a surjection, and any map
induces a map whose image consists of the elements supported on its range; so finitely many
elements of a group algebra come from the group algebra of a finitely generated subgroup. Mathlib
states the first two only for the bundled ring and algebra homomorphisms `mapDomainRingHom` and
`mapDomainAlgHom`; the unbundled forms are what a computation with the coefficients of an
inverse system of group algebras uses. A monoid homomorphism carrying a submonoid `S` into a
submonoid `S'` induces an algebra map between the algebras of `S` and `S'`. Also: the image of
`mapDomain f` commutes with a monomial `single n r` as soon as every `f m` commutes with `n` and
`r` is central, so on an `R[N]`-module on which `R[M]` acts through `mapDomain ι` for
`ι : M →* N`, the action of `single n 1` is `R[M]`-linear when `n` commutes with the image of `ι`;
and the algebra map `lift F` out of `k[N]` induced by a monoid homomorphism `F` restricts along
`mapDomain φ` to `lift` of the composite `F ∘ φ`.

## Main results

* `MonoidHom.isScalarTower_mapDomain`: the map on monoid algebras gives a scalar tower over
  the coefficient semiring.
* `MonoidAlgebra.mapDomain_id`, `MonoidAlgebra.mapDomain_mapDomain`: the functor laws, with
  additive forms `AddMonoidAlgebra.mapDomain_id` and `AddMonoidAlgebra.mapDomain_mapDomain`.
* `MonoidAlgebra.mapDomain_surjective`: the map induced by a surjection is surjective, with
  additive form `AddMonoidAlgebra.mapDomain_surjective`; likewise for the bundled algebra map,
  `MonoidAlgebra.mapDomainAlgHom_surjective` and `AddMonoidAlgebra.mapDomainAlgHom_surjective`.
* `MonoidAlgebra.mapDomainAlgHom_of`: the bundled algebra map sends `of m` to `of (f m)`.
* `MonoidAlgebra.mapDomainSubmonoidAlgHom`: the algebra map `R[S] → R[S']` of submonoid algebras
  induced by a monoid homomorphism carrying `S` into `S'`, with additive form
  `AddMonoidAlgebra.mapDomainAddSubmonoidAlgHom`.
* `MonoidAlgebra.mem_range_mapDomain_iff`: the image of the map induced by any map consists of
  the elements supported on its range, with additive form
  `AddMonoidAlgebra.mem_range_mapDomain_iff`.
* `MonoidAlgebra.exists_fg_forall_mem_range_mapDomain`: finitely many elements of a group algebra
  lie in the image of the group algebra of a finitely generated subgroup, with additive form
  `AddMonoidAlgebra.exists_fg_forall_mem_range_mapDomain`.
* `MonoidAlgebra.mapDomain_commute_single`: the image of `mapDomain f` commutes with `single n r`
  when the values of `f` commute with `n` and `r` is central, with additive form
  `AddMonoidAlgebra.mapDomain_commute_single`.
* `MonoidAlgebra.mapDomain_commute`: over a commutative coefficient semiring, the image of
  `mapDomain f` is central when the values of `f` are, with additive form
  `AddMonoidAlgebra.mapDomain_commute`.
* `MonoidHom.singleSMulLinearMap`: for `ι : M →* N` and `n` commuting with the image of `ι`, the
  action of `single n 1` on an `R[N]`-module on which `R[M]` acts through `mapDomain ι`, as an
  `R[M]`-linear endomorphism.
* `MonoidAlgebra.lift_mapDomain`: `lift F ∘ mapDomain φ = lift (F ∘ φ)`.
* `MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain`: the ring isomorphism induced by a monoid
  isomorphism `e` is `mapDomain e`, with additive form
  `AddMonoidAlgebra.mapDomainRingEquiv_eq_mapDomain`.
* `MonoidAlgebra.domCongr_eq_mapDomainRingHom`: the algebra isomorphism induced by a monoid
  isomorphism `e` is `mapDomainRingHom` along `e`, with additive form
  `AddMonoidAlgebra.domCongr_eq_mapDomainRingHom`.
* `MonoidAlgebra.coeff_mul_mapDomainRingEquiv_inv_one`: for a commutative group `G`, the
  coefficient of the identity in `x * σ x` is the sum of the squares of the coefficients of `x`,
  where `σ` is the involution of `R[G]` induced by inversion.
* `AddMonoidAlgebra.comapSMul_eq_mapDomain`: the action of a group on `S[M]` through the
  exponents (`AddMonoidAlgebra.comapMulSemiringAction`) is `mapDomain` along its action on `M`,
  and `AddMonoidAlgebra.comapSMul_eq_self_iff`: an element is fixed by `g` exactly when its
  coefficients are constant along `g`.
* `MonoidAlgebra.map_mapDomain`, `MonoidAlgebra.mapRingHom_mapDomain`,
  `MonoidAlgebra.mapAlgHom_mapDomain` (and additive forms): coefficient maps commute with
  pushing the index domain forward along an arbitrary function.
-/

public section

namespace MonoidAlgebra

variable {R : Type*} [Semiring R] {M N O : Type*}

/-- Pushing the coefficients forward along the identity does nothing. -/
@[to_additive (attr := simp)
/-- Pushing the coefficients forward along the identity does nothing. -/]
theorem mapDomain_id (x : MonoidAlgebra R M) : mapDomain id x = x :=
  ext <| by rw [coeff_mapDomain, Finsupp.mapDomain_id]

/-- Pushing the coefficients forward along two maps in turn is pushing them forward along the
composite. -/
@[to_additive (attr := simp)
/-- Pushing the coefficients forward along two maps in turn is pushing them forward along the
composite. -/]
theorem mapDomain_mapDomain (f : M → N) (g : N → O) (x : MonoidAlgebra R M) :
    mapDomain g (mapDomain f x) = mapDomain (g ∘ f) x :=
  ext <| by rw [coeff_mapDomain, coeff_mapDomain, coeff_mapDomain, Finsupp.mapDomain_comp]

/-- Pushing the coefficients forward along a surjection is surjective. -/
@[to_additive
/-- Pushing the coefficients forward along a surjection is surjective. -/]
theorem mapDomain_surjective {f : M → N} (hf : Function.Surjective f) :
    Function.Surjective (mapDomain (R := R) f) := fun y ↦ by
  obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective hf y.coeff
  exact ⟨ofCoeff x, ext <| by rw [coeff_mapDomain, coeff_ofCoeff, hx]⟩

/-- The algebra map of monoid algebras induced by a surjective monoid homomorphism is
surjective. -/
@[to_additive (dont_translate := k R)
/-- The algebra map of additive monoid algebras induced by a surjective additive monoid
homomorphism is surjective. -/]
theorem mapDomainAlgHom_surjective {k : Type*} [CommSemiring k] [Algebra k R] [Monoid M]
    [Monoid N] {f : M →* N} (hf : Function.Surjective f) :
    Function.Surjective (mapDomainAlgHom k R f) := fun y ↦ by
  obtain ⟨x, hx⟩ := mapDomain_surjective (R := R) hf y
  exact ⟨x, by rw [mapDomainAlgHom_apply, hx]⟩

/-- The algebra map of monoid algebras induced by a monoid homomorphism `f` sends the basis
element `of m` to `of (f m)`. -/
theorem mapDomainAlgHom_of {k : Type*} [CommSemiring k] [Algebra k R] [Monoid M] [Monoid N]
    (f : M →* N) (m : M) : mapDomainAlgHom k R f (of R M m) = of R N (f m) := by
  simp

/-- The map on monoid algebras gives a scalar tower over the coefficient semiring. -/
theorem _root_.MonoidHom.isScalarTower_mapDomain {R M N : Type*} [Semiring R]
    [Monoid M] [Monoid N] (p : M →* N) :
    letI := (mapDomainRingHom R p).toModule
    IsScalarTower R (MonoidAlgebra R M) (MonoidAlgebra R N) := by
  let := (mapDomainRingHom R p).toModule
  exact ⟨fun c a b ↦ by simp [RingHom.toModule_smul, mapDomain_smul, smul_mul_assoc]⟩

section Submonoid

variable (k : Type*) [CommSemiring k] [Algebra k R] [Monoid M] [Monoid N] (f : M →* N)
  {S : Submonoid M} {S' : Submonoid N} (hf : S.map f ≤ S')

/-- The `k`-algebra map `R[S] → R[S']` of submonoid algebras induced by a monoid homomorphism `f`
carrying `S` into `S'`. -/
@[to_additive (dont_translate := k R)
/-- The `k`-algebra map `R[S] → R[S']` of additive submonoid algebras induced by an additive
monoid homomorphism `f` carrying `S` into `S'`. -/]
noncomputable def mapDomainSubmonoidAlgHom : MonoidAlgebra R S →ₐ[k] MonoidAlgebra R S' :=
  mapDomainAlgHom k R ((f.comp S.subtype).codRestrict S'
    fun s ↦ (Submonoid.map_le_iff_le_comap.mp hf) s.property)

/-- `mapDomainSubmonoidAlgHom` is the algebra map induced by `f` restricted to the submonoids. -/
@[to_additive (dont_translate := k R)
/-- `mapDomainAddSubmonoidAlgHom` is the algebra map induced by `f` restricted to the additive
submonoids. -/]
theorem mapDomainSubmonoidAlgHom_def :
    mapDomainSubmonoidAlgHom k f hf =
      mapDomainAlgHom k R ((f.comp S.subtype).codRestrict S'
        fun s ↦ (Submonoid.map_le_iff_le_comap.mp hf) s.property) := (rfl)

/-- `mapDomainSubmonoidAlgHom` sends a monomial to the monomial at the image index with the same
coefficient. -/
@[to_additive (dont_translate := k R) (attr := simp)
/-- `mapDomainAddSubmonoidAlgHom` sends a monomial to the monomial at the image index with the
same coefficient. -/]
theorem mapDomainSubmonoidAlgHom_single (s : S) (r : R) :
    mapDomainSubmonoidAlgHom k f hf (single s r) =
      single (⟨f s, (Submonoid.map_le_iff_le_comap.mp hf) s.property⟩ : S') r := by
  simp only [mapDomainSubmonoidAlgHom, mapDomainAlgHom_apply, mapDomain_single]
  -- The codomain restriction of the composed homomorphism packages exactly this subtype.
  rfl

end Submonoid

/-- For any map `f`, an element lies in the image of `mapDomain f` exactly when its support lies
in the range of `f`. -/
@[to_additive
/-- For any map `f`, an element lies in the image of `mapDomain f` exactly when its support lies
in the range of `f`. -/]
theorem mem_range_mapDomain_iff {f : M → N} (x : MonoidAlgebra R N) :
    x ∈ Set.range (mapDomain (R := R) f) ↔ ∀ n ∈ x.coeff.support, n ∈ Set.range f := by
  have hsupp : (∀ n ∈ x.coeff.support, n ∈ Set.range f) ↔ ∀ n ∉ Set.range f, x.coeff n = 0 :=
    forall_congr' fun n ↦ by rw [Finsupp.mem_support_iff, not_imp_comm]
  rw [hsupp, ← Finsupp.mem_range_mapDomain_iff' f x.coeff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.coeff, by rw [← hy, coeff_mapDomain]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  exact ⟨ofCoeff y, ext <| by rw [coeff_mapDomain, coeff_ofCoeff, hy]⟩

/-- Finitely many elements of a group algebra `R[G]` lie in the image of the group algebra of a
finitely generated subgroup of `G`. -/
@[to_additive
/-- Finitely many elements of a group algebra `R[G]` lie in the image of the group algebra of a
finitely generated subgroup of `G`. -/]
theorem exists_fg_forall_mem_range_mapDomain {G : Type*} [Group G]
    (s : Finset (MonoidAlgebra R G)) :
    ∃ H : Subgroup G, H.FG ∧ ∀ x ∈ s, x ∈ Set.range (mapDomain (R := R) H.subtype) := by
  classical
  refine ⟨.closure ↑(s.biUnion fun x ↦ x.coeff.support),
    (Subgroup.fg_iff _).mpr ⟨_, rfl, Finset.finite_toSet _⟩, fun x hx ↦ ?_⟩
  refine (mem_range_mapDomain_iff x).mpr fun g hg ↦ ?_
  exact ⟨⟨g, Subgroup.subset_closure (Finset.mem_biUnion.mpr ⟨x, hx, hg⟩)⟩, rfl⟩

/-- The image of `mapDomain f` commutes with the monomial `single n r` when every value of `f`
commutes with `n` and `r` is central. -/
@[to_additive (dont_translate := R) mapDomain_commute_single
/-- The image of `mapDomain f` commutes with the monomial `single n r` when every value of `f`
additively commutes with `n` and `r` is central. -/]
theorem mapDomain_commute_single [Mul N] {f : M → N} {n : N} {r : R} (hm : ∀ m, Commute (f m) n)
    (hr : ∀ s, Commute s r) (x : MonoidAlgebra R M) : Commute (mapDomain f x) (single n r) := by
  induction x using induction_linear with
  | zero => rw [mapDomain_zero]; exact Commute.zero_left _
  | add x y hx hy => rw [mapDomain_add]; exact hx.add_left hy
  | single m s => rw [mapDomain_single]; exact single_commute_single (hm m) (hr s)

section Commute

variable {S : Type*} [CommSemiring S]

/-- Over a commutative coefficient semiring, the image of `mapDomain f` is central when every
value of `f` is central: it is a sum of monomials `single (f m) s`, each central by
`MonoidAlgebra.single_commute`. -/
@[to_additive (dont_translate := S) mapDomain_commute
/-- Over a commutative coefficient semiring, the image of `mapDomain f` is central when every
value of `f` is additively central. -/]
theorem mapDomain_commute [Mul N] {f : M → N} (hf : ∀ m n, Commute (f m) n)
    (x : MonoidAlgebra S M) (y : MonoidAlgebra S N) : Commute (mapDomain f x) y := by
  induction x using induction_linear with
  | zero => rw [mapDomain_zero]; exact Commute.zero_left _
  | add x z hx hz => rw [mapDomain_add]; exact hx.add_left hz
  | single m s => rw [mapDomain_single]; exact single_commute (hf m) (Commute.all s) y

end Commute

section SingleSMul

variable [Monoid M] [Monoid N] (ι : M →* N) {n : N} (hn : ∀ m, Commute (ι m) n) (X : Type*)
  [AddCommMonoid X] [Module (MonoidAlgebra R N) X] [Module (MonoidAlgebra R M) X]
  (hact : ∀ (r : MonoidAlgebra R M) (x : X), r • x = mapDomain ι r • x)

/-- The action of `single n 1` on an `R[N]`-module `X`, as an `R[M]`-linear endomorphism, when `n`
commutes with the image of `ι : M →* N` and `R[M]` acts on `X` through `mapDomain ι`. -/
noncomputable def _root_.MonoidHom.singleSMulLinearMap : X →ₗ[MonoidAlgebra R M] X where
  toFun x := (single n 1 : MonoidAlgebra R N) • x
  map_add' := smul_add _
  map_smul' r x := by
    rw [RingHom.id_apply, hact, hact, ← mul_smul, ← mul_smul,
      (mapDomain_commute_single hn (fun _ ↦ Commute.one_right _) r).eq]

/-- `MonoidHom.singleSMulLinearMap` acts as `single n 1`. -/
@[simp]
theorem _root_.MonoidHom.singleSMulLinearMap_apply (x : X) :
    ι.singleSMulLinearMap hn X hact x = (single n 1 : MonoidAlgebra R N) • x :=
  (rfl)

end SingleSMul

/-- The algebra map out of `k[N]` induced by a monoid homomorphism `F : N →* A`, after the map
induced by `φ : M →* N`, is the algebra map induced by `F ∘ φ`. -/
@[simp]
theorem lift_mapDomain {k A : Type*} [CommSemiring k] [Monoid M] [Monoid N] [Semiring A]
    [Algebra k A] (F : N →* A) (φ : M →* N) (x : MonoidAlgebra k M) :
    lift k A N F (mapDomain φ x) = lift k A M (F.comp φ) x := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy]
  | single m r => simp [lift_single]

/-- Mapping coefficients along an additive monoid homomorphism commutes with pushing the domain
forward along an arbitrary function. -/
@[to_additive (dont_translate := R S)
/-- Mapping coefficients along an additive monoid homomorphism commutes with pushing the domain
forward along an arbitrary function. -/]
theorem map_mapDomain {S : Type*} [Semiring S] (g : R →+ S) (f : M → N)
    (x : MonoidAlgebra R M) : map g (mapDomain f x) = mapDomain f (map g x) :=
  ext <| (Finsupp.mapDomain_mapRange f x.coeff g g.map_zero g.map_add).symm

/-- Mapping coefficients along a ring homomorphism commutes with pushing the domain forward along
an arbitrary function. -/
@[to_additive (dont_translate := R S)
/-- Mapping coefficients along a ring homomorphism commutes with pushing the domain forward along
an arbitrary function. -/]
theorem mapRingHom_mapDomain {S : Type*} [Semiring S] [Monoid M] [Monoid N] (g : R →+* S)
    (f : M → N) (x : MonoidAlgebra R M) :
    mapRingHom N g (mapDomain f x) = mapDomain f (mapRingHom M g x) :=
  map_mapDomain (g : R →+ S) f x

/-- Mapping coefficients along a ring homomorphism commutes with the isomorphism of monoid algebras
induced by an isomorphism of monoids. -/
@[to_additive (dont_translate := A B)
/-- Mapping coefficients along a ring homomorphism commutes with the isomorphism of additive monoid
algebras induced by an isomorphism of additive monoids. -/]
theorem mapRingHom_domCongr {A B : Type*} [CommSemiring A] [CommSemiring B] [Monoid M] [Monoid N]
    (g : A →+* B) (e : M ≃* N) (x : MonoidAlgebra A M) :
    mapRingHom N g (domCongr A A e x) = domCongr B B e (mapRingHom M g x) := by
  ext n
  simp

/-- Mapping coefficients along an algebra homomorphism commutes with pushing the domain forward
along an arbitrary function. -/
@[to_additive (dont_translate := k A B)
/-- Mapping coefficients along an algebra homomorphism commutes with pushing the domain forward
along an arbitrary function. -/]
theorem mapAlgHom_mapDomain {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] [Monoid M] [Monoid N] (φ : A →ₐ[k] B) (f : M → N)
    (x : MonoidAlgebra A M) :
    mapAlgHom N φ (mapDomain f x) = mapDomain f (mapAlgHom M φ x) :=
  map_mapDomain (φ : A →+ B) f x

/-- The ring isomorphism induced by an isomorphism of monoids is `mapDomain` along it. -/
@[to_additive (dont_translate := R)
/-- The ring isomorphism induced by an isomorphism of additive monoids is `mapDomain` along it. -/]
theorem mapDomainRingEquiv_eq_mapDomain [Monoid M] [Monoid N] (e : M ≃* N)
    (x : MonoidAlgebra R M) : mapDomainRingEquiv R e x = mapDomain e x :=
  ext <| by
    rw [coeff_mapDomainRingEquiv, coeff_mapDomain, Finsupp.equivMapDomain_eq_mapDomain,
      MulEquiv.coe_toEquiv]

/-- The algebra isomorphism induced by an isomorphism of monoids is `mapDomainRingHom` along it. -/
@[to_additive (dont_translate := k R)
/-- The algebra isomorphism induced by an isomorphism of additive monoids is `mapDomainRingHom`
along it. -/]
theorem domCongr_eq_mapDomainRingHom {k : Type*} [CommSemiring k] [Algebra k R] [Monoid M]
    [Monoid N] (e : M ≃* N) (x : MonoidAlgebra R M) :
    domCongr k R e x = mapDomainRingHom R e.toMonoidHom x :=
  -- `mapDomainAlgHom k R e` and `mapDomainRingHom R e` are the same function by definition.
  DFunLike.congr_fun (domCongr_toAlgHom (R := k) (A := R) e) x

section Group

variable {R G : Type*} [Semiring R] [CommGroup G]

/-- The coefficient of the identity in `x * σ x`, where `σ x` is the image of `x` under the
involution induced by inversion, is the sum of the squares of the coefficients of `x`. -/
@[to_additive (dont_translate := R) coeff_mul_mapDomainRingEquiv_neg_zero
/-- The coefficient of zero in `x * σ x`, where `σ x` is the image of `x` under the involution
induced by negation, is the sum of the squares of the coefficients of `x`. -/]
theorem coeff_mul_mapDomainRingEquiv_inv_one (x : MonoidAlgebra R G) :
    (x * mapDomainRingEquiv R (MulEquiv.inv G) x).coeff 1 =
      ∑ g ∈ x.coeff.support, x.coeff g * x.coeff g := by
  simp [coeff_mul_apply_left, Finsupp.sum]

end Group

end MonoidAlgebra

namespace AddMonoidAlgebra

section ComapSMul

variable {S G M : Type*} [CommSemiring S] [Group G] [AddMonoid M] [DistribMulAction G M]

attribute [local instance] comapMulSemiringAction

/-- The action of a group on `S[M]` through the exponents (`comapMulSemiringAction`) is
`mapDomain` along its action on `M`. -/
theorem comapSMul_eq_mapDomain (g : G) (x : AddMonoidAlgebra S M) :
    g • x = mapDomain (g • ·) x := by
  induction x using induction_linear with
  | zero => rw [smul_zero, mapDomain_zero]
  | add x y hx hy => rw [smul_add, hx, hy, mapDomain_add]
  | single m r => rw [comapSMul_single, mapDomain_single]

/-- An element of `S[M]` is fixed by `g` acting through the exponents exactly when its
coefficients are constant along `g`: `[e^{g m}] x = [e^m] x`. -/
theorem comapSMul_eq_self_iff (g : G) (x : AddMonoidAlgebra S M) :
    g • x = x ↔ ∀ m : M, x.coeff (g • m) = x.coeff m := by
  refine ⟨fun h m ↦ ?_, fun h ↦ ext (Finsupp.ext fun m ↦ ?_)⟩
  · rw [← congr(($h).coeff (g • m)), coeff_comapSMul, inv_smul_smul]
  · rw [coeff_comapSMul, ← h, smul_inv_smul]

end ComapSMul

end AddMonoidAlgebra
