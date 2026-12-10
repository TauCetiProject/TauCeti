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
inverse system of group algebras uses. Also: the image of `mapDomain f` commutes with a monomial
`single n r` as soon as every `f m` commutes with `n` and `r` is central, so on an `R[N]`-module on
which `R[M]` acts through `mapDomain ι` for `ι : M →* N`, the action of `single n 1` is
`R[M]`-linear when `n` commutes with the image of `ι`; and the algebra map `lift F` out of `k[N]`
induced by a monoid homomorphism `F` restricts along `mapDomain φ` to `lift` of the composite
`F ∘ φ`.

## Main results

* `MonoidAlgebra.mapDomain_id`, `MonoidAlgebra.mapDomain_mapDomain`: the functor laws, with
  additive forms `AddMonoidAlgebra.mapDomain_id` and `AddMonoidAlgebra.mapDomain_mapDomain`.
* `MonoidAlgebra.mapDomain_surjective`: the map induced by a surjection is surjective, with
  additive form `AddMonoidAlgebra.mapDomain_surjective`; likewise for the bundled algebra map,
  `MonoidAlgebra.mapDomainAlgHom_surjective` and `AddMonoidAlgebra.mapDomainAlgHom_surjective`.
* `MonoidAlgebra.mapDomainAlgHom_of`: the bundled algebra map sends `of m` to `of (f m)`.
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
* `MonoidAlgebra.mapDomain_commute_mapDomain`: over a commutative coefficient semiring, the images
  of `mapDomain f` and `mapDomain g` commute when the values of `f` and `g` do, with additive form
  `AddMonoidAlgebra.mapDomain_commute_mapDomain`.
* `MonoidAlgebra.coeff_noncommProd_mapDomain_mulSingle`: the coefficient of a commuting product of
  pushforwards along `Pi.mulSingle` over a finite set `s` is the product of the coordinate
  coefficients when the coordinates outside `s` are `1`, and `0` otherwise.
* `MonoidHom.singleSMulLinearMap`: for `ι : M →* N` and `n` commuting with the image of `ι`, the
  action of `single n 1` on an `R[N]`-module on which `R[M]` acts through `mapDomain ι`, as an
  `R[M]`-linear endomorphism.
* `MonoidAlgebra.lift_mapDomain`: `lift F ∘ mapDomain φ = lift (F ∘ φ)`.
* `MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain`: the ring isomorphism induced by a monoid
  isomorphism `e` is `mapDomain e`, with additive form
  `AddMonoidAlgebra.mapDomainRingEquiv_eq_mapDomain`.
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

/-- Over a commutative coefficient semiring, the images of `mapDomain f` and `mapDomain g`
commute when every value of `f` commutes with every value of `g`. -/
@[to_additive (dont_translate := S) mapDomain_commute_mapDomain
/-- Over a commutative coefficient semiring, the images of `mapDomain f` and `mapDomain g`
commute when every value of `f` additively commutes with every value of `g`. -/]
theorem mapDomain_commute_mapDomain [Mul N] {M' : Type*} {f : M → N} {g : M' → N}
    (hfg : ∀ m m', Commute (f m) (g m')) (x : MonoidAlgebra S M) (y : MonoidAlgebra S M') :
    Commute (mapDomain f x) (mapDomain g y) := by
  induction y using induction_linear with
  | zero => rw [mapDomain_zero]; exact Commute.zero_right _
  | add y z hy hz => rw [mapDomain_add]; exact hy.add_right hz
  | single m s =>
    rw [mapDomain_single]
    exact mapDomain_commute_single (fun _ ↦ hfg _ m) (fun _ ↦ Commute.all _ _) x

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

section PiMulSingle

variable {S ι : Type*} [CommSemiring S] [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]

/-- If `z` is supported where the `a`-th coordinate is `1`, the coefficient of
`mapDomain (Pi.mulSingle a) y * z` at `g` is `y (g a)` times the coefficient of `z` at `g` with its
`a`-th coordinate replaced by `1`. -/
theorem coeff_mapDomain_mulSingle_mul (a : ι) (y : MonoidAlgebra R (G a))
    (z : MonoidAlgebra R (∀ i, G i)) (hz : ∀ g, z.coeff g ≠ 0 → g a = 1) (g : ∀ i, G i) :
    (mapDomain (Pi.mulSingle a) y * z).coeff g =
      y.coeff (g a) * z.coeff (Function.update g a 1) := by
  classical
  rw [coeff_mul_apply_left, mapDomain, coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  rw [Finsupp.sum, Finset.sum_eq_single (g a)]
  · congr 2
    ext j
    rcases eq_or_ne j a with rfl | hj
    · simp
    · simp [hj]
  · intro h _ hh
    have : z.coeff ((Pi.mulSingle a h)⁻¹ * g) = 0 := by
      by_contra hne
      have := hz _ hne
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same] at this
      exact hh (inv_mul_eq_one.mp this)
    simp [this]
  · intro hg
    simp [Finsupp.notMem_support_iff.mp hg]

open scoped Classical in
/-- The coefficient of a commuting product of pushforwards along `Pi.mulSingle` over a finite set
`s` is the product of the coordinate coefficients, when all coordinates outside `s` are `1`. -/
theorem coeff_noncommProd_mapDomain_mulSingle (s : Finset ι) (x : ∀ i, MonoidAlgebra S (G i))
    (h : (s : Set ι).Pairwise (Function.onFun Commute fun i ↦ mapDomain (Pi.mulSingle i) (x i)))
    (g : ∀ i, G i) :
    (s.noncommProd (fun i ↦ mapDomain (Pi.mulSingle i) (x i)) h).coeff g =
      if ∀ j ∉ s, g j = 1 then ∏ i ∈ s, (x i).coeff (g i) else 0 := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.noncommProd_empty, one_def, coeff_single, Finsupp.single_apply]
    by_cases hg : ∀ j, g j = 1
    · simp [show (1 : ∀ i, G i) = g from funext fun j ↦ (hg j).symm, hg]
    · simp [show (1 : ∀ i, G i) ≠ g from fun e ↦ hg fun j ↦ by rw [← e]; rfl, hg]
  | insert a s ha ih =>
    -- The product over `s` is supported on tuples whose `a`-th coordinate is `1`.
    have hsupp (g' : ∀ i, G i) (hg' : (s.noncommProd _ (h.mono (by simp))).coeff g' ≠ 0) :
        g' a = 1 := by
      rw [ih] at hg'
      exact by_contra fun hne ↦ hg' (ite_eq_right_of_eq_false _ _ (eq_false fun hc ↦ hne (hc a ha)))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      coeff_mapDomain_mulSingle_mul a (x a) _ hsupp, ih, Finset.prod_insert ha]
    have hs : ∏ i ∈ s, (x i).coeff (Function.update g a 1 i) = ∏ i ∈ s, (x i).coeff (g i) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
    have hiff : (∀ j ∉ s, Function.update g a 1 j = 1) ↔ ∀ j ∉ insert a s, g j = 1 := by
      refine ⟨fun h' j hj ↦ ?_, fun h' j hj ↦ ?_⟩
      · have hja : j ≠ a := fun e ↦ hj (e ▸ Finset.mem_insert_self _ _)
        simpa [Function.update_of_ne hja] using h' j fun hs' ↦ hj (Finset.mem_insert_of_mem hs')
      · rcases eq_or_ne j a with rfl | hja
        · simp
        · rw [Function.update_of_ne hja]
          exact h' j (by simp [hja, hj])
    simp only [hiff, hs, mul_ite, mul_zero]

end PiMulSingle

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
