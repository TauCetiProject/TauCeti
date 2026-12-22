/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commute.Hom
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations

/-!
# Homomorphisms out of a product of monoids, and products of isomorphisms

A product of two monoids is their coproduct in commutative monoids: a homomorphism
`M × N →* P` with `P` commutative is the same data as a pair of homomorphisms `M →* P` and
`N →* P`, recovered by restricting along the two inclusions. Mathlib has the two directions
separately, as `MonoidHom.coprod` and composition with `MonoidHom.inl` and `MonoidHom.inr`,
together with the fact that they are mutually inverse; this file packages them as the
corresponding equivalence.

For a homomorphism `f : M × N →* P` into a group, the triangular map
`(m, n) ↦ (m, f (m, n))` is surjective exactly when its second component on `{1} × N` is
surjective. The additive version gives the same criterion for additive homomorphisms, without
any scalar or topological assumptions. For a homomorphism `f : M →* P` into a commutative group,
the kernel of `(m, p) ↦ f m * p` is the graph of `m ↦ (f m)⁻¹`, so it is isomorphic to `M`, and
more generally its fibre over `p` is the graph of `m ↦ p / f m`. A homomorphism out of `M` that
kills the second factor of a splitting `M ≃* N × P` only sees the first factor.

The file also records the value and the inverse of a product `MulEquiv.prodCongr` of two
multiplicative isomorphisms, which Mathlib states only for the underlying `Equiv.prodCongr`, the
fact that a product of automorphisms of order dividing `m` has order dividing `m`, and
recognizes a commutative monoid with projections and inclusions satisfying the biproduct
identities as the product of the two factors.

## Main definitions

* `MonoidHom.coprodEquiv`: the multiplicative equivalence `((M →* P) × (N →* P)) ≃* (M × N →* P)`
  for `P` a commutative monoid.
* `MonoidHom.mkerCoprodIdEquiv`: for `f : M →* P` into a commutative group, the isomorphism
  `m ↦ (m, (f m)⁻¹)` from `M` onto the kernel of `(m, p) ↦ f m * p`.
* `MulEquiv.ofProdCoprod`: the multiplicative equivalence `P ≃* A × B` determined by
  projections `P →* A`, `P →* B` and inclusions `A →* P`, `B →* P` satisfying the biproduct
  identities.

## Main results

* `MonoidHom.surjective_fst_prod_iff`: the triangular map `(m, n) ↦ (m, f (m, n))` is surjective
  if and only if `f.comp (MonoidHom.inr M N)` is.
* `MonoidHom.preimage_coprod_id_singleton`: the fibre of `(m, p) ↦ f m * p` over `p` is the graph
  of `m ↦ p / f m`.
* `MonoidHom.commute_apply_mk_one_apply_one_mk`: a homomorphism out of `M × N` sends the two
  factors to commuting elements.
* `MonoidHom.apply_mk_one_mul_apply_one_mk`: a homomorphism out of `M × N` sends `(m, n)` to
  the product of its values on `(m, 1)` and `(1, n)`.
* `MonoidHom.apply_one_mk_mul`: a homomorphism out of `M × N` is multiplicative on `{1} × N`.
* `MonoidHom.apply_mk_one_of_comp_inl_eq_id`,
  `MonoidHom.apply_eq_mul_apply_one_mk_of_comp_inl_eq_id`,
  `MonoidHom.commute_apply_one_mk_of_comp_inl_eq_id`: a homomorphism `f : M × N →* M` that is the
  identity on `M` sends `(m, 1)` to `m` and `(m, n)` to `m * f (1, n)`, and sends the second
  factor to elements commuting with all of `M`.
* `MonoidHom.apply_apply_one_mk_eq_one_of_comp_eq_comp_fst`: if `g.comp f = g.comp (fst M N)`,
  then `g` kills `f (1, n)`.
* `MonoidHom.apply_mk_one_apply_one_mk`: for an action `f : M × N →* MulAut G`, acting by `(1, n)`
  and then by `(m, 1)` is acting by `(m, n)`.
* `MonoidHom.apply_eq_apply_symm_fst_of_forall`: a homomorphism killing the second factor of a
  splitting `e : M ≃* N × P` only depends on the first component of `e x`.
* `MulEquiv.prodCongr_apply`, `MulEquiv.prodCongr_symm`: the product of two isomorphisms acts
  componentwise, and its inverse is the product of the inverses.
* `MulEquiv.iterate_prodCongr_eq_id`: the product of two automorphisms of order dividing `m` has
  order dividing `m`.
* `powMonoidHom_prod`, `nsmulAddMonoidHom_prod`: the `n`-th power / multiplication-by-`n` map on
  a product of commutative monoids is the product of those maps on the factors.
* `Subgroup.range_powMonoidHom_prod`, `AddSubgroup.range_nsmulAddMonoidHom_prod`: the subgroup of
  `n`-th powers / `n`-multiples in a product is the product of those subgroups on the factors.
-/

public section

namespace MonoidHom

section CoprodEquiv

variable {M N P : Type*} [MulOneClass M] [MulOneClass N] [CommMonoid P]

/-- Homomorphisms from a product of two monoids to a commutative monoid `P` are pairs of
homomorphisms out of the factors: the forward map is `MonoidHom.coprod` and the inverse
restricts along `MonoidHom.inl` and `MonoidHom.inr`. -/
@[to_additive /-- Homomorphisms from a product of two additive monoids to a commutative
additive monoid `P` are pairs of homomorphisms out of the factors: the forward map is
`AddMonoidHom.coprod` and the inverse restricts along `AddMonoidHom.inl` and
`AddMonoidHom.inr`. -/]
def coprodEquiv : ((M →* P) × (N →* P)) ≃* (M × N →* P) where
  toFun f := f.1.coprod f.2
  invFun f := (f.comp (inl M N), f.comp (inr M N))
  left_inv f := by ext x <;> simp
  right_inv f := coprod_unique f
  map_mul' f g := by ext x; simp [mul_mul_mul_comm]

@[to_additive (attr := simp) /-- The homomorphism attached to a pair of homomorphisms out of the
factors is their coproduct. -/]
theorem coprodEquiv_apply (f : (M →* P) × (N →* P)) (x : M × N) :
    coprodEquiv f x = f.1 x.1 * f.2 x.2 := (rfl)

@[to_additive (attr := simp) /-- The pair of homomorphisms attached to a homomorphism out of a
product restricts it along the two inclusions. -/]
theorem coprodEquiv_symm_apply (f : M × N →* P) :
    coprodEquiv.symm f = (f.comp (inl M N), f.comp (inr M N)) := (rfl)

end CoprodEquiv

variable {M N P : Type*} [MulOneClass M] [MulOneClass N] [Group P]

/-- The triangular map `(m, n) ↦ (m, f (m, n))` is surjective if and only if the restriction
of `f` to `{1} × N` is surjective. Neither factor of the domain needs inverses. -/
@[to_additive (attr := simp) surjective_fst_prod_iff
/-- The triangular map `(m, n) ↦ (m, f (m, n))` is surjective
if and only if the restriction of `f` to `{0} × N` is surjective. Neither factor of the domain
needs additive inverses. -/]
theorem surjective_fst_prod_iff (f : M × N →* P) :
    Function.Surjective ((fst M N).prod f) ↔ Function.Surjective (f.comp (inr M N)) := by
  refine ⟨fun h p ↦ ?_, fun h ⟨m, p⟩ ↦ ?_⟩
  · obtain ⟨⟨m, n⟩, hmn⟩ := h (1, p)
    obtain ⟨rfl, rfl⟩ : m = 1 ∧ f (m, n) = p := by simpa using hmn
    exact ⟨n, by simp⟩
  · obtain ⟨n, hn⟩ := h ((f (m, 1))⁻¹ * p)
    exact ⟨(m, n), by simpa [eq_inv_mul_iff_mul_eq, ← map_mul] using hn⟩

section ProductAction

variable {M N : Type*} [MulOneClass M] [MulOneClass N]

/-- A homomorphism out of a product sends the two factors to commuting elements. -/
@[to_additive /-- An additive homomorphism out of a product sends the two factors to additively
commuting elements. -/]
theorem commute_apply_mk_one_apply_one_mk {P : Type*} [MulOneClass P] (f : M × N →* P) (m : M)
    (n : N) : Commute (f (m, 1)) (f (1, n)) :=
  (commute_inl_inr m n).map f

/-- A homomorphism out of a product sends `(m, n)` to the product of its values on `(m, 1)` and
`(1, n)`. -/
@[to_additive /-- An additive homomorphism out of a product sends `(m, n)` to the sum of its
values on `(m, 0)` and `(0, n)`. -/]
theorem apply_mk_one_mul_apply_one_mk {P : Type*} [MulOneClass P] (f : M × N →* P) (m : M)
    (n : N) : f (m, 1) * f (1, n) = f (m, n) := by
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- A homomorphism out of a product is multiplicative on the second factor: it sends
`(1, a * b)` to the product of its values on `(1, a)` and `(1, b)`. -/
@[to_additive /-- An additive homomorphism out of a product is additive on the second factor: it
sends `(0, a + b)` to the sum of its values on `(0, a)` and `(0, b)`. -/]
theorem apply_one_mk_mul {P : Type*} [MulOneClass P] (f : M × N →* P) (a b : N) :
    f (1, a * b) = f (1, a) * f (1, b) :=
  map_mul (f.comp (inr M N)) a b

/-- A homomorphism `f : M × N →* M` that is the identity on the first factor sends `(m, 1)`
to `m`. -/
@[to_additive /-- An additive homomorphism `f : M × N →+ M` that is the identity on the first
factor sends `(m, 0)` to `m`. -/]
theorem apply_mk_one_of_comp_inl_eq_id {f : M × N →* M} (hf : f.comp (inl M N) = id M) (m : M) :
    f (m, 1) = m :=
  DFunLike.congr_fun hf m

/-- A homomorphism `f : M × N →* M` that is the identity on the first factor sends `(m, n)` to
`m * f (1, n)`. -/
@[to_additive /-- An additive homomorphism `f : M × N →+ M` that is the identity on the first
factor sends `(m, n)` to `m + f (0, n)`. -/]
theorem apply_eq_mul_apply_one_mk_of_comp_inl_eq_id {f : M × N →* M}
    (hf : f.comp (inl M N) = id M) (m : M) (n : N) : f (m, n) = m * f (1, n) := by
  rw [← f.apply_mk_one_mul_apply_one_mk, apply_mk_one_of_comp_inl_eq_id hf]

/-- A homomorphism `f : M × N →* M` that is the identity on the first factor sends the second
factor into the centralizer of `M`: `f (1, n)` commutes with every `m`. -/
@[to_additive /-- An additive homomorphism `f : M × N →+ M` that is the identity on the first
factor sends the second factor into the additive centralizer of `M`: `f (0, n)` additively
commutes with every `m`. -/]
theorem commute_apply_one_mk_of_comp_inl_eq_id {f : M × N →* M} (hf : f.comp (inl M N) = id M)
    (m : M) (n : N) : Commute m (f (1, n)) := by
  simpa only [apply_mk_one_of_comp_inl_eq_id hf m] using f.commute_apply_mk_one_apply_one_mk m n

/-- If `f : M × N →* M` agrees with the first projection after composing with `g : M →* P`, then
`g` kills the image of the second factor: `g (f (1, n)) = 1`. -/
@[to_additive /-- If `f : M × N →+ M` agrees with the first projection after composing with
`g : M →+ P`, then `g` kills the image of the second factor: `g (f (0, n)) = 0`. -/]
theorem apply_apply_one_mk_eq_one_of_comp_eq_comp_fst {P : Type*} [MulOneClass P]
    {f : M × N →* M} {g : M →* P} (h : g.comp f = g.comp (fst M N)) (n : N) :
    g (f (1, n)) = 1 := by
  simpa only [comp_apply, coe_fst, map_one] using DFunLike.congr_fun h (1, n)

/-- For an action `f : M × N →* MulAut G` of a product, acting by `(1, n)` and then by `(m, 1)`
is acting by `(m, n)`. -/
@[simp]
theorem apply_mk_one_apply_one_mk {G : Type*} [Mul G] (f : M × N →* MulAut G) (m : M) (n : N)
    (x : G) : f (m, 1) (f (1, n) x) = f (m, n) x := by
  rw [← MulAut.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

end ProductAction

section MkerCoprodId

variable {M P : Type*} [MulOneClass M] [CommGroup P]

/-- For a homomorphism `f : M →* P` into a commutative group, `m ↦ (m, (f m)⁻¹)` is an
isomorphism from `M` onto the kernel of `(m, p) ↦ f m * p`, with inverse the first projection. -/
@[to_additive /-- For an additive homomorphism `f : M →+ P` into an additive commutative group,
`m ↦ (m, -f m)` is an isomorphism from `M` onto the kernel of `(m, p) ↦ f m + p`, with inverse
the first projection. -/]
def mkerCoprodIdEquiv (f : M →* P) : M ≃* mker (f.coprod (MonoidHom.id P)) where
  toFun m := ⟨(m, (f m)⁻¹), by simp⟩
  invFun x := (x : M × P).1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (inv_eq_of_mul_eq_one_right (mem_mker.1 x.property)))
  map_mul' m m' := Subtype.ext (Prod.ext rfl (by simp [mul_comm]))

@[to_additive (attr := simp)]
theorem coe_mkerCoprodIdEquiv_apply (f : M →* P) (m : M) :
    (mkerCoprodIdEquiv f m : M × P) = (m, (f m)⁻¹) := (rfl)

@[to_additive (attr := simp)]
theorem mkerCoprodIdEquiv_symm_apply (f : M →* P) (x : mker (f.coprod (MonoidHom.id P))) :
    (mkerCoprodIdEquiv f).symm x = (x : M × P).1 := (rfl)

/-- For a homomorphism `f : M →* P` into a commutative group, the fibre of `(m, q) ↦ f m * q` over
`p` is the graph of `m ↦ p / f m`. -/
@[to_additive /-- For an additive homomorphism `f : M →+ P` into an additive commutative group, the
fibre of `(m, q) ↦ f m + q` over `p` is the graph of `m ↦ p - f m`. -/]
theorem preimage_coprod_id_singleton (f : M →* P) (p : P) :
    f.coprod (MonoidHom.id P) ⁻¹' {p} = Set.range fun m => (m, p / f m) := by
  ext ⟨m, q⟩
  simp only [Set.mem_preimage, coprod_apply, id_apply, Set.mem_singleton_iff, Set.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro rfl
    exact ⟨m, rfl, mul_div_cancel_left _ _⟩
  · rintro ⟨m', rfl, rfl⟩
    exact mul_div_cancel _ _

end MkerCoprodId

/-- If `e : M ≃* N × P` splits `M` and a homomorphism `f` kills the second factor of `e`, then
`f x` only depends on the first component of `e x`. -/
@[to_additive /-- If `e : M ≃+ N × P` splits `M` and an additive homomorphism `f` kills the second
factor of `e`, then `f x` only depends on the first component of `e x`. -/]
theorem apply_eq_apply_symm_fst_of_forall {M N P Q : Type*} [MulOneClass M] [MulOneClass N]
    [MulOneClass P] [MulOneClass Q] (e : M ≃* N × P) (f : M →* Q)
    (hf : ∀ p, f (e.symm (1, p)) = 1) (x : M) : f x = f (e.symm ((e x).1, 1)) := by
  have hx : x = e.symm ((e x).1, 1) * e.symm (1, (e x).2) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, MulEquiv.symm_apply_apply]
  conv_lhs => rw [hx, map_mul, hf, mul_one]

end MonoidHom

namespace MulEquiv

variable {M N M' N' : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass M'] [MulOneClass N']

/-- The product of two multiplicative isomorphisms acts componentwise. -/
@[to_additive (attr := simp) prodCongr_apply
/-- The product of two additive isomorphisms acts componentwise. -/]
theorem prodCongr_apply (f : M ≃* M') (g : N ≃* N') (x : M × N) :
    f.prodCongr g x = (f x.1, g x.2) := (rfl)

/-- The inverse of a product of two multiplicative isomorphisms is the product of the inverses. -/
@[to_additive (attr := simp) prodCongr_symm
/-- The inverse of a product of two additive isomorphisms is the product of the inverses. -/]
theorem prodCongr_symm (f : M ≃* M') (g : N ≃* N') :
    (f.prodCongr g).symm = f.symm.prodCongr g.symm := (rfl)

/-- If the automorphisms `f` and `g` have order dividing `m`, so does their product `f × g`. -/
@[to_additive iterate_prodCongr_eq_id
/-- If the additive automorphisms `f` and `g` have order dividing `m`, so does their product
`f × g`. -/]
theorem iterate_prodCongr_eq_id {f : M ≃* M} {g : N ≃* N} {m : ℕ} (hf : (⇑f)^[m] = id)
    (hg : (⇑g)^[m] = id) : (⇑(f.prodCongr g))^[m] = id :=
  (Prod.map_iterate f g m).trans (by rw [hf, hg, Prod.map_id])

section ofProdCoprod

variable {P A B : Type*} [CommMonoid P] [MulOneClass A] [MulOneClass B]
  (fst : P →* A) (snd : P →* B) (inl : A →* P) (inr : B →* P)
  (h : (inl.coprod inr).comp (fst.prod snd) = MonoidHom.id P)
  (fst_inl : fst.comp inl = MonoidHom.id A) (fst_inr : fst.comp inr = 1)
  (snd_inl : snd.comp inl = 1) (snd_inr : snd.comp inr = MonoidHom.id B)

/-- A commutative monoid `P` with projections `fst : P →* A`, `snd : P →* B` and inclusions
`inl : A →* P`, `inr : B →* P` satisfying the biproduct identities is the product `A × B`: the
forward map is `fst.prod snd` and the inverse is `inl.coprod inr`. -/
@[to_additive ofProdCoprod
/-- An additive commutative monoid `P` with projections `fst : P →+ A`,
`snd : P →+ B` and inclusions `inl : A →+ P`, `inr : B →+ P` satisfying the biproduct identities
is the product `A × B`: the forward map is `fst.prod snd` and the inverse is
`inl.coprod inr`. -/]
def ofProdCoprod : P ≃* A × B where
  toFun := fst.prod snd
  invFun := inl.coprod inr
  map_mul' := map_mul _
  left_inv x := DFunLike.congr_fun h x
  right_inv := fun ⟨x, y⟩ => by
    apply Prod.ext
    · simpa using congrArg₂ (· * ·)
        (DFunLike.congr_fun fst_inl x) (DFunLike.congr_fun fst_inr y)
    · simpa using congrArg₂ (· * ·)
        (DFunLike.congr_fun snd_inl x) (DFunLike.congr_fun snd_inr y)

/-- The equivalence `MulEquiv.ofProdCoprod` is given by the two projections. -/
@[to_additive (attr := simp) ofProdCoprod_apply
/-- The equivalence `AddEquiv.ofProdCoprod` is given by the two projections. -/]
theorem ofProdCoprod_apply (x : P) :
    ofProdCoprod fst snd inl inr h fst_inl fst_inr snd_inl snd_inr x = (fst x, snd x) := (rfl)

/-- The inverse of `MulEquiv.ofProdCoprod` multiplies the two inclusions. -/
@[to_additive (attr := simp) ofProdCoprod_symm_apply
/-- The inverse of `AddEquiv.ofProdCoprod` adds the two inclusions. -/]
theorem ofProdCoprod_symm_apply (x : A × B) :
    (ofProdCoprod fst snd inl inr h fst_inl fst_inr snd_inl snd_inr).symm x =
      inl x.1 * inr x.2 := (rfl)

end ofProdCoprod

section

variable {X Y P A B : Type*} [One X] [One Y] [CommGroup P] [Group A] [Group B]
  {p : X × Y → P} {a : X → A} {b : Y → B}
  (hp : Subgroup.closure (Set.range p) = ⊤)
  (ha : Subgroup.closure (Set.range a) = ⊤) (hb : Subgroup.closure (Set.range b) = ⊤)
  (h : ∀ z, p z = p (z.1, 1) * p (1, z.2))
  (fst : P →* A) (snd : P →* B) (inl : A →* P) (inr : B →* P)
  (hfst : ∀ z, fst (p z) = a z.1) (hsnd : ∀ z, snd (p z) = b z.2)
  (hinl : ∀ x, inl (a x) = p (x, 1)) (hinr : ∀ y, inr (b y) = p (1, y))

/-- The identities of `MulEquiv.ofProdCoprod` can be checked on generating families
indexed by `X`, `Y`, and `X × Y`, using the decomposition into components padded by `1`. -/
@[to_additive ofProdCoprodOfGenerators
/-- The identities of `AddEquiv.ofProdCoprod` can be checked on generating families
indexed by `X`, `Y`, and `X × Y`, using the decomposition into components padded by `0`. -/]
def ofProdCoprodOfGenerators : P ≃* A × B :=
  have hpone : p (1, 1) = 1 :=
    left_eq_mul.mp (h (1, 1))
  have hza : a 1 = 1 := by rw [← hfst (1, 1), hpone, map_one]
  have hzb : b 1 = 1 := by rw [← hsnd (1, 1), hpone, map_one]
  ofProdCoprod fst snd inl inr
    (MonoidHom.eq_of_eqOn_dense hp (by
      rintro _ ⟨z, rfl⟩
      simpa only [MonoidHom.comp_apply, MonoidHom.coprod_apply, MonoidHom.prod_apply,
        MonoidHom.id_apply, hfst, hsnd, hinl, hinr] using (h z).symm))
    (MonoidHom.eq_of_eqOn_dense ha (by rintro _ ⟨x, rfl⟩; simp [hinl, hfst]))
    (MonoidHom.eq_of_eqOn_dense hb (by rintro _ ⟨y, rfl⟩; simp [hinr, hfst, hza]))
    (MonoidHom.eq_of_eqOn_dense ha (by rintro _ ⟨x, rfl⟩; simp [hinl, hsnd, hzb]))
    (MonoidHom.eq_of_eqOn_dense hb (by rintro _ ⟨y, rfl⟩; simp [hinr, hsnd]))

/-- The forward equivalence `ofProdCoprodOfGenerators` is given by the two projections. -/
@[to_additive (attr := simp) ofProdCoprodOfGenerators_apply]
theorem ofProdCoprodOfGenerators_apply (z : P) :
    ofProdCoprodOfGenerators hp ha hb h fst snd inl inr hfst hsnd hinl hinr z =
      (fst z, snd z) := (rfl)

/-- The inverse equivalence `ofProdCoprodOfGenerators` multiplies the two inclusions. -/
@[to_additive (attr := simp) ofProdCoprodOfGenerators_symm_apply
/-- The inverse equivalence `ofProdCoprodOfGenerators` adds the two inclusions. -/]
theorem ofProdCoprodOfGenerators_symm_apply (z : A × B) :
    (ofProdCoprodOfGenerators hp ha hb h fst snd inl inr hfst hsnd hinl hinr).symm z =
      inl z.1 * inr z.2 := (rfl)

end

end MulEquiv

/-- The `n`-th power map on a product of commutative monoids is the product of the `n`-th power
maps on the factors. -/
@[to_additive nsmulAddMonoidHom_prod
/-- Multiplication by `n` on a product of commutative additive monoids is the product of
multiplication by `n` on the factors. -/]
theorem powMonoidHom_prod {A B : Type*} [CommMonoid A] [CommMonoid B] (n : ℕ) :
    (powMonoidHom n : A × B →* A × B) = (powMonoidHom n).prodMap (powMonoidHom n) := by
  ext x <;> simp

namespace Subgroup

/-- The subgroup of `n`-th powers in a product is the product of the subgroups of `n`-th
powers. -/
@[to_additive range_nsmulAddMonoidHom_prod
  /-- The subgroup of `n`-multiples in a product is the product of the subgroups of
  `n`-multiples. -/]
theorem range_powMonoidHom_prod {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    (powMonoidHom n : A × B →* A × B).range =
      (powMonoidHom n : A →* A).range.prod (powMonoidHom n : B →* B).range := by
  rw [powMonoidHom_prod, MonoidHom.range_prodMap]

end Subgroup
