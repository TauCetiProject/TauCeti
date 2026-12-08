/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# The matching map of two constraints and its sign

Let `a : U → V` and `b : S → V` be linear maps. The **matching map** of `a` and `b`
(`LinearMap.matchingMap a b`) is

`U × V × S → V × V`, `(u, v, s) ↦ (a u - v, v - b s)`.

It compares a point `v` of `V` with a point of `U` and a point of `S` through the two constraints
`a u = v` and `v = b s`, in this order. Its kernel is the set of triples with `a u = v = b s`
(`LinearMap.mem_ker_matchingMap_iff`), equivalent to the kernel of `a.coprod b : U × S → V`
through `(u, v, s) ↦ (u, -s)` (`LinearMap.kerMatchingMapEquiv`), and its range consists of the
pairs whose sum lies in the range of `a.coprod b` (`LinearMap.mem_range_matchingMap_iff`). So it
is injective, surjective or an isomorphism exactly when `a.coprod b` is
(`LinearMap.injective_matchingMap_iff`, `LinearMap.surjective_matchingMap_iff`,
`LinearMap.bijective_matchingMap_iff`). For the inclusions of two submodules `p` and `q` of `V`,
the kernel is `p ⊓ q` (`Submodule.kerMatchingMapEquiv`), the range is the pairs whose sum lies in
`p ⊔ q`, and the matching map is injective, surjective or an isomorphism exactly when `p` and `q`
are disjoint, codisjoint or complementary (`Submodule.bijective_matchingMap_iff`).

Over a linearly ordered field, for orientations of finite-dimensional `U`, `S` and `V`, of
dimensions `k`, `l` and `k + l`, the sign of the matching
map, from the product orientation `[U][V][S]` to `[V][V]`, is `(-1) ^ (k l)` times the sign of
`a.coprod b`, from `[U][S]` to `[V]` (`Orientation.linearMapSign_matchingMap`). When `V` is
even-dimensional, `k l` has the parity of `k`, so the sign is `(-1) ^ k` times that of
`a.coprod b` (`Orientation.linearMapSign_matchingMap_of_even`).

This is the linear algebra of the constant-core face of the Morse inverse family of the
Piunikhin–Salamon–Schwarz maps. There a constant map at a critical point `p` of a Morse function
on a symplectic manifold of dimension `2n` meets the unstable manifold of `p` at one pole and the
stable manifold of `p` at the other. The linearized constraints are the matching map of the
inclusions of the unstable tangent space `U = T_p W^u(p)`, of dimension `k = ind(p)`, and the
stable tangent space `S = T_p W^s(p)` into `V = T_p X`. Its kernel is `U ⊓ S`, and it is an
isomorphism exactly when `U` and `S` are complementary, the transversality of `W^u(p)` and
`W^s(p)` that makes the constant core an isolated, regular solution. Then, when `V` is
oriented as `[U][S]`, the matching map of the constant core has sign `(-1) ^ k`, in every index `k`.
The stable-first orientation `[S][U]` of `V` differs from `[U][S]` by the same sign `(-1) ^ (k l)`
(`Orientation.map_prodComm_prod`).

## Main definitions

* `LinearMap.matchingMap a b`: the map `(u, v, s) ↦ (a u - v, v - b s)`.
* `LinearMap.kerMatchingMapEquiv`: the kernel of the matching map is that of `a.coprod b`.
* `Submodule.kerMatchingMapEquiv`: for two submodules `p` and `q`, it is `p ⊓ q`.

## Main results

* `LinearMap.mem_range_matchingMap_iff`: the range of the matching map is the pairs whose sum lies
  in the range of `a.coprod b`, and in `p ⊔ q` for two submodules
  (`Submodule.mem_range_matchingMap_iff`).
* `LinearMap.injective_matchingMap_iff`, `LinearMap.surjective_matchingMap_iff`,
  `LinearMap.bijective_matchingMap_iff`: the matching map is injective, surjective or an
  isomorphism exactly when `a.coprod b` is.
* `Submodule.injective_matchingMap_iff`, `Submodule.surjective_matchingMap_iff`,
  `Submodule.bijective_matchingMap_iff`: for two submodules `p` and `q`, exactly when they are
  disjoint, codisjoint or complementary.
* `Orientation.map_matchingMap`: if `e : U × S ≃ V` carries `[U][S]` to `[V]`, the matching map
  of the restrictions of `e` to `U` and `S` carries `[U][V][S]` to `(-1) ^ (k l) [V][V]`.
* `Orientation.linearMapSign_matchingMap`: the sign of the matching map is `(-1) ^ (k l)` times
  the sign of `a.coprod b`, whether or not they are isomorphisms.
* `Orientation.linearMapSign_matchingMap_of_even`: for even-dimensional `V`, the sign is
  `(-1) ^ k` times the sign of `a.coprod b`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, §4,
  for the Morse inverse of the PSS maps and its constant-map end.
-/

public section

open Function Module

variable {U S V : Type*} [AddCommGroup U] [AddCommGroup S] [AddCommGroup V]

namespace LinearMap

variable {R : Type*} [Semiring R] [Module R U] [Module R S] [Module R V]

/-- The **matching map** `(u, v, s) ↦ (a u - v, v - b s)` of two linear maps `a : U → V` and
`b : S → V`. It compares a point `v` of `V` with a point of `U` and a point of `S` through the
constraints `a u = v` and `v = b s`, in this order. -/
def matchingMap (a : U →ₗ[R] V) (b : S →ₗ[R] V) : U × V × S →ₗ[R] V × V :=
  (a ∘ₗ fst R U (V × S) - fst R V S ∘ₗ snd R U (V × S)).prod
    (fst R V S ∘ₗ snd R U (V × S) - b ∘ₗ snd R V S ∘ₗ snd R U (V × S))

@[simp]
theorem matchingMap_apply (a : U →ₗ[R] V) (b : S →ₗ[R] V) (x : U × V × S) :
    matchingMap a b x = (a x.1 - x.2.1, x.2.1 - b x.2.2) :=
  (rfl)

/-- The kernel of the matching map consists of the triples `(u, v, s)` with `a u = v = b s`. -/
theorem mem_ker_matchingMap_iff (a : U →ₗ[R] V) (b : S →ₗ[R] V) (x : U × V × S) :
    x ∈ ker (matchingMap a b) ↔ a x.1 = x.2.1 ∧ x.2.1 = b x.2.2 := by
  simp [sub_eq_zero]

/-- **The kernel of the matching map is that of `a.coprod b`**, through `(u, v, s) ↦ (u, -s)`:
a matched triple is `(u, a u, s)` with `a u = b s`, so it is determined by `u` and `s`. -/
def kerMatchingMapEquiv (a : U →ₗ[R] V) (b : S →ₗ[R] V) :
    ker (matchingMap a b) ≃ₗ[R] ker (a.coprod b) where
  toFun x := ⟨(x.val.1, -x.val.2.2), by
    obtain ⟨h₁, h₂⟩ := (mem_ker_matchingMap_iff a b x.val).1 x.property
    simp [h₁, h₂]⟩
  invFun y := ⟨(y.val.1, a y.val.1, -y.val.2), by
    have hy : a y.val.1 + b y.val.2 = 0 := by simpa only [mem_ker, coprod_apply] using y.property
    rw [mem_ker_matchingMap_iff, map_neg, eq_neg_iff_add_eq_zero]
    exact ⟨rfl, hy⟩⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (neg_add _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (smul_neg _ _).symm)
  left_inv x := by
    obtain ⟨h₁, -⟩ := (mem_ker_matchingMap_iff a b x.val).1 x.property
    exact Subtype.ext (Prod.ext rfl (Prod.ext h₁ (neg_neg _)))
  right_inv _ := Subtype.ext (Prod.ext rfl (neg_neg _))

@[simp]
theorem coe_kerMatchingMapEquiv_apply (a : U →ₗ[R] V) (b : S →ₗ[R] V)
    (x : ker (matchingMap a b)) : (kerMatchingMapEquiv a b x : U × S) = (x.val.1, -x.val.2.2) :=
  (rfl)

@[simp]
theorem coe_kerMatchingMapEquiv_symm_apply (a : U →ₗ[R] V) (b : S →ₗ[R] V)
    (y : ker (a.coprod b)) :
    ((kerMatchingMapEquiv a b).symm y : U × V × S) = (y.val.1, a y.val.1, -y.val.2) :=
  (rfl)

/-- **The range of the matching map** consists of the pairs `(y, z)` with `y + z` in the range of
`a.coprod b`: the sum of `a u - v` and `v - b s` is `a u + b (-s)`, and conversely
`y + z = a u + b s` is matched by `(u, a u - y, -s)`. -/
theorem mem_range_matchingMap_iff (a : U →ₗ[R] V) (b : S →ₗ[R] V) (y : V × V) :
    y ∈ range (matchingMap a b) ↔ y.1 + y.2 ∈ range (a.coprod b) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x.1, -x.2.2), by simp only [coprod_apply, map_neg, matchingMap_apply]; abel⟩
  · rintro ⟨z, hz⟩
    simp only [coprod_apply] at hz
    refine ⟨(z.1, a z.1 - y.1, -z.2), Prod.ext ?_ ?_⟩
    · simp
    · simp only [matchingMap_apply, map_neg, sub_neg_eq_add]
      rw [sub_add_eq_add_sub, hz]
      abel

/-- The matching map of `a` and `b` is injective exactly when `a.coprod b : U × S → V` is. -/
@[simp]
theorem injective_matchingMap_iff (a : U →ₗ[R] V) (b : S →ₗ[R] V) :
    Injective (matchingMap a b) ↔ Injective (a.coprod b) := by
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero, ← ker_eq_bot', ← ker_eq_bot',
    ← Submodule.subsingleton_iff_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot, (kerMatchingMapEquiv a b).subsingleton_congr]

/-- The matching map of `a` and `b` is surjective exactly when `a.coprod b : U × S → V` is. -/
@[simp]
theorem surjective_matchingMap_iff (a : U →ₗ[R] V) (b : S →ₗ[R] V) :
    Surjective (matchingMap a b) ↔ Surjective (a.coprod b) := by
  constructor
  · intro h w
    simpa using (mem_range_matchingMap_iff a b (w, 0)).1 (mem_range.2 (h _))
  · intro h y
    exact mem_range.1 ((mem_range_matchingMap_iff a b y).2 (mem_range.2 (h _)))

/-- The matching map of `a` and `b` is an isomorphism exactly when `a.coprod b : U × S → V` is:
when `V` is the direct sum of the images of `a` and `b`, and both are injective. -/
@[simp]
theorem bijective_matchingMap_iff (a : U →ₗ[R] V) (b : S →ₗ[R] V) :
    Bijective (matchingMap a b) ↔ Bijective (a.coprod b) :=
  and_congr (injective_matchingMap_iff a b) (surjective_matchingMap_iff a b)

end LinearMap

namespace Submodule

variable {R : Type*} [Ring R] [Module R V] (p q : Submodule R V)

/-- **The kernel of the matching map of two submodules is their intersection**: a matched triple
of the inclusions of `p` and `q` is `(v, v, v)` for a vector `v` of both, read off from its middle
vector. -/
def kerMatchingMapEquiv :
    LinearMap.ker (LinearMap.matchingMap p.subtype q.subtype) ≃ₗ[R] ↥(p ⊓ q) where
  toFun x := ⟨x.val.2.1, by
    obtain ⟨h₁, h₂⟩ := (LinearMap.mem_ker_matchingMap_iff _ _ x.val).1 x.property
    simp only [subtype_apply] at h₁ h₂
    exact ⟨h₁ ▸ x.val.1.property, h₂ ▸ x.val.2.2.property⟩⟩
  invFun v := ⟨((⟨v, (mem_inf.mp v.property).1⟩ : p), (v : V),
      (⟨v, (mem_inf.mp v.property).2⟩ : q)),
    (LinearMap.mem_ker_matchingMap_iff _ _ _).2 ⟨rfl, rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    obtain ⟨h₁, h₂⟩ := (LinearMap.mem_ker_matchingMap_iff _ _ x.val).1 x.property
    exact Subtype.ext (Prod.ext (Subtype.ext h₁.symm) (Prod.ext rfl (Subtype.ext h₂)))
  right_inv _ := rfl

@[simp]
theorem coe_kerMatchingMapEquiv_apply
    (x : LinearMap.ker (LinearMap.matchingMap p.subtype q.subtype)) :
    (p.kerMatchingMapEquiv q x : V) = x.val.2.1 :=
  (rfl)

@[simp]
theorem coe_kerMatchingMapEquiv_symm_apply (v : ↥(p ⊓ q)) :
    ((p.kerMatchingMapEquiv q).symm v : p × V × q) =
      ((⟨v, (mem_inf.mp v.property).1⟩ : p), (v : V), (⟨v, (mem_inf.mp v.property).2⟩ : q)) :=
  (rfl)

/-- **The range of the matching map of two submodules** consists of the pairs `(y, z)` with
`y + z ∈ p ⊔ q`. -/
theorem mem_range_matchingMap_iff (y : V × V) :
    y ∈ LinearMap.range (LinearMap.matchingMap p.subtype q.subtype) ↔ y.1 + y.2 ∈ p ⊔ q := by
  rw [LinearMap.mem_range_matchingMap_iff, sup_eq_range]

-- The three `simp` lemmas below take priority over the general `LinearMap` ones, which would
-- stop at `p.subtype.coprod q.subtype`.

/-- The matching map of two submodules is injective exactly when they meet only in zero. -/
@[simp high]
theorem injective_matchingMap_iff :
    Injective (LinearMap.matchingMap p.subtype q.subtype) ↔ Disjoint p q := by
  rw [← LinearMap.ker_eq_bot, disjoint_iff, ← subsingleton_iff_eq_bot (p := p ⊓ q),
    ← (p.kerMatchingMapEquiv q).subsingleton_congr, subsingleton_iff_eq_bot]

/-- The matching map of two submodules is surjective exactly when they span `V`. -/
@[simp high]
theorem surjective_matchingMap_iff :
    Surjective (LinearMap.matchingMap p.subtype q.subtype) ↔ Codisjoint p q := by
  rw [LinearMap.surjective_matchingMap_iff, ← LinearMap.range_eq_top, ← sup_eq_range,
    codisjoint_iff]

/-- **The matching map of two submodules is an isomorphism exactly when they are
complementary.** For the unstable and stable tangent spaces of a critical point, this is the
transversality of the unstable and stable manifolds. -/
@[simp high]
theorem bijective_matchingMap_iff :
    Bijective (LinearMap.matchingMap p.subtype q.subtype) ↔ IsCompl p q := by
  rw [Bijective, injective_matchingMap_iff, surjective_matchingMap_iff, isCompl_iff]

end Submodule

namespace Orientation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Module K U] [Module K S]
  [Module K V] [FiniteDimensional K U] [FiniteDimensional K S] [FiniteDimensional K V] {k l : ℕ}

/-- **The matching map carries `[U][V][S]` to `(-1) ^ (k l) [V][V]`.** Let `e : U × S ≃ V` be a
linear equivalence carrying the product orientation `[U][S]` of orientations of dimensions `k` and
`l` to an orientation `oV`, and let `M` be a linear equivalence agreeing with the matching map
`(u, v, s) ↦ (e (u, 0) - v, v - e (0, s))`. Then `M` carries `[U][V][S]` to `(-1) ^ (k l)` times
`[V][V]`. -/
theorem map_matchingMap (oU : Orientation K U (Fin k)) (oS : Orientation K S (Fin l))
    (oV : Orientation K V (Fin (k + l))) (hU : finrank K U = k) (hS : finrank K S = l)
    (hV : finrank K V = k + l) (e : (U × S) ≃ₗ[K] V)
    (he : Orientation.map (Fin (k + l)) e (prod oU oS hU hS) = oV) (M : (U × V × S) ≃ₗ[K] V × V)
    (hM : ∀ x, M x = LinearMap.matchingMap (e.toLinearMap ∘ₗ LinearMap.inl K U S)
      (e.toLinearMap ∘ₗ LinearMap.inr K U S) x) :
    Orientation.map (Fin (k + (k + l + l))) M
        (prod oU (prod oV oS hV hS) hU (by rw [finrank_prod, hV, hS])) =
      (-1 : Kˣ) ^ (k * l) • Orientation.reindex K (V × V) (finCongr (by omega))
        (prod oV oV hV hV) := by
  set a := e.toLinearMap ∘ₗ LinearMap.inl K U S
  -- The shear `(u, v, s) ↦ (u, v - a u, s)` of `U × (V × S)`.
  let T₁ : (U × V × S) ≃ₗ[K] U × V × S := (LinearEquiv.refl K U).skewProd
    (LinearEquiv.refl K (V × S)) (-(LinearMap.inl K V S ∘ₗ a))
  -- The reordering `(u, w, s) ↦ (w, u, s)`.
  let R : (U × V × S) ≃ₗ[K] V × U × S :=
    ((LinearEquiv.prodAssoc K U V S).symm.trans
      ((LinearEquiv.prodComm K U V).prodCongr (LinearEquiv.refl K S))).trans
      (LinearEquiv.prodAssoc K V U S)
  -- The map `(w, u, s) ↦ (-w, e (u, -s))`.
  let P : (V × U × S) ≃ₗ[K] V × V := (LinearEquiv.neg K).prodCongr
    (((LinearEquiv.refl K U).prodCongr (LinearEquiv.neg K)).trans e)
  -- The shear `(x, y) ↦ (x, y - x)` of `V × V`.
  let T₂ : (V × V) ≃ₗ[K] V × V :=
    (LinearEquiv.refl K V).skewProd (LinearEquiv.refl K V) (-LinearMap.id)
  have hfac : M = ((T₁.trans R).trans P).trans T₂ := by
    refine LinearEquiv.ext fun ⟨u, v, s⟩ ↦ ?_
    rw [hM]
    have h₁ : e (u, -s) = e (u, 0) - e (0, s) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]
    refine Prod.ext ?_ ?_ <;> simp [T₁, R, P, T₂, a, h₁] <;> module
  have hT₁ := map_skewProd_refl (-(LinearMap.inl K V S ∘ₗ a))
    (prod oU (prod oV oS hV hS) hU (by rw [finrank_prod, hV, hS]))
    (by rw [Fintype.card_fin, finrank_prod, finrank_prod, hU, hV, hS])
  have hnV : Orientation.map (Fin (k + l)) (LinearEquiv.neg K) oV = (-1 : Kˣ) ^ (k + l) • oV := by
    rw [map_linearEquiv_neg oV (by rw [Fintype.card_fin, hV]), hV]
  have hnS : Orientation.map (Fin l) (LinearEquiv.neg K) oS = (-1 : Kˣ) ^ l • oS := by
    rw [map_linearEquiv_neg oS (by rw [Fintype.card_fin, hS]), hS]
  have hP : Orientation.map (Fin (k + l + (k + l))) P (prod oV (prod oU oS hU hS) hV
      (by rw [finrank_prod, hU, hS])) =
      ((-1 : Kˣ) ^ (k + l) * (-1 : Kˣ) ^ l) • prod oV oV hV hV := by
    rw [map_prod, map_trans, map_prod, map_refl, Equiv.refl_apply, hnV, hnS,
      prod_units_smul_right, map_units_smul, he, prod_units_smul_left, prod_units_smul_right,
      smul_smul]
  have hT₂ := map_skewProd_refl (-LinearMap.id : V →ₗ[K] V)
    (Orientation.reindex K (V × V) (finCongr (by omega)) (prod oV oV hV hV) :
      Orientation K (V × V) (Fin (k + (k + l + l))))
    (by rw [Fintype.card_fin, finrank_prod, hV]; omega)
  rw [hfac, map_trans, map_trans, map_trans, hT₁,
    map_prodAssoc_symm_trans_prodComm_prod oU oV oS hU hV hS, map_units_smul, map_reindex, hP,
    reindex_units_smul, map_units_smul, map_units_smul, hT₂, smul_smul, ← mul_assoc]
  congr 1
  -- The exponents `k (k + l) + (k + l) + l` and `k l` have the same parity.
  rw [← pow_add, ← pow_add, show k * (k + l) + (k + l) + l = k * l + (k * (k + 1) + 2 * l) by ring,
    pow_add, pow_add, (Nat.even_mul_succ_self k).neg_one_pow, (even_two_mul l).neg_one_pow, one_mul,
    mul_one]

/-- **The sign of the matching map.** For orientations `oU`, `oS` and `oV` of dimensions `k`, `l`
and `k + l`, the sign of the matching map `(u, v, s) ↦ (a u - v, v - b s)`, from the product
orientation `[U][V][S]` to `[V][V]`, is `(-1) ^ (k l)` times the sign of
`a.coprod b : U × S → V`, from `[U][S]` to `[V]`. Both signs are `0` when the maps are not
isomorphisms (`LinearMap.bijective_matchingMap_iff`). -/
theorem linearMapSign_matchingMap (oU : Orientation K U (Fin k)) (oS : Orientation K S (Fin l))
    (oV : Orientation K V (Fin (k + l))) (hU : finrank K U = k) (hS : finrank K S = l)
    (hV : finrank K V = k + l) (a : U →ₗ[K] V) (b : S →ₗ[K] V) :
    linearMapSign (prod oU (prod oV oS hV hS) hU (by rw [finrank_prod, hV, hS]))
        (Orientation.reindex K (V × V) (finCongr (by omega)) (prod oV oV hV hV))
        (LinearMap.matchingMap a b) =
      (-1) ^ (k * l) * linearMapSign (prod oU oS hU hS) oV (a.coprod b) := by
  by_cases h : Bijective (a.coprod b)
  · obtain ⟨u, hu, hmap⟩ := exists_linearMapSign_eq_and_map_eq (o := prod oU oS hU hS) (o' := oV)
      (by rw [Fintype.card_fin, hV]) h
    set w : Kˣ := Units.map (Int.castRingHom K).toMonoidHom u
    have hw : w * w = 1 := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> ext <;> simp [w]
    have hM := (LinearMap.bijective_matchingMap_iff a b).2 h
    have key := map_matchingMap oU oS (w • oV) hU hS hV (LinearEquiv.ofBijective _ h) hmap
      (LinearEquiv.ofBijective _ hM) fun _ ↦ by simp
    rw [prod_units_smul_left, prod_units_smul_right, map_units_smul, prod_units_smul_left,
      prod_units_smul_right, smul_smul, hw, one_smul] at key
    -- Since `w * w = 1`, the matching map carries `[U][V][S]` to `(-1) ^ (k l) w [V][V]`.
    have key' : Orientation.map _ (LinearEquiv.ofBijective _ hM)
        (prod oU (prod oV oS hV hS) hU (by rw [finrank_prod, hV, hS])) =
        ((-1) ^ (k * l) * w) • Orientation.reindex K (V × V) (finCongr (by omega))
          (prod oV oV hV hV) := by
      rw [← smul_left_cancel_iff w, key, smul_smul, mul_left_comm, hw, mul_one]
    rw [linearMapSign_eq_of_map_eq (L := LinearMap.matchingMap a b)
      (LinearEquiv.ofBijective _ hM) (fun _ ↦ rfl) (u := (-1) ^ (k * l) * u)
      (by rw [key']; congr 1; ext; simp [w]), hu, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  · rw [linearMapSign_of_not_bijective h, linearMapSign_of_not_bijective
      (mt (LinearMap.bijective_matchingMap_iff a b).1 h), mul_zero]

/-- **The sign of the matching map in even dimension.** When `V` has even dimension `k + l`, the
sign of the matching map `(u, v, s) ↦ (a u - v, v - b s)`, from `[U][V][S]` to `[V][V]`, is
`(-1) ^ k` times the sign of `a.coprod b`, from `[U][S]` to `[V]`: then `k l` has the parity of
`k`. For complementary unstable and stable tangent spaces of a Morse critical point of index `k`
in a symplectic manifold, oriented as `[V] = [U][S]`, this is the sign `(-1) ^ k` of the
constant-core face, in every index `k`. -/
theorem linearMapSign_matchingMap_of_even (oU : Orientation K U (Fin k))
    (oS : Orientation K S (Fin l)) (oV : Orientation K V (Fin (k + l))) (hU : finrank K U = k)
    (hS : finrank K S = l) (hV : finrank K V = k + l) (a : U →ₗ[K] V) (b : S →ₗ[K] V)
    (hkl : Even (k + l)) :
    linearMapSign (prod oU (prod oV oS hV hS) hU (by rw [finrank_prod, hV, hS]))
        (Orientation.reindex K (V × V) (finCongr (by omega)) (prod oV oV hV hV))
        (LinearMap.matchingMap a b) =
      (-1) ^ k * linearMapSign (prod oU oS hU hS) oV (a.coprod b) := by
  rw [linearMapSign_matchingMap]
  congr 1
  rcases Nat.even_or_odd k with hk | hk
  · rw [(hk.mul_right l).neg_one_pow, hk.neg_one_pow]
  · have hl : Odd l := by
      obtain ⟨r, hr⟩ := hkl
      obtain ⟨t, ht⟩ := hk
      exact ⟨r - t - 1, by omega⟩
    rw [(hk.mul hl).neg_one_pow, hk.neg_one_pow]

end Orientation
