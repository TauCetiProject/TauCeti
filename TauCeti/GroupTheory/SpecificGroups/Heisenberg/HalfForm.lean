/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear

/-!
# The Heisenberg group of a symplectic space over a field

For a bilinear form `ω` on a vector space `V` over a field `k`, the **Heisenberg group**
`H(V) = LinearMap.BilinForm.Heisenberg ω` is the central extension of `V` by `k` with factor set
`(v, w) ↦ ω(v, w) / 2` (`LinearMap.BilinForm.heisenbergFactorSet`). Its elements are pairs
`(t, v)`, coefficient first, multiplied by

`(t, v) * (s, w) = (t + s + ω(v, w) / 2, v + w)`.

This is the extension `E_{ω/2}` of the bilinear map `ω / 2` of
`TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear`, with the scalar `1 / 2` taken in the
field `k`; no second cocycle is constructed. The definition makes sense for every `ω` and every
field, but it is the Heisenberg group only for an alternating `ω` in characteristic different
from `2`: in characteristic `2` the scalar `1 / 2` takes the junk value `0`, and the extension is
the abelian group `k × V`. For alternating `ω` and `2 ≠ 0` in `k`, the commutator of `(t, v)` and
`(s, w)` is `(ω(v, w), 0)`, and the centre is the copy `{(t, 0)}` of `k` exactly when `ω` is
left-separating, in particular when `ω` is nondegenerate.

The isometry group `Sp(V) = LinearMap.isometryGroup ω` acts on `H(V)` by group automorphisms
`g · (t, v) = (t, g v)` fixing the elements `(t, 0)` (`LinearMap.BilinForm.heisenbergAction`),
which form the centre under the hypotheses above. Every isometry
of `ω` is an isometry of `ω / 2`, so this is the action
`LinearMap.BilinForm.isometryGroupToMulAut` of the isometry group of `ω / 2`, restricted to that
of `ω`; when `2 ≠ 0` the two isometry groups coincide (`LinearMap.isometryGroup_smul`). This
action is the one from which the Weil representation and the semidirect product `H(V) ⋊ Sp(V)`
are built.

## Main definitions

* `LinearMap.BilinForm.heisenbergFactorSet ω`: the factor set `(v, w) ↦ ω(v, w) / 2`.
* `LinearMap.BilinForm.Heisenberg ω`: the extension it defines, the Heisenberg group `H(V)`.
* `LinearMap.BilinForm.heisenbergEquivHalfForm ω`: for `2` invertible, `H(V)` is the extension
  of `⅟2 • ω` used by the half-form models.
* `LinearMap.BilinForm.heisenbergAction ω`: the action `g · (t, v) = (t, g v)` of the isometry
  group of `ω` on `H(V)`.
* `LinearMap.BilinForm.heisenbergCongr e he`: a linear isometry `e` from `ω` to `ω'` gives
  `H(V) ≃* H(V')`, `(t, v) ↦ (t, e v)`.
* `LinearMap.BilinForm.heisenbergSemidirectProductCongr e he`: the induced isomorphism
  `H(V) ⋊ Sp(V) ≃* H(V') ⋊ Sp(V')`, `(h, g) ↦ (e · h, e g e⁻¹)`.
* `LinearMap.BilinForm.heisenbergSubgroup ω A`: the subgroup `H(A)` of elements `(t, a)` with `a`
  in a subspace `A`.
* `LinearMap.BilinForm.heisenbergIsotropicChar ω ψ hA`: for `A` isotropic, the character
  `(t, a) ↦ ψ(t)` of `H(A)`; the induced models of `H(V)` are built from it.

## Main results

* `LinearMap.BilinForm.Heisenberg.toAdd_mul_left`: the coefficient of `(t, v) * (s, w)` is
  `t + s + ω(v, w) / 2`.
* `LinearMap.BilinForm.IsAlt.heisenberg_inv`: for alternating `ω`, `(t, v)⁻¹ = (-t, -v)`.
* `LinearMap.BilinForm.IsAlt.heisenberg_commutatorElement_eq_inl`: for alternating `ω` and
  `2 ≠ 0`, the commutator of `(t, v)` and `(s, w)` is `(ω(v, w), 0)`.
* `LinearMap.BilinForm.IsAlt.heisenberg_center_eq_range_iff`: for alternating `ω` and `2 ≠ 0`,
  the centre is `{(t, 0)}` exactly when `ω` is left-separating.
* `LinearMap.BilinForm.heisenbergAction_apply`, `LinearMap.BilinForm.heisenbergAction_inl`: the
  action is `(t, v) ↦ (t, g v)` and fixes the elements `(t, 0)`.

## References

* M. Neuhauser, *An explicit construction of the metaplectic representation over a finite
  field*, J. Lie Theory 12 (2002), 15–30, §2.
* J. Fintzen, *Types for tame p-adic groups*, Ann. of Math. 193 (2021), proof of Lemma 7.10.
* J. Fintzen and D. Schwein, *Construction of tame supercuspidal representations in arbitrary
  residue characteristic* (2025), arXiv:2501.18553, Example 3.1.6.
-/

public section

open Multiplicative TauCeti
open scoped commutatorElement

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open LinearMap.BilinMap (bilinearFactorSet)

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The factor set `(v, w) ↦ ω(v, w) / 2` of `V` with values in `k`, for the trivial action:
the factor set `LinearMap.BilinMap.bilinearFactorSet` of the bilinear form `ω / 2`. Its extension
is the Heisenberg group `LinearMap.BilinForm.Heisenberg ω`. It is reducible, so the API of
`LinearMap.BilinMap.bilinearFactorSet` and of its extension applies to it unchanged. -/
abbrev heisenbergFactorSet (ω : BilinForm k V) : FactorSet (Multiplicative V) (Multiplicative k) :=
  ((2 : k)⁻¹ • ω).bilinearFactorSet

/-- The value of the Heisenberg factor set at `(v, w)` is `ω(v, w) / 2`. -/
theorem heisenbergFactorSet_apply (ω : BilinForm k V) (v w : Multiplicative V) :
    ω.heisenbergFactorSet (v, w) = ofAdd (ω v.toAdd w.toAdd / 2) := by
  simp [div_eq_inv_mul]

/-- **The Heisenberg group** `H(V)` of a bilinear form `ω` on a vector space `V` over a field `k`:
the extension of `V` by `k` with factor set `(v, w) ↦ ω(v, w) / 2`. Its elements are pairs
`(t, v)`, coefficient first, with `(t, v) * (s, w) = (t + s + ω(v, w) / 2, v + w)`. For alternating
`ω` in characteristic different from `2` this is the Heisenberg group of the symplectic space
`(V, ω)`; in characteristic `2` the division by `2` takes the junk value `0` and the group is
abelian. -/
abbrev Heisenberg (ω : BilinForm k V) : Type _ :=
  ω.heisenbergFactorSet.Extension

namespace Heisenberg

variable {ω : BilinForm k V}

/-- **The group law of `H(V)`**: the coefficient of `(t, v) * (s, w)` is
`t + s + ω(v, w) / 2`. Its space coordinate is `v + w` (`TauCeti.FactorSet.Extension.mul_right`). -/
theorem toAdd_mul_left (p q : ω.Heisenberg) :
    (p * q).left.toAdd = p.left.toAdd + q.left.toAdd + ω p.right.toAdd q.right.toAdd / 2 := by
  simp [div_eq_inv_mul]

end Heisenberg

/-- With `2` invertible, the Heisenberg group `H(V)` is the extension of `⅟2 • ω`, the form in
which half-form models such as `LinearMap.schroedinger` are stated; the coordinates `(t, v)` are
unchanged. The two factor sets differ only in writing `1 / 2` as `2⁻¹` or as `⅟2`. -/
def heisenbergEquivHalfForm [Invertible (2 : k)] (ω : BilinForm k V) :
    ω.Heisenberg ≃* (⅟(2 : k) • ω).bilinearFactorSet.Extension where
  toFun p := ⟨p.left, p.right⟩
  invFun p := ⟨p.left, p.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by ext <;> simp [invOf_eq_inv]

@[simp]
theorem heisenbergEquivHalfForm_apply [Invertible (2 : k)] (ω : BilinForm k V)
    (p : ω.Heisenberg) : ω.heisenbergEquivHalfForm p = ⟨p.left, p.right⟩ :=
  (rfl)

@[simp]
theorem heisenbergEquivHalfForm_symm_apply [Invertible (2 : k)] (ω : BilinForm k V)
    (p : (⅟(2 : k) • ω).bilinearFactorSet.Extension) :
    ω.heisenbergEquivHalfForm.symm p = ⟨p.left, p.right⟩ :=
  (rfl)

namespace IsAlt

variable {ω : BilinForm k V}

/-- **The inverse in `H(V)`**: for alternating `ω`, the inverse of `(t, v)` is `(-t, -v)`, since
`ω(v, v) = 0`. -/
theorem heisenberg_inv (hω : ω.IsAlt) (p : ω.Heisenberg) :
    p⁻¹ = ⟨ofAdd (-p.left.toAdd), ofAdd (-p.right.toAdd)⟩ := by
  simp [HeisenbergGroup.Bilinear.bilinearExtension_inv, hω.self_eq_zero]

/-- **The commutator in `H(V)`**: for alternating `ω` and `2 ≠ 0` in `k`, the commutator
`p q p⁻¹ q⁻¹` of `(t, v)` and `(s, w)` is the central element `(ω(v, w), 0)`. -/
theorem heisenberg_commutatorElement_eq_inl (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0)
    (p q : ω.Heisenberg) :
    ⁅p, q⁆ = FactorSet.inl ω.heisenbergFactorSet (ofAdd (ω p.right.toAdd q.right.toAdd)) := by
  -- `halfForm_commutatorElement_eq_inl` is stated for `⅟2 • ω`, while `H(V)` uses `2⁻¹ • ω`.
  -- The types of `p` and `q` mention `2⁻¹`, so revert them before rewriting it to `⅟2`.
  let := invertibleOfNonzero h2
  revert p q
  unfold Heisenberg heisenbergFactorSet
  rw [← invOf_eq_inv]
  intro p q
  exact LinearMap.IsAlt.halfForm_commutatorElement_eq_inl hω p q

/-- **The centre of `H(V)`**: for alternating `ω` and `2 ≠ 0` in `k`, the centre of the
Heisenberg group is the subgroup `{(t, 0)}` exactly when `ω` is left-separating, in particular
when `ω` is nondegenerate. -/
theorem heisenberg_center_eq_range_iff (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0) :
    Subgroup.center ω.Heisenberg = (FactorSet.inl ω.heisenbergFactorSet).range ↔
      ω.SeparatingLeft := by
  -- As above, rewrite the `2⁻¹ • ω` of `H(V)` to the `⅟2 • ω` of `halfForm_center_eq_range_iff`.
  let := invertibleOfNonzero h2
  unfold Heisenberg heisenbergFactorSet
  rw [← invOf_eq_inv]
  exact LinearMap.IsAlt.halfForm_center_eq_range_iff hω

end IsAlt

/-- **The isometry action on the Heisenberg group**: the isometry group `Sp(V)` of `ω` acts on
`H(V)` by group automorphisms, `g · (t, v) = (t, g v)`. Each isometry of `ω` preserves `ω / 2`,
so this is `LinearMap.BilinForm.isometryGroupToMulAut` for `ω / 2`, restricted along the inclusion
of isometry groups (an equality when `2 ≠ 0`, `LinearMap.isometryGroup_smul`). -/
def heisenbergAction (ω : BilinForm k V) : isometryGroup ω →* MulAut ω.Heisenberg :=
  (isometryGroupToMulAut ((2 : k)⁻¹ • ω)).comp
    (Subgroup.inclusion (LinearMap.isometryGroup_le_isometryGroup_smul ω (2 : k)⁻¹))

@[simp]
theorem heisenbergAction_apply (ω : BilinForm k V) (g : isometryGroup ω) (p : ω.Heisenberg) :
    ω.heisenbergAction g p = ⟨p.left, ofAdd ((g : V ≃ₗ[k] V) p.right.toAdd)⟩ :=
  isometryGroupToMulAut_apply _ _ p

/-- Every isometry fixes the central elements `(t, 0)` of `H(V)`. -/
theorem heisenbergAction_inl (ω : BilinForm k V) (g : isometryGroup ω) (t : Multiplicative k) :
    ω.heisenbergAction g (FactorSet.inl _ t) = FactorSet.inl _ t :=
  isometryGroupToMulAut_inl _ _ t

/-- **The isometry action on `H(V)` is faithful**: an isometry is determined by its action on the
elements `(0, v)`. -/
theorem heisenbergAction_injective (ω : BilinForm k V) : Function.Injective ω.heisenbergAction :=
  (isometryGroupToMulAut_injective _).comp (Subgroup.inclusion_injective _)

section Congr

variable {V' : Type*} [AddCommGroup V'] [Module k V'] {ω : BilinForm k V} {ω' : BilinForm k V'}

/-- **The isomorphism of Heisenberg groups induced by an isometry**: a linear isometry `e` from
`ω` to `ω'` gives `H(V) ≃* H(V')`, `(t, v) ↦ (t, e v)`. -/
def heisenbergCongr (e : V ≃ₗ[k] V') (he : ∀ v w, ω' (e v) (e w) = ω v w) :
    ω.Heisenberg ≃* ω'.Heisenberg :=
  IsometryEquiv.extensionCongr (B := (2 : k)⁻¹ • ω) (D := (2 : k)⁻¹ • ω')
    { e with map_app' := fun v w ↦ by simp [he] }

@[simp]
theorem heisenbergCongr_apply (e : V ≃ₗ[k] V') (he : ∀ v w, ω' (e v) (e w) = ω v w)
    (p : ω.Heisenberg) : heisenbergCongr e he p = ⟨p.left, ofAdd (e p.right.toAdd)⟩ :=
  IsometryEquiv.extensionCongr_apply _ p

/-- The isomorphism induced by the identity isometry is the identity. -/
@[simp]
theorem heisenbergCongr_refl :
    heisenbergCongr (ω := ω) (ω' := ω) (LinearEquiv.refl k V) (fun _ _ ↦ by simp) =
      MulEquiv.refl _ := by
  ext p <;> simp

/-- The inverse of the isomorphism induced by `e` is the isomorphism induced by `e⁻¹`. -/
@[simp]
theorem heisenbergCongr_symm (e : V ≃ₗ[k] V') (he : ∀ v w, ω' (e v) (e w) = ω v w) :
    (heisenbergCongr e he).symm =
      heisenbergCongr e.symm fun v w ↦ by simpa using (he (e.symm v) (e.symm w)).symm :=
  MulEquiv.ext fun p ↦ (MulEquiv.symm_apply_eq _).2 (by ext <;> simp)

/-- The composite of the isomorphisms induced by `e` and `f` is the isomorphism induced by the
composite isometry `e.trans f`, which applies `e` first. -/
@[simp]
theorem heisenbergCongr_trans {V'' : Type*} [AddCommGroup V''] [Module k V'']
    {ω'' : BilinForm k V''} (e : V ≃ₗ[k] V') (f : V' ≃ₗ[k] V'')
    (he : ∀ v w, ω' (e v) (e w) = ω v w) (hf : ∀ v w, ω'' (f v) (f w) = ω' v w) :
    (heisenbergCongr e he).trans (heisenbergCongr f hf) =
      heisenbergCongr (e.trans f) fun v w ↦ by simp [hf, he] := by
  ext p <;> simp

/-- **The isomorphism of semidirect products `H(V) ⋊ Sp(V) ≃* H(V') ⋊ Sp(V')` induced by an
isometry** `e` from `ω` to `ω'`: `(h, g) ↦ (e · h, e g e⁻¹)`, combining
`LinearMap.BilinForm.heisenbergCongr` with conjugation `LinearMap.isometryGroupCongr` of
isometry groups. -/
def heisenbergSemidirectProductCongr (e : V ≃ₗ[k] V') (he : ∀ v w, ω' (e v) (e w) = ω v w) :
    ω.Heisenberg ⋊[ω.heisenbergAction] isometryGroup ω ≃*
      ω'.Heisenberg ⋊[ω'.heisenbergAction] isometryGroup ω' :=
  SemidirectProduct.congr (heisenbergCongr e he) (LinearMap.isometryGroupCongr e he)
    fun g ↦ by ext p <;> simp

@[simp]
theorem heisenbergSemidirectProductCongr_apply (e : V ≃ₗ[k] V')
    (he : ∀ v w, ω' (e v) (e w) = ω v w)
    (x : ω.Heisenberg ⋊[ω.heisenbergAction] isometryGroup ω) :
    heisenbergSemidirectProductCongr e he x =
      ⟨heisenbergCongr e he x.left, LinearMap.isometryGroupCongr e he x.right⟩ :=
  (rfl)

/-- On the normal factor `H(V)`, the isomorphism of semidirect products induced by `e` is
`LinearMap.BilinForm.heisenbergCongr`. -/
theorem heisenbergSemidirectProductCongr_inl (e : V ≃ₗ[k] V')
    (he : ∀ v w, ω' (e v) (e w) = ω v w) (h : ω.Heisenberg) :
    heisenbergSemidirectProductCongr e he (SemidirectProduct.inl h) =
      SemidirectProduct.inl (heisenbergCongr e he h) := by
  ext <;> simp

/-- On the factor `Sp(V)`, the isomorphism of semidirect products induced by `e` is conjugation
by `e` (`LinearMap.isometryGroupCongr`). -/
theorem heisenbergSemidirectProductCongr_inr (e : V ≃ₗ[k] V')
    (he : ∀ v w, ω' (e v) (e w) = ω v w) (g : isometryGroup ω) :
    heisenbergSemidirectProductCongr e he (SemidirectProduct.inr g) =
      SemidirectProduct.inr (LinearMap.isometryGroupCongr e he g) := by
  ext <;> simp

/-- The isomorphism of semidirect products induced by the identity isometry is the identity. -/
@[simp]
theorem heisenbergSemidirectProductCongr_refl :
    heisenbergSemidirectProductCongr (ω := ω) (ω' := ω) (LinearEquiv.refl k V)
      (fun _ _ ↦ by simp) = MulEquiv.refl _ := by
  ext x <;> simp

/-- The inverse of the isomorphism of semidirect products induced by `e` is the one induced by
`e⁻¹`. -/
@[simp]
theorem heisenbergSemidirectProductCongr_symm (e : V ≃ₗ[k] V')
    (he : ∀ v w, ω' (e v) (e w) = ω v w) :
    (heisenbergSemidirectProductCongr e he).symm =
      heisenbergSemidirectProductCongr e.symm
        fun v w ↦ by simpa using (he (e.symm v) (e.symm w)).symm :=
  MulEquiv.ext fun x ↦ (MulEquiv.symm_apply_eq _).2 (by ext <;> simp)

/-- The composite of the isomorphisms of semidirect products induced by `e` and `f` is the one
induced by the composite isometry `e.trans f`, which applies `e` first. -/
@[simp]
theorem heisenbergSemidirectProductCongr_trans {V'' : Type*} [AddCommGroup V''] [Module k V'']
    {ω'' : BilinForm k V''} (e : V ≃ₗ[k] V') (f : V' ≃ₗ[k] V'')
    (he : ∀ v w, ω' (e v) (e w) = ω v w) (hf : ∀ v w, ω'' (f v) (f w) = ω' v w) :
    (heisenbergSemidirectProductCongr e he).trans (heisenbergSemidirectProductCongr f hf) =
      heisenbergSemidirectProductCongr (e.trans f) fun v w ↦ by simp [hf, he] := by
  ext x <;> simp

end Congr

/-- **The subgroup of `H(V)` over a subspace**: for a subspace `A` of `V`, the elements `(t, a)` of
`H(V)` with `a ∈ A`, the inverse image of `A` under the projection `(t, v) ↦ v`. -/
def heisenbergSubgroup (ω : BilinForm k V) (A : Submodule k V) : Subgroup ω.Heisenberg :=
  (AddSubgroup.toSubgroup A.toAddSubgroup).comap (FactorSet.rightHom _)

@[simp]
theorem mem_heisenbergSubgroup {ω : BilinForm k V} {A : Submodule k V} {p : ω.Heisenberg} :
    p ∈ ω.heisenbergSubgroup A ↔ p.right.toAdd ∈ A := by
  simp [heisenbergSubgroup]

/-- **The character of `H(A)` for an isotropic `A`**: if `ω` vanishes on `A`, the elements `(t, a)`
with `a ∈ A` multiply by `(t, a) * (s, a') = (t + s, a + a')`, so `(t, a) ↦ ψ(t)` is a character of
`ω.heisenbergSubgroup A` for every additive character `ψ` of `k`. -/
def heisenbergIsotropicChar {K : Type*} [Monoid K] (ω : BilinForm k V) (ψ : AddChar k K)
    {A : Submodule k V} (hA : A ≤ ω.orthogonal A) : ω.heisenbergSubgroup A →* Kˣ where
  toFun p := ψ.toMonoidHom.toHomUnits (p : ω.Heisenberg).left
  map_one' := by simp
  map_mul' p q := by
    have hpq : ω (p : ω.Heisenberg).right.toAdd (q : ω.Heisenberg).right.toAdd = 0 :=
      hA (mem_heisenbergSubgroup.1 q.property) _ (mem_heisenbergSubgroup.1 p.property)
    ext
    simp [hpq]

/-- The character of `H(A)` takes the value `ψ(t)` at `(t, a)`. -/
@[simp]
theorem heisenbergIsotropicChar_apply {K : Type*} [Monoid K] (ω : BilinForm k V)
    (ψ : AddChar k K) {A : Submodule k V} (hA : A ≤ ω.orthogonal A)
    (p : ω.heisenbergSubgroup A) :
    (ω.heisenbergIsotropicChar ψ hA p : K) = ψ (p : ω.Heisenberg).left.toAdd :=
  (rfl)

end LinearMap.BilinForm
