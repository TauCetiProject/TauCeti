/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.GroupTheory.Coset.SubgroupOf
public import TauCeti.RepresentationTheory.Coinduced

/-!
# Precomposing coinduced functions with a homomorphism

Consider a commutative square of monoid homomorphisms
```
  L --ψ--> H
  |        |
  α        β
  v        v
  K --φ--> G
```
and a representation `σ` of `K`. Composing a function in the coinduction `σ.coind φ` with `β` gives
a function on `H` that is covariant under `L`, that is, a function in the coinduction along `ψ` of
the restriction of `σ` along `α`. This map commutes with the action of `H`.

For subgroups of a group and their inclusions, it is the restriction of coinduced functions to a
subgroup. The case `K ≤ H` is `Representation.coindResOfLE`, one half of the transitivity of
coinduction; the case `L = H ⊓ K` is `Representation.coindRes`, in
`TauCeti.RepresentationTheory.Coinduced.Supplement`.

The representation of `L` is any `τ` that acts through `σ`, rather than the composite of `σ` with
`α`, so that a representation of `L` given by a different formula can be used directly.

## Main definitions

* `Representation.coindPrecomp`: precomposition with `β`, as an `H`-equivariant map from `σ.coind φ`
  to `τ.coind ψ`.
* `Representation.coindResOfLE`: for subgroups `K ≤ H` of `G`, restriction to `H` of functions
  coinduced from `K` to `G`.

## Main results

* `Representation.coindSupport_coindResOfLE`: the support of the restriction to `H` of a function
  `f` is the preimage of the support of `f` along `H ⧸ K.subgroupOf H → G ⧸ K`.
-/

public section

namespace Representation

variable {A W : Type*} [Semiring A] [AddCommMonoid W] [Module A W]

section Square

variable {G H K L : Type*} [Monoid G] [Monoid H] [Monoid K] [Monoid L]
  {φ : K →* G} {ψ : L →* H} {α : L →* K} {β : H →* G}
  {σ : Representation A K W} {τ : Representation A L W}

/-- **Precomposition of coinduced functions.** For a commutative square `φ ∘ α = β ∘ ψ` of monoid
homomorphisms and a representation `τ` acting through `σ` along `α`, composing with `β` is an
equivariant map from the coinduction of `σ` along `φ`, restricted along `β`, to the coinduction of
`τ` along `ψ`. -/
def coindPrecomp (hcomm : φ.comp α = β.comp ψ) (hτ : ∀ x, τ x = σ (α x)) :
    IntertwiningMap ((σ.coind φ).comp β) (τ.coind ψ) where
  toFun f := ⟨f.val ∘ β, fun l h ↦ by
    have hl : β (ψ l) = φ (α l) := (DFunLike.congr_fun hcomm l).symm
    rw [Function.comp_apply, Function.comp_apply, map_mul, hl, hτ, f.property]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' h := LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦
    congrArg f.val (map_mul β x h).symm)

/-- `coindPrecomp` composes a coinduced function with `β`. -/
@[simp]
theorem coindPrecomp_apply (hcomm : φ.comp α = β.comp ψ) (hτ : ∀ x, τ x = σ (α x))
    (f : σ.coindV φ) (h : H) : (coindPrecomp hcomm hτ f).val h = f.val (β h) :=
  (rfl)

end Square

section Subgroup

variable {G : Type*} [Group G] {H K : Subgroup G} {σ : Representation A (K.subgroupOf H) W}

/-- **Restriction of coinduction to an intermediate subgroup.** For subgroups `K ≤ H` of `G` and a
representation `σ` of `K`, seen as the subgroup `K.subgroupOf H` of `H`, restricting functions on
`G` to `H` is an `H`-equivariant map from the coinduction of `σ` from `K` to `G` to the coinduction
of `σ` from `K` to `H`. -/
def coindResOfLE (hKH : K ≤ H) :
    IntertwiningMap
      ((coind K.subtype (σ.comp (Subgroup.subgroupOfEquivOfLe hKH).symm.toMonoidHom)).comp
        H.subtype)
      (σ.coind (K.subgroupOf H).subtype) :=
  coindPrecomp (α := (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom)
    (MonoidHom.ext fun k ↦ Subgroup.subgroupOfEquivOfLe_apply_coe hKH k)
    fun k ↦ (congrArg σ ((Subgroup.subgroupOfEquivOfLe hKH).symm_apply_apply k)).symm

-- This is not a simp lemma: `simp` first rewrites `MulEquiv.toMonoidHom` in the type of `f`.
/-- `coindResOfLE` restricts a function on `G` to `H`. -/
theorem coindResOfLE_apply (hKH : K ≤ H)
    (f : coindV K.subtype (σ.comp (Subgroup.subgroupOfEquivOfLe hKH).symm.toMonoidHom)) (x : H) :
    (coindResOfLE hKH f).val x = f.val x :=
  coindPrecomp_apply _ _ f x

-- This is not a simp lemma, for the same reason as `coindResOfLE_apply`.
/-- The support modulo `K` of the restriction of a coinduced function `f` to `H` is the preimage of
the support of `f` along the map `H ⧸ K.subgroupOf H → G ⧸ K`. -/
theorem coindSupport_coindResOfLE (hKH : K ≤ H)
    (f : coindV K.subtype (σ.comp (Subgroup.subgroupOfEquivOfLe hKH).symm.toMonoidHom)) :
    coindSupport (coindResOfLE hKH f) =
      Subgroup.quotientSubgroupOfToQuotient K H ⁻¹' coindSupport f := by
  ext q
  induction q using QuotientGroup.induction_on with | _ x
  obtain ⟨y, rfl⟩ := inv_surjective x
  rw [coindSupport_mk_inv_mem_iff, Set.mem_preimage,
    Subgroup.quotientSubgroupOfToQuotient_apply_mk, Subgroup.coe_inv, coindSupport_mk_inv_mem_iff,
    coindResOfLE_apply]

end Subgroup

end Representation
