/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.GroupTheory.GroupExtension.Basic
import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.Algebra.GroupAction.Trivial

/-!
# Group extensions built from a factor set

A *factor set* of a group `G` with values in a `G`-module `M` (written multiplicatively: `M` is a
commutative group carrying a `MulDistribMulAction` of `G`) is a normalized multiplicative
`2`-cocycle `α : G × G → M`. This file builds the group extension `1 → M → E_α → G → 1` it
determines: the underlying set is `M × G`, and the multiplication is the one of a semidirect
product twisted by `α`,

`⟨a, g⟩ * ⟨b, h⟩ = ⟨a * g • b * α (g, h), g * h⟩`.

The cocycle identity is exactly associativity of this product, and the normalization is exactly
what makes `⟨1, 1⟩` its identity, so both are carried as fields of `FactorSet` rather than as
hypotheses of the results below.

Two facts identify `α` as *the* factor set of the extension it builds. The set-theoretic section
`g ↦ ⟨1, g⟩` fails to be a homomorphism by exactly `α` (`TauCeti.FactorSet.canonicalSection_mul`),
and conjugating the copy of `M` inside the extension is the given action of `G` on `M`
(`TauCeti.FactorSet.mul_inl`). By the latter the copy of `M` is central exactly when `G` acts
trivially (`TauCeti.FactorSet.range_inl_le_center_iff`). For `M = kˣ` with the trivial action,
this central extension carries the linearization `TauCeti.IsProjectiveRep.linearization` of a
projective representation `ρ` of `G` with factor set `α`: the homomorphism
`E_α →* (V ≃ₗ[k] V)`, `⟨a, g⟩ ↦ a • ρ g`, which sends each element `inl a` of the central copy of
`kˣ` to multiplication by the scalar `a` and restricts to `ρ` along the canonical section.

A factor set is a multiplicative `2`-cocycle by definition, so no conversion is needed to reach
group cohomology: `groupCohomology.cocyclesOfIsMulCocycle₂ α.isMulCocycle₂` reads `α` as a
`2`-cocycle for the `ℤ`-linear representation of `G` on `Additive M`, the input to
`groupCohomology.H2`.

## Main definitions

* `TauCeti.FactorSet G M`: a normalized multiplicative `2`-cocycle `G × G → M`, bundled with its
  cocycle and normalization proofs.
* `TauCeti.FactorSet.Extension`: the twisted product `M × G` carrying the group structure above.
* `TauCeti.FactorSet.groupExtension`: that group as a `GroupExtension M _ G`, i.e. together with
  the inclusion of `M`, the projection to `G`, and the exactness proofs.
* `TauCeti.FactorSet.canonicalSection`: the section `g ↦ ⟨1, g⟩` of the projection.
* `TauCeti.FactorSet.rescaleEquiv`: the equivalence of extensions obtained by rescaling that
  section.
* `TauCeti.FactorSet.trivial`: the factor set that is constantly `1`.
* `TauCeti.FactorSet.map`: the pushforward of a factor set along a `G`-equivariant homomorphism of
  coefficient modules.
* `TauCeti.FactorSet.mapExtension`: the homomorphism of twisted products that this pushforward
  induces.
* `TauCeti.FactorSet.comap`: the pullback of a factor set along a homomorphism `f : G' →* G`
  compatible with the actions on `M`.
* `TauCeti.FactorSet.comapExtension`: the homomorphism `⟨a, g'⟩ ↦ ⟨a, f g'⟩` from the twisted
  product of the pullback to the twisted product of the factor set, over `f`.
* `TauCeti.FactorSet.instMul`: the pointwise product of two factor sets with values in the same
  module.
* `TauCeti.FactorSet.ofBimultiplicative`: the factor set of a map `G →* G →* M`, for a trivial
  action.
* `LinearMap.BilinMap.toBimultiplicative`: a bilinear map on `Additive A` read as a map
  `A →* A →* Multiplicative W`, the input of `TauCeti.FactorSet.ofBimultiplicative`.
* `TauCeti.FactorSet.extendHom`: for a trivial action, the homomorphism `x ↦ χ x.left` attached to
  a homomorphism `χ` out of `M` that kills every value of the factor set.
* `TauCeti.FactorSet.ofIsCocycle₂`: the factor set named by a normalized additive `2`-cocycle
  `G × G → Additive M`.

## Main results

* `TauCeti.FactorSet.canonicalSection_mul`: `σ g * σ h = inl (α (g, h)) * σ (g * h)`, so `α`
  measures the failure of the canonical section to be a homomorphism, and
  `TauCeti.FactorSet.inl_mul_canonicalSection`: every element of the extension is its `M`-component
  times the section at its `G`-component, so the two together determine a homomorphism out of the
  extension.
* `TauCeti.FactorSet.mul_inl`: conjugation moves the copy of `M` by the action of the image in `G`,
  so the extension induces the given action (`TauCeti.FactorSet.inducesAction_groupExtension`).
* `TauCeti.FactorSet.range_inl_le_center_iff`: the extension is central exactly when `G` acts
  trivially.
* `TauCeti.FactorSet.characterTwist_groupExtension_left` and
  `TauCeti.FactorSet.characterTwist_groupExtension_right`: when the extension is central, a
  character twist multiplies the `M`-component by the character value and keeps the
  `G`-component.
* `TauCeti.FactorSet.commutatorElement_eq_inl`: for commutative `G` acting trivially, the
  commutator of `x` and `y` is the ratio of the values of `α` on their images in the two orders.
* `TauCeti.FactorSet.forall_map_mul_left_iff` and `TauCeti.FactorSet.eq_extendHom`: for a trivial
  action, `x ↦ χ x.left` is multiplicative exactly when `χ` kills the factor set, and it is then the
  only homomorphism restricting to `χ` on `M` and trivial on the canonical section.
* `TauCeti.FactorSet.forall_canonicalSection_mul_iff`: the canonical section is a homomorphism
  exactly for the trivial factor set.
* `TauCeti.FactorSet.nonempty_groupExtensionEquiv`: cohomologous factor sets build equivalent
  extensions.
* `TauCeti.FactorSet.trivialMulEquiv`: the extension attached to the trivial factor set is the
  semidirect product, and `TauCeti.FactorSet.trivialSplitting` splits it.
* `TauCeti.isCoboundary₂_of_isCocycle₂_of_symm`: a symmetric `2`-cocycle of a commutative group,
  with values in a divisible abelian group with the trivial action, is a coboundary, because the
  commutative extension it defines splits.

## References

G. Karpilovsky, *Projective Representations
of Finite Groups*, Marcel Dekker (1985), Ch. 1, and I. M. Isaacs, *Character Theory of Finite
Groups*, AMS Chelsea (1976), Ch. 11.
-/

public section

namespace TauCeti

open groupCohomology

universe u v

variable (G : Type u) (M : Type v) [Group G] [CommGroup M] [MulDistribMulAction G M]

/-- A **factor set** of `G` with values in the `G`-module `M`: a multiplicative `2`-cocycle
`α : G × G → M` normalized by `α (1, 1) = 1`. The cocycle identity is Mathlib's
`groupCohomology.IsMulCocycle₂`; it gives associativity of `TauCeti.FactorSet.Extension`, while the
normalization makes `⟨1, 1⟩` the identity there. -/
structure FactorSet where
  /-- The underlying function of a factor set. -/
  toFun : G × G → M
  /-- A factor set satisfies the multiplicative `2`-cocycle identity. -/
  isMulCocycle₂' : IsMulCocycle₂ toFun
  /-- A factor set is normalized. Together with the cocycle identity this forces
  `α (1, g) = α (g, 1) = 1` for every `g`. -/
  map_one_one' : toFun (1, 1) = 1

namespace FactorSet

variable {G M}

instance instFunLike : FunLike (FactorSet G M) (G × G) M where
  coe := toFun
  coe_injective := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl

@[simp]
theorem coe_mk (f : G × G → M) (hf : IsMulCocycle₂ f) (hf₁ : f (1, 1) = 1) :
    ⇑(mk f hf hf₁) = f :=
  rfl

@[ext]
theorem ext {α β : FactorSet G M} (h : ∀ p : G × G, α p = β p) : α = β :=
  DFunLike.ext _ _ h

instance [Finite G] [Finite M] : Finite (FactorSet G M) :=
  DFunLike.finite (FactorSet G M)

section

variable (α : FactorSet G M)

/-- The cocycle identity of a factor set, restated for the coercion `⇑α` rather than for the
field `toFun`, so that it rewrites in the goals the rest of the API produces. -/
theorem isMulCocycle₂ : IsMulCocycle₂ ⇑α := α.isMulCocycle₂'

/-- The normalization of a factor set, restated for the coercion `⇑α` rather than for the field
`toFun`, so that it rewrites in the goals the rest of the API produces. Not `@[simp]`: the two
lemmas below subsume it. -/
theorem map_one_one : α (1, 1) = 1 := α.map_one_one'

/-- The normalization of a factor set, stated at `1 : G × G`. -/
@[simp]
theorem apply_one : α 1 = 1 := α.map_one_one

@[simp]
theorem map_one_fst (g : G) : α (1, g) = 1 := by
  rw [map_one_fst_of_isMulCocycle₂ α.isMulCocycle₂, map_one_one]

@[simp]
theorem map_one_snd (g : G) : α (g, 1) = 1 := by
  rw [map_one_snd_of_isMulCocycle₂ α.isMulCocycle₂, map_one_one, smul_one]

/-- The two values of a factor set on an element and its inverse agree up to the action. This is
what makes the inverse of `TauCeti.FactorSet.Extension` a two-sided inverse. -/
theorem smul_apply_inv_left (g : G) : g • α (g⁻¹, g) = α (g, g⁻¹) := by
  have h := smul_map_inv_div_map_inv_of_isMulCocycle₂ α.isMulCocycle₂ g
  rwa [map_one_one, map_one_snd, div_self', div_eq_one] at h

end

/-! ### The additive reading of a factor set -/

/-- **A factor set, read additively, is a `2`-cocycle.** The multiplicative cocycle identity of `α`
is the additive identity `groupCohomology.IsCocycle₂` for `Additive.ofMul ∘ α`, because the sum
and the action on `Additive M` are the product and the action on `M`. -/
theorem isCocycle₂_ofMul (α : FactorSet G M) :
    IsCocycle₂ fun p : G × G => Additive.ofMul (α p) :=
  fun g h j => congrArg Additive.ofMul (α.isMulCocycle₂ g h j)

section

variable {z : G × G → Additive M}

/-- **The factor set named by a normalized additive `2`-cocycle** `z : G × G → Additive M`, read
multiplicatively through `Additive.toMul`. -/
def ofIsCocycle₂ (hz : IsCocycle₂ z) (hz₁ : z (1, 1) = 0) : FactorSet G M where
  toFun p := (z p).toMul
  isMulCocycle₂' g h j := congrArg Additive.toMul (hz g h j)
  map_one_one' := congrArg Additive.toMul hz₁

@[simp]
theorem ofIsCocycle₂_apply (hz : IsCocycle₂ z) (hz₁ : z (1, 1) = 0) (p : G × G) :
    ofIsCocycle₂ hz hz₁ p = (z p).toMul :=
  (rfl)

end

/-! ### Pushforward along a coefficient map -/

section Map

variable {N : Type*} [CommGroup N] [MulDistribMulAction G N] (α : FactorSet G M) (f : M →*[G] N)

/-- **Pushforward of a factor set along an equivariant homomorphism of coefficient modules**: the
factor set `(g, h) ↦ f (α (g, h))` of `G` with values in `N`. -/
def map : FactorSet G N where
  toFun p := f (α p)
  isMulCocycle₂' g h j := by
    simp only [← map_mul, ← map_smul]
    exact congrArg f (α.isMulCocycle₂ g h j)
  map_one_one' := by simp

@[simp]
theorem map_apply (p : G × G) : α.map f p = f (α p) :=
  (rfl)

end Map

/-! ### Pullback along a homomorphism -/

section Comap

variable {G' : Type*} [Group G'] [MulDistribMulAction G' M] (f : G' →* G)
  (hf : ∀ (g : G') (m : M), g • m = f g • m)

/-- **The pullback of a factor set along a homomorphism** `f : G' →* G` compatible with the
actions on `M`: the factor set `(g'₁, g'₂) ↦ α (f g'₁, f g'₂)` of `G'`. -/
def comap (α : FactorSet G M) : FactorSet G' M where
  toFun p := α (f p.1, f p.2)
  isMulCocycle₂' g h j := by
    simpa only [map_mul, hf] using α.isMulCocycle₂ (f g) (f h) (f j)
  map_one_one' := by simp

@[simp]
theorem comap_apply (α : FactorSet G M) (p : G' × G') :
    α.comap f hf p = α (f p.1, f p.2) :=
  (rfl)

end Comap

/-! ### The product of two factor sets -/

section Mul

/-- **The product of two factor sets** with values in the same module: the pointwise product
`(g, h) ↦ α (g, h) * β (g, h)`. It is again a factor set because `M` is commutative and `G` acts
by group homomorphisms. Read additively it is the sum of the two `2`-cocycles, and the extension
it builds is the Baer sum of the extensions built from `α` and `β`. -/
instance instMul : Mul (FactorSet G M) where
  mul α β :=
    { toFun := fun p => α p * β p
      isMulCocycle₂' := fun g h j => by
        rw [mul_mul_mul_comm, α.isMulCocycle₂, β.isMulCocycle₂, mul_mul_mul_comm, smul_mul']
      map_one_one' := by simp }

@[simp]
theorem mul_apply (α β : FactorSet G M) (p : G × G) : (α * β) p = α p * β p :=
  (rfl)

theorem coe_mul (α β : FactorSet G M) : ⇑(α * β) = ⇑α * ⇑β :=
  (rfl)

end Mul

/-- The **twisted product** `M × G` attached to a factor set `α`: the underlying set of the group
extension of `G` by `M` that `α` determines, with multiplication
`⟨a, g⟩ * ⟨b, h⟩ = ⟨a * g • b * α (g, h), g * h⟩`. For the trivial factor set this is the
semidirect product `M ⋊ G` (`TauCeti.FactorSet.trivialMulEquiv`). -/
@[ext]
structure Extension (α : FactorSet G M) where
  /-- The `M`-component of an element of the twisted product. -/
  left : M
  /-- The `G`-component of an element of the twisted product. -/
  right : G

namespace Extension

/-- **The twisted product is `M × G` as a type.** It is the multiplication that the factor set
twists, not the underlying set. -/
def equivProd (α : FactorSet G M) : α.Extension ≃ M × G where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply {α : FactorSet G M} (x : α.Extension) :
    equivProd α x = (x.left, x.right) :=
  (rfl)

@[simp]
theorem equivProd_symm_apply {α : FactorSet G M} (p : M × G) :
    (equivProd α).symm p = ⟨p.1, p.2⟩ :=
  (rfl)

/-- The cardinality of a factor-set extension is the product of the cardinalities of its
coefficient group and quotient group. -/
@[simp]
theorem natCard (α : FactorSet G M) : Nat.card α.Extension = Nat.card M * Nat.card G := by
  rw [Nat.card_congr (equivProd α), Nat.card_prod]

variable {α : FactorSet G M}

instance [Finite G] [Finite M] : Finite α.Extension :=
  Finite.of_equiv _ (equivProd α).symm

instance instMul : Mul α.Extension where
  mul x y := ⟨x.left * x.right • y.left * α (x.right, y.right), x.right * y.right⟩

@[simp]
theorem mul_left (x y : α.Extension) :
    (x * y).left = x.left * x.right • y.left * α (x.right, y.right) :=
  rfl

@[simp]
theorem mul_right (x y : α.Extension) : (x * y).right = x.right * y.right := rfl

instance instOne : One α.Extension where one := ⟨1, 1⟩

@[simp] theorem one_left : (1 : α.Extension).left = 1 := rfl

@[simp] theorem one_right : (1 : α.Extension).right = 1 := rfl

instance instInv : Inv α.Extension where
  inv x := ⟨x.right⁻¹ • (x.left * α (x.right, x.right⁻¹))⁻¹, x.right⁻¹⟩

@[simp]
theorem inv_left (x : α.Extension) :
    x⁻¹.left = x.right⁻¹ • (x.left * α (x.right, x.right⁻¹))⁻¹ :=
  rfl

@[simp] theorem inv_right (x : α.Extension) : x⁻¹.right = x.right⁻¹ := rfl

/-- The `M`-component of associativity in the twisted product, which is exactly the cocycle
identity of `α` after collecting the two factor-set values. -/
private theorem mul_assoc_left (a b c : M) (g h j : G) :
    a * g • b * α (g, h) * (g * h) • c * α (g * h, j)
      = a * g • (b * h • c * α (h, j)) * α (g, h * j) :=
  calc a * g • b * α (g, h) * (g * h) • c * α (g * h, j)
      = a * g • b * (g • h • c) * (α (g * h, j) * α (g, h)) := by rw [mul_smul]; ac_rfl
    _ = a * g • b * (g • h • c) * (g • α (h, j) * α (g, h * j)) := by rw [α.isMulCocycle₂ g h j]
    _ = a * g • (b * h • c * α (h, j)) * α (g, h * j) := by simp only [smul_mul']; ac_rfl

/-- The `M`-component of `x⁻¹ * x` in the twisted product is trivial: the two values of `α` on
`x.right` and its inverse cancel by `TauCeti.FactorSet.smul_apply_inv_left`. -/
private theorem inv_mul_left (x : α.Extension) : (x⁻¹ * x).left = 1 := by
  have key : x.right⁻¹ • α (x.right, x.right⁻¹) = α (x.right⁻¹, x.right) := by
    simpa using α.smul_apply_inv_left x.right⁻¹
  simp only [mul_left, inv_left, inv_right, smul_inv', smul_mul', key, mul_assoc, inv_mul_cancel]

instance instGroup : Group α.Extension where
  mul_assoc x y z := by
    ext
    · simp only [mul_left, mul_right]
      exact mul_assoc_left _ _ _ _ _ _
    · exact mul_assoc _ _ _
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by
    ext
    · exact inv_mul_left x
    · simp

end Extension

section MapExtension

variable {N : Type*} [CommGroup N] [MulDistribMulAction G N]

/-- The homomorphism of twisted products induced by an equivariant coefficient homomorphism. -/
def mapExtension (α : FactorSet G M) (f : M →*[G] N) :
    α.Extension →* (α.map f).Extension where
  toFun x := ⟨f x.left, x.right⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_smul]

@[simp]
theorem mapExtension_left (α : FactorSet G M) (f : M →*[G] N) (x : α.Extension) :
    (α.mapExtension f x).left = f x.left := (rfl)

@[simp]
theorem mapExtension_right (α : FactorSet G M) (f : M →*[G] N) (x : α.Extension) :
    (α.mapExtension f x).right = x.right := (rfl)

end MapExtension

section ComapExtension

variable {G' : Type*} [Group G'] [MulDistribMulAction G' M] (f : G' →* G)
  (hf : ∀ (g : G') (m : M), g • m = f g • m)

/-- **The homomorphism of twisted products over `f`**: `⟨a, g'⟩ ↦ ⟨a, f g'⟩`, from the twisted
product of the pullback `α.comap f hf` to the twisted product of `α`. It is the identity on the
kernels (`TauCeti.FactorSet.comapExtension_comp_inl`) and covers `f`
(`TauCeti.FactorSet.rightHom_comp_comapExtension`). -/
def comapExtension (α : FactorSet G M) : (α.comap f hf).Extension →* α.Extension where
  toFun x := ⟨x.left, f x.right⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [hf]

@[simp]
theorem comapExtension_left (α : FactorSet G M) (x : (α.comap f hf).Extension) :
    (α.comapExtension f hf x).left = x.left :=
  (rfl)

@[simp]
theorem comapExtension_right (α : FactorSet G M) (x : (α.comap f hf).Extension) :
    (α.comapExtension f hf x).right = f x.right :=
  (rfl)

end ComapExtension

section

variable (α : FactorSet G M)

/-- The inclusion of `M` into the twisted product, as `a ↦ ⟨a, 1⟩`. -/
def inl : M →* α.Extension where
  toFun a := ⟨a, 1⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

@[simp] theorem inl_left (a : M) : (inl α a).left = a := (rfl)

@[simp] theorem inl_right (a : M) : (inl α a).right = 1 := (rfl)

/-- The projection of the twisted product onto `G`. -/
def rightHom : α.Extension →* G where
  toFun := Extension.right
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem rightHom_apply (x : α.Extension) : rightHom α x = x.right := (rfl)

/-- The projection of the twisted product onto `G` is the `G`-coordinate. -/
theorem coe_rightHom : ⇑(rightHom α) = fun x : α.Extension => x.right :=
  funext (rightHom_apply α)

/-- The induced map of extensions commutes with the coefficient inclusions. -/
@[simp]
theorem mapExtension_comp_inl {N : Type*} [CommGroup N] [MulDistribMulAction G N]
    (f : M →*[G] N) :
    (α.mapExtension f).comp (inl α) = (inl (α.map f)).comp f.toMonoidHom := by
  ext <;> rfl

/-- The induced map of extensions preserves the projection to the quotient group. -/
@[simp]
theorem rightHom_comp_mapExtension {N : Type*} [CommGroup N] [MulDistribMulAction G N]
    (f : M →*[G] N) :
    (rightHom (α.map f)).comp (α.mapExtension f) = rightHom α := by
  ext
  rfl

/-- The homomorphism of twisted products over `f` is the identity on the kernels. -/
@[simp]
theorem comapExtension_comp_inl {G' : Type*} [Group G'] [MulDistribMulAction G' M] (f : G' →* G)
    (hf : ∀ (g : G') (m : M), g • m = f g • m) :
    (α.comapExtension f hf).comp (inl (α.comap f hf)) = inl α := by
  ext a <;> simp

/-- The homomorphism of twisted products over `f` covers `f`. -/
@[simp]
theorem rightHom_comp_comapExtension {G' : Type*} [Group G'] [MulDistribMulAction G' M]
    (f : G' →* G) (hf : ∀ (g : G') (m : M), g • m = f g • m) :
    (rightHom α).comp (α.comapExtension f hf) = f.comp (rightHom (α.comap f hf)) := by
  ext x
  simp

theorem inl_injective : Function.Injective (inl α) := fun _ _ h => congrArg Extension.left h

-- The proof is adapted from Mathlib's `SemidirectProduct.range_inl_eq_ker_rightHom`.
theorem range_inl_eq_ker_rightHom : (inl α).range = (rightHom α).ker :=
  le_antisymm ((MonoidHom.range_le_ker_iff (inl α) (rightHom α)).2 (by ext a; simp))
    fun x hx => ⟨x.left, by ext <;> simp_all [MonoidHom.mem_ker]⟩

/-- An element of the extension lies in the image of `inl` exactly when its `G`-coordinate is
`1`. -/
theorem mem_range_inl_iff {x : α.Extension} : x ∈ (inl α).range ↔ x.right = 1 := by
  rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker, rightHom_apply]

theorem rightHom_surjective : Function.Surjective (rightHom α) := fun g => ⟨⟨1, g⟩, rfl⟩

/-- The group extension `1 → M → E_α → G → 1` determined by a factor set. -/
def groupExtension : GroupExtension M α.Extension G where
  inl := inl α
  rightHom := rightHom α
  inl_injective := inl_injective α
  range_inl_eq_ker_rightHom := range_inl_eq_ker_rightHom α
  rightHom_surjective := rightHom_surjective α

@[simp] theorem groupExtension_inl : α.groupExtension.inl = inl α := (rfl)

@[simp] theorem groupExtension_rightHom : α.groupExtension.rightHom = rightHom α := (rfl)

/-- The canonical set-theoretic section `g ↦ ⟨1, g⟩` of the projection. It fails to be a
homomorphism by exactly `α`; see `TauCeti.FactorSet.canonicalSection_mul`. -/
def canonicalSection : α.groupExtension.Section where
  toFun g := ⟨1, g⟩
  rightInverse_rightHom _ := rfl

@[simp] theorem canonicalSection_apply (g : G) : α.canonicalSection g = ⟨1, g⟩ := (rfl)

/-- The canonical section is normalized. Not `@[simp]`: `canonicalSection_apply` already rewrites
the left-hand side, to `⟨1, 1⟩`. -/
theorem canonicalSection_one : α.canonicalSection 1 = 1 := by ext <;> simp

/-- **A factor set is the factor set of the extension it builds**: the canonical section fails to
be a homomorphism by exactly `α`. -/
theorem canonicalSection_mul (g h : G) :
    α.canonicalSection g * α.canonicalSection h
      = inl α (α (g, h)) * α.canonicalSection (g * h) := by
  ext <;> simp

/-- The inverse of a value of the canonical section is the section at the inverse, corrected by the
value of `α` on `g` and `g⁻¹`. -/
theorem inv_canonicalSection (g : G) :
    (α.canonicalSection g)⁻¹ = inl α (g⁻¹ • (α (g, g⁻¹))⁻¹) * α.canonicalSection g⁻¹ := by
  ext <;> simp

/-- **Every element of the twisted product factors through the canonical section**, as its
`M`-component times the section at its `G`-component. Together with
`TauCeti.FactorSet.canonicalSection_mul` this reduces any statement about a homomorphism out of the
extension to its values on the copy of `M` and on the section. -/
theorem inl_mul_canonicalSection (x : α.Extension) :
    inl α x.left * α.canonicalSection x.right = x := by
  ext <;> simp

/-- Conjugation in the twisted product moves the copy of `M` by the action of the image in `G`.
The copy of `M` is normal for a second reason: it is a kernel,
by `TauCeti.FactorSet.range_inl_eq_ker_rightHom`. -/
theorem mul_inl (x : α.Extension) (a : M) : x * inl α a = inl α (x.right • a) * x := by
  ext <;> simp [mul_comm]

/-- Conjugation by an element of the copy of `M`, in coordinates. -/
theorem inl_mul_mul_inv_inl (a : M) (x : α.Extension) :
    inl α a * x * (inl α a)⁻¹ = ⟨a * x.left * x.right • a⁻¹, x.right⟩ := by
  rw [mul_inv_eq_iff_eq_mul]
  ext <;> simp [mul_comm, mul_left_comm]

/-- Conjugation by a value of the canonical section, in coordinates: the conjugation function
`h ↦ α (g, h) / α (g * h * g⁻¹, g)` of `α` at `g` appears in the `M`-component. -/
theorem canonicalSection_mul_mul_inv (g : G) (x : α.Extension) :
    α.canonicalSection g * x * (α.canonicalSection g)⁻¹ =
      ⟨g • x.left * (α (g, x.right) / α (g * x.right * g⁻¹, g)), g * x.right * g⁻¹⟩ := by
  rw [mul_inv_eq_iff_eq_mul]
  ext <;> simp [mul_assoc]

/-- The twisted product built from a factor set conjugates its kernel by the given action of `G`. -/
theorem inducesAction_groupExtension :
    GroupExtension.InducesAction α.groupExtension := by
  refine GroupExtension.inducesAction_iff.2 fun x a => ?_
  refine α.groupExtension.inl_injective ?_
  rw [GroupExtension.inl_conjAct_comm]
  simp only [groupExtension_inl, groupExtension_rightHom, rightHom_apply]
  rw [mul_inl, mul_inv_cancel_right]

/-- **The extension is central exactly when `G` acts trivially on `M`.** This is
`GroupExtension.InducesAction.range_inl_le_center_iff` for the twisted product, which
induces the given action by `TauCeti.FactorSet.inducesAction_groupExtension`. For `M = kˣ` with
the trivial action this is the central extension on which `TauCeti.IsProjectiveRep.linearization`
is defined: for a projective representation `ρ` with factor set `α`, that homomorphism
`⟨a, g⟩ ↦ a • ρ g` sends each `inl a` to multiplication by the scalar `a` and restricts to `ρ`
along `TauCeti.FactorSet.canonicalSection`. -/
theorem range_inl_le_center_iff :
    (inl α).range ≤ Subgroup.center α.Extension ↔ ∀ (g : G) (a : M), g • a = a := by
  simpa only [groupExtension_inl] using
    α.inducesAction_groupExtension.range_inl_le_center_iff

/-- A character twist of a central twisted product keeps the `G`-component. -/
theorem characterTwist_groupExtension_right
    (h : α.groupExtension.inl.range ≤ Subgroup.center α.Extension) (χ : G →* M)
    (x : α.Extension) :
    (GroupExtension.characterTwist α.groupExtension h χ x).right = x.right := by
  simp [GroupExtension.characterTwist_apply]

/-- A character twist of a central twisted product multiplies the `M`-component by the value of
the character at the `G`-component. -/
theorem characterTwist_groupExtension_left
    (h : α.groupExtension.inl.range ≤ Subgroup.center α.Extension) (χ : G →* M)
    (x : α.Extension) :
    (GroupExtension.characterTwist α.groupExtension h χ x).left = χ x.right * x.left := by
  simp [GroupExtension.characterTwist_apply]

end

section Commutator

open scoped commutatorElement

variable {A : Type*} [CommGroup A] [MulDistribMulAction A M] (α : FactorSet A M)

/-- **Commutators in a central extension of a commutative group.** When `A` is commutative and acts
trivially on `M`, the commutator of two elements of the extension lies in the copy of `M`, and it is
the ratio of the two values of `α` on their images, taken in the two orders. In particular it
depends only on those images. -/
theorem commutatorElement_eq_inl (h : ∀ (g : A) (a : M), g • a = a) (x y : α.Extension) :
    ⁅x, y⁆ = inl α (α (x.right, y.right) / α (y.right, x.right)) := by
  have hxy : x * y = inl α (α (x.right, y.right) / α (y.right, x.right)) * (y * x) := by
    ext
    · simp only [Extension.mul_left, inl_left, inl_right, h, Extension.mul_right, map_one_fst,
        mul_one]
      rw [div_mul_eq_mul_div, eq_div_iff_mul_eq']
      ac_rfl
    · simp only [Extension.mul_right, inl_right, one_mul]
      exact mul_comm _ _
  rw [commutatorElement_def, hxy]
  group

end Commutator

section ExtendHom

variable {A : Type*} [Monoid A] (α : FactorSet G M) (h : ∀ (g : G) (a : M), g • a = a)
  (χ : M →* A)

include h in
/-- **Reading off the `M`-component is multiplicative exactly when `χ` kills the factor set.** For
a trivial action, `x ↦ χ x.left` preserves multiplication on the twisted product if and only if
`χ (α (g, k)) = 1` for all `g` and `k`. -/
theorem forall_map_mul_left_iff :
    (∀ x y : α.Extension, χ (x * y).left = χ x.left * χ y.left) ↔ ∀ p, χ (α p) = 1 := by
  refine ⟨fun H p => ?_, fun H x y => by simp [h, H]⟩
  simpa using H ⟨1, p.1⟩ ⟨1, p.2⟩

/-- **The section-trivial extension of a homomorphism on the kernel.** For a trivial action and a
homomorphism `χ : M →* A` killing every value of `α`, the map `x ↦ χ x.left` is a homomorphism on
the twisted product. It restricts to `χ` on the copy of `M`
(`TauCeti.FactorSet.extendHom_comp_inl`), is trivial on the canonical section
(`TauCeti.FactorSet.extendHom_canonicalSection`), and is the only homomorphism with these two
properties (`TauCeti.FactorSet.eq_extendHom`). -/
def extendHom (hχ : ∀ p, χ (α p) = 1) : α.Extension →* A where
  toFun x := χ x.left
  map_one' := by simp
  map_mul' := (forall_map_mul_left_iff α h χ).2 hχ

variable (hχ : ∀ p, χ (α p) = 1)

@[simp]
theorem extendHom_apply (x : α.Extension) : α.extendHom h χ hχ x = χ x.left := (rfl)

/-- The section-trivial extension of `χ` restricts to `χ` on the copy of `M`. -/
@[simp]
theorem extendHom_comp_inl : (α.extendHom h χ hχ).comp (inl α) = χ := by
  ext
  simp

/-- The section-trivial extension of `χ` is trivial on the canonical section. -/
theorem extendHom_canonicalSection (g : G) : α.extendHom h χ hχ (α.canonicalSection g) = 1 := by
  simp

/-- **Uniqueness of the section-trivial extension.** A homomorphism out of the twisted product
that restricts to `χ` on the copy of `M` and is trivial on the canonical section is
`TauCeti.FactorSet.extendHom`. -/
theorem eq_extendHom (f : α.Extension →* A) (hf : ∀ a, f (inl α a) = χ a)
    (hs : ∀ g, f (α.canonicalSection g) = 1) : f = α.extendHom h χ hχ := by
  ext x
  rw [← inl_mul_canonicalSection α x]
  simp only [map_mul, hf, hs]
  simp

end ExtendHom

section Rescale

variable (α β : FactorSet G M) (x : G → M)
  (hx : ∀ g h : G, α (g, h) * x (g * h) = β (g, h) * (g • x h * x g))

include hx

/-- A rescaling turning one factor set into another is normalized. -/
theorem rescale_one : x 1 = 1 := by simpa using hx 1 1

/-- **Rescaling the canonical section by `x` turns the extension built from `α` into the one built
from `β`.** The hypothesis says that `α` and `β` differ by the coboundary of `x`; see
`TauCeti.FactorSet.nonempty_groupExtensionEquiv`. -/
def rescaleEquiv : α.groupExtension.Equiv β.groupExtension where
  toFun y := ⟨y.left * x y.right, y.right⟩
  invFun y := ⟨y.left * (x y.right)⁻¹, y.right⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_mul' y z := by
    ext
    · simp only [Extension.mul_left, Extension.mul_right]
      rw [mul_assoc, hx, smul_mul']
      ac_rfl
    · rfl
  inl_comm := by
    funext a
    ext <;> simp [rescale_one α β x hx]
  rightHom_comm := rfl

@[simp]
theorem rescaleEquiv_apply (y : α.Extension) :
    rescaleEquiv α β x hx y = ⟨y.left * x y.right, y.right⟩ :=
  (rfl)

@[simp]
theorem rescaleEquiv_symm_apply (y : β.Extension) :
    (rescaleEquiv α β x hx).symm y = ⟨y.left * (x y.right)⁻¹, y.right⟩ :=
  (rfl)

end Rescale

section

variable (α β : FactorSet G M)

/-- The coboundary relation `g • x h / x (g * h) * x g = α (g, h) / β (g, h)` between two factor
sets, rearranged into the hypothesis of `TauCeti.FactorSet.rescaleEquiv`. -/
theorem smul_div_mul_eq_div_iff {x : G → M} {g h : G} :
    g • x h / x (g * h) * x g = α (g, h) / β (g, h) ↔
      α (g, h) * x (g * h) = β (g, h) * (g • x h * x g) := by
  rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul, mul_comm (β (g, h)), eq_comm]

/-- **Cohomologous factor sets build equivalent extensions.** Two factor sets whose quotient is a
multiplicative `2`-coboundary give equivalent group extensions of `G` by `M`, the equivalence
rescaling the canonical section by the function the coboundary comes from. -/
theorem nonempty_groupExtensionEquiv (h : IsMulCoboundary₂ fun p : G × G => α p / β p) :
    Nonempty (α.groupExtension.Equiv β.groupExtension) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨rescaleEquiv α β x fun g h => (smul_div_mul_eq_div_iff α β).1 (hx g h)⟩

end

section Trivial

variable (G M)

/-- The **trivial factor set**, constantly `1`. Its extension is the semidirect product
(`TauCeti.FactorSet.trivialMulEquiv`) and is split (`TauCeti.FactorSet.trivialSplitting`). -/
def trivial : FactorSet G M where
  toFun _ := 1
  isMulCocycle₂' g h j := by simp
  map_one_one' := rfl

@[simp] theorem trivial_apply (p : G × G) : trivial G M p = 1 := (rfl)

/-- The extension attached to the trivial factor set is the semidirect product of `M` by `G`. -/
def trivialMulEquiv : (trivial G M).Extension ≃* M ⋊[MulDistribMulAction.toMulAut G M] G where
  toFun x := ⟨x.left, x.right⟩
  invFun x := ⟨x.left, x.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by ext <;> simp

@[simp]
theorem trivialMulEquiv_apply (x : (trivial G M).Extension) :
    trivialMulEquiv G M x = ⟨x.left, x.right⟩ :=
  (rfl)

@[simp]
theorem trivialMulEquiv_symm_apply (x : M ⋊[MulDistribMulAction.toMulAut G M] G) :
    (trivialMulEquiv G M).symm x = ⟨x.left, x.right⟩ :=
  (rfl)

/-- The extension attached to the trivial factor set is split: there the canonical section is a
homomorphism. -/
def trivialSplitting : (trivial G M).groupExtension.Splitting :=
  GroupExtension.Splitting.mk
    { toFun g := ⟨1, g⟩
      map_one' := rfl
      map_mul' _ _ := by ext <;> simp }
    fun _ => rfl

@[simp] theorem trivialSplitting_apply (g : G) : trivialSplitting G M g = ⟨1, g⟩ := (rfl)

variable {G M} in
/-- **The canonical section is a homomorphism exactly for the trivial factor set.** This is the
converse of `TauCeti.FactorSet.trivialSplitting`: a nontrivial value of `α` is a failure of
multiplicativity of the section, by `TauCeti.FactorSet.canonicalSection_mul`. -/
theorem forall_canonicalSection_mul_iff (α : FactorSet G M) :
    (∀ g h : G, α.canonicalSection (g * h) = α.canonicalSection g * α.canonicalSection h) ↔
      α = trivial G M := by
  simp only [canonicalSection_mul, right_eq_mul, map_eq_one_iff _ (inl_injective α)]
  exact ⟨fun hα => ext fun p => by simpa using hα p.1 p.2, fun hα g h => by simp [hα]⟩

end Trivial

section Bimultiplicative

/-- **A bimultiplicative map is a factor set for a trivial action.** For a map `β : G →* G →* M`
that is multiplicative in each variable, both sides of the cocycle identity are the product of
`β g h`, `β g j` and `β h j`. Bilinear sign cocycles on lattices, such as the ordered sign cocycle
`Matrix.signFactorSet` of an integer matrix, are of this form. -/
def ofBimultiplicative (β : G →* G →* M) (h : ∀ (g : G) (a : M), g • a = a) : FactorSet G M where
  toFun p := β p.1 p.2
  isMulCocycle₂' g k j := by
    simp only [map_mul, _root_.mul_apply, h, mul_comm, mul_left_comm]
  map_one_one' := by simp

@[simp]
theorem ofBimultiplicative_apply (β : G →* G →* M) (h : ∀ (g : G) (a : M), g • a = a)
    (p : G × G) : ofBimultiplicative β h p = β p.1 p.2 :=
  (rfl)

/-- **A bilinear map read as a bimultiplicative map.** A bilinear map `β` on the additive group
`Additive A` of a commutative monoid `A`, with values in `W`, is the map
`A →* A →* Multiplicative W` sending `a` and `b` to `ofAdd (β (ofMul a) (ofMul b))`, the input
shape of `TauCeti.FactorSet.ofBimultiplicative`. -/
def _root_.LinearMap.BilinMap.toBimultiplicative {R A W : Type*} [CommSemiring R] [CommMonoid A]
    [AddCommMonoid W] [Module R (Additive A)] [Module R W]
    (β : LinearMap.BilinMap R (Additive A) W) : A →* A →* Multiplicative W where
  toFun a :=
    { toFun b := Multiplicative.ofAdd (β (Additive.ofMul a) (Additive.ofMul b))
      map_one' := by simp
      map_mul' x y := by simp [← ofAdd_add] }
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [← ofAdd_add]

/-- `LinearMap.BilinMap.toBimultiplicative β` sends `a` and `b` to
`ofAdd (β (ofMul a) (ofMul b))`. -/
@[simp]
theorem _root_.LinearMap.BilinMap.toBimultiplicative_apply {R A W : Type*} [CommSemiring R]
    [CommMonoid A] [AddCommMonoid W] [Module R (Additive A)] [Module R W]
    (β : LinearMap.BilinMap R (Additive A) W) (a b : A) :
    β.toBimultiplicative a b = Multiplicative.ofAdd (β (Additive.ofMul a) (Additive.ofMul b)) :=
  (rfl)

end Bimultiplicative

end FactorSet

section Symmetric

open scoped commutatorElement

/-- **A symmetric `2`-cocycle of a commutative group with divisible coefficients is a
coboundary.** Let `A` be a commutative group acting trivially on a divisible abelian group `D`.
Every `2`-cocycle `f : A × A → D` with `f (a, b) = f (b, a)` is a `2`-coboundary. -/
theorem isCoboundary₂_of_isCocycle₂_of_symm {A D : Type*} [CommGroup A] [AddCommGroup D]
    [IsDivisibleBy D ℕ] [SMul A D] (htriv : ∀ (g : A) (d : D), g • d = d) {f : A × A → D}
    (hf : IsCocycle₂ f) (hsymm : ∀ a b, f (a, b) = f (b, a)) : IsCoboundary₂ f := by
  -- The central extension of `A` by `D` with the normalized factor set `f - f (1, 1)` is
  -- commutative, because its commutators are `f (a, b) - f (b, a)`
  -- (`TauCeti.FactorSet.commutatorElement_eq_inl`). As `D` is divisible, the inclusion of `D` has
  -- a retraction `r`, and `f` is the coboundary of `a ↦ r (σ a) + f (1, 1)`, for the canonical
  -- section `σ`.
  let _ := trivialMulDistribMulAction A (Multiplicative D)
  let α : FactorSet A (Multiplicative D) :=
    { toFun p := Multiplicative.ofAdd (f p - f (1, 1))
      isMulCocycle₂' g h j := by
        have hc := hf g h j
        rw [htriv] at hc
        simp only [trivialMulDistribMulAction_smul, ← ofAdd_add, sub_add_sub_comm, hc]
      map_one_one' := by simp }
  have hα (p : A × A) : (α p).toAdd = f p - f (1, 1) := by simp [α]
  have hcomm (x y : α.Extension) : x * y = y * x := by
    rw [← commutatorElement_eq_one_iff_mul_comm,
      FactorSet.commutatorElement_eq_inl α trivialMulDistribMulAction_smul]
    simp [α, hsymm x.right y.right]
  let _ : CommGroup α.Extension := { (inferInstance : Group α.Extension) with mul_comm := hcomm }
  -- as `D` is divisible, the inclusion of the kernel has a retraction `r`
  obtain ⟨r, hr⟩ := (Module.Baer.of_isDivisibleBy D).extension_property_addMonoidHom
    (FactorSet.inl α).toAdditive (FactorSet.inl_injective α)
    (AddEquiv.additiveMultiplicative D).toAddMonoidHom
  have hri (m : Multiplicative D) : r (Additive.ofMul (FactorSet.inl α m)) = m.toAdd := by
    simpa using DFunLike.congr_fun hr (Additive.ofMul m)
  refine ⟨fun a ↦ r (Additive.ofMul (α.canonicalSection a)) + f (1, 1), fun a b ↦ ?_⟩
  -- apply `r` to `σ a * σ b = inl (α (a, b)) * σ (a * b)`
  have h := congrArg (fun x ↦ r (Additive.ofMul x)) (α.canonicalSection_mul a b)
  simp only [ofMul_mul, map_add, hri, hα] at h
  simp only [htriv]
  rw [← sub_eq_zero] at h ⊢
  convert h using 1
  abel

end Symmetric

end TauCeti
