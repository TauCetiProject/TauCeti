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
import TauCeti.RepresentationTheory.EquivariantExtension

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

If `G = φ(K) β(H)`, the map is injective. If moreover `H` and `K` are groups and `L` maps onto the
fibre product of `H` and `K` over `G`, it is bijective: a function `f` on `H` that is covariant
under `L` extends to `G` by `φ k * β h ↦ σ k (f h)`. Two cases are a supplement, where `φ` and `β`
are the inclusions of subgroups of `G`, and an inflation, where `β` is surjective.

The representation of `L` is any `τ` that acts through `σ`, rather than the composite of `σ` with
`α`, so that a representation of `L` given by a different formula can be used directly.

## Main definitions

* `Representation.coindPrecomp`: precomposition with `β`, as an `H`-equivariant map from `σ.coind φ`
  to `τ.coind ψ`.
* `Representation.coindResOfLE`: for subgroups `K ≤ H` of `G`, restriction to `H` of functions
  coinduced from `K` to `G`.
* `Representation.coindPrecompEquiv`: if `G`, `H` and `K` are groups, `G = φ(K) β(H)` and `L` maps
  onto the fibre product of `H` and `K` over `G`, precomposition with `β` is an isomorphism of
  representations of `H`.
* `Representation.coindPrecompEquivOfSurjective`: the case of a surjective `β : H →* G`, a subgroup
  `R` of `G` and a subgroup of `H` that contains the preimage of `R`.

* `Representation.coindRestrictFactor`: for a homomorphism `j : L →* G` and an element `h` of `G`
  that commutes with its image, the map that sends `f` to `l ↦ f (j l * h)`.

## Main results

* `Representation.coindPrecomp_injective`, `Representation.coindPrecomp_bijective`: the injectivity
  and the bijectivity of precomposition with `β`.
* `Representation.coindPrecompEquiv_symm_apply_mul`: the inverse of `coindPrecompEquiv` sends `f` to
  the function with the value `σ k (f h)` at `φ k * β h`.
* `Representation.coindRestrictFactor_ext`: if `j` has a retraction whose kernel commutes with its
  image, then the maps `coindRestrictFactor` for `h` in this kernel are jointly injective.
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

/-- If every element of `G` is a product `φ k * β h`, then a function coinduced along `φ` is
determined by its composite with `β`. -/
theorem coindPrecomp_injective (hcomm : φ.comp α = β.comp ψ) (hτ : ∀ x, τ x = σ (α x))
    (hG : ∀ g, ∃ k h, φ k * β h = g) : Function.Injective (coindPrecomp hcomm hτ) := by
  intro f₁ f₂ hf
  refine Subtype.ext (funext fun g ↦ ?_)
  obtain ⟨k, h, rfl⟩ := hG g
  have hh := congrArg (fun f ↦ f.val h) hf
  simp only [coindPrecomp_apply] at hh
  rw [f₁.property, f₂.property, hh]

end Square

section Group

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Monoid L]
  {φ : K →* G} {ψ : L →* H} {α : L →* K} {β : H →* G}
  {σ : Representation A K W} {τ : Representation A L W}

/-- Let `G`, `H` and `K` be groups. If every element of `G` is a product `φ k * β h` and `L` maps
onto the fibre product of `H` and `K` over `G`, then composition with `β` is a bijection of the
coinduced modules. -/
theorem coindPrecomp_bijective (hcomm : φ.comp α = β.comp ψ) (hτ : ∀ x, τ x = σ (α x))
    (hG : ∀ g, ∃ k h, φ k * β h = g) (hL : ∀ h k, β h = φ k → ∃ l, ψ l = h ∧ α l = k) :
    Function.Bijective (coindPrecomp hcomm hτ) := by
  refine ⟨coindPrecomp_injective hcomm hτ hG, fun f ↦ ?_⟩
  -- The fibre product condition is the overlap condition of the extension `φ k * β h ↦ σ k (f h)`.
  have hc : σ.CosetCompatible φ β ⊥ f.val := by
    refine (σ.cosetCompatible_iff φ β ⊥ f.val).mpr fun k h₁ h₂ hk ↦ ?_
    rw [Subgroup.mem_bot, mul_assoc, inv_mul_eq_one] at hk
    obtain ⟨l, hl, hl'⟩ := hL (h₁ * h₂⁻¹) k (by rw [map_mul, hk, map_inv, mul_inv_cancel_right])
    have hf := f.property l h₂
    rw [hl, inv_mul_cancel_right, hτ, hl'] at hf
    exact hf.symm
  exact ⟨⟨σ.cosetExtension φ β ⊥ f.val, σ.cosetExtension_mul_left φ β ⊥ f.val hc⟩,
    Subtype.ext (funext fun h ↦ (coindPrecomp_apply hcomm hτ _ h).trans
      (σ.cosetExtension_apply_map φ β ⊥ f.val hc h))⟩

/-- **Coinduction along a commutative square.** Let `G`, `H` and `K` be groups. If every element of
`G` is a product `φ k * β h` and `L` maps onto the fibre product of `H` and `K` over `G`, then
composition with `β` identifies the coinduction of `σ` along `φ`, restricted along `β`, with the
coinduction along `ψ` of a representation `τ` acting through `σ` along `α`. -/
noncomputable def coindPrecompEquiv (hcomm : φ.comp α = β.comp ψ) (hτ : ∀ x, τ x = σ (α x))
    (hG : ∀ g, ∃ k h, φ k * β h = g) (hL : ∀ h k, β h = φ k → ∃ l, ψ l = h ∧ α l = k) :
    Equiv ((σ.coind φ).comp β) (τ.coind ψ) :=
  .mk (.ofBijective (coindPrecomp hcomm hτ).toLinearMap (coindPrecomp_bijective hcomm hτ hG hL))
    (coindPrecomp hcomm hτ).isIntertwining'

/-- The function underlying `coindPrecompEquiv` is `coindPrecomp`. -/
theorem coe_coindPrecompEquiv (hcomm : φ.comp α = β.comp ψ) (hτ : ∀ x, τ x = σ (α x))
    (hG : ∀ g, ∃ k h, φ k * β h = g) (hL : ∀ h k, β h = φ k → ∃ l, ψ l = h ∧ α l = k) :
    ⇑(coindPrecompEquiv hcomm hτ hG hL) = coindPrecomp hcomm hτ :=
  (rfl)

/-- `coindPrecompEquiv` composes a coinduced function with `β`. -/
@[simp]
theorem coindPrecompEquiv_apply (hcomm : φ.comp α = β.comp ψ) (hτ : ∀ x, τ x = σ (α x))
    (hG : ∀ g, ∃ k h, φ k * β h = g) (hL : ∀ h k, β h = φ k → ∃ l, ψ l = h ∧ α l = k)
    (f : σ.coindV φ) (h : H) : (coindPrecompEquiv hcomm hτ hG hL f).val h = f.val (β h) :=
  coindPrecomp_apply hcomm hτ f h

/-- The inverse of `coindPrecompEquiv` sends `f` to the function with the value `f h` at `β h`. -/
@[simp]
theorem coindPrecompEquiv_symm_apply (hcomm : φ.comp α = β.comp ψ) (hτ : ∀ x, τ x = σ (α x))
    (hG : ∀ g, ∃ k h, φ k * β h = g) (hL : ∀ h k, β h = φ k → ∃ l, ψ l = h ∧ α l = k)
    (f : τ.coindV ψ) (h : H) :
    ((coindPrecompEquiv hcomm hτ hG hL).symm f).val (β h) = f.val h := by
  rw [← coindPrecompEquiv_apply hcomm hτ hG hL, Equiv.apply_symm_apply]

/-- The inverse of `coindPrecompEquiv` sends `f` to the function with the value `σ k (f h)` at
`φ k * β h`. -/
@[simp]
theorem coindPrecompEquiv_symm_apply_mul (hcomm : φ.comp α = β.comp ψ) (hτ : ∀ x, τ x = σ (α x))
    (hG : ∀ g, ∃ k h, φ k * β h = g) (hL : ∀ h k, β h = φ k → ∃ l, ψ l = h ∧ α l = k)
    (f : τ.coindV ψ) (k : K) (h : H) :
    ((coindPrecompEquiv hcomm hτ hG hL).symm f).val (φ k * β h) = σ k (f.val h) := by
  rw [((coindPrecompEquiv hcomm hτ hG hL).symm f).property, coindPrecompEquiv_symm_apply]

end Group

section Surjective

variable {G H : Type*} [Group G] [Group H] {β : H →* G} {R : Subgroup G} {S : Subgroup H}
  {α : S →* R} {σ : Representation A R W} {τ : Representation A S W}

/-- **Coinduction along a surjection.** Let `β : H →* G` be surjective, let `R` be a subgroup of `G`
and `S` a subgroup of `H` that contains the preimage of `R`, with `α : S →* R` the restriction of
`β`. Composition with `β` identifies the coinduction of `σ` from `R` to `G`, restricted along `β`,
with the coinduction from `S` to `H` of a representation `τ` acting through `σ` along `α`. -/
noncomputable def coindPrecompEquivOfSurjective (hβ : Function.Surjective β)
    (hα : ∀ s, (α s : G) = β s) (hS : ∀ h, β h ∈ R → h ∈ S) (hτ : ∀ x, τ x = σ (α x)) :
    Equiv ((σ.coind R.subtype).comp β) (τ.coind S.subtype) :=
  coindPrecompEquiv (MonoidHom.ext hα) hτ
    (fun g ↦ (hβ g).elim fun h hh ↦ ⟨1, h, by rw [map_one, one_mul, hh]⟩)
    fun h r hh ↦ ⟨⟨h, hS h (hh ▸ r.property)⟩, rfl, Subtype.ext ((hα _).trans hh)⟩

/-- `coindPrecompEquivOfSurjective` composes a coinduced function with `β`. -/
@[simp]
theorem coindPrecompEquivOfSurjective_apply (hβ : Function.Surjective β)
    (hα : ∀ s, (α s : G) = β s) (hS : ∀ h, β h ∈ R → h ∈ S) (hτ : ∀ x, τ x = σ (α x))
    (f : σ.coindV R.subtype) (h : H) :
    (coindPrecompEquivOfSurjective hβ hα hS hτ f).val h = f.val (β h) :=
  coindPrecompEquiv_apply _ _ _ _ f h

/-- The inverse of `coindPrecompEquivOfSurjective` sends `f` to the function with the value `f h`
at `β h`. -/
@[simp]
theorem coindPrecompEquivOfSurjective_symm_apply (hβ : Function.Surjective β)
    (hα : ∀ s, (α s : G) = β s) (hS : ∀ h, β h ∈ R → h ∈ S) (hτ : ∀ x, τ x = σ (α x))
    (f : τ.coindV S.subtype) (h : H) :
    ((coindPrecompEquivOfSurjective hβ hα hS hτ).symm f).val (β h) = f.val h :=
  coindPrecompEquiv_symm_apply _ _ _ _ f h

end Surjective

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

section Factor

variable {G L : Type*} [Group G] [Group L] {B : Subgroup G} {C : Subgroup L} {j : L →* G}
  {p : G →* L} {σ : Representation A B W} {τ : Representation A C W}

/-- **Restriction of a coinduced function to a translate of a factor.** If `h : G` commutes with the
image of `j : L → G`, then `f ↦ (l ↦ f (j l * h))` is an `L`-equivariant map from the coinduction of
`σ` from `B` to `G` to the coinduction of `τ` from `C` to `L`. Here `j` maps `C` to `B`, and `τ`
acts through `σ`. -/
def coindRestrictFactor (hj : C ≤ B.comap j) (hτ : ∀ x : C, τ x = σ ⟨j x, hj x.property⟩) {h : G}
    (hh : ∀ l, Commute h (j l)) :
    IntertwiningMap ((σ.coind B.subtype).comp j) (τ.coind C.subtype) :=
  (coindPrecomp (φ := B.subtype) (ψ := C.subtype) (β := j)
      (α := (j.subgroupComap B).comp (Subgroup.inclusion hj))
      (MonoidHom.ext fun _ ↦ (j.subgroupComap_apply_coe B _).symm) hτ).comp
    ⟨σ.coind B.subtype h, fun l ↦ ((hh l).map (σ.coind B.subtype)).eq⟩

/-- The value of `coindRestrictFactor` at `l` is `f (j l * h)`. -/
@[simp]
theorem coindRestrictFactor_apply_val (hj : C ≤ B.comap j)
    (hτ : ∀ x : C, τ x = σ ⟨j x, hj x.property⟩) {h : G} (hh : ∀ l, Commute h (j l))
    (f : σ.coindV B.subtype) (l : L) :
    (coindRestrictFactor hj hτ hh f).val l = f.val (j l * h) :=
  coindPrecomp_apply (α := (j.subgroupComap B).comp (Subgroup.inclusion hj))
    (MonoidHom.ext fun _ ↦ (j.subgroupComap_apply_coe B _).symm) hτ (σ.coind B.subtype h f) l

/-- If `p : G → L` is a retraction of `j` whose kernel commutes with the image of `j`, then a
coinduced function `f` on `G` is determined by the functions `l ↦ f (j l * h)` for `h ∈ ker p`. -/
theorem coindRestrictFactor_ext (hj : C ≤ B.comap j) (hτ : ∀ x : C, τ x = σ ⟨j x, hj x.property⟩)
    (hpj : ∀ l, p (j l) = l) (hcomm : ∀ h ∈ p.ker, ∀ l, Commute h (j l))
    {f f' : σ.coindV B.subtype}
    (hf : ∀ h : p.ker, coindRestrictFactor hj hτ (hcomm h h.property) f =
      coindRestrictFactor hj hτ (hcomm h h.property) f') : f = f' := by
  refine Subtype.ext (funext fun g ↦ ?_)
  have hg : (j (p g))⁻¹ * g ∈ p.ker := by simp [MonoidHom.mem_ker, hpj]
  simpa using congrArg (fun F : τ.coindV C.subtype ↦ F.val (p g)) (hf ⟨_, hg⟩)

end Factor

end Representation
