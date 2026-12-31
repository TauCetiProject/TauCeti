/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import TauCeti.Logic.Function.Extend

/-!
# Post-composition with a monoid homomorphism, one-point families and restriction

`MonoidHom.compLeft f I` applies `f : α →* β` coordinatewise to a family `I → α`. It sends the
one-point family `Pi.mulSingle i a` to the one-point family `Pi.mulSingle i (f a)`, since `f` sends
`1` to `1`; more generally, `f ∘ Pi.mulSingle i a = Pi.mulSingle i (f a)` holds for any
`1`-preserving map `f` (`TauCeti.map_comp_mulSingle`, `TauCeti.map_comp_single`).

Restriction `g ↦ fun i ↦ g (f i)` of a product of monoids along an injective map `f`, the monoid
homomorphism `MonoidHom.pi fun i ↦ Pi.evalMonoidHom G (f i)`, is surjective: extend by `1` off the
range of `f`.

## Main results

* `TauCeti.map_comp_mulSingle`, `TauCeti.map_comp_single`: composing a `1`- or `0`-preserving map
  with a one-point family gives the mapped one-point family.
* `TauCeti.single_ne_neg_single`: if `x ≠ -x`, then `Pi.single a x ≠ -Pi.single b x`.
* `TauCeti.neg_single_left_injective`: if `x ≠ 0`, then `a ↦ -Pi.single a x` is injective.
* `TauCeti.single_ne_one`: over at least two indices, `Pi.single i x ≠ 1` when `0 ≠ 1`.
* `TauCeti.const_mul_mulSingle_of_subsingleton`, `TauCeti.const_add_single_of_subsingleton`: over
  a subsingleton index type, a one-point family is constant, so it multiplies or adds coordinatewise
  into a constant family.
* `MonoidHom.compLeft_mulSingle`, `AddMonoidHom.compLeft_single`: post-composition maps
  one-point families to one-point families.
* `MonoidHom.piMap_mulSingle`, `AddMonoidHom.piMap_single`: a product of homomorphisms maps
  one-point families to one-point families.
* `Pi.exists_eq_mul_mulSingle`, `Pi.exists_eq_add_single`: an element of a product of monoids is an
  element commuting with the factor at `i`, times an element of this factor.
* `MonoidHom.pi_evalMonoidHom_surjective_of_injective`,
  `AddMonoidHom.pi_evalAddMonoidHom_surjective_of_injective`: restriction of a product of monoids
  along an injective map is surjective.
* `TauCeti.funLeftMonoidHom`: precomposition `(κ → G) →* (ι → G)` with a map `ι → κ`, with its
  functoriality `funLeftMonoidHom_id` and `funLeftMonoidHom_comp`.
* `Function.extend_const_eq_mulSingle`, `Function.extend_const_eq_single`: extending a constant
  family from a unique index type yields `Pi.mulSingle` / `Pi.single`.
* `Function.update_mul_mulSingle_self`, `Function.update_mul_mulSingle_of_ne`,
  `Function.update_mul_mulSingle_eq_update_mul`, `Function.update_div_mulSingle_eq_update_div` and
  their additive versions: how `Function.update` interacts with multiplying or dividing by a
  one-point family.
* `Function.uncurry_one`, `Function.uncurry_div` and their additive versions: uncurrying
  `α → β → M` commutes with the pointwise `1` and `/`.
* `Function.Involutive.add_self_comp_apply_eq`, `Function.Involutive.sub_self_comp_apply_eq_neg`:
  for an involution `σ`, `c + c ∘ σ` is `σ`-even and `c - c ∘ σ` is `σ`-odd.
-/

public section

/-- A single-coordinate vector is independent of the decidable equality on its index type. -/
theorem Pi.single_decidableEq {I : Type*} {M : I → Type*} [∀ i, Zero (M i)]
    [d : DecidableEq I] (i : I) (x : M i) :
    @Pi.single I M _ d i x = @Pi.single I M _ (Classical.decEq I) i x := by
  congr!

/-- An element of a product of monoids is the product of an element which commutes with the factor
at `i` and of an element of this factor. -/
@[to_additive /-- An element of a product of additive monoids is the sum of an element which commutes
with the factor at `i` and of an element of this factor. -/]
theorem Pi.exists_eq_mul_mulSingle {I : Type*} [DecidableEq I] {M : I → Type*}
    [∀ i, MulOneClass (M i)] (x : ∀ i, M i) (i : I) :
    ∃ y g, x = y * MonoidHom.mulSingle M i g ∧ ∀ h, Commute y (MonoidHom.mulSingle M i h) := by
  refine ⟨Function.update x i 1, x i, funext fun j ↦ ?_, fun h ↦ Pi.commute_iff.2 fun j ↦ ?_⟩ <;>
    obtain rfl | hij := eq_or_ne j i <;> simp [*]

namespace TauCeti

section FunLeft

variable (G : Type*) [MulOneClass G] {ι κ μ : Type*}

/-- Precomposition with a map `f : ι → κ` as a monoid homomorphism `(κ → G) →* (ι → G)`. -/
def funLeftMonoidHom (f : ι → κ) : (κ → G) →* (ι → G) :=
  MonoidHom.pi fun i => Pi.evalMonoidHom (fun _ : κ => G) (f i)

/-- The homomorphism `funLeftMonoidHom G f` sends `γ` to `γ ∘ f`. -/
@[simp]
theorem funLeftMonoidHom_apply (f : ι → κ) (γ : κ → G) : funLeftMonoidHom G f γ = γ ∘ f :=
  (rfl)

/-- Precomposition with the identity map is the identity homomorphism. -/
@[simp]
theorem funLeftMonoidHom_id : funLeftMonoidHom G (id : ι → ι) = MonoidHom.id _ :=
  MonoidHom.ext fun γ => by simp

/-- Precomposition with a composite `g ∘ f` is the composite of the precompositions. -/
theorem funLeftMonoidHom_comp (f : ι → κ) (g : κ → μ) :
    funLeftMonoidHom G (g ∘ f) = (funLeftMonoidHom G f).comp (funLeftMonoidHom G g) :=
  MonoidHom.ext fun γ => by simp [Function.comp_assoc]

end FunLeft

/-- A map preserving `1` applied coordinatewise to `Pi.mulSingle i a` gives
`Pi.mulSingle i (f a)`. -/
@[to_additive (attr := simp) /-- A map preserving `0` applied coordinatewise to `Pi.single i a`
gives `Pi.single i (f a)`. -/]
theorem map_comp_mulSingle {F α β I : Type*} [One α] [One β] [DecidableEq I] [FunLike F α β]
    [OneHomClass F α β] (f : F) (i : I) (a : α) :
    f ∘ Pi.mulSingle i a = Pi.mulSingle i (f a) :=
  (Pi.mulSingle_op (fun _ ↦ f) (fun _ ↦ map_one f) i a).symm

/-- If `x ≠ -x`, no one-point family `Pi.single a x` is the negative of another, `-Pi.single b x`:
over `ℤ`, the coordinate vectors `eₐ` and `-e_b` are distinct. -/
theorem single_ne_neg_single {ι M : Type*} [DecidableEq ι] [NegZeroClass M] {x : M}
    (hx : x ≠ -x) (a b : ι) : (Pi.single a x : ι → M) ≠ -Pi.single b x := by
  intro h
  have := congr_fun h a
  rcases eq_or_ne a b with rfl | hab
  · exact hx (by simpa using this)
  · rw [Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab, neg_zero] at this
    exact hx (by rw [this, neg_zero])

/-- If `x ≠ 0`, the negated one-point families `a ↦ -Pi.single a x` are pairwise distinct. -/
theorem neg_single_left_injective {ι M : Type*} [DecidableEq ι] [AddGroup M] {x : M}
    (hx : x ≠ 0) : Function.Injective (fun a ↦ -Pi.single a x : ι → ι → M) :=
  neg_injective.comp (Pi.single_left_injective hx)

/-- Over an index type with at least two elements, a one-point family is never the constant
family `1`, provided `0 ≠ 1`: it vanishes at every other index. -/
theorem single_ne_one {ι M : Type*} [DecidableEq ι] [Nontrivial ι] [Zero M] [One M]
    [NeZero (1 : M)] (i : ι) (x : M) : (Pi.single i x : ι → M) ≠ 1 := fun h => by
  obtain ⟨j, hj⟩ := exists_ne i
  exact NeZero.ne' (1 : M) (by simpa [Pi.single_eq_of_ne hj] using congrFun h j)

/-- Over a subsingleton index type, multiplying the constant family `x` by `Pi.mulSingle i y` gives
the constant family `x * y`. -/
@[to_additive /-- Over a subsingleton index type, adding `Pi.single i y` to the constant family `x`
gives the constant family `x + y`. -/]
theorem const_mul_mulSingle_of_subsingleton {ι M : Type*} [DecidableEq ι] [Subsingleton ι]
    [MulOneClass M] (i : ι) (x y : M) :
    ((fun _ => x : ι → M) * Pi.mulSingle i y) = fun _ => x * y := by
  rw [Subsingleton.pi_mulSingle_eq, Pi.mul_def]

end TauCeti

namespace MonoidHom

variable {α β I : Type*} [MulOneClass α] [MulOneClass β] [DecidableEq I]

/-- Post-composition with `f` sends the one-point family `Pi.mulSingle i a` to
`Pi.mulSingle i (f a)`. -/
@[to_additive (attr := simp) /-- Post-composition with `f` sends the one-point family
`Pi.single i a` to `Pi.single i (f a)`. -/]
theorem compLeft_mulSingle (f : α →* β) (i : I) (a : α) :
    f.compLeft I (Pi.mulSingle i a) = Pi.mulSingle i (f a) :=
  TauCeti.map_comp_mulSingle f i a

section PiMap

variable {M N : I → Type*} [∀ i, MulOneClass (M i)] [∀ i, MulOneClass (N i)]

/-- The product of the homomorphisms `f i` sends the one-point family `Pi.mulSingle i a` to
`Pi.mulSingle i (f i a)`. -/
@[to_additive (attr := simp) /-- The product of the homomorphisms `f i` sends the one-point family
`Pi.single i a` to `Pi.single i (f i a)`. -/]
theorem piMap_mulSingle (f : ∀ i, M i →* N i) (i : I) (a : M i) :
    MonoidHom.piMap f (Pi.mulSingle i a) = Pi.mulSingle i (f i a) :=
  funext fun j ↦ Pi.apply_mulSingle (fun i ↦ f i) (fun i ↦ map_one (f i)) i a j

/-- The product of the homomorphisms `f i`, restricted to one factor, is the homomorphism of that
factor. -/
@[to_additive /-- The product of the homomorphisms `f i`, restricted to one factor, is the
homomorphism of that factor. -/]
theorem piMap_comp_mulSingle (f : ∀ i, M i →* N i) (i : I) :
    (MonoidHom.piMap f).comp (MonoidHom.mulSingle M i) = (MonoidHom.mulSingle N i).comp (f i) :=
  MonoidHom.ext <| piMap_mulSingle f i

end PiMap

/-- Restriction `g ↦ fun i ↦ g (f i)` of a product of monoids along an injective map `f` is
surjective: extend by `1` off the range of `f`. -/
@[to_additive /-- Restriction `g ↦ fun i ↦ g (f i)` of a product of additive monoids along an
injective map `f` is surjective: extend by `0` off the range of `f`. -/]
theorem pi_evalMonoidHom_surjective_of_injective {σ τ : Type*} {G : τ → Type*}
    [∀ j, MulOneClass (G j)] {f : σ → τ} (hf : Function.Injective f) :
    Function.Surjective (MonoidHom.pi fun i ↦ Pi.evalMonoidHom G (f i)) :=
  hf.surjective_pi_comp_right 1

end MonoidHom

/-- Extending a constant family on a unique index type `κ` along `f : κ → ι` with fallback `1`
produces `Pi.mulSingle (f default) x`. -/
@[to_additive /-- Extending a constant family on a unique index type `κ` along `f : κ → ι` with
fallback `0` produces `Pi.single (f default) x`. -/]
theorem Function.extend_const_eq_mulSingle {κ ι α : Type*} [Unique κ] [DecidableEq ι]
    [One α] (f : κ → ι) (x : α) :
    Function.extend f (fun _ ↦ x) 1 = Pi.mulSingle (f default) x := by
  rw [← Subsingleton.pi_mulSingle_eq default x,
    (Function.injective_of_subsingleton f).extend_mulSingle]

namespace Function

variable {ι M : Type*} [DecidableEq ι] [MulOneClass M]

/-- Updating `f * Pi.mulSingle i b` at `i` forgets the one-point family. -/
@[to_additive (attr := simp) /-- Updating `f + Pi.single i b` at `i` forgets the one-point
family. -/]
theorem update_mul_mulSingle_self (f : ι → M) (i : ι) (b x : M) :
    update (f * Pi.mulSingle i b) i x = update f i x := by
  funext j
  rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Multiplying by a one-point family at `j` commutes with updating at another index `i`. -/
@[to_additive /-- Adding a one-point family at `j` commutes with updating at another index
`i`. -/]
theorem update_mul_mulSingle_of_ne (f : ι → M) {i j : ι} (h : j ≠ i) (b x : M) :
    update (f * Pi.mulSingle j b) i x = update f i x * Pi.mulSingle j b := by
  funext k
  rcases eq_or_ne k i with rfl | hk <;> simp [*, Pi.mulSingle_apply, h.symm]

/-- Multiplying an update at `i` by a one-point family at `i` multiplies the updated value. -/
@[to_additive (attr := simp) /-- Adding a one-point family at `i` to an update at `i` adds to
the updated value. -/]
theorem update_mul_mulSingle_eq_update_mul (f : ι → M) (i : ι) (x b : M) :
    update f i x * Pi.mulSingle i b = update f i (x * b) := by
  funext j
  rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Dividing an update at `i` by a one-point family at `i` divides the updated value. -/
@[to_additive (attr := simp) /-- Subtracting a one-point family at `i` from an update at `i`
subtracts from the updated value. -/]
theorem update_div_mulSingle_eq_update_div {G : Type*} [DivInvOneMonoid G] (f : ι → G) (i : ι)
    (x b : G) : update f i x / Pi.mulSingle i b = update f i (x / b) := by
  simpa only [Pi.mulSingle, div_one] using (update_div f (1 : ι → G) i x b).symm

end Function

namespace Function

variable {α β M : Type*}

/-- Uncurrying the constant family `1` gives the constant family `1`. -/
@[to_additive (attr := simp) /-- Uncurrying the constant family `0` gives the constant family
`0`. -/]
theorem uncurry_one [One M] : uncurry (1 : α → β → M) = 1 :=
  (rfl)

/-- Uncurrying commutes with pointwise division. -/
@[to_additive (attr := simp) /-- Uncurrying commutes with pointwise subtraction. -/]
theorem uncurry_div [Div M] (f g : α → β → M) : uncurry (f / g) = uncurry f / uncurry g :=
  (rfl)

end Function

namespace Function.Involutive

/-- For an involution `σ`, the symmetrization `c + c ∘ σ` is `σ`-even. -/
theorem add_self_comp_apply_eq {G M : Type*} [AddCommMagma M] {σ : G → G}
    (hσ : Function.Involutive σ) (c : G → M) (g : G) :
    (c + c ∘ σ) (σ g) = (c + c ∘ σ) g := by
  simp only [Pi.add_apply, Function.comp_apply, hσ g, add_comm]

/-- For an involution `σ`, the antisymmetrization `c - c ∘ σ` is `σ`-odd. -/
theorem sub_self_comp_apply_eq_neg {G M : Type*} [SubtractionMonoid M] {σ : G → G}
    (hσ : Function.Involutive σ) (c : G → M) (g : G) :
    (c - c ∘ σ) (σ g) = -((c - c ∘ σ) g) := by
  simp only [Pi.sub_apply, Function.comp_apply, hσ g, neg_sub]

end Function.Involutive
