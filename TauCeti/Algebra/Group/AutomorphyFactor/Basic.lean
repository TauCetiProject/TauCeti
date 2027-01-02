/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
import TauCeti.Algebra.GroupAction.TypeTags

/-!
# Automorphy factors

Let a monoid `G` act on the left on a set `X`, and let `H` be a monoid. An *automorphy factor*
`J : AutomorphyFactor G X H` is a function `J : G → X → H` with

* `J 1 x = 1` (normalization), and
* `J (g * h) x = J g (h • x) * J h x` (the cocycle law, with the base point shifted to `h • x` in
  the first factor).

When `H` acts on a coefficient `V`, a *section* of `J` is a function `f : X → V` with the
transformation law `f (g • x) = J g x • f x`; the cocycle law is exactly what applying this law
twice requires. The typical coefficient group is `H = V ≃ₗ[R] V`, acting on `V` by evaluation, whose
product is composition, so that the cocycle law reads `J (g * h) x = J g (h • x) ∘ J h x`. The
scalar factors of classical modular forms take values in `H = ℂˣ` acting on `V = ℂ`, for example
`J g τ = (c τ + d) ^ k` for `g = [a, b; c, d]` in `SL(2, ℤ)` acting on the upper half-plane.

A frame change by `u : X → H` replaces `J` by `J' g x = u (g • x) * J g x * (u x)⁻¹`
(`AutomorphyFactor.changeFrame`). It is an action of the group `X → H` on automorphy factors, and
`f ↦ (x ↦ u x • f x)` identifies the sections of `J` with those of `J'`
(`AutomorphyFactor.changeFrameSectionsEquiv`). Factors with values in a commutative monoid
(respectively group) form a commutative monoid (respectively group) under pointwise
multiplication; for scalar factors this is the addition of weights.

Conversely, a scalar transformation law detects the cocycle law at every point where the section
does not vanish (`TauCeti.AutomorphicBundles.cocycle_at_of_automorphy_of_ne_zero`), so a nowhere
vanishing scalar section determines an automorphy factor (`AutomorphyFactor.ofNeZero`). At a zero of
the section nothing can be deduced: the zero function satisfies the transformation law for every
function `J`.

## Main declarations

* `TauCeti.AutomorphicBundles.AutomorphyFactor`: normalized functional automorphy factors.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.sections`: the module of sections of a factor.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.changeFrame`: gauge change by a frame `u : X → H`.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.changeFrameSectionsEquiv`: the induced isomorphism
  of section modules.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.map_mul_inv_rev`: the cocycle law of the right base
  action `x ↦ g⁻¹ • x`.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.apply_ofAdd_add`,
  `TauCeti.AutomorphicBundles.AutomorphyFactor.changeFrame_apply_ofAdd`: the cocycle law and the
  change of frame for the translations of a module by a submodule, written additively.
* `TauCeti.AutomorphicBundles.cocycle_at_of_automorphy_of_ne_zero`: a scalar transformation law
  forces the cocycle law where the section is nonzero.

## References

* Kai-Wen Lan, *An example-based introduction to Shimura varieties*, §4.2.7, pp. 49–50. The scalar
  cocycle printed on p. 49 omits the shift of the base point in its first factor; the law here is
  the one forced by the transformation law, and agrees with Mathlib's
  `UpperHalfPlane.denom_cocycle`.
* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*,
  in *Automorphic forms, Shimura varieties, and L-functions I*, 1990, III §2.
-/

public section

namespace TauCeti.AutomorphicBundles

/-- A normalized automorphy factor for a left action of `G` on `X` with values in a monoid `H`: a
function `J : G → X → H` with `J 1 x = 1` and `J (g * h) x = J g (h • x) * J h x`. -/
structure AutomorphyFactor (G X H : Type*) [Monoid G] [MulAction G X] [Monoid H] where
  /-- The value `J g x` of the factor at `g : G` and `x : X`. -/
  toFun : G → X → H
  map_one' : ∀ x, toFun 1 x = 1
  map_mul' : ∀ g h x, toFun (g * h) x = toFun g (h • x) * toFun h x

namespace AutomorphyFactor

section Monoid

variable {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H]

instance : FunLike (AutomorphyFactor G X H) G (X → H) where
  coe := toFun
  coe_injective J J' h := by cases J; cases J'; congr

@[simp]
theorem toFun_eq_coe (J : AutomorphyFactor G X H) : J.toFun = ⇑J := rfl

@[simp]
theorem coe_mk (f : G → X → H) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : AutomorphyFactor G X H) = f := rfl

/-- Two automorphy factors with the same value at every `g` and `x` are equal. -/
@[ext]
theorem ext {J J' : AutomorphyFactor G X H} (h : ∀ g x, J g x = J' g x) : J = J' :=
  DFunLike.coe_injective <| funext fun g ↦ funext (h g)

@[simp]
protected theorem map_one (J : AutomorphyFactor G X H) (x : X) : J 1 x = 1 :=
  J.map_one' x

@[simp]
protected theorem map_mul (J : AutomorphyFactor G X H) (g h : G) (x : X) :
    J (g * h) x = J g (h • x) * J h x :=
  J.map_mul' g h x

/-- A monoid homomorphism gives an automorphy factor independent of the base point. -/
def ofMonoidHom (ρ : G →* H) : AutomorphyFactor G X H where
  toFun g _ := ρ g
  map_one' _ := map_one ρ
  map_mul' g h _ := map_mul ρ g h

@[simp] theorem ofMonoidHom_apply (ρ : G →* H) (g : G) (x : X) :
    (ofMonoidHom ρ : AutomorphyFactor G X H) g x = ρ g := (rfl)

/-- The trivial automorphy factor, with every value `1`. -/
instance : One (AutomorphyFactor G X H) :=
  ⟨⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun _ _ _ ↦ (mul_one 1).symm⟩⟩

@[simp]
theorem one_apply (g : G) (x : X) : (1 : AutomorphyFactor G X H) g x = 1 := rfl

@[simp, norm_cast]
theorem coe_one : ⇑(1 : AutomorphyFactor G X H) = 1 := rfl

instance : Inhabited (AutomorphyFactor G X H) := ⟨1⟩

end Monoid

/-! ### The right base action -/

section InverseBase

variable {G X H : Type*} [Group G] [MulAction G X] [Monoid H]

/-- The cocycle law of the right base action `x ↦ g⁻¹ • x`: the right factor `(x, g) ↦ J g⁻¹ x`
satisfies `J (g * h)⁻¹ x = J h⁻¹ (g⁻¹ • x) * J g⁻¹ x`. -/
theorem map_mul_inv_rev (J : AutomorphyFactor G X H) (g h : G) (x : X) :
    J (g * h)⁻¹ x = J h⁻¹ (g⁻¹ • x) * J g⁻¹ x := by
  rw [mul_inv_rev, AutomorphyFactor.map_mul]

end InverseBase

section GroupValued

variable {G X H : Type*} [Group G] [MulAction G X] [DivisionMonoid H]

/-- The value of an automorphy factor at `g⁻¹` and the translated point `g • x` is the inverse of
its value at `g` and `x`. -/
@[simp]
theorem map_inv_smul (J : AutomorphyFactor G X H) (g : G) (x : X) :
    J g⁻¹ (g • x) = (J g x)⁻¹ := by
  apply (DivisionMonoid.inv_eq_of_mul (J g x) _ ?_).symm
  simpa only [mul_inv_cancel, AutomorphyFactor.map_one, inv_smul_smul] using
    (J.map_mul g g⁻¹ (g • x)).symm

/-- An inverse acts by the inverse factor evaluated at the translated point. -/
theorem map_inv (J : AutomorphyFactor G X H) (g : G) (x : X) :
    J g⁻¹ x = (J g (g⁻¹ • x))⁻¹ := by
  simpa only [smul_inv_smul] using J.map_inv_smul g (g⁻¹ • x)

end GroupValued

/-! ### Pointwise products -/

section Commutative

variable {G X H : Type*} [Monoid G] [MulAction G X]

section CommMonoid

variable [CommMonoid H]

instance : Mul (AutomorphyFactor G X H) where
  mul J J' := ⟨fun g x ↦ J g x * J' g x, fun x ↦ by simp, fun g h x ↦ by
    simp only [AutomorphyFactor.map_mul]; exact mul_mul_mul_comm _ _ _ _⟩

@[simp]
theorem mul_apply (J J' : AutomorphyFactor G X H) (g : G) (x : X) :
    (J * J') g x = J g x * J' g x := rfl

@[simp, norm_cast]
theorem coe_mul (J J' : AutomorphyFactor G X H) : ⇑(J * J') = ⇑J * ⇑J' := rfl

instance : Pow (AutomorphyFactor G X H) ℕ where
  pow J n := ⟨fun g x ↦ J g x ^ n, fun x ↦ by simp, fun g h x ↦ by simp [mul_pow]⟩

@[simp]
theorem pow_apply (J : AutomorphyFactor G X H) (n : ℕ) (g : G) (x : X) :
    (J ^ n) g x = J g x ^ n := rfl

@[simp, norm_cast]
theorem coe_pow (J : AutomorphyFactor G X H) (n : ℕ) : ⇑(J ^ n) = ⇑J ^ n := rfl

/-- Automorphy factors with values in a commutative monoid form a commutative monoid under
pointwise multiplication. -/
instance : CommMonoid (AutomorphyFactor G X H) :=
  DFunLike.coe_injective.commMonoid _ coe_one coe_mul coe_pow

end CommMonoid

section CommGroup

variable [CommGroup H]

instance : Inv (AutomorphyFactor G X H) where
  inv J := ⟨fun g x ↦ (J g x)⁻¹, fun x ↦ by simp, fun g h x ↦ by simp [mul_comm]⟩

@[simp]
theorem inv_apply (J : AutomorphyFactor G X H) (g : G) (x : X) : J⁻¹ g x = (J g x)⁻¹ := rfl

@[simp, norm_cast]
theorem coe_inv (J : AutomorphyFactor G X H) : ⇑J⁻¹ = (⇑J)⁻¹ := rfl

instance : Div (AutomorphyFactor G X H) where
  div J J' := ⟨fun g x ↦ J g x / J' g x, fun x ↦ by simp, fun g h x ↦ by
    simp only [AutomorphyFactor.map_mul]; exact mul_div_mul_comm _ _ _ _⟩

@[simp]
theorem div_apply (J J' : AutomorphyFactor G X H) (g : G) (x : X) :
    (J / J') g x = J g x / J' g x := rfl

@[simp, norm_cast]
theorem coe_div (J J' : AutomorphyFactor G X H) : ⇑(J / J') = ⇑J / ⇑J' := rfl

instance : Pow (AutomorphyFactor G X H) ℤ where
  pow J n := ⟨fun g x ↦ J g x ^ n, fun x ↦ by simp, fun g h x ↦ by simp [mul_zpow]⟩

@[simp]
theorem zpow_apply (J : AutomorphyFactor G X H) (n : ℤ) (g : G) (x : X) :
    (J ^ n) g x = J g x ^ n := rfl

@[simp, norm_cast]
theorem coe_zpow (J : AutomorphyFactor G X H) (n : ℤ) : ⇑(J ^ n) = ⇑J ^ n := rfl

/-- Automorphy factors with values in a commutative group form a commutative group under pointwise
multiplication. -/
instance : CommGroup (AutomorphyFactor G X H) :=
  DFunLike.coe_injective.commGroup _ coe_one coe_mul coe_inv coe_div coe_pow coe_zpow

end CommGroup

end Commutative

/-! ### Change of frame -/

section ChangeFrame

variable {G X H : Type*} [Monoid G] [MulAction G X] [Group H]

/-- The automorphy factor `J' g x = u (g • x) * J g x * (u x)⁻¹` obtained from `J` by the change of
frame `u : X → H`. -/
def changeFrame (J : AutomorphyFactor G X H) (u : X → H) : AutomorphyFactor G X H where
  toFun g x := u (g • x) * J g x * (u x)⁻¹
  map_one' x := by simp
  map_mul' g h x := by simp [mul_smul, mul_assoc]

@[simp]
theorem changeFrame_apply (J : AutomorphyFactor G X H) (u : X → H) (g : G) (x : X) :
    J.changeFrame u g x = u (g • x) * J g x * (u x)⁻¹ := (rfl)

/-- A frame change conjugates the action of each point stabilizer, so it cannot remove
a nontrivial stabilizer action on the fibre. -/
theorem changeFrame_eq_one_iff_of_smul_eq (J : AutomorphyFactor G X H) (u : X → H)
    {g : G} {x : X} (hg : g • x = x) :
    J.changeFrame u g x = 1 ↔ J g x = 1 := by
  rw [changeFrame_apply, hg, conj_eq_one_iff]

/-- Changing frame by the constant identity frame does nothing. -/
@[simp]
theorem changeFrame_one (J : AutomorphyFactor G X H) : J.changeFrame 1 = J := by
  ext; simp

/-- Changing frame first by `u` and then by `v` is changing frame by `x ↦ v x * u x`. -/
@[simp]
theorem changeFrame_changeFrame (J : AutomorphyFactor G X H) (u v : X → H) :
    (J.changeFrame u).changeFrame v = J.changeFrame (v * u) := by
  ext; simp [mul_assoc]

end ChangeFrame

/-! ### Translations by a submodule -/

section Translation

open Multiplicative

variable {R V H : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {L : Submodule R V}

/-- The cocycle law of an automorphy factor for translations, written additively. -/
theorem apply_ofAdd_add [Monoid H] (J : AutomorphyFactor (Multiplicative L) V H) (l m : L)
    (z : V) : J (ofAdd (l + m)) z = J (ofAdd l) (z + m) * J (ofAdd m) z := by
  rw [ofAdd_add, J.map_mul, Submodule.multiplicative_smul_eq_add, toAdd_ofAdd, add_comm z]

/-- The change of frame of an automorphy factor for translations, written additively. -/
theorem changeFrame_apply_ofAdd [Group H] (J : AutomorphyFactor (Multiplicative L) V H)
    (u : V → H) (l : L) (z : V) :
    J.changeFrame u (ofAdd l) z = u (z + l) * J (ofAdd l) z * (u z)⁻¹ := by
  rw [changeFrame_apply, Submodule.multiplicative_smul_eq_add, toAdd_ofAdd, add_comm z]

end Translation

/-! ### Sections -/

section Sections

variable {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H]
  (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] [DistribMulAction H V]
  [SMulCommClass H R V]

/-- The `R`-module of sections of an automorphy factor `J` with coefficients in `V`: the functions
`f : X → V` with `f (g • x) = J g x • f x` for all `g` and `x`. -/
def sections (J : AutomorphyFactor G X H) : Submodule R (X → V) where
  carrier := {f | ∀ g x, f (g • x) = J g x • f x}
  add_mem' hf hf' g x := by simp [hf g x, hf' g x, smul_add]
  zero_mem' g x := by simp
  smul_mem' r f hf g x := by simpa [hf g x] using (smul_comm (J g x) r (f x)).symm

variable {R V}

@[simp]
theorem mem_sections_iff {J : AutomorphyFactor G X H} {f : X → V} :
    f ∈ J.sections R V ↔ ∀ g x, f (g • x) = J g x • f x := Iff.rfl

/-- The sections of the trivial automorphy factor are the `G`-invariant functions. -/
theorem mem_sections_one_iff {f : X → V} :
    f ∈ (1 : AutomorphyFactor G X H).sections R V ↔ ∀ (g : G) x, f (g • x) = f x := by
  simp

end Sections

section SectionsChangeFrame

variable {G X H : Type*} [Monoid G] [MulAction G X] [Group H]
  {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [DistribMulAction H V]
  [SMulCommClass H R V]

/-- Multiplying a function by a frame `u` turns the sections of `J` exactly into the sections of the
frame change of `J` by `u`. -/
theorem smul_mem_sections_changeFrame_iff (J : AutomorphyFactor G X H) (u : X → H) {f : X → V} :
    (fun x ↦ u x • f x) ∈ (J.changeFrame u).sections R V ↔ f ∈ J.sections R V := by
  simp only [mem_sections_iff, changeFrame_apply, mul_smul, inv_smul_smul]
  exact forall₂_congr fun g x ↦ (MulAction.injective (u (g • x))).eq_iff

/-- The isomorphism `f ↦ (x ↦ u x • f x)` from the sections of `J` to the sections of its frame
change by `u`. -/
def changeFrameSectionsEquiv (J : AutomorphyFactor G X H) (u : X → H) :
    J.sections R V ≃ₗ[R] (J.changeFrame u).sections R V where
  toFun f := ⟨fun x ↦ u x • f.val x, (smul_mem_sections_changeFrame_iff J u).2 f.property⟩
  invFun f := ⟨fun x ↦ (u x)⁻¹ • f.val x, (smul_mem_sections_changeFrame_iff J u).1 <| by
    simpa only [smul_inv_smul] using f.property⟩
  map_add' f f' := by ext; simp [smul_add]
  map_smul' r f := by ext; exact smul_comm _ _ _
  left_inv f := by ext; simp
  right_inv f := by ext; simp

@[simp]
theorem changeFrameSectionsEquiv_apply (J : AutomorphyFactor G X H) (u : X → H)
    (f : J.sections R V) (x : X) :
    (changeFrameSectionsEquiv J u f : X → V) x = u x • (f : X → V) x := (rfl)

@[simp]
theorem changeFrameSectionsEquiv_symm_apply (J : AutomorphyFactor G X H) (u : X → H)
    (f : (J.changeFrame u).sections R V) (x : X) :
    ((changeFrameSectionsEquiv J u).symm f : X → V) x = (u x)⁻¹ • (f : X → V) x := (rfl)

end SectionsChangeFrame

end AutomorphyFactor

/-! ### Scalar sections detect the cocycle law -/

section Scalar

variable {G X K : Type*} [Monoid G] [MulAction G X] [MonoidWithZero K]

/-- If a scalar function `f` satisfies the transformation law `f (g • x) = J g x * f x`, then `J` is
normalized at every point where `f` does not vanish. -/
theorem one_at_of_automorphy_of_ne_zero [IsRightCancelMulZero K] {J : G → X → K} {f : X → K}
    (hf : ∀ g x, f (g • x) = J g x * f x) {x : X} (hx : f x ≠ 0) : J 1 x = 1 := by
  refine mul_right_cancel₀ hx ?_
  rw [one_mul, ← hf, one_smul]

/-- If a scalar function `f` satisfies the transformation law `f (g • x) = J g x * f x`, then `J`
satisfies the shifted cocycle law at every point where `f` does not vanish. -/
theorem cocycle_at_of_automorphy_of_ne_zero [IsRightCancelMulZero K] {J : G → X → K} {f : X → K}
    (hf : ∀ g x, f (g • x) = J g x * f x) {x : X} (hx : f x ≠ 0) (g h : G) :
    J (g * h) x = J g (h • x) * J h x := by
  refine mul_right_cancel₀ hx ?_
  rw [← hf, mul_smul, hf, hf, mul_assoc]

/-- The automorphy factor determined by a nowhere vanishing scalar section `f` of a function
`J : G → X → K`. -/
def AutomorphyFactor.ofNeZero [IsRightCancelMulZero K] (J : G → X → K) (f : X → K)
    (hf : ∀ g x, f (g • x) = J g x * f x) (hf₀ : ∀ x, f x ≠ 0) : AutomorphyFactor G X K where
  toFun := J
  map_one' x := one_at_of_automorphy_of_ne_zero hf (hf₀ x)
  map_mul' g h x := cocycle_at_of_automorphy_of_ne_zero hf (hf₀ x) g h

@[simp]
theorem AutomorphyFactor.coe_ofNeZero [IsRightCancelMulZero K] (J : G → X → K) (f : X → K)
    (hf : ∀ g x, f (g • x) = J g x * f x) (hf₀ : ∀ x, f x ≠ 0) :
    ⇑(AutomorphyFactor.ofNeZero J f hf hf₀) = J := (rfl)

end Scalar

end TauCeti.AutomorphicBundles
