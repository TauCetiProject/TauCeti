/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Homomorphisms of commutative groups and integral duals

Let `X` and `U` be commutative groups, written multiplicatively. The dual `Hom(X, ℤ)` of `X` is
`Module.Dual ℤ (Additive X)`. This file identifies it with the group of homomorphisms from `X` to
`Multiplicative ℤ`, and relates it to the group of homomorphisms from `X` to `U`: a homomorphism
`o : U →* Multiplicative ℤ` gives a map `b ↦ o ∘ b` to the dual, and an element `u` of `U` gives a
map `λ ↦ (x ↦ u ^ λ(x))` from the dual.

If `X` is the character group of a split torus `T` over a field `L` and `U = Lˣ`, the homomorphisms
from `X` to `U` are the points of `T`, the dual is the group of cocharacters, and the second map
sends `λ` to the point `λ(u)`.

An automorphism `s` of `X` acts on the dual by `λ ↦ λ ∘ s⁻¹`. Together with a homomorphism
`φ : U →* V` it gives the homomorphism `b ↦ φ ∘ b ∘ s⁻¹` from `X →* U` to `X →* V`. If
`o' ∘ φ = o`, the maps to the dual given by `o` and `o'` intertwine it with `λ ↦ λ ∘ s⁻¹`. In the
other direction, it carries the image of `λ` for the element `u` to the image of `λ ∘ s⁻¹` for the
element `φ(u)`.

## Main definitions

* `MonoidHom.intDualMulEquiv`: the isomorphism from `X →* Multiplicative ℤ` to `Hom(X, ℤ)`.
* `MonoidHom.toIntDual o`: the homomorphism `b ↦ o ∘ b` from `X →* U` to `Hom(X, ℤ)`.
* `MonoidHom.ofIntDual u`: the homomorphism from `Hom(X, ℤ)` to `X →* U` sending `λ` to
  `x ↦ u ^ λ(x)`.
* `MulEquiv.intDualAddEquiv s`: the automorphism `λ ↦ λ ∘ s⁻¹` of `Hom(X, ℤ)`.
* `MonoidHom.conjComp s φ`: for `φ : U →* V`, the homomorphism `b ↦ φ ∘ b ∘ s⁻¹` from `X →* U` to
  `X →* V`.

## Main results

* `TauCeti.intDual_eq_of_eqOn_dense`: an element of `Hom(X, ℤ)` is determined by its values on
  generators of `X`.
* `MonoidHom.toIntDual_ofIntDual`: `toIntDual o` is a left inverse of `ofIntDual u` if `o u = 1`.
* `MonoidHom.toIntDual_surjective`: `toIntDual o` is surjective if `o` is.
* `MonoidHom.toAdd_toIntDual_comp`, `MonoidHom.ofIntDual_comp`: naturality in `X`;
  `MonoidHom.toIntDual_comp_apply`, `MonoidHom.comp_ofIntDual`: naturality in `U`.
* `MulEquiv.dualMap_intDualAddEquiv`: the dual map of a homomorphism which intertwines two
  automorphisms intertwines their actions on the duals.
* `MonoidHom.toAdd_toIntDual_conjComp`: if `o' ∘ φ = o`, then `toIntDual o'` sends `φ ∘ b ∘ s⁻¹` to
  `λ ∘ s⁻¹`, where `λ` is the image of `b` under `toIntDual o`.
* `MonoidHom.conjComp_ofIntDual`: `b ↦ φ ∘ b ∘ s⁻¹` sends `ofIntDual u λ` to
  `ofIntDual (φ u) (λ ∘ s⁻¹)`.
-/

public section

open Function

namespace MonoidHom

variable {X U : Type*} [CommGroup X] [CommGroup U]

/-- The isomorphism from the group of homomorphisms from `X` to `ℤ`, written multiplicatively, to
the dual `Hom(X, ℤ)`. -/
def intDualMulEquiv :
    (X →* Multiplicative ℤ) ≃* Multiplicative (Module.Dual ℤ (Additive X)) :=
  toAdditiveLeftMulEquiv.trans (addMonoidHomLequivInt ℤ).toAddEquiv.toMultiplicative

@[simp]
theorem toAdd_intDualMulEquiv_apply_ofMul (f : X →* Multiplicative ℤ) (x : X) :
    (intDualMulEquiv f).toAdd (.ofMul x) = (f x).toAdd :=
  (rfl)

@[simp]
theorem intDualMulEquiv_symm_apply_apply (l : Multiplicative (Module.Dual ℤ (Additive X))) (x : X) :
    intDualMulEquiv.symm l x = .ofAdd (l.toAdd (.ofMul x)) :=
  (rfl)

/-- Composition with `o : U →* ℤ`, as a homomorphism from the group of homomorphisms `X →* U` to
the dual `Hom(X, ℤ)`. -/
def toIntDual (o : U →* Multiplicative ℤ) :
    (X →* U) →* Multiplicative (Module.Dual ℤ (Additive X)) :=
  intDualMulEquiv.toMonoidHom.comp (compHom o)

@[simp]
theorem toAdd_toIntDual_apply_ofMul (o : U →* Multiplicative ℤ) (b : X →* U) (x : X) :
    (toIntDual o b).toAdd (.ofMul x) = (o (b x)).toAdd :=
  (rfl)

theorem mem_ker_toIntDual {o : U →* Multiplicative ℤ} {b : X →* U} :
    b ∈ (toIntDual (X := X) o).ker ↔ b.range ≤ o.ker := by
  rw [mem_ker, ← Multiplicative.toAdd.injective.eq_iff, LinearMap.ext_iff]
  simp [Additive.forall, IsMemLE.le_iff_mem_imp_mem, mem_ker]

/-- The homomorphism from the dual `Hom(X, ℤ)` to the group of homomorphisms `X →* U` which sends
`λ` to `x ↦ u ^ λ(x)`, for `u : U`. If `X` is the character group of a torus `T` and `U = Lˣ`, then
`λ` is a cocharacter of `T` and its image is the point `λ(u)` of `T`. -/
def ofIntDual (u : U) : Multiplicative (Module.Dual ℤ (Additive X)) →* (X →* U) :=
  (compHom (zpowersHom U u)).comp intDualMulEquiv.symm.toMonoidHom

@[simp]
theorem ofIntDual_apply_apply (u : U) (l : Multiplicative (Module.Dual ℤ (Additive X)))
    (x : X) : ofIntDual u l x = u ^ l.toAdd (.ofMul x) :=
  (rfl)

/-- If `o u = 1`, then `λ` is recovered from the homomorphism `x ↦ u ^ λ(x)`. -/
theorem toIntDual_ofIntDual {o : U →* Multiplicative ℤ} {u : U}
    (hu : o u = .ofAdd 1) (l : Multiplicative (Module.Dual ℤ (Additive X))) :
    toIntDual o (ofIntDual u l) = l :=
  Multiplicative.toAdd.injective <| LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toIntDual_apply_ofMul]
    simp [hu]

/-- If `o` is surjective, every element of the dual of `X` has the form `o ∘ b`. -/
theorem toIntDual_surjective {o : U →* Multiplicative ℤ} (ho : Surjective o) :
    Surjective (toIntDual (X := X) o) :=
  fun l ↦
    let ⟨_, hu⟩ := ho (.ofAdd 1)
    ⟨_, toIntDual_ofIntDual hu l⟩

/-- Naturality in the group of values: `o ∘ (f ∘ b) = (o ∘ f) ∘ b`. -/
theorem toIntDual_comp_apply {V : Type*} [CommGroup V] (o : V →* Multiplicative ℤ) (f : U →* V)
    (b : X →* U) : toIntDual o (f.comp b) = toIntDual (o.comp f) b :=
  (rfl)

/-- Naturality in the group of values: the composite of `x ↦ u ^ λ(x)` with `f` is
`x ↦ f(u) ^ λ(x)`. -/
theorem comp_ofIntDual {V : Type*} [CommGroup V] (f : U →* V) (u : U)
    (l : Multiplicative (Module.Dual ℤ (Additive X))) :
    f.comp (ofIntDual u l) = ofIntDual (f u) l :=
  MonoidHom.ext fun x ↦ by simp

variable {Y : Type*} [CommGroup Y]

/-- **Naturality in the character group**: composition with `f : X →* Y` corresponds to the dual
map of `f`. -/
theorem toAdd_toIntDual_comp (o : U →* Multiplicative ℤ) (b : Y →* U) (f : X →* Y) :
    (toIntDual o (b.comp f)).toAdd =
      f.toAdditive.toIntLinearMap.dualMap (toIntDual o b).toAdd :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toIntDual_apply_ofMul, LinearMap.dualMap_apply,
      AddMonoidHom.coe_toIntLinearMap, toAdditive_apply_apply, toMul_ofMul,
      toAdd_toIntDual_apply_ofMul, comp_apply]

/-- Composition of `y ↦ u ^ λ(y)` with `f : X →* Y` is `x ↦ u ^ (λ ∘ f)(x)`. -/
theorem ofIntDual_comp (u : U) (l : Module.Dual ℤ (Additive Y)) (f : X →* Y) :
    (ofIntDual u (.ofAdd l)).comp f =
      ofIntDual u (.ofAdd (f.toAdditive.toIntLinearMap.dualMap l)) :=
  MonoidHom.ext fun x ↦ by simp

end MonoidHom

namespace TauCeti

/-- An element of the dual `Hom(X, ℤ)` is determined by its values on generators of `X`. -/
theorem intDual_eq_of_eqOn_dense {X : Type*} [CommGroup X] {S : Set X}
    (hS : Subgroup.closure S = ⊤) {l l' : Multiplicative (Module.Dual ℤ (Additive X))}
    (h : ∀ x ∈ S, l.toAdd (.ofMul x) = l'.toAdd (.ofMul x)) : l = l' :=
  MonoidHom.intDualMulEquiv.symm.injective <| MonoidHom.eq_of_eqOn_dense hS fun x hx ↦ by
    simp [h x hx]

end TauCeti

namespace MulEquiv

variable {X : Type*} [CommGroup X] (s : X ≃* X)

/-- The automorphism `λ ↦ λ ∘ s⁻¹` of the dual `Hom(X, ℤ)` of a commutative group `X`, for an
automorphism `s` of `X`. -/
def intDualAddEquiv : Module.Dual ℤ (Additive X) ≃+ Module.Dual ℤ (Additive X) :=
  s.toAdditive.toIntLinearEquiv.symm.dualMap.toAddEquiv

@[simp]
theorem intDualAddEquiv_apply_ofMul (l : Module.Dual ℤ (Additive X)) (x : X) :
    s.intDualAddEquiv l (.ofMul x) = l (.ofMul (s.symm x)) :=
  (rfl)

@[simp]
theorem intDualAddEquiv_symm_apply_ofMul (l : Module.Dual ℤ (Additive X)) (x : X) :
    s.intDualAddEquiv.symm l (.ofMul x) = l (.ofMul (s x)) :=
  (rfl)

/-- The iterates of `λ ↦ λ ∘ s⁻¹` are `λ ↦ λ ∘ s⁻ⁿ`. -/
@[simp]
theorem iterate_intDualAddEquiv_apply_ofMul (n : ℕ) (l : Module.Dual ℤ (Additive X)) (x : X) :
    s.intDualAddEquiv^[n] l (.ofMul x) = l (.ofMul (s.symm^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', intDualAddEquiv_apply_ofMul, ih, iterate_succ_apply]

/-- If the `n`-th iterate of `s` is the identity, so is the `n`-th iterate of `λ ↦ λ ∘ s⁻¹`. -/
theorem isPeriodicPt_intDualAddEquiv {n : ℕ} (hs : ∀ x, IsPeriodicPt s n x)
    (l : Module.Dual ℤ (Additive X)) : IsPeriodicPt s.intDualAddEquiv n l :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, iterate_intDualAddEquiv_apply_ofMul,
      ((hs _).to_leftInverse (LeftInverse.iterate s.symm_apply_apply n)).eq]

variable {s} {Y : Type*} [CommGroup Y] {t : Y ≃* Y} {f : X →* Y}

/-- If `f : X →* Y` intertwines `s` with `t`, the dual map of `f` intertwines `λ ↦ λ ∘ t⁻¹` with
`λ ↦ λ ∘ s⁻¹`. -/
theorem dualMap_intDualAddEquiv (hf : Semiconj f s t) (l : Module.Dual ℤ (Additive Y)) :
    f.toAdditive.toIntLinearMap.dualMap (t.intDualAddEquiv l) =
      s.intDualAddEquiv (f.toAdditive.toIntLinearMap.dualMap l) :=
  LinearMap.ext fun x ↦ by
    have hx : t.symm (f x.toMul) = f (s.symm x.toMul) := by
      rw [MulEquiv.symm_apply_eq, ← hf.eq, MulEquiv.apply_symm_apply]
    rw [← ofMul_toMul x, LinearMap.dualMap_apply, intDualAddEquiv_apply_ofMul,
      LinearMap.dualMap_apply, AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul, toMul_ofMul, intDualAddEquiv_apply_ofMul, hx]

end MulEquiv

namespace MonoidHom

section ConjComp

variable {X U V : Type*} [MulOneClass X] [CommMonoid U] [CommMonoid V] (s : X ≃* X) (φ : U →* V)

/-- The homomorphism `b ↦ φ ∘ b ∘ s⁻¹` from the monoid of homomorphisms from `X` to `U` to the
monoid of those from `X` to `V`. For `V = U` it is an endomorphism. -/
def conjComp : (X →* U) →* (X →* V) :=
  (compHom φ).comp (compHom' s.symm.toMonoidHom)

@[simp]
theorem conjComp_apply_apply (b : X →* U) (x : X) : conjComp s φ b x = φ (b (s.symm x)) :=
  (rfl)

/-- The iterates of `b ↦ φ ∘ b ∘ s⁻¹` are `b ↦ φⁿ ∘ b ∘ s⁻ⁿ`. -/
@[simp]
theorem iterate_conjComp_apply_apply (φ : U →* U) (n : ℕ) (b : X →* U) (x : X) :
    (conjComp s φ)^[n] b x = φ^[n] (b (s.symm^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', conjComp_apply_apply, ih, ← iterate_succ_apply' φ,
      ← iterate_succ_apply s.symm]

end ConjComp

section IntDual

variable {X U V : Type*} [CommGroup X] [CommGroup U] [CommGroup V] {s : X ≃* X} {φ : U →* V}
  {o : U →* Multiplicative ℤ} {o' : V →* Multiplicative ℤ}

/-- If `o' ∘ φ = o`, for instance if `V = U` and `o' = o` is `φ`-invariant, then `b ↦ o ∘ b` and
`b ↦ o' ∘ b` intertwine `b ↦ φ ∘ b ∘ s⁻¹` with `λ ↦ λ ∘ s⁻¹`. -/
theorem toAdd_toIntDual_conjComp (ho : o'.comp φ = o) (b : X →* U) :
    (toIntDual o' (conjComp s φ b)).toAdd =
      s.intDualAddEquiv (toIntDual o b).toAdd :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toIntDual_apply_ofMul, conjComp_apply_apply,
      ← MonoidHom.comp_apply, ho, MulEquiv.intDualAddEquiv_apply_ofMul,
      toAdd_toIntDual_apply_ofMul]

/-- The homomorphism `b ↦ φ ∘ b ∘ s⁻¹` sends `x ↦ u ^ λ(x)` to `x ↦ φ(u) ^ (λ ∘ s⁻¹)(x)`. -/
theorem conjComp_ofIntDual (u : U) (l : Module.Dual ℤ (Additive X)) :
    conjComp s φ (ofIntDual u (.ofAdd l)) =
      ofIntDual (φ u) (.ofAdd (s.intDualAddEquiv l)) :=
  MonoidHom.ext fun x ↦ by simp

end IntDual

end MonoidHom
