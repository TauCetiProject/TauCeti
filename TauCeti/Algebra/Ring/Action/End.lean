/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# Endomorphism representations of actions on rings

A group `G` acting on a semiring `S` by ring automorphisms is represented by
`MulSemiringAction.toRingAut G S`. This file reads off the kernel of that representation: an
element lies in it exactly when it fixes every element of `S`, so a faithful action has trivial
kernel. When `S` is moreover generated over a base ring `R` by a single element `ξ` and a monoid
acts faithfully by `R`-algebra maps, the action is already determined by where it sends `ξ`. For a
monoid acting on `S`, the ring endomorphisms `MulSemiringAction.toRingHom` of its elements multiply
like the elements.

## Main results

* `TauCeti.MulSemiringAction.toRingHom_one`, `TauCeti.MulSemiringAction.toRingHom_mul`: the
  identity acts by the identity, and a product by the composition.
* `TauCeti.map_mul_apply`, `TauCeti.apply_apply_comm`: for a multiplicative map
  `ψ : M →ₙ* (R →+* R)` to the ring endomorphisms, `ψ (m * k) x = ψ m (ψ k x)`, and the
  endomorphisms commute when `M` is commutative.
* `TauCeti.MulSemiringAction.powProdHom`: a ring endomorphism commuting with the action of `M` gives
  an action of `ℕ × M`, in which `(n, g)` acts by `f ^ n ∘ g`.
* `TauCeti.MulSemiringAction.mapAlgEnd` transports an action through a functorial construction
  on ring endomorphisms when the transported action fixes the target scalars.
* `TauCeti.MulSemiringAction.mem_ker_toRingAut_iff`: membership in the kernel is acting trivially
  on every element.
* `TauCeti.MulSemiringAction.ker_toRingAut_eq_bot`: a faithful action is a faithful
  representation.
* `TauCeti.smul_left_injective_of_adjoin_singleton_eq_top`: for a faithful action of a monoid by
  `R`-algebra maps, distinct elements move a single generator of `S` over `R` to distinct elements.
* `TauCeti.eq_one_of_smul_eq_of_adjoin_singleton_eq_top`: under the same hypotheses, only the
  identity fixes the generator.
-/

public section

namespace TauCeti.MulSemiringAction

section Monoid

variable {M : Type*} [Monoid M] {S : Type*} [Semiring S] [MulSemiringAction M S]

variable (M S) in
/-- The identity of a monoid acts by the identity ring endomorphism. -/
@[simp]
theorem toRingHom_one : _root_.MulSemiringAction.toRingHom M S 1 = RingHom.id S :=
  RingHom.ext (one_smul M)

/-- A product in a monoid acts by the composition of the ring endomorphisms of its factors. -/
@[simp]
theorem toRingHom_mul (g h : M) :
    _root_.MulSemiringAction.toRingHom M S (g * h) =
      (_root_.MulSemiringAction.toRingHom M S g).comp (_root_.MulSemiringAction.toRingHom M S h) :=
  RingHom.ext (mul_smul g h)

/-- A ring endomorphism `f` of `S` which commutes with the action of a monoid `M` gives an action of
`Multiplicative ℕ × M`, in which `(n, g)` acts by `f ^ n ∘ g`.

The construction is modelled on `WittVector.frobeniusPowSMulHom` in
`TauCeti/RingTheory/WittVector/Action.lean`, where `f` is the Witt vector Frobenius. -/
def powProdHom (f : S →+* S) (hf : ∀ (g : M) (x : S), f (g • x) = g • f x) :
    Multiplicative ℕ × M →* S →+* S :=
  MonoidHom.noncommCoprod (powersHom (S →+* S) f)
    { toFun := _root_.MulSemiringAction.toRingHom M S
      map_one' := toRingHom_one M S
      map_mul' := toRingHom_mul } fun n g ↦ by
    rw [powersHom_apply]
    exact Commute.pow_left (RingHom.ext (hf g)) n.toAdd

/-- `(n, g)` acts through `powProdHom f hf` by `x ↦ f^[n] (g • x)`. -/
@[simp]
theorem powProdHom_apply_apply (f : S →+* S) (hf : ∀ (g : M) (x : S), f (g • x) = g • f x)
    (a : Multiplicative ℕ × M) (x : S) :
    powProdHom f hf a x = f^[a.1.toAdd] (a.2 • x) := by
  rw [powProdHom, MonoidHom.noncommCoprod_apply, RingHom.coe_mul, Function.comp_apply,
    powersHom_apply, RingHom.coe_pow, MonoidHom.coe_mk, OneHom.coe_mk,
    _root_.MulSemiringAction.toRingHom_apply]

end Monoid

variable {O A B : Type*} [Semiring O] [CommSemiring A] [Semiring B] [Algebra A B]

/-- Transport an action through a map of ring endomorphisms preserving identity and
composition, when the resulting endomorphisms fix the scalars. -/
def mapAlgEnd (G : Type*) [Monoid G] [MulSemiringAction G O]
    (f : (O →+* O) → (B →+* B))
    (hid : f (RingHom.id O) = RingHom.id B)
    (hcomp : ∀ g k, f (g.comp k) = (f g).comp (f k))
    (hscalar : ∀ (g : G) a,
      f (_root_.MulSemiringAction.toRingHom G O g) (algebraMap A B a) = algebraMap A B a) :
    G →* (B →ₐ[A] B) where
  toFun g := { f (_root_.MulSemiringAction.toRingHom G O g) with commutes' := hscalar g }
  map_one' := by
    ext x
    simp only [AlgHom.coe_mk, toRingHom_one, hid, RingHom.id_apply, AlgHom.one_apply]
  map_mul' g k := by
    ext x
    simp only [AlgHom.coe_mk, toRingHom_mul, hcomp, RingHom.comp_apply, AlgHom.mul_apply]

@[simp]
theorem mapAlgEnd_apply_apply (G : Type*) [Monoid G] [MulSemiringAction G O]
    (f : (O →+* O) → (B →+* B))
    (hid : f (RingHom.id O) = RingHom.id B)
    (hcomp : ∀ g k, f (g.comp k) = (f g).comp (f k))
    (hscalar : ∀ (g : G) a,
      f (_root_.MulSemiringAction.toRingHom G O g) (algebraMap A B a) = algebraMap A B a)
    (g : G) (x : B) :
    mapAlgEnd G f hid hcomp hscalar g x = f (_root_.MulSemiringAction.toRingHom G O g) x :=
  (rfl)

variable {G : Type*} [Group G] {S : Type*} [Semiring S] [MulSemiringAction G S]

/-- A group element acts by the ring homomorphism underlying its automorphism. -/
theorem toRingHom_eq_toRingEquiv (g : G) :
    _root_.MulSemiringAction.toRingHom G S g =
      (_root_.MulSemiringAction.toRingEquiv G S g : S →+* S) :=
  RingHom.ext fun _ ↦ by simp

/-- Membership in the kernel of the automorphism representation means acting trivially on every
element. -/
theorem mem_ker_toRingAut_iff {σ : G} :
    σ ∈ MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S) ↔ ∀ x : S, σ • x = x := by
  simp [MonoidHom.mem_ker, RingEquiv.ext_iff]

/-- A faithful action by ring automorphisms has trivial kernel. -/
theorem ker_toRingAut_eq_bot [FaithfulSMul G S] :
    MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ eq_of_smul_eq_smul fun x : S ↦ by
    rw [mem_ker_toRingAut_iff.1 hσ x, one_smul]

end TauCeti.MulSemiringAction

namespace TauCeti

variable {M R F : Type*} [NonAssocSemiring R] [FunLike F M (R →+* R)]

/-- For a multiplicative map `ψ` from `M` to the ring endomorphisms of `R`, the endomorphism of a
product is the composite of the endomorphisms of the factors. -/
theorem map_mul_apply [Mul M] [MulHomClass F M (R →+* R)] (ψ : F) (m k : M) (x : R) :
    ψ (m * k) x = ψ m (ψ k x) := by
  rw [map_mul, RingHom.coe_mul, Function.comp_apply]

/-- The ring endomorphisms in the image of a multiplicative map from a commutative magma commute
with each other. -/
theorem apply_apply_comm [CommMagma M] [MulHomClass F M (R →+* R)] (ψ : F) (m k : M) (x : R) :
    ψ m (ψ k x) = ψ k (ψ m x) := by
  rw [← map_mul_apply, ← map_mul_apply, mul_comm]

end TauCeti

namespace TauCeti

variable {G : Type*} [Monoid G] {S : Type*} [Semiring S] [MulSemiringAction G S]
variable {R : Type*} [CommSemiring R] [Algebra R S] [SMulCommClass G R S]

/-- For a faithful action by `R`-algebra maps on `S = R[ξ]`, the orbit map at `ξ` is injective. -/
theorem smul_left_injective_of_adjoin_singleton_eq_top [FaithfulSMul G S] {ξ : S}
    (hξ : Algebra.adjoin R {ξ} = ⊤) : Function.Injective fun σ : G ↦ σ • ξ :=
  fun _ _ h ↦ MulSemiringAction.toAlgHom_injective R S <|
    AlgHom.ext_of_adjoin_eq_top hξ <| Set.eqOn_singleton.2 h

/-- For a faithful action by `R`-algebra maps on `S = R[ξ]`, an element fixing the generator `ξ`
is the identity. -/
theorem eq_one_of_smul_eq_of_adjoin_singleton_eq_top [FaithfulSMul G S] {ξ : S}
    (hξ : Algebra.adjoin R {ξ} = ⊤) {σ : G} (h : σ • ξ = ξ) : σ = 1 :=
  smul_left_injective_of_adjoin_singleton_eq_top hξ <| h.trans (one_smul G ξ).symm

end TauCeti
