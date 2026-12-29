/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Lattice.Image
public import TauCeti.Algebra.Group.Action.TwistedConj
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Twisted transporters of a family of endomorphisms

Let `G` be a group and let `α i : G →* G` be a family of group endomorphisms indexed by `i`.
For two families `a b : ι → G`, the twisted transporter is the set of `t : G` with
`a i * α i t = t * b i` for all `i`. Equivalently, the twisted conjugate `t⁻¹ * a i * α i t`
(`MonoidHom.twistedConjugate`) is `b i` for all `i`. In terms of the action
`MonoidHom.twistedConjAction (α i)`, this says `t • b i = a i`.

Transporters multiply and invert like the morphisms of a groupoid whose objects are the families
`ι → G`. The automorphisms of `a` form a subgroup of `G`, the twisted centralizer of `a`. A
nonempty transporter from `a` to `b` is thus a bitorsor: the twisted centralizer of `a` acts on
the left and the twisted centralizer of `b` acts on the right, each simply transitively.
Isomorphisms between two morphisms of Galois gerbs have this form: the family gives the images of
the Galois elements.

## Main definitions

* `TauCeti.twistedTransporter`: the set of `t` with `a i * α i t = t * b i` for all `i`.
* `TauCeti.twistedCentralizer`: the subgroup of `x` with `a i * α i x = x * a i` for all `i`.

## Main results

* `TauCeti.mul_mem_twistedTransporter`, `TauCeti.inv_mem_twistedTransporter`: transporters
  multiply and invert like morphisms of a groupoid.
* `TauCeti.twistedCentralizer_eq_iInf_stabilizer`: the twisted centralizer is the intersection of
  the stabilizers of `a i` for the twisted conjugation actions.
* `TauCeti.mul_left_mem_twistedTransporter_iff`, `TauCeti.mul_right_mem_twistedTransporter_iff`:
  an element of the transporter translates each of the two centralizers to the transporter.
* `TauCeti.twistedTransporter_eq_image_mul_left`, `TauCeti.twistedTransporter_eq_image_mul_right`:
  the same statements as equalities of sets.

## References

* M. Kisin, *Mod p points on Shimura varieties of abelian type*,
  J. Amer. Math. Soc. 30 (2017), §3.1.1.
-/

public section

namespace TauCeti

variable {G ι : Type*} [Group G] {α : ι → G →* G} {a b c : ι → G}

/-- The twisted transporter from `a` to `b` along `α`: the elements `t` whose twisted conjugate
`t⁻¹ * a i * α i t` of `a i` is `b i`, for every index `i`. For the action
`MonoidHom.twistedConjAction (α i)`, this says `t • b i = a i`. -/
def twistedTransporter (α : ι → G →* G) (a b : ι → G) : Set G :=
  ⋂ i, (α i).twistedConjugate (a i) ⁻¹' {b i}

/-- An element `t` lies in the twisted transporter exactly when `a i * α i t = t * b i` for every
index `i`. -/
@[simp]
theorem mem_twistedTransporter {t : G} :
    t ∈ twistedTransporter α a b ↔ ∀ i, a i * α i t = t * b i := by
  simp [twistedTransporter, mul_assoc, inv_mul_eq_iff_eq_mul]

/-- The product of an element of the transporter from `a` to `b` and an element of the transporter
from `b` to `c` lies in the transporter from `a` to `c`. -/
theorem mul_mem_twistedTransporter {s t : G} (hs : s ∈ twistedTransporter α a b)
    (ht : t ∈ twistedTransporter α b c) : s * t ∈ twistedTransporter α a c := by
  rw [mem_twistedTransporter] at hs ht ⊢
  intro i
  rw [map_mul, ← mul_assoc, hs i, mul_assoc, ht i, mul_assoc]

/-- The inverse of an element of the transporter from `a` to `b` lies in the transporter from `b`
to `a`. -/
theorem inv_mem_twistedTransporter {t : G} (ht : t ∈ twistedTransporter α a b) :
    t⁻¹ ∈ twistedTransporter α b a := by
  rw [mem_twistedTransporter] at ht ⊢
  intro i
  rw [map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, ht i, inv_mul_cancel_left]

/-- The twisted centralizer of `a` along `α`: the subgroup of the elements `x` with
`a i * α i x = x * a i` for every index `i`. -/
def twistedCentralizer (α : ι → G →* G) (a : ι → G) : Subgroup G where
  carrier := twistedTransporter α a a
  one_mem' := by simp
  mul_mem' := mul_mem_twistedTransporter
  inv_mem' := inv_mem_twistedTransporter

/-- The transporter from `a` to itself is the twisted centralizer of `a`. -/
@[simp]
theorem coe_twistedCentralizer : (twistedCentralizer α a : Set G) = twistedTransporter α a a :=
  (rfl)

/-- An element `x` lies in the twisted centralizer of `a` exactly when `a i * α i x = x * a i` for
every index `i`. -/
@[simp]
theorem mem_twistedCentralizer {x : G} :
    x ∈ twistedCentralizer α a ↔ ∀ i, a i * α i x = x * a i := by
  rw [← SetLike.mem_coe, coe_twistedCentralizer, mem_twistedTransporter]

/-- The twisted centralizer is the intersection of the stabilizers of the `a i` for the twisted
conjugation actions. -/
theorem twistedCentralizer_eq_iInf_stabilizer (α : ι → G →* G) (a : ι → G) :
    twistedCentralizer α a = ⨅ i, @MulAction.stabilizer G G _ (α i).twistedConjAction (a i) := by
  ext x
  simp only [mem_twistedCentralizer, Subgroup.mem_iInf,
    MonoidHom.mem_stabilizer_twistedConjAction_iff, mul_inv_eq_iff_eq_mul]
  exact forall_congr' fun i ↦ eq_comm

/-- If `t₀` lies in the transporter from `a` to `b`, then `t₀ * y` lies in it exactly when `y` lies
in the twisted centralizer of `b`. -/
theorem mul_left_mem_twistedTransporter_iff {t₀ : G} (ht₀ : t₀ ∈ twistedTransporter α a b)
    (y : G) : t₀ * y ∈ twistedTransporter α a b ↔ y ∈ twistedCentralizer α b := by
  rw [← SetLike.mem_coe, coe_twistedCentralizer]
  refine ⟨fun h ↦ ?_, mul_mem_twistedTransporter ht₀⟩
  simpa only [inv_mul_cancel_left] using
    mul_mem_twistedTransporter (inv_mem_twistedTransporter ht₀) h

/-- If `t₀` lies in the transporter from `a` to `b`, then `x * t₀` lies in it exactly when `x` lies
in the twisted centralizer of `a`. -/
theorem mul_right_mem_twistedTransporter_iff {t₀ : G} (ht₀ : t₀ ∈ twistedTransporter α a b)
    (x : G) : x * t₀ ∈ twistedTransporter α a b ↔ x ∈ twistedCentralizer α a := by
  rw [← SetLike.mem_coe, coe_twistedCentralizer]
  refine ⟨fun h ↦ ?_, fun h ↦ mul_mem_twistedTransporter h ht₀⟩
  simpa only [mul_inv_cancel_right] using
    mul_mem_twistedTransporter h (inv_mem_twistedTransporter ht₀)

/-- If `t₀` lies in the transporter from `a` to `b`, then the transporter is the left translate by
`t₀` of the twisted centralizer of `b`. -/
theorem twistedTransporter_eq_image_mul_left {t₀ : G} (ht₀ : t₀ ∈ twistedTransporter α a b) :
    twistedTransporter α a b = (t₀ * ·) '' twistedCentralizer α b := by
  ext t
  rw [Set.image_mul_left, Set.mem_preimage, SetLike.mem_coe,
    ← mul_left_mem_twistedTransporter_iff ht₀, mul_inv_cancel_left]

/-- If `t₀` lies in the transporter from `a` to `b`, then the transporter is the right translate by
`t₀` of the twisted centralizer of `a`. -/
theorem twistedTransporter_eq_image_mul_right {t₀ : G} (ht₀ : t₀ ∈ twistedTransporter α a b) :
    twistedTransporter α a b = (· * t₀) '' twistedCentralizer α a := by
  ext t
  rw [Set.image_mul_right, Set.mem_preimage, SetLike.mem_coe,
    ← mul_right_mem_twistedTransporter_iff ht₀, inv_mul_cancel_right]

end TauCeti
