/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite
-- Proof-only: `Set.Finite.preimage'`, for the kernel of a composite.
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# A nonempty fiber of a group homomorphism is a copy of the kernel

A nonempty fiber of `f` is a coset of `ker f`. Mathlib's `AddMonoidHom.fiberEquivKer` says this in
the set-preimage form `f ⁻¹' {f a}`, with the attained value written as a value of `f`, and over an
additive *group*. A caller usually meets the fiber as the subtype `{a // f a = b}` instead and
holds `f a = b` separately, and a kernel asks only `AddZeroClass` of the codomain, so
`subtypeFiberEquivKer` is built here at that generality: `x ↦ -a + x`, with `a + ·` back. Several
consequences follow from it: a nonempty fiber is counted, every fiber is counted by whether its
value is in the range, every fiber is made finite, and a sum over a nonempty fiber is reindexed as
a sum over the kernel; summing `g ∘ f` along a surjective `f` counts each value of `g` as often as
the kernel has elements; and the preimage of a set is counted as the part of the set in the range
times the kernel, which is the whole set times the kernel for a surjective `f`.

Finiteness and the count by range membership need no preimage: an empty fiber is finite as well,
and its count is `0`, so these statements are available before any point of the fiber is known,
which is what a caller quantifying over all values of `f` wants.

For a distributive scalar action `r • ·` on an additive group (for instance `n • ·` on an additive
commutative group, as used in counting arguments for isogenies), each nonempty fiber has as many
elements as `{P // r • P = 0}`. Emptiness is not excluded by fiat — `r • ·` need not be
surjective. Apart from the count by range membership, the fiber cardinality results, and the
reindexing over a single fiber, therefore take a point in the fiber as an argument.

## Main results

* `AddMonoidHom.subtypeFiberEquivKer` (and `MonoidHom.subtypeFiberEquivKer`): the fiber over an
  attained value, as a subtype, is equivalent to the kernel, translating by `-a` and its inverse
  by `a`.
* `AddMonoidHom.apply_eq_apply_iff_exists_vadd_eq` (and
  `MonoidHom.apply_eq_apply_iff_exists_smul_eq`): the fibers are the orbits of the kernel, acting
  by translation.
* `AddMonoidHom.existsUnique_preimage_iff_ker_eq_bot` (and its multiplicative form):
  an inhabited fiber is unique exactly when the kernel is trivial.
* `AddMonoidHom.card_fiber_eq_card_ker` (and `MonoidHom.card_fiber_eq_card_ker`): a nonempty
  fiber has as many elements as the kernel.
* `AddMonoidHom.natCard_fiber_eq_ite` (and `MonoidHom.natCard_fiber_eq_ite`): the fiber over `b`
  has as many elements as the kernel if `b` is in the range, and none otherwise.
* `AddMonoidHom.finite_fiber` (and `MonoidHom.finite_fiber`): every fiber is finite when the
  kernel is.
* `AddMonoidHom.finite_ker_comp` (and `MonoidHom.finite_ker_comp`): the kernel of a composite is
  finite when both kernels are.
* `AddMonoidHom.natCard_preimage` (and `MonoidHom.natCard_preimage`): the preimage of a set `t`
  has as many elements as `t ∩ range f` times the kernel; `natCard_preimage_of_surjective` is the
  surjective specialization.
* `AddMonoidHom.sum_fiber_eq_sum_ker_add_left` (and
  `MonoidHom.prod_fiber_eq_prod_ker_mul_left`): summing an arbitrary function over a nonempty fiber
  is summing its values on `a + t` over the kernel.
* `AddMonoidHom.sum_comp_of_surjective` (and `MonoidHom.prod_comp_of_surjective`): summing
  `g ∘ f` along a surjective homomorphism counts each value of `g` as often as the kernel;
  `MonoidHom.sum_comp_of_surjective` is the same for a function with additive values.
* `AddMonoidHom.expect_comp_of_surjective` (and `MonoidHom.expect_comp_of_surjective`): the mean
  of `φ ∘ f` along a surjective homomorphism of finite structures is the mean of `φ`.
* `AddMonoidHom.sum_fiber_one_div_card_of_surjective` (and
  `MonoidHom.sum_fiber_one_div_card_of_surjective`): summing the constant weight
  `1 / Fintype.card G` over a fiber of a surjective homomorphism gives `1 / Fintype.card H` over
  any division semiring in which `#ker f` is nonzero (giving total mass `1` on each side when
  `Fintype.card H` is also nonzero in `K`).
* `MonoidHom.card_filter_ker_mul_mem` and `MonoidHom.sum_ite_mul_mem_over_ker` (and their
  additive forms): count and sum the contributions from a finite subset along a left translate of
  the kernel.
* `TauCeti.card_smul_fiber_eq_card_smul_eq_zero`: the nonempty fiber count for any distributive
  scalar action `r • ·` on an additive group.

## Provenance

Generalized from the AINTLIB `HasseWeil` project (`github.com/CBirkbeck/AINTLIB`, Apache-2.0)
pinned at `a302aeacd86053f9d5f991fbbf664e1cc1051d08`: `HasseWeil/HasseBound/WeilPairing/Fiber.lean`,
declarations `fiberEquivKer`, `fiber_finite` and `fiber_card_eq_ker_card`, and
`HasseWeil/HasseBound/WeilPairing/SigmaBridge.lean`, declaration `fiber_sum_eq_ker_sum`. There they
are stated for an endomorphism of the point group of an elliptic curve; here they hold of any
homomorphism of groups, the commutative hypothesis appearing only where an unordered product is
taken. Like the source, the equivalence is built directly: Mathlib's `fiberEquivKer` requires a
group codomain, while this version only needs `MulOneClass` (additively, `AddZeroClass`). On the
overlap the two equivalences use the same translations.

`AddMonoidHom.expect_comp_of_surjective` is the `Finset.expect` form of
`New.finMean_comp_surjective` of `src/Lib/General/Groups/CharacterTheory.lean` in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace MonoidHom

section Basic

variable {G H : Type*} [Group G] [MulOneClass H]

/-- **A nonempty fiber is a copy of the kernel**, in the subtype form: given `ha : f a = b`, the
fiber over `b` is `a` times the kernel. Mathlib's `MonoidHom.fiberEquivKer` is the same map at
`[Group H]`, stated on the set preimage `f ⁻¹' {f a}`; the codomain of a kernel needs only
`MulOneClass`, which is where this is built. -/
@[to_additive
/-- **A nonempty fiber is a copy of the kernel**, in the subtype form: given `ha : f a = b`, the
fiber over `b` is `a` plus the kernel. Mathlib's `AddMonoidHom.fiberEquivKer` is the same map at
`[AddGroup H]`, stated on the set preimage `f ⁻¹' {f a}`; the codomain of a kernel needs only
`AddZeroClass`, which is where this is built. -/]
def subtypeFiberEquivKer (f : G →* H) {b : H} {a : G} (ha : f a = b) :
    {x : G // f x = b} ≃ f.ker where
  toFun x := ⟨a⁻¹ * x, f.eq_iff.mp (x.property.trans ha.symm)⟩
  invFun t := ⟨a * t, by rw [map_mul, MonoidHom.mem_ker.mp t.property, mul_one, ha]⟩
  left_inv _ := Subtype.ext (mul_inv_cancel_left a _)
  right_inv _ := Subtype.ext (inv_mul_cancel_left a _)

/-- **The equivalence translates by `a⁻¹`.** -/
@[to_additive (attr := simp)
/-- **The equivalence translates by `-a`.** -/]
theorem subtypeFiberEquivKer_apply (f : G →* H) {b : H} {a : G} (ha : f a = b)
    (x : {x : G // f x = b}) :
    ((f.subtypeFiberEquivKer ha x : f.ker) : G) = a⁻¹ * (x : G) := by
  simp [MonoidHom.subtypeFiberEquivKer]

/-- **Its inverse translates by `a`.** -/
@[to_additive (attr := simp)
/-- **Its inverse translates by `a`.** -/]
theorem subtypeFiberEquivKer_symm_apply (f : G →* H) {b : H} {a : G} (ha : f a = b) (t : f.ker) :
    (((f.subtypeFiberEquivKer ha).symm t : {x : G // f x = b}) : G) = a * (t : G) := by
  simp [MonoidHom.subtypeFiberEquivKer]

/-- An inhabited fiber of a homomorphism from a group is unique precisely when its kernel
is trivial. No inverse, cancellation, or associativity assumption is needed on the codomain. -/
@[to_additive /-- An inhabited fiber of an additive homomorphism from a group is unique
precisely when its kernel is trivial. The codomain only needs addition with zero. -/]
theorem existsUnique_preimage_iff_ker_eq_bot (f : G →* H) {y : H}
    (hy : y ∈ Set.range f) : (∃! x, f x = y) ↔ f.ker = ⊥ := by
  obtain ⟨a, ha⟩ := hy
  constructor
  · intro h
    have hFiber : Subsingleton {x : G // f x = y} :=
      ⟨fun x z ↦ Subtype.ext (h.unique x.property z.property)⟩
    have : Subsingleton f.ker := (f.subtypeFiberEquivKer ha).subsingleton_congr.mp hFiber
    exact Subgroup.eq_bot_of_subsingleton f.ker
  · intro hker
    exact (f.ker_eq_bot_iff.mp hker).existsUnique_iff_exists.mpr ⟨a, ha⟩

/-- Without a range hypothesis, existence and a trivial kernel are separate requirements. -/
@[to_additive /-- Without a range hypothesis, existence and a trivial additive kernel are
separate requirements. -/]
theorem existsUnique_preimage_iff_mem_range_and_ker_eq_bot (f : G →* H) (y : H) :
    (∃! x, f x = y) ↔ y ∈ Set.range f ∧ f.ker = ⊥ :=
  ⟨fun h ↦ ⟨h.exists, (f.existsUnique_preimage_iff_ker_eq_bot h.exists).mp h⟩,
    fun ⟨hy, hker⟩ ↦ (f.existsUnique_preimage_iff_ker_eq_bot hy).mpr hker⟩

/-- **The fibers are the orbits of the kernel**, acting by left multiplication: `f x = f y`
exactly when `y = k * x` for some `k` in the kernel. -/
@[to_additive
/-- **The fibers are the orbits of the kernel**, acting by left translation: `f x = f y`
exactly when `y = k + x` for some `k` in the kernel. -/]
theorem apply_eq_apply_iff_exists_smul_eq (f : G →* H) (x y : G) :
    f x = f y ↔ ∃ k : f.ker, k • x = y := by
  refine ⟨fun h ↦ ⟨⟨y * x⁻¹, ?_⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [← div_eq_mul_inv, f.div_mem_ker_iff, h]
  · rw [Subgroup.mk_smul, smul_eq_mul, inv_mul_cancel_right]
  · rw [← hk, Subgroup.smul_def, smul_eq_mul, map_mul, MonoidHom.mem_ker.1 k.property, one_mul]

/-- **A nonempty fiber has as many elements as the kernel.** -/
@[to_additive
/-- **A nonempty fiber has as many elements as the kernel.** -/]
theorem card_fiber_eq_card_ker (f : G →* H) {b : H} {a : G} (ha : f a = b) :
    Nat.card {x : G // f x = b} = Nat.card f.ker :=
  Nat.card_congr (f.subtypeFiberEquivKer ha)

/-- **The size of a fiber.** The fiber over `b` has as many elements as the kernel if `b` is in
the range, and it is empty otherwise. -/
@[to_additive
/-- **The size of a fiber.** The fiber over `b` has as many elements as the kernel if `b` is in
the range, and it is empty otherwise. -/]
theorem natCard_fiber_eq_ite (f : G →* H) (b : H) [Decidable (b ∈ Set.range f)] :
    Nat.card {x : G // f x = b} = if b ∈ Set.range f then Nat.card f.ker else 0 := by
  split_ifs with hb
  · obtain ⟨a, ha⟩ := hb
    exact f.card_fiber_eq_card_ker ha
  · have : IsEmpty {x : G // f x = b} := ⟨fun x ↦ hb ⟨x, x.property⟩⟩
    exact Nat.card_of_isEmpty

/-- **Every fiber is finite when the kernel is.** The empty fiber is covered too, so no preimage
has to be produced first. -/
@[to_additive
/-- **Every fiber is finite when the kernel is.** The empty fiber is covered too, so no preimage
has to be produced first. -/]
theorem finite_fiber (f : G →* H) [Finite f.ker] (b : H) : Finite {x : G // f x = b} := by
  rcases isEmpty_or_nonempty {x : G // f x = b} with _ | ⟨⟨a, ha⟩⟩
  · infer_instance
  · exact Finite.of_equiv _ (f.subtypeFiberEquivKer ha).symm

/-- **The preimage of a set under a homomorphism** is as large as the part of the set in the range
times the kernel. As an identity of `Nat.card`s this holds for every `t`, without any surjectivity
or finiteness hypothesis. -/
@[to_additive
/-- **The preimage of a set under a homomorphism** is as large as the part of the set in the range
times the kernel. As an identity of `Nat.card`s this holds for every `t`, without any surjectivity
or finiteness hypothesis. -/]
theorem natCard_preimage (f : G →* H) (t : Set H) :
    Nat.card (f ⁻¹' t) = Nat.card ↥(t ∩ Set.range f) * Nat.card f.ker := by
  rw [← Set.preimage_inter_range, ← Nat.card_prod]
  exact Nat.card_congr <| (Equiv.sigmaSubtypeFiberEquivSubtype f fun _ ↦ Iff.rfl).symm.trans <|
    (Equiv.sigmaCongrRight fun y : ↥(t ∩ Set.range f) ↦
      f.subtypeFiberEquivKer y.property.2.choose_spec).trans (Equiv.sigmaEquivProd _ _)

/-- **The preimage of a set under a surjective homomorphism** has as many elements as the set times
the kernel. As an identity of `Nat.card`s this holds for every `t`; when both sides are finite it
counts the preimage. -/
@[to_additive
/-- **The preimage of a set under a surjective homomorphism** has as many elements as the set times
the kernel. As an identity of `Nat.card`s this holds for every `t`; when both sides are finite it
counts the preimage. -/]
theorem natCard_preimage_of_surjective (f : G →* H) (hf : Function.Surjective f) (t : Set H) :
    Nat.card (f ⁻¹' t) = Nat.card t * Nat.card f.ker := by
  rw [f.natCard_preimage, hf.range_eq, Set.inter_univ]

end Basic

/-- **The kernel of a composite is finite when both kernels are.** -/
@[to_additive
/-- **The kernel of a composite is finite when both kernels are.** -/]
theorem finite_ker_comp {G H K : Type*} [Group G] [Group H] [MulOneClass K]
    (g : H →* K) (f : G →* H) (hg : (g.ker : Set H).Finite) (hf : (f.ker : Set G).Finite) :
    ((g.comp f).ker : Set G).Finite := by
  rw [← g.comap_ker f, Subgroup.coe_comap]
  have := hf.to_subtype
  exact hg.preimage' fun b _ ↦ Set.finite_coe_iff.1 (f.finite_fiber b)

section BigOperators

variable {G H : Type*} [Group G] [MulOneClass H]

/-- **A product over a nonempty fiber is a product over the kernel translated on the left.** For
a chosen point `a` in the fiber over `b`, the product of `g` over the fiber equals the product of
`g (a * t)` over the kernel. Both `Fintype` instances are supplied by the caller. -/
@[to_additive
/-- **A sum over a nonempty fiber is a sum over the kernel translated on the left.** For a chosen
point `a` in the fiber over `b`, the sum of `g` over the fiber equals the sum of `g (a + t)` over
the kernel. Both `Fintype` instances are supplied by the caller. -/]
theorem prod_fiber_eq_prod_ker_mul_left {M : Type*} [CommMonoid M] (f : G →* H) {b : H} {a : G}
    (ha : f a = b) [Fintype {x : G // f x = b}] [Fintype f.ker] (g : G → M) :
    (∏ x : {x : G // f x = b}, g x) = ∏ t : f.ker, g (a * t) :=
  Fintype.prod_equiv (f.subtypeFiberEquivKer ha) _ _ fun _ ↦ by simp

/-- **A product along a surjective homomorphism.** The product of `g ∘ f` over `G` is the product
of `g` over `H`, raised to the order of the kernel. -/
@[to_additive
/-- **A sum along a surjective homomorphism.** The sum of `g ∘ f` over `G` is the order of the
kernel times the sum of `g` over `H`. -/]
theorem prod_comp_of_surjective {M : Type*} [CommMonoid M] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (g : H → M) :
    ∏ x, g (f x) = (∏ y, g y) ^ Nat.card f.ker := by
  classical
  rw [← Fintype.prod_fiberwise f (fun x ↦ g (f x)), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  obtain ⟨a, ha⟩ := hf y
  rw [← f.card_fiber_eq_card_ker ha, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.prod_const]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [x.property]

/-- **A sum along a surjective homomorphism of groups.** The sum of `g ∘ f` over `G` is the order
of the kernel times the sum of `g` over `H`. This is `MonoidHom.prod_comp_of_surjective` for a
function with additive values. -/
@[to_additive existing (dont_translate := M)]
theorem sum_comp_of_surjective {M : Type*} [AddCommMonoid M] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (g : H → M) :
    ∑ x, g (f x) = Nat.card f.ker • ∑ y, g y :=
  Multiplicative.ofAdd.injective <| by
    simpa only [ofAdd_sum, ofAdd_nsmul] using
      f.prod_comp_of_surjective hf fun y ↦ Multiplicative.ofAdd (g y)

open scoped BigOperators in
/-- **A mean along a surjective homomorphism.** For a surjective `f : G →* H` from a finite group
to a finite `MulOneClass`, the mean of `φ ∘ f` over `G` is the mean of `φ` over `H`. -/
@[to_additive (dont_translate := M)
/-- **A mean along a surjective homomorphism.** For a surjective `f : G →+ H` from a finite
additive group to a finite `AddZeroClass`, the mean of `φ ∘ f` over `G` is the mean of `φ` over
`H`. -/]
theorem expect_comp_of_surjective {M : Type*} [Fintype G] [Fintype H] [AddCommMonoid M]
    [Module ℚ≥0 M] (f : G →* H) (hf : Function.Surjective f) (φ : H → M) :
    𝔼 x, φ (f x) = 𝔼 y, φ y := by
  have h_card : Fintype.card G = Nat.card f.ker * Fintype.card H := by
    simpa using f.sum_comp_of_surjective hf fun _ ↦ (1 : ℕ)
  have h_ker : (Nat.card f.ker : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [Finset.expect, Finset.expect, f.sum_comp_of_surjective hf, Finset.card_univ,
    Finset.card_univ, h_card, Nat.cast_mul, mul_inv_rev, mul_smul,
    ← Nat.cast_smul_eq_nsmul ℚ≥0, inv_smul_smul₀ h_ker]

open Finset in
/-- Summing the constant weight `(1 : K) / Fintype.card G` over any fiber of a surjective
homomorphism `f : G →* H` equals `1 / (Fintype.card H : K)` over any division semiring `K` in
which `(Nat.card f.ker : K) ≠ 0`. When `(Fintype.card H : K) ≠ 0`, both constant weight functions
have total mass `1`. -/
@[to_additive (dont_translate := K) sum_fiber_one_div_card_of_surjective
/-- Summing the constant weight `(1 : K) / Fintype.card G` over any fiber of a surjective additive
homomorphism `f : G →+ H` equals `1 / (Fintype.card H : K)` over any division semiring `K` in
which `(Nat.card f.ker : K) ≠ 0`. When `(Fintype.card H : K) ≠ 0`, both constant weight functions
have total mass `1`. -/]
theorem sum_fiber_one_div_card_of_surjective [Fintype G] [Fintype H] [DecidableEq H]
    (f : G →* H) (hf : Function.Surjective f) (K : Type*) [DivisionSemiring K]
    (hker : (Nat.card f.ker : K) ≠ 0) (y : H) :
    ∑ x with f x = y, (1 : K) / Fintype.card G = 1 / (Fintype.card H : K) := by
  obtain ⟨a, ha⟩ := hf y
  have hcard : Fintype.card G = Fintype.card H * Nat.card f.ker := by
    simpa [mul_comm] using f.sum_comp_of_surjective hf fun _ ↦ (1 : ℕ)
  have hfib : (univ.filter fun x ↦ f x = y).card = Nat.card f.ker := by
    rw [← f.card_fiber_eq_card_ker ha, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [sum_const, hfib, nsmul_eq_mul, one_div, one_div, hcard, Nat.cast_mul, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ hker, one_mul]

end BigOperators

section Filter

open Finset

variable {G H : Type*} [Group G] [MulOneClass H] [DecidableEq G] [DecidableEq H]

/-- The number of kernel elements `t` of `π` with `g * t ∈ B` equals the number of elements of `B`
in the fiber over `π g`. -/
@[to_additive
/-- The number of kernel elements `t` of `π` with `g + t ∈ B` equals the number of elements of `B`
in the fiber over `π g`. -/]
theorem card_filter_ker_mul_mem (π : G →* H) [Fintype π.ker] (B : Finset G) (g : G) :
    (univ.filter fun t : π.ker ↦ g * (t : G) ∈ B).card =
      (B.filter fun b ↦ π b = π g).card := by
  rw [← card_subtype (fun b ↦ π b = π g) B]
  exact card_equiv (π.subtypeFiberEquivKer rfl).symm fun t ↦ by simp

/-- Sum a two-valued function over a left translate of the kernel. Each element contributes
`v` by default, with an extra `u - v` for each element of `B` in the fiber over `π g`. -/
@[to_additive (dont_translate := M)
/-- Sum a two-valued function over a left translate of the kernel. Each element contributes
`v` by default, with an extra `u - v` for each element of `B` in the fiber over `π g`. -/]
theorem sum_ite_mul_mem_over_ker {M : Type*} [AddCommGroup M] (π : G →* H) [Fintype π.ker]
    (B : Finset G) (g : G) (u v : M) :
    ∑ t : π.ker, (if g * (t : G) ∈ B then u else v) =
      Fintype.card π.ker • v + (B.filter fun b ↦ π b = π g).card • (u - v) := by
  rw [sum_ite_eq_card_nsmul_add, card_univ, π.card_filter_ker_mul_mem]

end Filter

end MonoidHom

namespace TauCeti

/-- **A nonempty fiber of `r • ·` has as many elements as `{P // r • P = 0}`**, for any
distributive scalar action on an additive group. -/
theorem card_smul_fiber_eq_card_smul_eq_zero {R G : Type*} [AddGroup G] [DistribSMul R G]
    {r : R} {T P₀ : G} (hP₀ : r • P₀ = T) :
    Nat.card {P : G // r • P = T} = Nat.card {P : G // r • P = 0} :=
  ((DistribSMul.toAddMonoidHom G r).card_fiber_eq_card_ker hP₀).trans <|
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ by simp

end TauCeti

end
