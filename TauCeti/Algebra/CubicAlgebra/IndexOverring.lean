/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CubicAlgebra.IndexForm
public import TauCeti.Algebra.Polynomial.Cubic.ProjectiveZeros.ModSq
public import TauCeti.RingTheory.IntegralOrder.OverringIdeal
import Mathlib.Data.Nat.Prime.Int
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal

/-!
# Overrings of prime index of the cubic ring of a binary cubic form

Let `f` be an integral binary cubic form, `R(f)` its cubic ring `Cubic.CubicAlgebra f` and `p` a
prime. An overring of index `p` of `R(f)` is a subring `S` of `R(f) ⊗ ℚ` containing `R(f)` in
which `R(f)` has index `p`; here `R(f) ⊗ ℚ` is the cubic algebra of `f` over `ℚ`, containing
`R(f)` through `Cubic.CubicAlgebra.mapRingHom`. This file shows that these overrings correspond to
the points `α` of `ℙ¹(𝔽_p)` with `f(α') ≡ 0 (mod p²)` for every integral lift `α'` of `α`
(`Cubic.projectiveZerosModSq`), the double zeros of `f` modulo `p` satisfying the extra condition
of Bhargava–Shankar–Tsimerman, Proposition 16. This is the companion of the count of the subrings
of index `p` by the zeros of `f` modulo `p` in `TauCeti.Algebra.CubicAlgebra.IndexSubring`.

An overring `S` of index `p` satisfies `p S ⊆ R(f)`, so it is `p⁻¹ J` for the ideal
`J = p S ∩ R(f)`, which has `p R(f) ⊆ J`, `J * J ⊆ p J` and `[J : p R(f)] = p`
(`RingHom.overringEquivIdeal`). We count these ideals for any commutative ring `A` with a
`ℤ`-basis `⟨1, c 1, c 2⟩`, in terms of its index form `I_c`. Such an ideal `J` is `p A + ℤ u` for
any `u ∈ J` outside `p A`, and `u = u₀ + u₁ c 1 + u₂ c 2` has `(u₁, u₂) ≢ 0 (mod p)` because
`u² ∈ p A`. The point attached to `J` is the class of `(u₁, u₂)`; it does not depend on `u`.
Moving it to `(1 : 0)`, that is choosing a basis with `c 1 ∈ J`, the conditions `c 1 * c 1 ∈ p J`
and `c 1 * c 2 ∈ J` say that `p² ∣ a` and `p ∣ b` for the index form, which is the condition
defining `Cubic.projectiveZerosModSq` (`Cubic.mem_projectiveZerosModSq_iff_exists`). Conversely,
if `p² ∣ a` and `p ∣ b`, then after shifting `c 1` and `c 2` by scalars so that `c 1 * c 2` is a
scalar, the ideal `(p, c 1)` is such an ideal. Two such ideals with the same point agree: if
`u ∈ J` and `u + k ∈ J'` for an integer `k`, then `2 k u + k²` lies in `p A`, which forces `p ∣ k`.

The normal basis `⟨1, -ω, -θ⟩` of `R(f)` has index form `f`
(`Cubic.CubicAlgebra.indexForm_negBasis`), which gives the count for `R(f)`.

## Main definitions

* `Module.Basis.overringIdealEquiv`: for a basis `c` with `c 0 = 1`, the ideals `J` of `A` with
  `p A ⊆ J`, `J * J ⊆ p J` and `[J : p A] = p` correspond to the projective zeros modulo `p²` of
  the index form of `c`.
* `Cubic.CubicAlgebra.overringIndexEquiv`: the overrings of index `p` of `R(f)` in `R(f) ⊗ ℚ`
  correspond to the projective zeros of `f` modulo `p²`.

## Main results

* `Module.Basis.coe_overringIdealEquiv_eq_mk_iff`: the point attached to `J` is the class of
  `(x, y)` exactly when `r + x c 1 + y c 2 ∈ J` for some integer `r`.
* `Cubic.CubicAlgebra.coe_overringIndexEquiv_eq_mk_iff`: the point attached to an overring `S` is
  the class of `(x, y)` exactly when `(r + x ω + y θ) / p ∈ S` for some integer `r`.
* `Cubic.CubicAlgebra.card_overring_index_eq_card_projectiveZerosModSq`: the number of overrings
  of index `p` of `R(f)` is the number of projective zeros of `f` modulo `p²`.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, §3, Proposition 16 and its proof.
-/

public section

open Module Cubic Cubic.CubicAlgebra
open scoped LinearAlgebra.Projectivization

namespace Module.Basis

variable {A : Type*} [CommRing A]

/-- In coordinates, `x ∈ p A` exactly when `p` divides every coordinate of `x`. -/
private theorem mem_span_natCast_iff {p : ℕ} (c : Basis (Fin 3) ℤ A) {x : A} :
    x ∈ Ideal.span {(p : A)} ↔ ∀ i, (p : ℤ) ∣ c.repr x i := by
  rw [← map_natCast (algebraMap ℤ A), c.mem_span_algebraMap_iff]

variable {c : Basis (Fin 3) ℤ A} (hc : c 0 = 1) {p : ℕ}
include hc

/-- The coordinates of `r + x c 1 + y c 2` are `(r, x, y)`. -/
private theorem repr_algebraMap_add_smul_add_smul (r x y : ℤ) (i : Fin 3) :
    c.repr (algebraMap ℤ A r + x • c 1 + y • c 2) i = ![r, x, y] i := by
  simp only [map_add, map_zsmul, repr_algebraMap hc, repr_self]
  fin_cases i <;> simp

/-- `Module.Basis.algebraMap_repr_add_smul_add_smul` with integer casts and products. -/
private theorem eq_intCast_add_mul (x : A) :
    x = (c.repr x 0 : A) + (c.repr x 1 : A) * c 1 + (c.repr x 2 : A) * c 2 := by
  have h := c.algebraMap_repr_add_smul_add_smul hc x
  rw [zsmul_eq_mul, zsmul_eq_mul, algebraMap_int_eq, eq_intCast] at h
  exact h.symm

/-- If `J * J ⊆ p J`, an element `u ∈ J` outside `p A` has a coordinate along `c 1` or `c 2` prime
to `p`: otherwise `u ≡ u₀ (mod p A)`, and `u² ∈ p A` forces `p ∣ u₀`. -/
private theorem not_dvd_and_dvd (hp : p.Prime) {J : Ideal A}
    (hmul : J * J ≤ Ideal.span {(p : A)} * J) {u : A} (hu : u ∈ J)
    (hu' : u ∉ Ideal.span {(p : A)}) : ¬ ((p : ℤ) ∣ c.repr u 1 ∧ (p : ℤ) ∣ c.repr u 2) := by
  rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have hsq : u * u ∈ Ideal.span {(p : A)} :=
    (hmul.trans Ideal.mul_le_left) (Ideal.mul_mem_mul hu hu)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, c.repr u 0 = u₀ := ⟨_, rfl⟩
  have e := eq_intCast_add_mul hc u
  rw [hu₀, hk₁, hk₂] at e
  -- `u = u₀ + p z`, so `u₀² = u² - p (2 u₀ z + p z²)` lies in `p A`
  have h₀ : ((u₀ ^ 2 : ℤ) : A) ∈ Ideal.span {(p : A)} := by
    have : ((u₀ ^ 2 : ℤ) : A) = u * u - (p : A) * (2 * (u₀ : A) * ((k₁ : A) * c 1 +
        (k₂ : A) * c 2) + (p : A) * ((k₁ : A) * c 1 + (k₂ : A) * c 2) ^ 2) := by
      linear_combination (norm := (push_cast; ring1))
        (-(u + (u₀ : A) + (p : A) * ((k₁ : A) * c 1 + (k₂ : A) * c 2))) * e
    rw [this]
    exact Ideal.sub_mem _ hsq (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hdvd : (p : ℤ) ∣ u₀ := by
    have := (mem_span_natCast_iff c).1 h₀ 0
    rw [← eq_intCast (algebraMap ℤ A), repr_algebraMap hc, Finsupp.single_eq_same] at this
    exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow this
  refine hu' ((mem_span_natCast_iff c).2 fun i ↦ ?_)
  fin_cases i
  exacts [hu₀ ▸ hdvd, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩]

omit hc in
/-- If `J / p A` has prime order `p`, every `v ∈ J` is `k u` modulo `p A` for any `u ∈ J` outside
`p A`. -/
private theorem exists_sub_zsmul_mem [Fact p.Prime] {J : Ideal A}
    (hrel : (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p) {u v : A}
    (hu : u ∈ J) (hu' : u ∉ Ideal.span {(p : A)}) (hv : v ∈ J) :
    ∃ k : ℤ, v - k • u ∈ Ideal.span {(p : A)} := by
  set H := (Ideal.span {(p : A)}).toAddSubgroup.addSubgroupOf J.toAddSubgroup
  have hcard : Nat.card (J.toAddSubgroup ⧸ H) = p := hrel
  have hne : (QuotientAddGroup.mk ⟨u, hu⟩ : J.toAddSubgroup ⧸ H) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    (mem_zmultiples_of_prime_card hcard hne (g' := QuotientAddGroup.mk ⟨v, hv⟩))
  refine ⟨k, ?_⟩
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hk
  simpa [neg_add_eq_sub] using hk

omit hc in
/-- An ideal of relative index `p > 1` over `p A` is not contained in `p A`. -/
private theorem exists_mem_notMem (hp : p.Prime) {J : Ideal A}
    (hrel : (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p) :
    ∃ u ∈ J, u ∉ Ideal.span {(p : A)} := by
  by_contra! h
  exact hp.one_lt.ne' (hrel ▸ AddSubgroup.relIndex_eq_one.2 fun x hx ↦ h x hx)

/-- The reduction modulo `p` of `(u₁, u₂)` for `u` as in `Module.Basis.not_dvd_and_dvd`. -/
private theorem intCast_comp_ne_zero (hp : p.Prime) {J : Ideal A}
    (hmul : J * J ≤ Ideal.span {(p : A)} * J) {u : A} (hu : u ∈ J)
    (hu' : u ∉ Ideal.span {(p : A)}) :
    (Int.cast ∘ ![c.repr u 1, c.repr u 2] : Fin 2 → ZMod p) ≠ 0 := by
  intro h
  refine not_dvd_and_dvd hc hp hmul hu hu' ⟨?_, ?_⟩ <;>
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exacts [congr_fun h 0, congr_fun h 1]

/-- **The point of an ideal.** For `J` with `p A ⊆ J`, `J * J ⊆ p J` and `[J : p A] = p`, and
`u ∈ J` outside `p A`, the class of `(u₁, u₂)` is the class of `(x, y)` exactly when
`r + x c 1 + y c 2 ∈ J` for some integer `r`. -/
private theorem mk_eq_mk_iff_exists [Fact p.Prime] {J : Ideal A} (hJ : Ideal.span {(p : A)} ≤ J)
    (hmul : J * J ≤ Ideal.span {(p : A)} * J)
    (hrel : (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p) {u : A}
    (hu : u ∈ J) (hu' : u ∉ Ideal.span {(p : A)}) (v : Fin 2 → ℤ)
    (hv : (Int.cast ∘ v : Fin 2 → ZMod p) ≠ 0) :
    Projectivization.mk (ZMod p) _ (intCast_comp_ne_zero hc Fact.out hmul hu hu') =
        Projectivization.mk (ZMod p) _ hv ↔
      ∃ r : ℤ, algebraMap ℤ A r + v 0 • c 1 + v 1 • c 2 ∈ J := by
  have hpJ : (p : A) ∈ J := hJ (Ideal.mem_span_singleton_self _)
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h.symm
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective l
    have hdvd (j : Fin 2) : (p : ℤ) ∣ v j - m * ![c.repr u 1, c.repr u 2] j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congr_fun hl j
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
      push_cast
      rw [← this, sub_self]
    obtain ⟨t₁, ht₁⟩ := hdvd 0
    obtain ⟨t₂, ht₂⟩ := hdvd 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht₁ ht₂
    refine ⟨m * c.repr u 0, ?_⟩
    have key : algebraMap ℤ A (m * c.repr u 0) + v 0 • c 1 + v 1 • c 2 =
        (m : A) * u + (p : A) * ((t₁ : A) * c 1 + (t₂ : A) * c 2) := by
      rw [algebraMap_int_eq, eq_intCast, zsmul_eq_mul, zsmul_eq_mul]
      linear_combination (norm := (push_cast; ring1)) (-(m : A)) * eq_intCast_add_mul hc u +
        c 1 * congrArg (Int.cast : ℤ → A) ht₁ + c 2 * congrArg (Int.cast : ℤ → A) ht₂
    rw [key]
    exact J.add_mem (J.mul_mem_left _ hu) (J.mul_mem_right _ hpJ)
  · rintro ⟨r, hr⟩
    obtain ⟨k, hk⟩ := exists_sub_zsmul_mem hrel hu hu' hr
    rw [mem_span_natCast_iff c] at hk
    refine ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨(k : ZMod p), funext fun j ↦ ?_⟩).symm
    have h₁ := hk 1
    have h₂ := hk 2
    simp only [map_sub, map_zsmul, sub_apply, smul_apply,
      smul_eq_mul, repr_algebraMap_add_smul_add_smul hc] at h₁ h₂
    fin_cases j
    · exact Eq.symm (by simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h₁)
    · exact Eq.symm (by simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h₂)

omit hc in
/-- **Index forms of bases adapted to an ideal.** If `J` has `p A ⊆ J`, `J * J ⊆ p J` and
`[J : p A] = p`, and a basis `c'` with `c' 0 = 1` has `c' 1 ∈ J`, then the index form of `c'` has
`p² ∣ a` and `p ∣ b`: every element of `J` has `c' 2`-coordinate divisible by `p`, and
`c' 1 * c' 1 ∈ p J`, `c' 1 * c' 2 ∈ J`. -/
private theorem sq_dvd_indexForm_a_and_dvd_b [Fact p.Prime] {J : Ideal A}
    (hmul : J * J ≤ Ideal.span {(p : A)} * J)
    (hrel : (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p)
    {c' : Basis (Fin 3) ℤ A}
    (hc' : c' 0 = 1) (h1 : c' 1 ∈ J) :
    (p : ℤ) ^ 2 ∣ c'.indexForm.a ∧ (p : ℤ) ∣ c'.indexForm.b := by
  have hp : p.Prime := Fact.out
  have h1' : c' 1 ∉ Ideal.span {(p : A)} := by
    rw [mem_span_natCast_iff c']
    intro h
    have := h 1
    rw [repr_self, Finsupp.single_eq_same] at this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 (by simpa using this))
  have h2 {x : A} (hx : x ∈ J) : (p : ℤ) ∣ c'.repr x 2 := by
    obtain ⟨k, hk⟩ := exists_sub_zsmul_mem hrel h1 h1' hx
    have := (mem_span_natCast_iff c').1 hk 2
    rwa [map_sub, map_zsmul, repr_self, sub_apply, smul_apply,
      Finsupp.single_eq_of_ne (by decide), smul_zero, sub_zero] at this
  obtain ⟨w, hw, hww⟩ := Ideal.mem_span_singleton_mul.1 (hmul (Ideal.mul_mem_mul h1 h1))
  have e (i : Fin 3) : c'.repr (c' 1 * c' 1) i = p * c'.repr w i := by
    rw [← hww, ← nsmul_eq_mul, map_nsmul, smul_apply, nsmul_eq_mul]
  have h12 : (p : ℤ) ∣ c'.repr (c' 1 * c' 2) 2 := h2 (J.mul_mem_right _ h1)
  have ha := congrArg Cubic.a (c'.indexForm_eq_neg_cubicForm hc')
  have hb := congrArg Cubic.b (c'.indexForm_eq_neg_cubicForm hc')
  simp only [cubicForm_a, cubicForm_b, neg_neg] at ha hb
  rw [ha, hb, e, e]
  obtain ⟨k, hk⟩ := h2 hw
  exact ⟨⟨k, by rw [hk]; ring⟩, dvd_neg.2 ((dvd_mul_right _ _).sub (h12.mul_left 2))⟩

omit hc in
/-- An ideal `J ∋ d 1` all of whose elements have `d 0`- and `d 2`-coordinates divisible by `p`
has index `p` over `p A`: the `d 1`-coordinate modulo `p` identifies `J / p A` with `ZMod p`. -/
private theorem relIndex_eq_of_forall_dvd [Fact p.Prime] {d : Basis (Fin 3) ℤ A} {J : Ideal A}
    (h1 : d 1 ∈ J) (hcoord : ∀ x ∈ J, (p : ℤ) ∣ d.repr x 0 ∧ (p : ℤ) ∣ d.repr x 2) :
    (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p := by
  let ψ : J.toAddSubgroup →+ ZMod p :=
    ((Int.castAddHom (ZMod p)).comp (d.coord 1).toAddMonoidHom).comp J.toAddSubgroup.subtype
  have hker : ψ.ker = (Ideal.span {(p : A)}).toAddSubgroup.addSubgroupOf J.toAddSubgroup := by
    ext ⟨x, hx⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
      ψ, AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
      LinearMap.toAddMonoidHom_coe, coord_apply, Int.coe_castAddHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd, mem_span_natCast_iff d]
    refine ⟨fun h i ↦ ?_, fun h ↦ h 1⟩
    fin_cases i
    exacts [(hcoord x hx).1, h, (hcoord x hx).2]
  have hsurj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    refine ⟨⟨n • d 1, zsmul_mem ((Submodule.mem_toAddSubgroup J).2 h1) n⟩, ?_⟩
    simp only [ψ, AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
      LinearMap.toAddMonoidHom_coe, map_zsmul, coord_apply, repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, Int.coe_castAddHom]
  rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj,
    AddSubgroup.card_top, Nat.card_zmod]

omit hc in
/-- In a basis `d` with `d 0 = 1` and `d 1 * d 2` a scalar, if `p ∣ a` for the form
`d.cubicForm`, every element of `(p, d 1)` has `d 0`- and `d 2`-coordinates divisible by `p`. -/
private theorem dvd_repr_of_mem_span_pair {d : Basis (Fin 3) ℤ A} (hd₀ : d 0 = 1) {r₀ : ℤ}
    (hd : d 1 * d 2 = algebraMap ℤ A r₀) (ha : (p : ℤ) ∣ d.cubicForm.a) {x : A}
    (hx : x ∈ Ideal.span {(p : A), d 1}) : (p : ℤ) ∣ d.repr x 0 ∧ (p : ℤ) ∣ d.repr x 2 := by
  have h11 := d.apply_one_mul_apply_one_cubicForm hd₀ hd
  have h12 := d.apply_one_mul_apply_two_cubicForm hd₀ hd
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h11 h12
  set F := d.cubicForm
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  have key : a * p + b * d 1 = algebraMap ℤ A (p * d.repr a 0 - d.repr b 1 * F.a * F.c -
      d.repr b 2 * F.a * F.d) + (p * d.repr a 1 + d.repr b 0 + d.repr b 1 * F.b) • d 1 +
      (p * d.repr a 2 - d.repr b 1 * F.a) • d 2 := by
    rw [algebraMap_int_eq, eq_intCast, zsmul_eq_mul, zsmul_eq_mul]
    linear_combination (norm := (push_cast; ring1)) (p : A) * eq_intCast_add_mul hd₀ a +
      d 1 * eq_intCast_add_mul hd₀ b + (d.repr b 1 : A) * h11 + (d.repr b 2 : A) * h12
  rw [key, repr_algebraMap_add_smul_add_smul hd₀, repr_algebraMap_add_smul_add_smul hd₀]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact ⟨((dvd_mul_right _ _).sub ((ha.mul_left _).mul_right _)).sub
    ((ha.mul_left _).mul_right _), (dvd_mul_right _ _).sub (ha.mul_left _)⟩

omit hc in
/-- **The ideal of a normalized basis.** Let `d` be a basis with `d 0 = 1` and `d 1 * d 2` a
scalar, whose form `d.cubicForm` has `p² ∣ a` and `p ∣ b`. Then `J = (p, d 1)` has
`p A ⊆ J`, `J * J ⊆ p J` and `[J : p A] = p`. -/
private theorem exists_ideal_of_sq_dvd_a_of_dvd_b [Fact p.Prime] {d : Basis (Fin 3) ℤ A}
    (hd₀ : d 0 = 1) {r₀ : ℤ} (hd : d 1 * d 2 = algebraMap ℤ A r₀)
    (ha : (p : ℤ) ^ 2 ∣ d.cubicForm.a) (hb : (p : ℤ) ∣ d.cubicForm.b) :
    ∃ J : Ideal A, d 1 ∈ J ∧ Ideal.span {(p : A)} ≤ J ∧ J * J ≤ Ideal.span {(p : A)} * J ∧
      (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p := by
  have h11 := d.apply_one_mul_apply_one_cubicForm hd₀ hd
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h11
  set F := d.cubicForm
  set J := Ideal.span {(p : A), d 1}
  have hmem (x y : A) : x * p + y * d 1 ∈ J := Ideal.mem_span_pair.2 ⟨x, y, rfl⟩
  have h1 : d 1 ∈ J := Ideal.subset_span (by simp)
  refine ⟨J, h1, Ideal.span_mono (by simp), ?_, relIndex_eq_of_forall_dvd h1 fun x hx ↦
    dvd_repr_of_mem_span_pair hd₀ hd ((dvd_pow_self _ two_ne_zero).trans ha) hx⟩
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  rw [Ideal.span_mul_span]
  refine Ideal.span_le.2 ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  refine Ideal.mem_span_singleton_mul.2 ?_
  -- each product of two generators is `p` times an element of `J`
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨_, by simpa using hmem 1 0, rfl⟩
  · exact ⟨_, by simpa using hmem 0 1, rfl⟩
  · exact ⟨_, by simpa using hmem 0 1, mul_comm _ _⟩
  · refine ⟨_, hmem (-((a' * F.c : ℤ) : A) - (a' : A) * d 2) b', ?_⟩
    beta_reduce
    rw [h11, ha', hb']
    push_cast
    ring

variable (p) in
/-- The point of `ℙ¹(𝔽_p)` attached to an ideal `J` with `p A ⊆ J`, `J * J ⊆ p J` and
`[J : p A] = p`: the class of `(u₁, u₂)` for some `u ∈ J` outside `p A`. -/
private noncomputable def point [Fact p.Prime]
    (J : {J : Ideal A // Ideal.span {(p : A)} ≤ J ∧ J * J ≤ Ideal.span {(p : A)} * J ∧
      (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p}) :
    ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Projectivization.mk (ZMod p) _ (intCast_comp_ne_zero hc Fact.out J.property.2.1
    (exists_mem_notMem Fact.out J.property.2.2).choose_spec.1
    (exists_mem_notMem Fact.out J.property.2.2).choose_spec.2)

private theorem point_eq_mk_iff [Fact p.Prime]
    (J : {J : Ideal A // Ideal.span {(p : A)} ≤ J ∧ J * J ≤ Ideal.span {(p : A)} * J ∧
      (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p})
    (v : Fin 2 → ℤ) (hv : (Int.cast ∘ v : Fin 2 → ZMod p) ≠ 0) :
    point hc p J = Projectivization.mk (ZMod p) _ hv ↔
      ∃ r : ℤ, algebraMap ℤ A r + v 0 • c 1 + v 1 • c 2 ∈ J.val :=
  mk_eq_mk_iff_exists hc J.property.1 J.property.2.1 J.property.2.2
    (exists_mem_notMem Fact.out J.property.2.2).choose_spec.1
    (exists_mem_notMem Fact.out J.property.2.2).choose_spec.2 v hv

/-- The point attached to `J` is the class of `(u₁, u₂)` for every `u ∈ J` outside `p A`. -/
private theorem point_eq_mk [Fact p.Prime]
    (J : {J : Ideal A // Ideal.span {(p : A)} ≤ J ∧ J * J ≤ Ideal.span {(p : A)} * J ∧
      (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p})
    {u : A} (hu : u ∈ J.val) (hu' : u ∉ Ideal.span {(p : A)}) :
    point hc p J = Projectivization.mk (ZMod p) _
      (intCast_comp_ne_zero hc Fact.out J.property.2.1 hu hu') :=
  (point_eq_mk_iff hc J _ _).2 ⟨c.repr u 0, by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      c.algebraMap_repr_add_smul_add_smul hc u] using hu⟩

private theorem point_mem [Fact p.Prime]
    (J : {J : Ideal A // Ideal.span {(p : A)} ≤ J ∧ J * J ≤ Ideal.span {(p : A)} * J ∧
      (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p}) :
    point hc p J ∈ c.indexForm.projectiveZerosModSq p := by
  obtain ⟨J, hJ, hmul, hrel⟩ := J
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu, hu'⟩ := exists_mem_notMem hp hrel
  rw [point_eq_mk hc _ hu hu']
  -- move `(u₁, u₂)` to the first row of some `g ∈ GL₂(ℤ)`
  obtain ⟨g, α, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := Matrix.GeneralLinearGroup.exists_dvd_mul_sub_row_zero
    (Nat.prime_iff_prime_int.1 hp).irreducible (not_dvd_and_dvd hc hp hmul hu hu')
  obtain ⟨c', hc'0, hc'1, -, hI⟩ := c.exists_basis_indexForm_eq_smul hc g (α * c.repr u 0) 0
  have h1 : c' 1 ∈ J := by
    have : c' 1 = α * u - p * (k₁ * c 1 + k₂ * c 2) := by
      rw [hc'1, algebraMap_int_eq, eq_intCast, zsmul_eq_mul, zsmul_eq_mul]
      linear_combination (norm := (push_cast; ring1)) (-(α : A)) * eq_intCast_add_mul hc u -
        c 1 * congrArg (Int.cast : ℤ → A) hk₁ - c 2 * congrArg (Int.cast : ℤ → A) hk₂
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ hu) (J.mul_mem_right _ (hJ (Ideal.mem_span_singleton_self _)))
  have hrow : Projectivization.mk (ZMod p) _ (intCast_comp_ne_zero hc hp hmul hu hu') =
      Projectivization.mk (ZMod p) (Int.cast ∘ (g : Matrix (Fin 2) (Fin 2) ℤ) 0)
        (fun h ↦ by
          have h0 := congr_fun h 0
          have h1 := congr_fun h 1
          simp only [Function.comp_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 h1
          exact (Nat.prime_iff_prime_int.1 hp).not_isUnit
            ((Matrix.GeneralLinearGroup.isCoprime_row g 0).isUnit_of_dvd' h0 h1)) :=
    (mk_eq_mk_iff_exists hc hJ hmul hrel hu hu' _ _).2 ⟨α * c.repr u 0, by
      simpa [hc'1] using h1⟩
  rw [hrow, mk_row_mem_projectiveZerosModSq_iff, ← hI]
  exact sq_dvd_indexForm_a_and_dvd_b hmul hrel hc'0 h1

/-- Two ideals with the same point agree: if `u ∈ J` lies outside `p A` and `u + k ∈ J'` for an
integer `k`, then `2 k u + k² ∈ p A`, which forces `p ∣ k`. -/
private theorem le_of_point_eq [Fact p.Prime]
    {J J' : {J : Ideal A // Ideal.span {(p : A)} ≤ J ∧ J * J ≤ Ideal.span {(p : A)} * J ∧
      (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p}}
    (h : point hc p J = point hc p J') : J.val ≤ J'.val := by
  have hp : p.Prime := Fact.out
  intro x hx
  by_cases hx' : x ∈ Ideal.span {(p : A)}
  · exact J'.property.1 hx'
  rw [point_eq_mk hc J hx hx', eq_comm, point_eq_mk_iff] at h
  obtain ⟨r, hr⟩ := h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr
  obtain ⟨k, hk_def⟩ : ∃ k, k = r - c.repr x 0 := ⟨_, rfl⟩
  have hy : x + (k : A) ∈ J'.val := by
    convert hr using 1
    rw [algebraMap_int_eq, eq_intCast, zsmul_eq_mul, zsmul_eq_mul]
    linear_combination (norm := (push_cast; ring1)) eq_intCast_add_mul hc x +
      congrArg (Int.cast : ℤ → A) hk_def
  have hsq (y : A) (J : Ideal A) (hmul : J * J ≤ Ideal.span {(p : A)} * J) (hy : y ∈ J) :
      y * y ∈ Ideal.span {(p : A)} :=
    (hmul.trans Ideal.mul_le_left) (Ideal.mul_mem_mul hy hy)
  -- `(x + k)² - x² = k² + 2 k x ∈ p A`
  have hdiff : algebraMap ℤ A (k ^ 2 + 2 * k * c.repr x 0) + (2 * k * c.repr x 1) • c 1 +
      (2 * k * c.repr x 2) • c 2 ∈ Ideal.span {(p : A)} := by
    have : algebraMap ℤ A (k ^ 2 + 2 * k * c.repr x 0) + (2 * k * c.repr x 1) • c 1 +
        (2 * k * c.repr x 2) • c 2 = (x + k) * (x + k) - x * x := by
      rw [algebraMap_int_eq, eq_intCast, zsmul_eq_mul, zsmul_eq_mul]
      linear_combination (norm := (push_cast; ring1)) (-2 * (k : A)) * eq_intCast_add_mul hc x
    rw [this]
    exact Ideal.sub_mem _ (hsq _ _ J'.property.2.1 hy) (hsq _ _ J.property.2.1 hx)
  rw [mem_span_natCast_iff c] at hdiff
  have h₀ := hdiff 0
  have h₁ := hdiff 1
  have h₂ := hdiff 2
  simp only [repr_algebraMap_add_smul_add_smul hc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h₀ h₁ h₂
  have hpz := Nat.prime_iff_prime_int.1 hp
  -- `p ∣ 2 k`, since `p` does not divide both `x₁` and `x₂`
  have h2k : (p : ℤ) ∣ 2 * k := by
    by_contra h2k
    exact not_dvd_and_dvd hc hp J.property.2.1 hx hx'
      ⟨(hpz.dvd_or_dvd h₁).resolve_left h2k, (hpz.dvd_or_dvd h₂).resolve_left h2k⟩
  have hk : (p : ℤ) ∣ k := hpz.dvd_of_dvd_pow (n := 2) <| by
    simpa using h₀.sub (h2k.mul_right (c.repr x 0))
  have hkJ : ((k : ℤ) : A) ∈ J'.val := by
    obtain ⟨m, hm⟩ := hk
    rw [hm, Int.cast_mul, Int.cast_natCast]
    exact J'.val.mul_mem_right _ (J'.property.1 (Ideal.mem_span_singleton_self _))
  simpa using J'.val.sub_mem hy hkJ

variable (c) (p) in
/-- **Ideals giving overrings of index `p`.** Let `A` be a commutative ring with a `ℤ`-basis `c`
whose first vector is `1`, and `p` a prime. The ideals `J` of `A` with `p A ⊆ J`, `J * J ⊆ p J`
and `[J : p A] = p`, which give the overrings `p⁻¹ J` of index `p`, correspond to the points of
`ℙ¹(𝔽_p)` at which every integral lift is a zero of the index form of `c` modulo `p²`. The point
attached to `J` is the class of `(x, y)` exactly when `r + x c 1 + y c 2 ∈ J` for some integer
`r` (`Module.Basis.coe_overringIdealEquiv_eq_mk_iff`). -/
noncomputable def overringIdealEquiv [Fact p.Prime] :
    {J : Ideal A // Ideal.span {(p : A)} ≤ J ∧ J * J ≤ Ideal.span {(p : A)} * J ∧
      (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p} ≃
      c.indexForm.projectiveZerosModSq p :=
  Equiv.ofBijective (fun J ↦ ⟨point hc p J, point_mem hc J⟩) <| by
    refine ⟨fun J J' h ↦ Subtype.ext (le_antisymm (le_of_point_eq hc (congrArg Subtype.val h))
      (le_of_point_eq hc (congrArg Subtype.val h).symm)), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨g, hg, rfl, ha, hb⟩ := mem_projectiveZerosModSq_iff_exists.1 hx
    -- a basis `c'` realising `g • I_c`, and its normalization `d`
    obtain ⟨c', hc'0, hc'1, -, hI⟩ := c.exists_basis_indexForm_eq_smul hc g 0 0
    set d := c'.cubicNormalize hc'0
    have hF : d.cubicForm = c'.cubicForm := cubicForm_cubicNormalize _ _
    have hIa : c'.indexForm.a = -c'.cubicForm.a := by rw [c'.indexForm_eq_neg_cubicForm hc'0]
    have hIb : c'.indexForm.b = -c'.cubicForm.b := by rw [c'.indexForm_eq_neg_cubicForm hc'0]
    obtain ⟨J, h1, hJ, hmul, hrel⟩ := exists_ideal_of_sq_dvd_a_of_dvd_b
      (cubicNormalize_zero _ hc'0) (cubicNormalize_one_mul_cubicNormalize_two _ hc'0)
      (by rw [hF, ← dvd_neg, ← hIa, hI]; exact ha)
      (by rw [hF, ← dvd_neg, ← hIb, hI]; exact hb)
    refine ⟨⟨J, hJ, hmul, hrel⟩, Subtype.ext ?_⟩
    refine (point_eq_mk_iff hc ⟨J, hJ, hmul, hrel⟩ _ hg).2 ⟨-c'.repr (c' 1 * c' 2) 2, ?_⟩
    convert h1 using 1
    rw [cubicNormalize_one, hc'1]
    simp only [map_neg, map_zero, zero_add]
    abel

/-- The point attached to `J` by `Module.Basis.overringIdealEquiv` is the class of `(x, y)`
exactly when `r + x c 1 + y c 2 ∈ J` for some integer `r`. -/
theorem coe_overringIdealEquiv_eq_mk_iff [Fact p.Prime]
    (J : {J : Ideal A // Ideal.span {(p : A)} ≤ J ∧ J * J ≤ Ideal.span {(p : A)} * J ∧
      (Ideal.span {(p : A)}).toAddSubgroup.relIndex J.toAddSubgroup = p})
    (v : Fin 2 → ℤ) (hv : (Int.cast ∘ v : Fin 2 → ZMod p) ≠ 0) :
    (c.overringIdealEquiv hc p J : ℙ (ZMod p) (Fin 2 → ZMod p)) =
        Projectivization.mk (ZMod p) _ hv ↔
      ∃ r : ℤ, algebraMap ℤ A r + v 0 • c 1 + v 1 • c 2 ∈ J.val :=
  point_eq_mk_iff hc J v hv

end Module.Basis

namespace Cubic.CubicAlgebra

variable (P : Cubic ℤ) (p : ℕ) [Fact p.Prime]

/-- `p` is invertible in `R(f) ⊗ ℚ`. -/
private theorem isUnit_natCast : IsUnit ((p : ℕ) : (P.map (Int.castRingHom ℚ)).CubicAlgebra) := by
  have := (IsUnit.mk0 (p : ℚ) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map
    (algebraMap ℚ (P.map (Int.castRingHom ℚ)).CubicAlgebra)
  rwa [map_natCast] at this

private theorem isUnit_natCast_inv_mul (y : (P.map (Int.castRingHom ℚ)).CubicAlgebra) :
    ↑(isUnit_natCast P p).unit⁻¹ * y = (p : ℚ)⁻¹ • y := by
  rw [Algebra.smul_def]
  congr 1
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [IsUnit.unit_spec, ← map_natCast (algebraMap ℚ _), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), map_one]

/-- **Overrings of index `p` of a cubic ring.** For an integral binary cubic form `f` and a prime
`p`, the subrings `S` of `R(f) ⊗ ℚ` containing `R(f)` in which `R(f)` has index `p` correspond to
the points of `ℙ¹(𝔽_p)` at which every integral lift is a zero of `f` modulo `p²`. The point
attached to `S` is the class of `(x, y)` exactly when `(r + x ω + y θ) / p ∈ S` for some integer
`r` (`Cubic.CubicAlgebra.coe_overringIndexEquiv_eq_mk_iff`). -/
noncomputable def overringIndexEquiv :
    {S : Subring (P.map (Int.castRingHom ℚ)).CubicAlgebra //
      (mapRingHom (Int.castRingHom ℚ) P).range ≤ S ∧
        (mapRingHom (Int.castRingHom ℚ) P).range.toAddSubgroup.relIndex S.toAddSubgroup = p} ≃
      P.projectiveZerosModSq p :=
  ((mapRingHom (Int.castRingHom ℚ) P).overringEquivIdeal (isUnit_natCast P p)
      (mapRingHom_injective (P := P) (Int.castRingHom ℚ) Int.cast_injective)).trans <|
    ((negBasis P).overringIdealEquiv negBasis_zero p).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [indexForm_negBasis])

/-- The point attached to an overring `S` of index `p` of `R(f)` is the class of `(x, y)` exactly
when `(r + x ω + y θ) / p ∈ S` for some integer `r`. -/
theorem coe_overringIndexEquiv_eq_mk_iff
    (S : {S : Subring (P.map (Int.castRingHom ℚ)).CubicAlgebra //
      (mapRingHom (Int.castRingHom ℚ) P).range ≤ S ∧
        (mapRingHom (Int.castRingHom ℚ) P).range.toAddSubgroup.relIndex S.toAddSubgroup = p})
    (v : Fin 2 → ℤ) (hv : (Int.cast ∘ v : Fin 2 → ZMod p) ≠ 0) :
    (overringIndexEquiv P p S : ℙ (ZMod p) (Fin 2 → ZMod p)) =
        Projectivization.mk (ZMod p) _ hv ↔
      ∃ r : ℤ, (p : ℚ)⁻¹ • mapRingHom (Int.castRingHom ℚ) P
        ((r : P.CubicAlgebra) + v 0 • ω P + v 1 • θ P) ∈ S.val := by
  have hneg : (Int.cast ∘ (-v) : Fin 2 → ZMod p) = -(Int.cast ∘ v) := by
    ext j
    simp
  have hv' : (Int.cast ∘ (-v) : Fin 2 → ZMod p) ≠ 0 := hneg ▸ neg_ne_zero.2 hv
  have hmk : Projectivization.mk (ZMod p) _ hv = Projectivization.mk (ZMod p) _ hv' :=
    (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨-1, by rw [hneg, neg_one_smul, neg_neg]⟩
  rw [hmk]
  rw [overringIndexEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    Basis.coe_overringIdealEquiv_eq_mk_iff]
  refine exists_congr fun r ↦ ?_
  rw [RingHom.mem_overringEquivIdeal_iff, isUnit_natCast_inv_mul]
  simp [negBasis_one, negBasis_two]

/-- **The number of overrings of index `p` of a cubic ring.** For an integral binary cubic form
`f` and a prime `p`, the number of overrings of index `p` of the cubic ring `R(f)` in `R(f) ⊗ ℚ` is
the number of points of `ℙ¹(𝔽_p)` at which every integral lift is a zero of `f` modulo `p²`. -/
theorem card_overring_index_eq_card_projectiveZerosModSq :
    Nat.card {S : Subring (P.map (Int.castRingHom ℚ)).CubicAlgebra //
      (mapRingHom (Int.castRingHom ℚ) P).range ≤ S ∧
        (mapRingHom (Int.castRingHom ℚ) P).range.toAddSubgroup.relIndex S.toAddSubgroup = p} =
      Nat.card (P.projectiveZerosModSq p) :=
  Nat.card_congr (overringIndexEquiv P p)

section Examples

/-- `x³ + y³ ≡ (x + y)³ (mod 3)`, and among the points of `ℙ¹(𝔽₃)` only `(1 : -1)` is a zero
modulo `9` of every lift: `f(1 + 3s, -1 + 3t) ≡ 0 (mod 9)`, while the lifts `(1, 0)`, `(0, 1)` and
`(1, 1)` give `1`, `1` and `2`. So `ℤ[x]/(x³ + 1)` has exactly one overring of index `3`. -/
example : Nat.card {S : Subring ((⟨1, 0, 0, 1⟩ : Cubic ℤ).map (Int.castRingHom ℚ)).CubicAlgebra //
      (mapRingHom (Int.castRingHom ℚ) (⟨1, 0, 0, 1⟩ : Cubic ℤ)).range ≤ S ∧
        (mapRingHom (Int.castRingHom ℚ) (⟨1, 0, 0, 1⟩ : Cubic ℤ)).range.toAddSubgroup.relIndex
          S.toAddSubgroup = 3} = 1 := by
  have key : (⟨1, 0, 0, 1⟩ : Cubic ℤ).projectiveZerosModSq 3 =
      {Projectivization.mk (ZMod 3) ![1, -1] (by decide)} := by
    ext x
    constructor
    · intro hx
      induction x using Projectivization.ind with | h u hu => ?_
      have hz : (Int.cast ∘ fun j ↦ ((u j).val : ℤ) : Fin 2 → ZMod 3) = u := by
        ext j
        simp
      have h := mem_projectiveZerosModSq.1 hx _ (hz ▸ hu) (by simp_rw [hz])
      rw [Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff']
      obtain ⟨u₀, u₁, rfl⟩ : ∃ a b, u = ![a, b] := ⟨u 0, u 1, by ext j; fin_cases j <;> rfl⟩
      simp only [homogenize_toPoly, MvPolynomial.eval_add, MvPolynomial.eval_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      fin_cases u₀ <;> fin_cases u₁
      all_goals first
        | exact (hu (by decide)).elim
        | decide
        | (exfalso; revert h; decide)
    · rintro rfl
      set g : GL (Fin 2) ℤ :=
        Matrix.GeneralLinearGroup.mk'' !![1, -1; 0, 1] (by simp [Matrix.det_fin_two])
      have hg : (Int.cast ∘ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 : Fin 2 → ZMod 3) ≠ 0 :=
        fun h ↦ by simpa [g] using congr_fun h 0
      refine mem_projectiveZerosModSq_iff_exists.2 ⟨g, hg, ?_, ?_, ?_⟩
      · refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨1, ?_⟩
        ext j
        fin_cases j <;> simp [g]
      · simp [g, Cubic.smul_a]
      · simp [g, Cubic.smul_b]
  rw [card_overring_index_eq_card_projectiveZerosModSq, key, Nat.card_unique]

end Examples

end Cubic.CubicAlgebra
