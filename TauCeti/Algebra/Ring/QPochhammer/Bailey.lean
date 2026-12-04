/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Bailey pairs

For parameters `a` and `q` in a commutative ring, the Bailey transform sends the sequence
`α` to the sequence whose `n`th term is the sum of `α r / ((q;q)_{n-r} (a*q;q)_{n+r})`
over `r ≤ n`. The two families of denominators are supplied as units. Bailey pairs are
the graph of this linear map, and projection to the first sequence is a linear equivalence.

The parameter `q` can be zero. The first coefficient of the transform is always `α 0`,
so normalization is an independent condition.

## Main definitions

* `TauCeti.BaileyUnits`: specified units for the two families of denominator products.
* `TauCeti.baileyTransform`: the finite triangular linear transform.
* `TauCeti.baileyPair`: the graph of the transform, with projection `TauCeti.baileyPairEquiv`.

## References

* G. E. Andrews, *The fifth and seventh order mock theta functions*, equation (2.3).
* Axiom Math, *QSeriesLib*, `Bailey.IsBaileyPair` in `QSeriesLib.NumberTheory.QTheory.Bailey`.
-/

public section

namespace TauCeti

open Finset

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Specified units for the products `(q;q)ₙ` and `(a*q;q)ₙ` in the Bailey relation. -/
structure BaileyUnits (a q : R) where
  /-- The products `(q;q)ₙ`, as units. -/
  base : ℕ → Rˣ
  /-- The products `(a*q;q)ₙ`, as units. -/
  shifted : ℕ → Rˣ
  /-- The base units have the prescribed values. -/
  coe_base : ∀ n, (base n : R) = qPochhammer q q n
  /-- The shifted units have the prescribed values. -/
  coe_shifted : ∀ n, (shifted n : R) = qPochhammer (a * q) q n

namespace BaileyUnits

variable {a q : R}

section

variable (hb : ∀ n, IsUnit (qPochhammer q q n)) (hs : ∀ n, IsUnit (qPochhammer (a * q) q n))

/-- Choose denominator units from proofs that the two families of products are units. -/
noncomputable def ofIsUnit : BaileyUnits a q where
  base n := (hb n).unit
  shifted n := (hs n).unit
  coe_base n := (hb n).unit_spec
  coe_shifted n := (hs n).unit_spec

@[simp]
theorem ofIsUnit_base (n : ℕ) : (ofIsUnit hb hs).base n = (hb n).unit :=
  (rfl)

@[simp]
theorem ofIsUnit_shifted (n : ℕ) : (ofIsUnit hb hs).shifted n = (hs n).unit :=
  (rfl)

end

/-- The two families of denominator products uniquely determine their units. -/
instance : Subsingleton (BaileyUnits a q) where
  allEq u v := by
    have hbase : u.base = v.base :=
      funext fun n => Units.ext ((u.coe_base n).trans (v.coe_base n).symm)
    have hshifted : u.shifted = v.shifted :=
      funext fun n => Units.ext ((u.coe_shifted n).trans (v.coe_shifted n).symm)
    cases u
    cases v
    cases hbase
    cases hshifted
    rfl

variable (u : BaileyUnits a q)

/-- Send the denominator units along a ring homomorphism. -/
def map (f : R →+* S) : BaileyUnits (f a) (f q) where
  base n := Units.map f.toMonoidHom (u.base n)
  shifted n := Units.map f.toMonoidHom (u.shifted n)
  coe_base n := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      u.coe_base, map_qPochhammer]
  coe_shifted n := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      u.coe_shifted, map_qPochhammer, map_mul]

@[simp]
theorem map_base (f : R →+* S) (n : ℕ) :
    (u.map f).base n = Units.map f.toMonoidHom (u.base n) :=
  (rfl)

@[simp]
theorem map_shifted (f : R →+* S) (n : ℕ) :
    (u.map f).shifted n = Units.map f.toMonoidHom (u.shifted n) :=
  (rfl)

/-- Transport along the identity preserves the denominator units. -/
@[simp]
theorem map_id : u.map (RingHom.id R) = u :=
  Subsingleton.elim _ _

/-- Transport along a composite agrees with successive transport of the denominator units. -/
@[simp]
theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (u.map f).map g = u.map (g.comp f) :=
  Subsingleton.elim _ _

/-- At zero length the base product is the identity unit. -/
@[simp]
theorem base_zero : u.base 0 = 1 :=
  Units.ext (by rw [u.coe_base, qPochhammer_zero, Units.val_one])

/-- At zero length the shifted product is the identity unit. -/
@[simp]
theorem shifted_zero : u.shifted 0 = 1 :=
  Units.ext (by rw [u.coe_shifted, qPochhammer_zero, Units.val_one])

end BaileyUnits

variable {a q : R} (u : BaileyUnits a q)

/-- The finite Bailey transform relative to the specified units for `(a,q)`. -/
def baileyTransform : (ℕ → R) →ₗ[R] (ℕ → R) where
  toFun α n := ∑ r ∈ range (n + 1), α r * ↑((u.base (n - r) * u.shifted (n + r))⁻¹)
  map_add' α γ := by
    funext n
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c α := by
    funext n
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

/-- The `n`th term of a Bailey transform is the finite sum over `0 ≤ r ≤ n`. -/
theorem baileyTransform_apply (α : ℕ → R) (n : ℕ) :
    baileyTransform u α n =
      ∑ r ∈ range (n + 1), α r * ↑((u.base (n - r) * u.shifted (n + r))⁻¹) :=
  (rfl)

@[simp]
theorem baileyTransform_apply_zero (α : ℕ → R) : baileyTransform u α 0 = α 0 := by
  simp [baileyTransform_apply]

/-- At index one the diagonal term uses the shifted product of length two. -/
theorem baileyTransform_apply_one (α : ℕ → R) :
    baileyTransform u α 1 =
      α 0 * ↑((u.base 1 * u.shifted 1)⁻¹) + α 1 * ↑((u.shifted 2)⁻¹) := by
  simp [baileyTransform_apply, sum_range_succ]

/-- Bailey pairs form a submodule of pairs of sequences. -/
def baileyPair : Submodule R ((ℕ → R) × (ℕ → R)) := (baileyTransform u).graph

/-- The graph gives every first sequence its unique second sequence. -/
theorem mem_baileyPair_iff {α β : ℕ → R} :
    (α, β) ∈ baileyPair u ↔ β = baileyTransform u α :=
  (Iff.rfl)

/-- The Bailey relation, stated one coefficient at a time. -/
theorem mem_baileyPair_iff_forall {α β : ℕ → R} :
    (α, β) ∈ baileyPair u ↔
      ∀ n, β n = ∑ r ∈ range (n + 1), α r * ↑((u.base (n - r) * u.shifted (n + r))⁻¹) := by
  simp only [mem_baileyPair_iff, funext_iff, baileyTransform_apply]

/-- Projection to the first sequence is an equivalence with the module of Bailey pairs. -/
def baileyPairEquiv : baileyPair u ≃ₗ[R] (ℕ → R) where
  toFun x := x.val.1
  invFun α := ⟨(α, baileyTransform u α), (mem_baileyPair_iff u).mpr rfl⟩
  left_inv := by
    rintro ⟨⟨α, β⟩, h⟩
    exact Subtype.ext (Prod.ext rfl ((mem_baileyPair_iff u).mp h).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- Keep the projection equation available for rewriting without hiding the equivalence from simp.
theorem baileyPairEquiv_apply (x : baileyPair u) : baileyPairEquiv u x = x.val.1 :=
  (rfl)

@[simp]
theorem baileyPairEquiv_symm_apply (α : ℕ → R) :
    ((baileyPairEquiv u).symm α).val = (α, baileyTransform u α) :=
  (rfl)

/-- Applying a ring homomorphism to a Bailey transform transports the denominator units. -/
theorem map_baileyTransform (f : R →+* S) (α : ℕ → R) (n : ℕ) :
    f (baileyTransform u α n) = baileyTransform (u.map f) (f ∘ α) n := by
  rw [baileyTransform_apply, baileyTransform_apply, map_sum]
  apply sum_congr rfl
  intro r _
  rw [map_mul, Function.comp_apply, BaileyUnits.map_base, BaileyUnits.map_shifted]
  congr 1
  rw [← map_mul (Units.map f.toMonoidHom)]
  simp only [Units.coe_map_inv, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- A ring homomorphism sends Bailey pairs to Bailey pairs with the image denominator units. -/
theorem map_mem_baileyPair (f : R →+* S) {α β : ℕ → R} (h : (α, β) ∈ baileyPair u) :
    (f ∘ α, f ∘ β) ∈ baileyPair (u.map f) := by
  rw [mem_baileyPair_iff] at h ⊢
  funext n
  rw [Function.comp_apply, h, map_baileyTransform]

/-- The impulse at zero transforms to the reciprocal of the two length-`n` products. -/
theorem baileyTransform_single_zero (n : ℕ) :
    baileyTransform u (Pi.single 0 1) n = ↑((u.base n * u.shifted n)⁻¹) := by
  rw [baileyTransform_apply, sum_eq_single 0]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

end TauCeti
