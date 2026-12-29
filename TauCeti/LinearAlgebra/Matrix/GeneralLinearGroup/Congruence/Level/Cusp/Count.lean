/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Cusp.Orbit
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.DedekindDomain.PID
import TauCeti.RingTheory.Ideal.FiniteQuotient
import TauCeti.RingTheory.StableRange.Commutative

/-!
# The cusps of `K₀(𝔫)` over a principal ideal domain

Let `A` be a principal ideal domain with fraction field `K` and let `𝔫` be an ideal of `A`. Every
point of `ℙ¹(K)` has a coprime representative `(a, b)`, unique up to a unit, and
`TauCeti.GL2K0.orbitRel_map_mk_iff` decides when two of them are in one orbit of `K₀(𝔫)`. This
file turns that criterion into a parametrisation of the orbits, the *cusps*.

A cusp `[a : b]` has the *denominator ideal* `𝔡 = (b) + 𝔫`, a divisor of `𝔫`. Write `𝔡 = (δ)` for
the chosen generator `δ` of `𝔡` and `𝔤_𝔡 = 𝔡 + 𝔫 𝔡⁻¹` for the *cusp modulus*
(`TauCeti.GL2K0.cuspModulus`, written as `𝔡 + (𝔫 : 𝔡)` with the colon ideal to avoid division).
Then `δ 𝔤_𝔡 = 𝔡² + 𝔫`, so the invariant `a b` modulo `𝔡² + 𝔫` of `TauCeti.GL2K0.exists_smul_eq_iff`
is `δ` times a unit `a (b / δ)` modulo `𝔤_𝔡` (`TauCeti.GL2K0.cuspResidue`). An element `γ` of
`K₀(𝔫)` multiplies it by `det γ`, and rescaling `(a, b)` by a unit `t` by `t²`. So the cusps of
`K₀(𝔫)` correspond to the pairs `(𝔡, ū)` with `𝔫 ≤ 𝔡` and `ū ∈ (A ⧸ 𝔤_𝔡)ˣ / im Aˣ`, and those of
its determinant-one part `K₀(𝔫) ∩ SL₂(A)` to the pairs with `ū ∈ (A ⧸ 𝔤_𝔡)ˣ / im (Aˣ)²`
(`TauCeti.GL2K0.cuspEquiv`, `TauCeti.GL2K0.cuspEquivSL`). Every pair occurs: for `δ ≠ 0` and a
unit `x` modulo `𝔤_𝔡`, some `a ≡ x` modulo `𝔤_𝔡` is coprime to `δ`, and `[a : δ]` has label
`(𝔡, [x])`. Hence

`#cusps K₀(𝔫) = ∑_{𝔡 ⊇ 𝔫} #((A ⧸ 𝔤_𝔡)ˣ / im Aˣ)` and
`#cusps (K₀(𝔫) ∩ SL₂(A)) = ∑_{𝔡 ⊇ 𝔫} #((A ⧸ 𝔤_𝔡)ˣ / im (Aˣ)²)`

when `A ⧸ 𝔫` is finite. For the ring of integers of an imaginary quadratic field of class number
one these count the cusps of the Bianchi congruence subgroups `Γ₀(𝔫)` and `Γ₀(𝔫) ∩ SL₂` (such a ring
of integers is a principal ideal domain, `NumberField.classNumber_eq_one_iff`). Over `ℤ`, whose
only square unit is `1`, the second sum is the classical count `∑_{d ∣ N} φ(gcd(d, N / d))` of
the cusps of `Γ₀(N)`.

## Main definitions

* `TauCeti.GL2K0.cuspModulus 𝔫 𝔡`: the modulus `𝔤_𝔡 = 𝔡 + (𝔫 : 𝔡)`.
* `TauCeti.GL2K0.cuspResidue 𝔫 v hv`: the unit `a (b / δ)` modulo `𝔤_𝔡` of a coprime pair.
* `TauCeti.GL2K0.CuspResidueClass 𝔫 H 𝔡`: the units modulo `𝔤_𝔡` up to the image of a subgroup `H`
  of `Aˣ`.
* `TauCeti.GL2K0.cuspLabel 𝔫 H v hv`: the label `(𝔡, ū)` of a coprime pair.
* `TauCeti.GL2K0.cuspEquiv 𝔫`, `TauCeti.GL2K0.cuspEquivSL 𝔫`: the parametrisations of the cusps.

## Main results

* `TauCeti.GL2K0.span_singleton_mul_cuspModulus`: `𝔡 𝔤_𝔡 = 𝔡² + 𝔫` for principal `𝔡 ⊇ 𝔫`.
* `TauCeti.GL2K0.cuspLabel_eq_cuspLabel_iff`: equality of labels is the criterion of
  `TauCeti.GL2K0.exists_smul_eq_iff`, with the unit taken in `H`.
* `TauCeti.GL2K0.exists_cuspLabel_eq`: every pair `(𝔡, ū)` is a label.
* `TauCeti.GL2K0.card_orbitRel_quotient_map`,
  `TauCeti.GL2K0.card_orbitRel_quotient_map_comap_toGL`: the two cusp counts.
* `TauCeti.GL2K0.card_orbitRel_quotient_map_of_isMaximal`,
  `TauCeti.GL2K0.card_orbitRel_quotient_map_comap_toGL_of_isMaximal`: for a maximal ideal `𝔭`
  both groups have exactly two cusps, `∞` and `0`.

## References

* J. Cremona, *Hyperbolic tessellations, modular symbols, and elliptic curves over complex
  quadratic fields*, Compositio Math. 51 (1984), §2.1, Lemma 2.1.5.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, §3.8.
-/

public section

open Ideal MulAction Projectivization Submodule.IsPrincipal
open scoped LinearAlgebra.Projectivization

namespace TauCeti.GL2K0

section CommRing

variable {A : Type*} [CommRing A] (𝔫 : Ideal A)

/-- **The cusp modulus** `𝔤_𝔡 = 𝔡 + 𝔫 𝔡⁻¹` of an ideal `𝔡` dividing the level `𝔫`, written
without division as `𝔡 + (𝔫 : 𝔡)` with the colon ideal. The cusps of `K₀(𝔫)` with denominator
ideal `𝔡` are parametrised by units modulo `𝔤_𝔡`. -/
def cuspModulus (𝔡 : Ideal A) : Ideal A :=
  𝔡 ⊔ 𝔫.colon (𝔡 : Set A)

theorem cuspModulus_def (𝔡 : Ideal A) : cuspModulus 𝔫 𝔡 = 𝔡 ⊔ 𝔫.colon (𝔡 : Set A) := by
  rw [cuspModulus]

/-- **`𝔡 𝔤_𝔡 = 𝔡² + 𝔫`** for a principal ideal `𝔡 = (δ)` containing `𝔫`: indeed `𝔡 (𝔫 : 𝔡) = 𝔫`,
since every element of `𝔫` is `δ c` with `c 𝔡 ⊆ 𝔫`. -/
theorem span_singleton_mul_cuspModulus {δ : A} (h : 𝔫 ≤ span {δ}) :
    span {δ} * cuspModulus 𝔫 (span {δ}) = span {δ} ^ 2 ⊔ 𝔫 := by
  have hcolon : span {δ} * 𝔫.colon (span {δ} : Set A) = 𝔫 := by
    refine le_antisymm (mul_le.mpr fun r hr s hs ↦ ?_) fun x hx ↦ ?_
    · rw [mul_comm]
      exact Submodule.mem_colon.mp hs r hr
    · obtain ⟨c, rfl⟩ := mem_span_singleton'.mp (h hx)
      rw [mul_comm c δ]
      refine mul_mem_mul (mem_span_singleton_self δ) (Submodule.mem_colon.mpr fun y hy ↦ ?_)
      obtain ⟨d, rfl⟩ := mem_span_singleton'.mp hy
      simpa [smul_eq_mul, mul_assoc, mul_left_comm] using mul_mem_left 𝔫 d hx
  rw [cuspModulus, Ideal.mul_sup, hcolon, sq]

/-- The unit residues modulo `𝔡² + 𝔫` of multiples of `δ` are the residues modulo `𝔤_𝔡`:
`δ x ∈ 𝔡² + 𝔫` exactly when `x ∈ 𝔤_𝔡`, for `𝔡 = (δ)`. Indeed `δ x = δ² r + n` with `n ∈ 𝔫` says
that `x - δ r` lies in `(𝔫 : 𝔡)`. -/
theorem mul_mem_sq_sup_iff {δ x : A} :
    δ * x ∈ span {δ} ^ 2 ⊔ 𝔫 ↔ x ∈ cuspModulus 𝔫 (span {δ}) := by
  rw [sq, span_singleton_mul_span_singleton, cuspModulus, mem_span_singleton_sup,
    mem_span_singleton_sup]
  constructor
  · rintro ⟨r, n, hn, hrn⟩
    refine ⟨r, x - r * δ, Submodule.mem_colon.mpr fun y hy ↦ ?_, by ring⟩
    obtain ⟨d, rfl⟩ := mem_span_singleton'.mp hy
    have : (x - r * δ) • (d * δ) = d * n := by
      rw [smul_eq_mul]
      linear_combination (-d) * hrn
    rw [this]
    exact mul_mem_left _ _ hn
  · rintro ⟨a, m, hm, rfl⟩
    refine ⟨a, δ * m, ?_, by ring⟩
    simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon.mp hm δ (mem_span_singleton_self δ)

/-- **The residue classes of the cusps with denominator ideal `𝔡`**: the units modulo the cusp
modulus `𝔤_𝔡`, up to the image of a subgroup `H` of `Aˣ`. For `K₀(𝔫)` the subgroup is all of
`Aˣ`, for `K₀(𝔫) ∩ SL₂(A)` it is the group of squares. -/
abbrev CuspResidueClass (H : Subgroup Aˣ) (𝔡 : Ideal A) : Type _ :=
  (A ⧸ cuspModulus 𝔫 𝔡)ˣ ⧸ H.map (Units.map (Ideal.Quotient.mk (cuspModulus 𝔫 𝔡)).toMonoidHom)

/-- Two residues of the same denominator ideal define the same class exactly when their
representatives agree up to an element of `H`. The ideals are only propositionally equal, so the
classes are compared as `HEq`. -/
theorem heq_coe_cuspResidueClass_iff (H : Subgroup Aˣ) {𝔡 𝔡' : Ideal A} (h : 𝔡 = 𝔡')
    {x : (A ⧸ cuspModulus 𝔫 𝔡)ˣ} {y : (A ⧸ cuspModulus 𝔫 𝔡')ˣ} {a b : A}
    (ha : (x : A ⧸ cuspModulus 𝔫 𝔡) = Ideal.Quotient.mk _ a)
    (hb : (y : A ⧸ cuspModulus 𝔫 𝔡') = Ideal.Quotient.mk _ b) :
    HEq (x : CuspResidueClass 𝔫 H 𝔡) (y : CuspResidueClass 𝔫 H 𝔡') ↔
      ∃ u ∈ H, a * u - b ∈ cuspModulus 𝔫 𝔡 := by
  subst h
  rw [heq_iff_eq, QuotientGroup.eq, Subgroup.mem_map]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [eq_inv_mul_iff_mul_eq, Units.ext_iff, Units.val_mul, Units.coe_map, ha, hb,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_mul,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem]

private theorem isUnit_mk_of_sub_mem {I : Ideal A} {x y : A} (h : 1 - x * y ∈ I) :
    IsUnit (Ideal.Quotient.mk I x) :=
  IsUnit.of_mul_eq_one (Ideal.Quotient.mk I y) (by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      ← neg_sub, neg_mem_iff]
    exact h)

/-- Over a finite quotient `A ⧸ 𝔫`, every class group `CuspResidueClass 𝔫 H 𝔡` is finite. -/
private theorem finite_cuspResidueClass [Finite (A ⧸ 𝔫)] (H : Subgroup Aˣ)
    (𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}) : Finite (CuspResidueClass 𝔫 H 𝔡) :=
  have : Finite (A ⧸ cuspModulus 𝔫 𝔡) := Finite.of_surjective _
    (Ideal.Quotient.factor_surjective (𝔡.property.trans le_sup_left))
  inferInstance

/-- Counting the labels with denominator ideal in a finite set of divisors. -/
private theorem card_sigma_cuspResidueClass [Finite (A ⧸ 𝔫)] (H : Subgroup Aˣ) :
    Nat.card (Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡) =
      ∑ᶠ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, Nat.card (CuspResidueClass 𝔫 H 𝔡) := by
  have := finite_le_of_finite_quotient 𝔫
  have := Fintype.ofFinite {𝔡 : Ideal A // 𝔫 ≤ 𝔡}
  have := finite_cuspResidueClass 𝔫 H
  rw [Nat.card_sigma, finsum_eq_sum_of_fintype]

/-- At a maximal ideal `𝔭` there are two cusp labels, `(𝔭, 1)` and `(A, 1)`: both cusp moduli are
the unit ideal, since `(𝔭 : 𝔭) = A` and `A + (𝔭 : A) = A`. -/
private theorem card_sigma_cuspResidueClass_of_isMaximal (𝔭 : Ideal A) [h𝔭 : 𝔭.IsMaximal]
    (H : Subgroup Aˣ) : Nat.card (Σ 𝔡 : {𝔡 : Ideal A // 𝔭 ≤ 𝔡}, CuspResidueClass 𝔭 H 𝔡) = 2 := by
  have htop (𝔡 : {𝔡 : Ideal A // 𝔭 ≤ 𝔡}) : cuspModulus 𝔭 𝔡 = ⊤ := by
    obtain h | h := eq_or_ne (𝔡 : Ideal A) ⊤
    · rw [cuspModulus, h, top_sup_eq]
    · rw [cuspModulus, ← h𝔭.eq_of_le h 𝔡.property, Submodule.colon_eq_top_iff_le.mpr le_rfl,
        sup_top_eq]
  have (𝔡 : {𝔡 : Ideal A // 𝔭 ≤ 𝔡}) : Unique (CuspResidueClass 𝔭 H 𝔡) :=
    have : Subsingleton (A ⧸ cuspModulus 𝔭 𝔡) :=
      Ideal.Quotient.subsingleton_iff.mpr (htop 𝔡)
    have : Subsingleton (CuspResidueClass 𝔭 H 𝔡) := QuotientGroup.mk_surjective.subsingleton
    uniqueOfSubsingleton 1
  rw [Nat.card_congr (Equiv.sigmaUnique _ _), ← Set.coe_ofPred, Nat.card_coe_set_eq]
  have hset : {𝔡 : Ideal A | 𝔭 ≤ 𝔡} = {𝔭, ⊤} := Set.ext fun 𝔡 ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain h' | h' := eq_or_ne 𝔡 ⊤
      exacts [Or.inr h', Or.inl (h𝔭.eq_of_le h' h).symm]
    · rintro (h | h) <;> simp_all
  rw [hset, Set.ncard_pair h𝔭.ne_top]

end CommRing

section PrincipalIdealRing

variable {A : Type*} [CommRing A] [IsPrincipalIdealRing A] (𝔫 : Ideal A)

/-- The second coordinate `b` of a vector is a multiple of the chosen generator `δ` of its
denominator ideal `(b) + 𝔫`. -/
private theorem exists_mul_generator_eq (v : Fin 2 → A) :
    ∃ β, β * generator (span {v 1} ⊔ 𝔫) = v 1 :=
  mem_span_singleton'.mp (by
    rw [Ideal.span_singleton_generator]
    exact mem_sup_left (mem_span_singleton_self _))

/-- The cofactor `b / δ` of the second coordinate `b` of `v` by the generator `δ` of `(b) + 𝔫`. -/
private noncomputable def cofactor (v : Fin 2 → A) : A :=
  (exists_mul_generator_eq 𝔫 v).choose

private theorem cofactor_mul_generator (v : Fin 2 → A) :
    cofactor 𝔫 v * generator (span {v 1} ⊔ 𝔫) = v 1 :=
  (exists_mul_generator_eq 𝔫 v).choose_spec

/-- For a coprime pair `(a, b)` with `b = β δ`, the product `a β` is a unit modulo `𝔤_𝔡`: `a` is a
unit modulo `δ`, and `δ ∈ (β δ) + 𝔫` makes `β` a unit modulo `(𝔫 : 𝔡)`. -/
private theorem isUnit_mk_mul_cofactor {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    IsUnit (Ideal.Quotient.mk (cuspModulus 𝔫 (span {v 1} ⊔ 𝔫)) (v 0 * cofactor 𝔫 v)) := by
  set D := span {v 1} ⊔ 𝔫
  set δ := generator D
  have hD : span {δ} = D := Ideal.span_singleton_generator D
  have hδ : δ ∈ D := hD ▸ mem_span_singleton_self δ
  have hβ := cofactor_mul_generator 𝔫 v
  rw [map_mul]
  refine IsUnit.mul ?_ ?_
  · obtain ⟨x, y, hxy⟩ := hv
    refine isUnit_mk_of_sub_mem (y := x) ?_
    have : 1 - v 0 * x = y * cofactor 𝔫 v * δ := by rw [mul_assoc, hβ]; linear_combination -hxy
    rw [this, cuspModulus]
    exact mem_sup_left (mul_mem_left _ _ hδ)
  · obtain ⟨r, n, hn, hrn⟩ := mem_span_singleton_sup.mp hδ
    refine isUnit_mk_of_sub_mem (y := r) (mem_sup_right ?_)
    rw [← hD, Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul]
    have : (1 - cofactor 𝔫 v * r) * δ = n := by rw [← hβ] at hrn; linear_combination -hrn
    rw [this]
    exact hn

/-- **The cusp residue** of a coprime pair `v = (a, b)`: the unit `a (b / δ)` modulo the cusp
modulus `𝔤_𝔡`, where `δ` is the chosen generator of the denominator ideal `𝔡 = (b) + 𝔫`. It is
characterised by `δ x ≡ a b` modulo `𝔡² + 𝔫` (`TauCeti.GL2K0.cuspResidue_eq_mk_iff`). -/
noncomputable def cuspResidue (v : Fin 2 → A) (hv : IsCoprime (v 0) (v 1)) :
    (A ⧸ cuspModulus 𝔫 (span {v 1} ⊔ 𝔫))ˣ :=
  (isUnit_mk_mul_cofactor 𝔫 hv).unit

/-- **The label of a cusp**: the denominator ideal `𝔡 = (b) + 𝔫` of a coprime pair `(a, b)`,
together with the class of its cusp residue modulo the image of a subgroup `H` of `Aˣ`. With
`H = ⊤` it classifies the cusps of `K₀(𝔫)` (`TauCeti.GL2K0.cuspEquiv`), with `H` the squares those
of `K₀(𝔫) ∩ SL₂(A)` (`TauCeti.GL2K0.cuspEquivSL`). -/
noncomputable def cuspLabel (H : Subgroup Aˣ) (v : Fin 2 → A) (hv : IsCoprime (v 0) (v 1)) :
    Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡 :=
  ⟨⟨span {v 1} ⊔ 𝔫, le_sup_right⟩, cuspResidue 𝔫 v hv⟩

/-- The denominator ideal in the label of `(a, b)` is `(b) + 𝔫`. -/
@[simp]
theorem coe_cuspLabel_fst (H : Subgroup Aˣ) {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    ((cuspLabel 𝔫 H v hv).1 : Ideal A) = span {v 1} ⊔ 𝔫 :=
  (rfl)


/-- **The characterisation of the cusp residue.** The residue of `x` is the cusp residue of the
coprime pair `(a, b)` exactly when `δ x ≡ a b` modulo `𝔡² + 𝔫`, for `𝔡 = (b) + 𝔫 = (δ)`. -/
theorem cuspResidue_eq_mk_iff {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) (x : A) :
    (cuspResidue 𝔫 v hv : A ⧸ cuspModulus 𝔫 (span {v 1} ⊔ 𝔫)) = Ideal.Quotient.mk _ x ↔
      generator (span {v 1} ⊔ 𝔫) * x - v 0 * v 1 ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  have hD : span {generator (span {v 1} ⊔ 𝔫)} = span {v 1} ⊔ 𝔫 := Ideal.span_singleton_generator _
  have key :=
    mul_mem_sq_sup_iff 𝔫 (δ := generator (span {v 1} ⊔ 𝔫)) (x := x - v 0 * cofactor 𝔫 v)
  rw [hD] at key
  have hx : generator (span {v 1} ⊔ 𝔫) * (x - v 0 * cofactor 𝔫 v) =
      generator (span {v 1} ⊔ 𝔫) * x - v 0 * v 1 := by
    linear_combination (-v 0) * cofactor_mul_generator 𝔫 v
  rw [cuspResidue, IsUnit.unit_spec, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← key, hx]

/-- **Equality of cusp labels.** Two coprime pairs `(a, b)` and `(a', b')` have the same label
exactly when `(b) + 𝔫 = (b') + 𝔫 = 𝔡` and `a b ≡ u a' b'` modulo `𝔡² + 𝔫` for some `u ∈ H`. -/
theorem cuspLabel_eq_cuspLabel_iff (H : Subgroup Aˣ) {v w : Fin 2 → A}
    (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)) :
    cuspLabel 𝔫 H v hv = cuspLabel 𝔫 H w hw ↔ span {v 1} ⊔ 𝔫 = span {w 1} ⊔ 𝔫 ∧
      ∃ u ∈ H, v 0 * v 1 - u * (w 0 * w 1) ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  rw [cuspLabel, cuspLabel, Sigma.mk.inj_iff, Subtype.mk.injEq]
  refine and_congr_right fun h ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (cuspResidue 𝔫 v hv).val
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (cuspResidue 𝔫 w hw).val
  have ha' := (cuspResidue_eq_mk_iff 𝔫 hv a).mp ha.symm
  have hb' := (cuspResidue_eq_mk_iff 𝔫 hw b).mp hb.symm
  rw [heq_coe_cuspResidueClass_iff 𝔫 H h ha.symm hb.symm]
  rw [← h] at hb'
  set D := span {v 1} ⊔ 𝔫
  set δ := generator D
  have hD : span {δ} = D := Ideal.span_singleton_generator D
  -- `a u - b ∈ 𝔤_𝔡` is `δ (a u - b) = (δ a) u - δ b ∈ 𝔡² + 𝔫`, and `δ a ≡ v₀ v₁`, `δ b ≡ w₀ w₁`.
  have key (u : Aˣ) : a * u - b ∈ cuspModulus 𝔫 D ↔ v 0 * v 1 * u - w 0 * w 1 ∈ D ^ 2 ⊔ 𝔫 := by
    have := mul_mem_sq_sup_iff 𝔫 (δ := δ) (x := a * u - b)
    rw [hD] at this
    rw [← this]
    constructor
    · intro hu
      convert sub_mem (sub_mem hu (mul_mem_right (u : A) _ ha')) (neg_mem hb') using 1
      ring
    · intro hu
      convert sub_mem (add_mem hu (mul_mem_right (u : A) _ ha')) hb' using 1
      ring
  simp_rw [key]
  constructor
  · rintro ⟨u, hu, hmem⟩
    refine ⟨u⁻¹, inv_mem hu, ?_⟩
    convert mul_mem_left _ ((u⁻¹ : Aˣ) : A) hmem using 1
    linear_combination (-(v 0 * v 1)) * Units.inv_mul u
  · rintro ⟨u, hu, hmem⟩
    refine ⟨u⁻¹, inv_mem hu, ?_⟩
    convert mul_mem_left _ ((u⁻¹ : Aˣ) : A) hmem using 1
    linear_combination (w 0 * w 1) * Units.inv_mul u

/-- **Every pair `(𝔡, ū)` is a cusp label.** For `𝔡 = (δ) ⊇ 𝔫` with `δ ≠ 0` and a unit `x` modulo
`𝔤_𝔡`, some `a ≡ x` modulo `𝔤_𝔡` is coprime to `δ`, and `(a, δ)` has label `(𝔡, [x])`. For
`δ = 0` the modulus is the unit ideal and `(1, 0)` has the label. -/
theorem exists_cuspLabel_eq [IsDomain A] (H : Subgroup Aˣ)
    (l : Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡) :
    ∃ (v : Fin 2 → A) (hv : IsCoprime (v 0) (v 1)), cuspLabel 𝔫 H v hv = l := by
  obtain ⟨⟨D, hD𝔫⟩, r⟩ := l
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective r
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (x : A ⧸ cuspModulus 𝔫 D)
  set δ := generator D
  have hD : span {δ} = D := Ideal.span_singleton_generator D
  -- The coprime pair: `(1, 0)` if `δ = 0`, otherwise `(a, δ)` with `a ≡ c` modulo `𝔤_𝔡`.
  obtain ⟨a, hac, hcop⟩ : ∃ a, a - c ∈ cuspModulus 𝔫 D ∧ IsCoprime a δ := by
    obtain hδ | hδ := eq_or_ne δ 0
    · refine ⟨1, ?_, by rw [hδ]; exact isCoprime_one_left⟩
      have : cuspModulus 𝔫 D = ⊤ := by
        rw [cuspModulus, ← hD, hδ, span_singleton_eq_bot.mpr rfl, Submodule.colon_bot, sup_top_eq]
      simp [this]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x⁻¹ : (A ⧸ cuspModulus 𝔫 D)ˣ).val
    have hcy : c * y - 1 ∈ cuspModulus 𝔫 D := by
      rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_mul, hc, hy, map_one, Units.mul_inv]
    obtain ⟨k, hk⟩ :=
      (show IsCoprime c (c * y - 1) from ⟨y, -1, by ring⟩).exists_isCoprime_add_mul hδ
    exact ⟨c + k * (c * y - 1), by simpa using mul_mem_left _ k hcy, hk⟩
  have hv : IsCoprime (![a, δ] 0) (![a, δ] 1) := hcop
  have hvD : span {![a, δ] 1} ⊔ 𝔫 = D := by
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, hD]
    exact sup_eq_left.mpr hD𝔫
  refine ⟨![a, δ], hv, ?_⟩
  rw [cuspLabel, Sigma.mk.inj_iff, Subtype.mk.injEq]
  refine ⟨hvD, ?_⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (cuspResidue 𝔫 ![a, δ] hv).val
  have hb' := (cuspResidue_eq_mk_iff 𝔫 hv b).mp hb.symm
  rw [heq_coe_cuspResidueClass_iff 𝔫 H hvD hb.symm hc.symm]
  refine ⟨1, one_mem H, ?_⟩
  rw [Units.val_one, mul_one, hvD]
  -- `δ (b - c) = (δ b - a δ) + δ (a - c)`, and both terms lie in `𝔡² + 𝔫 = δ 𝔤_𝔡`.
  have := mul_mem_sq_sup_iff 𝔫 (δ := δ) (x := b - c)
  rw [hD] at this
  rw [← this]
  rw [hvD] at hb'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb'
  have hδ : δ * (a - c) ∈ D ^ 2 ⊔ 𝔫 := by
    rw [← hD, ← span_singleton_mul_cuspModulus 𝔫 (hD ▸ hD𝔫), hD]
    exact mul_mem_mul (hD ▸ mem_span_singleton_self δ) hac
  convert add_mem hb' hδ using 1
  ring

variable {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

/-- The coprime representative chosen for a point of `ℙ¹(K)`. -/
private theorem exists_rep [Nontrivial A] (P : ℙ K (Fin 2 → K)) :
    ∃ (v : Fin 2 → A) (hv : IsCoprime (v 0) (v 1)),
      mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero = P :=
  exists_isCoprime_mk_algebraMap_comp_eq A P

/-- A parametrisation of the orbits of a subgroup `Γ ≤ GL₂(K)` on `ℙ¹(K)` by cusp labels, given
that equality of labels decides when two points are in one orbit. -/
private noncomputable def equivOfOrbitRelIff [Nontrivial A] (Γ : Subgroup (GL (Fin 2) K))
    (H : Subgroup Aˣ)
    (hΓ : ∀ (v w : Fin 2 → A) (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)),
      orbitRel Γ (ℙ K (Fin 2 → K)) (mk K (algebraMap A K ∘ w) hw.algebraMap_comp_ne_zero)
          (mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero) ↔
        cuspLabel 𝔫 H v hv = cuspLabel 𝔫 H w hw) :
    orbitRel.Quotient Γ (ℙ K (Fin 2 → K)) ≃ Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡 :=
  Equiv.ofBijective
    (Quotient.lift
      (fun P ↦ cuspLabel 𝔫 H (exists_rep (A := A) P).choose (exists_rep P).choose_spec.choose)
      fun P Q hPQ ↦ by
        obtain ⟨hP, hP'⟩ := (exists_rep (A := A) P).choose_spec
        obtain ⟨hQ, hQ'⟩ := (exists_rep (A := A) Q).choose_spec
        refine (hΓ _ _ hP hQ).mp ?_
        rw [hP', hQ']
        exact (orbitRel Γ _).symm hPQ)
    ⟨fun P Q ↦ Quotient.inductionOn₂ P Q fun P Q h ↦ by
      obtain ⟨hP, hP'⟩ := (exists_rep (A := A) P).choose_spec
      obtain ⟨hQ, hQ'⟩ := (exists_rep (A := A) Q).choose_spec
      have := (hΓ _ _ hP hQ).mpr h
      rw [hP', hQ'] at this
      exact Quotient.sound ((orbitRel Γ _).symm this),
    fun l ↦ by
      have := IsDomain.of_faithfulSMul A K
      obtain ⟨v, hv, rfl⟩ := exists_cuspLabel_eq 𝔫 H l
      refine ⟨⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧, ?_⟩
      obtain ⟨hP, hP'⟩ := (exists_rep (A := A) (mk K (algebraMap A K ∘ v)
        hv.algebraMap_comp_ne_zero)).choose_spec
      refine (hΓ _ _ hP hv).mp ?_
      rw [hP']⟩

private theorem equivOfOrbitRelIff_mk [Nontrivial A] (Γ : Subgroup (GL (Fin 2) K))
    (H : Subgroup Aˣ) (hΓ)
    {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    equivOfOrbitRelIff 𝔫 Γ H hΓ ⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧ =
      cuspLabel 𝔫 H v hv := by
  obtain ⟨hP, hP'⟩ := (exists_rep (A := A) (mk K (algebraMap A K ∘ v)
    hv.algebraMap_comp_ne_zero)).choose_spec
  refine (hΓ _ _ hP hv).mp ?_
  rw [hP']

variable (K) in
/-- **The cusps of `K₀(𝔫)`** over a principal ideal domain `A` with fraction field `K`: the orbits
of the image of `K₀(𝔫)` on `ℙ¹(K)` are in bijection with the pairs `(𝔡, ū)` of an ideal
`𝔡 ⊇ 𝔫` and a unit `ū` modulo `𝔤_𝔡` up to the image of `Aˣ`. The cusp `[a : b]` corresponds to the
label of `(a, b)` (`TauCeti.GL2K0.cuspEquiv_mk`). -/
noncomputable def cuspEquiv :
    orbitRel.Quotient ((GL2K0 𝔫).map (Matrix.GeneralLinearGroup.map (algebraMap A K)))
        (ℙ K (Fin 2 → K)) ≃
      Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 ⊤ 𝔡 :=
  haveI := IsDomain.of_faithfulSMul A K
  equivOfOrbitRelIff 𝔫 _ ⊤ fun _ _ hv hw ↦ by
    rw [orbitRel_map_mk_iff hv hw, cuspLabel_eq_cuspLabel_iff]
    simp

/-- The cusp `[a : b]` of `K₀(𝔫)` corresponds to the label of the coprime pair `(a, b)`. -/
@[simp]
theorem cuspEquiv_mk [Nontrivial A] {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    cuspEquiv 𝔫 K ⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧ = cuspLabel 𝔫 ⊤ v hv :=
  equivOfOrbitRelIff_mk ..

variable (K) in
/-- **The cusps of `K₀(𝔫) ∩ SL₂(A)`** over a principal ideal domain `A` with fraction field `K`:
the orbits on `ℙ¹(K)` of the image of the matrices of `SL₂(A)` with lower-left entry in `𝔫` are in
bijection with the pairs `(𝔡, ū)` of an ideal `𝔡 ⊇ 𝔫` and a unit `ū` modulo `𝔤_𝔡` up to the image
of the squares of `Aˣ`. The cusp `[a : b]` corresponds to the label of `(a, b)`
(`TauCeti.GL2K0.cuspEquivSL_mk`), which depends on the chosen generators of the ideals `𝔡`. -/
noncomputable def cuspEquivSL :
    orbitRel.Quotient (((GL2K0 𝔫).comap Matrix.SpecialLinearGroup.toGL).map
        ((Matrix.GeneralLinearGroup.map (algebraMap A K)).comp Matrix.SpecialLinearGroup.toGL))
        (ℙ K (Fin 2 → K)) ≃
      Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 (powMonoidHom 2 : Aˣ →* Aˣ).range 𝔡 :=
  haveI := IsDomain.of_faithfulSMul A K
  equivOfOrbitRelIff 𝔫 _ _ fun _ _ hv hw ↦ by
    rw [orbitRel_map_comap_toGL_mk_iff hv hw, cuspLabel_eq_cuspLabel_iff]
    simp

/-- The cusp `[a : b]` of `K₀(𝔫) ∩ SL₂(A)` corresponds to the label of the coprime pair
`(a, b)`. -/
@[simp]
theorem cuspEquivSL_mk [Nontrivial A] {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    cuspEquivSL 𝔫 K ⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧ =
      cuspLabel 𝔫 (powMonoidHom 2 : Aˣ →* Aˣ).range v hv :=
  equivOfOrbitRelIff_mk ..

variable (K) in
/-- **The number of cusps of `K₀(𝔫)`** over a principal ideal domain with finite quotient `A ⧸ 𝔫`:
`∑_{𝔡 ⊇ 𝔫} #((A ⧸ 𝔤_𝔡)ˣ / im Aˣ)`. -/
theorem card_orbitRel_quotient_map [Finite (A ⧸ 𝔫)] :
    Nat.card (orbitRel.Quotient ((GL2K0 𝔫).map (Matrix.GeneralLinearGroup.map (algebraMap A K)))
        (ℙ K (Fin 2 → K))) =
      ∑ᶠ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, Nat.card (CuspResidueClass 𝔫 ⊤ 𝔡) := by
  rw [Nat.card_congr (cuspEquiv 𝔫 K), card_sigma_cuspResidueClass]

variable (K) in
/-- **The number of cusps of `K₀(𝔫) ∩ SL₂(A)`** over a principal ideal domain with finite quotient
`A ⧸ 𝔫`: `∑_{𝔡 ⊇ 𝔫} #((A ⧸ 𝔤_𝔡)ˣ / im (Aˣ)²)`. -/
theorem card_orbitRel_quotient_map_comap_toGL [Finite (A ⧸ 𝔫)] :
    Nat.card (orbitRel.Quotient (((GL2K0 𝔫).comap Matrix.SpecialLinearGroup.toGL).map
        ((Matrix.GeneralLinearGroup.map (algebraMap A K)).comp Matrix.SpecialLinearGroup.toGL))
        (ℙ K (Fin 2 → K))) =
      ∑ᶠ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡},
        Nat.card (CuspResidueClass 𝔫 (powMonoidHom 2 : Aˣ →* Aˣ).range 𝔡) := by
  rw [Nat.card_congr (cuspEquivSL 𝔫 K), card_sigma_cuspResidueClass]

variable (K) in
/-- **`K₀(𝔭)` has two cusps** at a maximal ideal `𝔭` of a principal ideal domain, `[0 : 1]` and
`[1 : 0]`, with denominator ideals `A` and `𝔭`. -/
theorem card_orbitRel_quotient_map_of_isMaximal (𝔭 : Ideal A) [𝔭.IsMaximal] :
    Nat.card (orbitRel.Quotient ((GL2K0 𝔭).map (Matrix.GeneralLinearGroup.map (algebraMap A K)))
      (ℙ K (Fin 2 → K))) = 2 := by
  rw [Nat.card_congr (cuspEquiv 𝔭 K), card_sigma_cuspResidueClass_of_isMaximal]

variable (K) in
/-- **`K₀(𝔭) ∩ SL₂(A)` has two cusps** at a maximal ideal `𝔭` of a principal ideal domain. -/
theorem card_orbitRel_quotient_map_comap_toGL_of_isMaximal (𝔭 : Ideal A) [𝔭.IsMaximal] :
    Nat.card (orbitRel.Quotient (((GL2K0 𝔭).comap Matrix.SpecialLinearGroup.toGL).map
        ((Matrix.GeneralLinearGroup.map (algebraMap A K)).comp Matrix.SpecialLinearGroup.toGL))
        (ℙ K (Fin 2 → K))) = 2 := by
  rw [Nat.card_congr (cuspEquivSL 𝔭 K), card_sigma_cuspResidueClass_of_isMaximal]

end PrincipalIdealRing

end TauCeti.GL2K0
