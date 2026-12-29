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
import TauCeti.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.FiniteQuotient
import TauCeti.RingTheory.Ideal.Quotient.Coprime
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
* `TauCeti.GL2K0.cuspModulus_top`, `TauCeti.GL2K0.cuspModulus_self`: `𝔤_A = 𝔤_𝔫 = A`.
* `TauCeti.GL2K0.finite_cuspResidueClass`: the residue classes are finite when `A ⧸ 𝔫` is.
* `TauCeti.GL2K0.cuspLabel_eq_cuspLabel_iff`: equality of labels is the criterion of
  `TauCeti.GL2K0.exists_smul_eq_iff`, with the unit taken in `H`.
* `TauCeti.GL2K0.exists_cuspLabel_eq`: every pair `(𝔡, ū)` is a label.
* `TauCeti.GL2K0.cuspEquiv_mk`, `TauCeti.GL2K0.cuspEquiv_symm_cuspLabel` and their `SL` versions:
  the cusp `[a : b]` corresponds to the label of `(a, b)`.
* `TauCeti.GL2K0.finite_orbitRel_quotient_map`,
  `TauCeti.GL2K0.finite_orbitRel_quotient_map_comap_toGL`: there are finitely many cusps when
  `A ⧸ 𝔫` is finite.
* `TauCeti.GL2K0.card_orbitRel_quotient_map`,
  `TauCeti.GL2K0.card_orbitRel_quotient_map_comap_toGL`: the two cusp counts.
* `TauCeti.GL2K0.card_orbitRel_quotient_map_of_isMaximal`,
  `TauCeti.GL2K0.card_orbitRel_quotient_map_comap_toGL_of_isMaximal`: for a maximal ideal `𝔭`
  the orbit spaces of both groups on `ℙ¹(K)` have exactly two elements.

## References

* J. Cremona, *Hyperbolic tessellations, modular symbols, and elliptic curves over complex
  quadratic fields*, Compositio Math. 51 (1984), §2.1, Lemma 2.1.5, in the rational case.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, §3.8, for the classical
  `Γ₀(N)` over `ℤ`.
-/

public section

open Ideal MulAction Projectivization Submodule.IsPrincipal
open scoped LinearAlgebra.Projectivization

namespace TauCeti.GL2K0

section CommRing

variable {A : Type*} [CommRing A] (𝔫 : Ideal A)

/-- **The cusp modulus** `𝔤_𝔡 = 𝔡 + 𝔫 𝔡⁻¹` of an ideal `𝔡` dividing the level `𝔫`, written
without division as `𝔡 + (𝔫 : 𝔡)` with the colon ideal. The cusps of `K₀(𝔫)` with denominator
ideal `𝔡` are parametrised by units modulo `𝔤_𝔡` up to the image of `Aˣ`, and those of the
determinant-one part up to the image of `(Aˣ)²` (`TauCeti.GL2K0.CuspResidueClass`). -/
def cuspModulus (𝔡 : Ideal A) : Ideal A :=
  𝔡 ⊔ 𝔫.colon (𝔡 : Set A)

theorem cuspModulus_def (𝔡 : Ideal A) : cuspModulus 𝔫 𝔡 = 𝔡 ⊔ 𝔫.colon (𝔡 : Set A) := by
  rw [cuspModulus]

/-- The cusp modulus of the unit ideal is the unit ideal. -/
@[simp]
theorem cuspModulus_top : cuspModulus 𝔫 ⊤ = ⊤ := by
  rw [cuspModulus, top_sup_eq]

/-- The cusp modulus of the level itself is the unit ideal, since `(𝔫 : 𝔫) = A`. -/
@[simp]
theorem cuspModulus_self : cuspModulus 𝔫 𝔫 = ⊤ := by
  rw [cuspModulus, Submodule.colon_eq_top_iff_le.mpr le_rfl, sup_top_eq]

/-- **`𝔡 𝔤_𝔡 = 𝔡² + 𝔫`** for a principal ideal `𝔡 = (δ)` containing `𝔫`: indeed `𝔡 (𝔫 : 𝔡) = 𝔫`,
since every element of `𝔫` is `δ c` with `c 𝔡 ⊆ 𝔫`. -/
theorem span_singleton_mul_cuspModulus {δ : A} (h : 𝔫 ≤ span {δ}) :
    span {δ} * cuspModulus 𝔫 (span {δ}) = span {δ} ^ 2 ⊔ 𝔫 := by
  rw [cuspModulus, Ideal.mul_sup, Ideal.colon_span,
    ← Ideal.inf_span_singleton_eq_span_singleton_mul_colon, inf_eq_left.mpr h, sq]

/-- Multiplication by `δ` identifies `𝔤_𝔡` with the elements `x` such that `δ x ∈ 𝔡² + 𝔫`, for
`𝔡 = (δ)`. Indeed `δ x = δ² r + n` with `n ∈ 𝔫` says that `x - δ r` lies in `(𝔫 : 𝔡)`. -/
theorem mul_mem_sq_sup_iff {δ x : A} :
    δ * x ∈ span {δ} ^ 2 ⊔ 𝔫 ↔ x ∈ cuspModulus 𝔫 (span {δ}) := by
  rw [sq, span_singleton_mul_span_singleton, cuspModulus, mem_span_singleton_sup,
    mem_span_singleton_sup]
  constructor
  · rintro ⟨r, n, hn, hrn⟩
    refine ⟨r, x - r * δ, mem_colon_span_singleton.mpr ?_, by ring⟩
    convert hn using 1
    linear_combination -hrn
  · rintro ⟨a, m, hm, rfl⟩
    exact ⟨a, δ * m, by simpa [mul_comm] using mem_colon_span_singleton.mp hm, by ring⟩

/-- **The residue classes of the cusps with denominator ideal `𝔡`**: the units modulo the cusp
modulus `𝔤_𝔡`, up to the image of a subgroup `H` of `Aˣ`. For `K₀(𝔫)` the subgroup is all of
`Aˣ`, for `K₀(𝔫) ∩ SL₂(A)` it is the group of squares. -/
abbrev CuspResidueClass (H : Subgroup Aˣ) (𝔡 : Ideal A) : Type _ :=
  (A ⧸ cuspModulus 𝔫 𝔡)ˣ ⧸ H.map (Units.map (Ideal.Quotient.mk (cuspModulus 𝔫 𝔡)).toMonoidHom)

/-- Two residues of the same denominator ideal define the same class exactly when their
representatives agree up to an element of `H`. The ideals are only propositionally equal, so the
classes are compared as `HEq`. -/
private theorem heq_coe_cuspResidueClass_iff (H : Subgroup Aˣ) {𝔡 𝔡' : Ideal A} (h : 𝔡 = 𝔡')
    {x : (A ⧸ cuspModulus 𝔫 𝔡)ˣ} {y : (A ⧸ cuspModulus 𝔫 𝔡')ˣ} {a b : A}
    (ha : (x : A ⧸ cuspModulus 𝔫 𝔡) = Ideal.Quotient.mk _ a)
    (hb : (y : A ⧸ cuspModulus 𝔫 𝔡') = Ideal.Quotient.mk _ b) :
    HEq (x : CuspResidueClass 𝔫 H 𝔡) (y : CuspResidueClass 𝔫 H 𝔡') ↔
      ∃ u ∈ H, a * u - b ∈ cuspModulus 𝔫 𝔡 := by
  subst h
  rw [heq_iff_eq, QuotientGroup.eq, Subgroup.mem_map]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [eq_inv_mul_iff_mul_eq, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  simp [Units.ext_iff, ha, hb]

/-- Over a finite quotient `A ⧸ 𝔫`, every class group `CuspResidueClass 𝔫 H 𝔡` is finite: the
cusp modulus contains `𝔫`, since `𝔫 ≤ (𝔫 : 𝔡)`. -/
theorem finite_cuspResidueClass [Finite (A ⧸ 𝔫)] (H : Subgroup Aˣ) (𝔡 : Ideal A) :
    Finite (CuspResidueClass 𝔫 H 𝔡) :=
  have : Finite (A ⧸ cuspModulus 𝔫 𝔡) := Finite.of_surjective _
    (Ideal.Quotient.factor_surjective (le_colon.trans le_sup_right))
  inferInstance

/-- Counting the labels with denominator ideal in a finite set of divisors. -/
private theorem card_sigma_cuspResidueClass [Finite (A ⧸ 𝔫)] (H : Subgroup Aˣ) :
    Nat.card (Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡) =
      ∑ᶠ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, Nat.card (CuspResidueClass 𝔫 H 𝔡) := by
  have := finite_le_of_finite_quotient 𝔫
  have := Fintype.ofFinite {𝔡 : Ideal A // 𝔫 ≤ 𝔡}
  have (𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}) := finite_cuspResidueClass 𝔫 H 𝔡
  rw [Nat.card_sigma, finsum_eq_sum_of_fintype]

/-- At a maximal ideal `𝔭` there are two cusp labels, `(𝔭, 1)` and `(A, 1)`: both cusp moduli are
the unit ideal, since `(𝔭 : 𝔭) = A` and `A + (𝔭 : A) = A`. -/
private theorem card_sigma_cuspResidueClass_of_isMaximal (𝔭 : Ideal A) [h𝔭 : 𝔭.IsMaximal]
    (H : Subgroup Aˣ) : Nat.card (Σ 𝔡 : {𝔡 : Ideal A // 𝔭 ≤ 𝔡}, CuspResidueClass 𝔭 H 𝔡) = 2 := by
  have htop (𝔡 : {𝔡 : Ideal A // 𝔭 ≤ 𝔡}) : cuspModulus 𝔭 𝔡 = ⊤ := by
    obtain h | h := eq_or_ne (𝔡 : Ideal A) ⊤
    · rw [h, cuspModulus_top]
    · rw [← h𝔭.eq_of_le h 𝔡.property, cuspModulus_self]
  have (𝔡 : {𝔡 : Ideal A // 𝔭 ≤ 𝔡}) : Unique (CuspResidueClass 𝔭 H 𝔡) :=
    have : Subsingleton (A ⧸ cuspModulus 𝔭 𝔡) :=
      Ideal.Quotient.subsingleton_iff.mpr (htop 𝔡)
    have : Subsingleton (CuspResidueClass 𝔭 H 𝔡) := QuotientGroup.mk_surjective.subsingleton
    uniqueOfSubsingleton 1
  rw [Nat.card_congr (Equiv.sigmaUnique _ _), ← Set.coe_ofPred, Nat.card_coe_set_eq]
  have hset : {𝔡 : Ideal A | 𝔭 ≤ 𝔡} = {⊤, 𝔭} := h𝔭.out.Ici_eq
  rw [hset, Set.ncard_pair h𝔭.ne_top.symm]

end CommRing

section PrincipalIdealRing

variable {A : Type*} [CommRing A] [IsPrincipalIdealRing A] (𝔫 : Ideal A)

/-- `TauCeti.GL2K0.mul_mem_sq_sup_iff` for the chosen generator `δ` of an ideal `𝔡`:
`δ x ∈ 𝔡² + 𝔫` exactly when `x ∈ 𝔤_𝔡`. -/
private theorem generator_mul_mem_sq_sup_iff (D : Ideal A) {x : A} :
    generator D * x ∈ D ^ 2 ⊔ 𝔫 ↔ x ∈ cuspModulus 𝔫 D := by
  have := mul_mem_sq_sup_iff 𝔫 (δ := generator D) (x := x)
  rwa [Ideal.span_singleton_generator] at this

/-- The cofactor `b / δ` of the second coordinate `b` of `v` by the generator `δ` of `(b) + 𝔫`. -/
private noncomputable def cofactor (v : Fin 2 → A) : A :=
  ((mem_iff_eq_smul_generator (span {v 1} ⊔ 𝔫)).mp
    (mem_sup_left (mem_span_singleton_self (v 1)))).choose

private theorem cofactor_mul_generator (v : Fin 2 → A) :
    cofactor 𝔫 v * generator (span {v 1} ⊔ 𝔫) = v 1 :=
  ((mem_iff_eq_smul_generator (span {v 1} ⊔ 𝔫)).mp
    (mem_sup_left (mem_span_singleton_self (v 1)))).choose_spec.symm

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
    refine Quotient.isUnit_mk_iff.mpr ((eq_top_iff_one _).mpr
      (mem_span_singleton_sup.mpr ⟨x, y * v 1, ?_, hxy⟩))
    rw [cuspModulus]
    exact mem_sup_left (mul_mem_left _ _ (mem_sup_left (mem_span_singleton_self _)))
  · obtain ⟨r, n, hn, hrn⟩ := mem_span_singleton_sup.mp hδ
    refine Quotient.isUnit_mk_iff.mpr ((eq_top_iff_one _).mpr
      (mem_span_singleton_sup.mpr ⟨r, 1 - cofactor 𝔫 v * r, mem_sup_right ?_, by ring⟩))
    rw [← hD, mem_colon_span_singleton]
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

/-- The label of `(a, b)` is the denominator ideal `(b) + 𝔫` together with the class of the cusp
residue of `(a, b)`. -/
theorem cuspLabel_def (H : Subgroup Aˣ) {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    cuspLabel 𝔫 H v hv = ⟨⟨span {v 1} ⊔ 𝔫, le_sup_right⟩, cuspResidue 𝔫 v hv⟩ :=
  (rfl)

/-- **The characterisation of the cusp residue.** The residue of `x` is the cusp residue of the
coprime pair `(a, b)` exactly when `δ x ≡ a b` modulo `𝔡² + 𝔫`, for `𝔡 = (b) + 𝔫 = (δ)`. -/
theorem cuspResidue_eq_mk_iff {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) (x : A) :
    (cuspResidue 𝔫 v hv : A ⧸ cuspModulus 𝔫 (span {v 1} ⊔ 𝔫)) = Ideal.Quotient.mk _ x ↔
      generator (span {v 1} ⊔ 𝔫) * x - v 0 * v 1 ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  have key := generator_mul_mem_sq_sup_iff 𝔫 (span {v 1} ⊔ 𝔫) (x := x - v 0 * cofactor 𝔫 v)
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
  rw [cuspLabel_def, cuspLabel_def, Sigma.mk.inj_iff, Subtype.mk.injEq]
  refine and_congr_right fun h ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (cuspResidue 𝔫 v hv).val
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (cuspResidue 𝔫 w hw).val
  have ha' := (cuspResidue_eq_mk_iff 𝔫 hv a).mp ha.symm
  have hb' := (cuspResidue_eq_mk_iff 𝔫 hw b).mp hb.symm
  rw [heq_coe_cuspResidueClass_iff 𝔫 H h ha.symm hb.symm]
  rw [← h] at hb'
  set D := span {v 1} ⊔ 𝔫
  set δ := generator D
  -- `a u - b ∈ 𝔤_𝔡` is `δ (a u - b) = (δ a) u - δ b ∈ 𝔡² + 𝔫`, and `δ a ≡ v₀ v₁`, `δ b ≡ w₀ w₁`.
  have key (u : Aˣ) : a * u - b ∈ cuspModulus 𝔫 D ↔ v 0 * v 1 * u - w 0 * w 1 ∈ D ^ 2 ⊔ 𝔫 := by
    rw [← generator_mul_mem_sq_sup_iff]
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
  rw [cuspLabel_def, Sigma.mk.inj_iff, Subtype.mk.injEq]
  refine ⟨hvD, ?_⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (cuspResidue 𝔫 ![a, δ] hv).val
  have hb' := (cuspResidue_eq_mk_iff 𝔫 hv b).mp hb.symm
  rw [heq_coe_cuspResidueClass_iff 𝔫 H hvD hb.symm hc.symm]
  refine ⟨1, one_mem H, ?_⟩
  rw [Units.val_one, mul_one, hvD]
  -- `δ (b - c) = (δ b - a δ) + δ (a - c)`, and both terms lie in `𝔡² + 𝔫 = δ 𝔤_𝔡`.
  rw [← generator_mul_mem_sq_sup_iff]
  rw [hvD] at hb'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb'
  have hδ : δ * (a - c) ∈ D ^ 2 ⊔ 𝔫 := by
    rw [← hD, ← span_singleton_mul_cuspModulus 𝔫 (hD ▸ hD𝔫), hD]
    exact mul_mem_mul (hD ▸ mem_span_singleton_self δ) hac
  convert add_mem hb' hδ using 1
  ring

variable {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

/-- The coprime representative chosen for a point of `ℙ¹(K)`. -/
private theorem exists_rep (P : ℙ K (Fin 2 → K)) :
    ∃ (v : Fin 2 → A) (hv : IsCoprime (v 0) (v 1)),
      mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero = P :=
  exists_isCoprime_mk_algebraMap_comp_eq A P

/-- The label of the coprime representative chosen for a point of `ℙ¹(K)`. -/
private noncomputable def repLabel (H : Subgroup Aˣ) (P : ℙ K (Fin 2 → K)) :
    Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡 :=
  cuspLabel 𝔫 H (exists_rep (A := A) P).choose (exists_rep P).choose_spec.choose

section repLabel

variable {𝔫} (Γ : Subgroup (GL (Fin 2) K)) {H : Subgroup Aˣ}
  (hΓ : ∀ (v w : Fin 2 → A) (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)),
    orbitRel Γ (ℙ K (Fin 2 → K)) (mk K (algebraMap A K ∘ w) hw.algebraMap_comp_ne_zero)
        (mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero) ↔
      cuspLabel 𝔫 H v hv = cuspLabel 𝔫 H w hw)
include hΓ

/-- If equality of labels decides when two points are in one orbit of `Γ`, then the labels of the
chosen representatives of two points agree exactly when the points are in one orbit. -/
private theorem repLabel_eq_repLabel_iff (P Q : ℙ K (Fin 2 → K)) :
    repLabel 𝔫 H P = repLabel 𝔫 H Q ↔ orbitRel Γ _ P Q := by
  obtain ⟨hP, hP'⟩ := (exists_rep (A := A) P).choose_spec
  obtain ⟨hQ, hQ'⟩ := (exists_rep (A := A) Q).choose_spec
  unfold repLabel
  rw [← hΓ _ _ hP hQ, hP', hQ']
  exact ⟨(orbitRel Γ _).symm, (orbitRel Γ _).symm⟩

/-- The chosen representative of the point `[a : b]` has the same label as `(a, b)`. -/
private theorem repLabel_mk {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    repLabel 𝔫 H (mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero) = cuspLabel 𝔫 H v hv := by
  obtain ⟨hP, hP'⟩ := (exists_rep (A := A) (mk K (algebraMap A K ∘ v)
    hv.algebraMap_comp_ne_zero)).choose_spec
  unfold repLabel
  rw [← hΓ _ _ hP hv, hP']

/-- A parametrisation of the orbits of a subgroup `Γ ≤ GL₂(K)` on `ℙ¹(K)` by cusp labels, given
that equality of labels decides when two points are in one orbit: the label of a chosen
representative. -/
private noncomputable def equivOfOrbitRelIff :
    orbitRel.Quotient Γ (ℙ K (Fin 2 → K)) ≃ Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡 :=
  Equiv.ofBijective (Quotient.lift (repLabel 𝔫 H) fun P Q ↦ (repLabel_eq_repLabel_iff Γ hΓ P Q).2)
    ⟨fun P Q ↦ Quotient.inductionOn₂ P Q fun P Q h ↦ Quotient.sound
      ((repLabel_eq_repLabel_iff Γ hΓ P Q).1 (by simpa only [Quotient.lift_mk] using h)),
    fun l ↦ by
      have := IsDomain.of_faithfulSMul A K
      obtain ⟨v, hv, rfl⟩ := exists_cuspLabel_eq 𝔫 H l
      exact ⟨⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧,
        (Quotient.lift_mk _ _ _).trans (repLabel_mk Γ hΓ hv)⟩⟩

private theorem equivOfOrbitRelIff_mk {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    equivOfOrbitRelIff Γ hΓ ⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧ =
      cuspLabel 𝔫 H v hv := by
  -- Unfolding the definition, `simp` evaluates `Equiv.ofBijective` and `Quotient.lift` on `⟦_⟧`.
  simp only [equivOfOrbitRelIff]
  exact repLabel_mk Γ hΓ hv

end repLabel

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
  equivOfOrbitRelIff (H := ⊤) _ fun _ _ hv hw ↦ by
    rw [orbitRel_map_mk_iff hv hw, cuspLabel_eq_cuspLabel_iff]
    simp

/-- The cusp `[a : b]` of `K₀(𝔫)` corresponds to the label of the coprime pair `(a, b)`. -/
@[simp]
theorem cuspEquiv_mk {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    cuspEquiv 𝔫 K ⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧ = cuspLabel 𝔫 ⊤ v hv :=
  equivOfOrbitRelIff_mk ..

/-- The label of the coprime pair `(a, b)` corresponds to the cusp `[a : b]` of `K₀(𝔫)`. -/
@[simp]
theorem cuspEquiv_symm_cuspLabel {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    (cuspEquiv 𝔫 K).symm (cuspLabel 𝔫 ⊤ v hv) =
      ⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧ :=
  (Equiv.symm_apply_eq _).mpr (cuspEquiv_mk 𝔫 hv).symm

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
  equivOfOrbitRelIff (H := (powMonoidHom 2 : Aˣ →* Aˣ).range) _ fun _ _ hv hw ↦ by
    rw [orbitRel_map_comap_toGL_mk_iff hv hw, cuspLabel_eq_cuspLabel_iff]
    simp

/-- The cusp `[a : b]` of `K₀(𝔫) ∩ SL₂(A)` corresponds to the label of the coprime pair
`(a, b)`. -/
@[simp]
theorem cuspEquivSL_mk {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    cuspEquivSL 𝔫 K ⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧ =
      cuspLabel 𝔫 (powMonoidHom 2 : Aˣ →* Aˣ).range v hv :=
  equivOfOrbitRelIff_mk ..

/-- The label of the coprime pair `(a, b)` corresponds to the cusp `[a : b]` of
`K₀(𝔫) ∩ SL₂(A)`. -/
@[simp]
theorem cuspEquivSL_symm_cuspLabel {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    (cuspEquivSL 𝔫 K).symm (cuspLabel 𝔫 (powMonoidHom 2 : Aˣ →* Aˣ).range v hv) =
      ⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧ :=
  (Equiv.symm_apply_eq _).mpr (cuspEquivSL_mk 𝔫 hv).symm

variable (K) in
/-- Over a finite quotient `A ⧸ 𝔫`, `K₀(𝔫)` has finitely many cusps. -/
theorem finite_orbitRel_quotient_map [Finite (A ⧸ 𝔫)] :
    Finite (orbitRel.Quotient ((GL2K0 𝔫).map (Matrix.GeneralLinearGroup.map (algebraMap A K)))
      (ℙ K (Fin 2 → K))) :=
  have := finite_le_of_finite_quotient 𝔫
  have (𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}) := finite_cuspResidueClass 𝔫 ⊤ 𝔡
  Finite.of_equiv _ (cuspEquiv 𝔫 K).symm

variable (K) in
/-- Over a finite quotient `A ⧸ 𝔫`, `K₀(𝔫) ∩ SL₂(A)` has finitely many cusps. -/
theorem finite_orbitRel_quotient_map_comap_toGL [Finite (A ⧸ 𝔫)] :
    Finite (orbitRel.Quotient (((GL2K0 𝔫).comap Matrix.SpecialLinearGroup.toGL).map
        ((Matrix.GeneralLinearGroup.map (algebraMap A K)).comp Matrix.SpecialLinearGroup.toGL))
        (ℙ K (Fin 2 → K))) :=
  have := finite_le_of_finite_quotient 𝔫
  have (𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}) :=
    finite_cuspResidueClass 𝔫 (powMonoidHom 2 : Aˣ →* Aˣ).range 𝔡
  Finite.of_equiv _ (cuspEquivSL 𝔫 K).symm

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
/-- **`K₀(𝔭)` has two cusps** at a maximal ideal `𝔭` of a principal ideal domain: the orbit space
of `K₀(𝔭)` on `ℙ¹(K)` has exactly two elements. -/
theorem card_orbitRel_quotient_map_of_isMaximal (𝔭 : Ideal A) [𝔭.IsMaximal] :
    Nat.card (orbitRel.Quotient ((GL2K0 𝔭).map (Matrix.GeneralLinearGroup.map (algebraMap A K)))
      (ℙ K (Fin 2 → K))) = 2 := by
  rw [Nat.card_congr (cuspEquiv 𝔭 K), card_sigma_cuspResidueClass_of_isMaximal]

variable (K) in
/-- **`K₀(𝔭) ∩ SL₂(A)` has two cusps** at a maximal ideal `𝔭` of a principal ideal domain: the
orbit space of `K₀(𝔭) ∩ SL₂(A)` on `ℙ¹(K)` has exactly two elements. -/
theorem card_orbitRel_quotient_map_comap_toGL_of_isMaximal (𝔭 : Ideal A) [𝔭.IsMaximal] :
    Nat.card (orbitRel.Quotient (((GL2K0 𝔭).comap Matrix.SpecialLinearGroup.toGL).map
        ((Matrix.GeneralLinearGroup.map (algebraMap A K)).comp Matrix.SpecialLinearGroup.toGL))
        (ℙ K (Fin 2 → K))) = 2 := by
  rw [Nat.card_congr (cuspEquivSL 𝔭 K), card_sigma_cuspResidueClass_of_isMaximal]

end PrincipalIdealRing

end TauCeti.GL2K0
