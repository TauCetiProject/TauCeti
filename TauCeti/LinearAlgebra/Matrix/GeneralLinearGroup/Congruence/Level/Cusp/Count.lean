/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Cusp.Orbit
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Data.Setoid.Basic
import TauCeti.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The cusps of `K₀(𝔫)` over a principal ideal domain

Let `A` be a principal ideal domain with fraction field `K` and let `𝔫` be an ideal of `A`. Every
point of `ℙ¹(K)` has a coprime representative `(a, b)`, unique up to a unit, and
`TauCeti.GL2K0.orbitRel_map_mk_iff` decides when two of them are in one orbit of `K₀(𝔫)`. This
file turns that criterion into a parametrisation of the orbits, the *cusps*.

A cusp `[a : b]` has the *denominator ideal* `𝔡 = (b) + 𝔫`, a divisor of `𝔫`. Write `𝔡 = (δ)` for
a generator `δ` of `𝔡` and `𝔤_𝔡 = 𝔡 + (𝔫 : 𝔡)` for the *cusp modulus*
(`TauCeti.GL2K0.cuspModulus`), where `(𝔫 : 𝔡)` is the colon ideal; for `𝔡 ≠ 0` this is
`𝔡 + 𝔫 𝔡⁻¹`, and for `𝔡 = 0` it is the unit ideal. Then `δ 𝔤_𝔡 = 𝔡² + 𝔫`, so writing `b = β δ` the
invariant `a b` modulo `𝔡² + 𝔫` of `TauCeti.GL2K0.exists_smul_eq_iff` is `δ` times a unit `a β`
modulo `𝔤_𝔡` (`TauCeti.GL2K0.cuspResidue`), which is trivial for `𝔡 = 0`. Replacing `δ` by `u δ`
for a unit `u` multiplies it by `u⁻¹` (`TauCeti.GL2K0.cuspResidue_units_mul`), an element `γ` of
`K₀(𝔫)` by `det γ` (`TauCeti.GL2K0.quotEquivOfEq_cuspResidue_smul`), and rescaling `(a, b)` by a
unit `t` by `t²` (`TauCeti.GL2K0.quotEquivOfEq_cuspResidue_units_smul`). Taking the residue at the
chosen generators `δ` of the ideals `𝔡`, the cusps of `K₀(𝔫)` correspond to the pairs `(𝔡, ū)`
with `𝔫 ≤ 𝔡` and `ū ∈ (A ⧸ 𝔤_𝔡)ˣ / im Aˣ`, and those of its determinant-one part
`K₀(𝔫) ∩ SL₂(A)` to the pairs with `ū ∈ (A ⧸ 𝔤_𝔡)ˣ / im (Aˣ)²`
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
* `TauCeti.GL2K0.cuspResidue 𝔫 v hv δ hδ`: the unit `a β` modulo `𝔤_𝔡` of a coprime pair
  `(a, b)` with `b = β δ`, for a generator `δ` of `𝔡`.
* `TauCeti.GL2K0.CuspResidueClass 𝔫 H 𝔡`: the units modulo `𝔤_𝔡` up to the image of a subgroup `H`
  of `Aˣ`.
* `TauCeti.GL2K0.cuspLabel 𝔫 H v hv`: the label `(𝔡, ū)` of a coprime pair, with the residue taken
  at the chosen generator of `𝔡`.
* `TauCeti.GL2K0.cuspEquiv 𝔫`, `TauCeti.GL2K0.cuspEquivSL 𝔫`: the parametrisations of the cusps.

## Main results

* `TauCeti.GL2K0.span_singleton_mul_cuspModulus`: `𝔡 𝔤_𝔡 = 𝔡² + 𝔫` for principal `𝔡 ⊇ 𝔫`.
* `TauCeti.GL2K0.cuspModulus_bot`, `TauCeti.GL2K0.cuspModulus_top`,
  `TauCeti.GL2K0.cuspModulus_self`: `𝔤_0 = 𝔤_A = 𝔤_𝔫 = A`.
* `TauCeti.GL2K0.finite_cuspResidueClass`: the residue classes are finite when `A ⧸ 𝔫` is.
* `TauCeti.GL2K0.coe_cuspResidue_of_mul_eq`: the cusp residue is the class of `a β` for every `β`
  with `b = β δ`.
* `TauCeti.GL2K0.cuspResidue_units_mul`: replacing the generator `δ` by `u δ` multiplies the cusp
  residue by `u⁻¹`.
* `TauCeti.GL2K0.quotEquivOfEq_cuspResidue_smul`,
  `TauCeti.GL2K0.quotEquivOfEq_cuspResidue_units_smul`: `γ ∈ K₀(𝔫)` multiplies the cusp residue by
  `det γ`, and rescaling the pair by a unit `t` multiplies it by `t²`.
* `TauCeti.GL2K0.cuspLabel_eq_cuspLabel_iff`: equality of labels is the criterion of
  `TauCeti.GL2K0.exists_smul_eq_iff`, with the unit taken in `H`.
* `TauCeti.GL2K0.exists_cuspLabel_eq`: every pair `(𝔡, ū)` is a label.
* `TauCeti.GL2K0.cuspEquiv_mk`, `TauCeti.GL2K0.cuspEquiv_symm_cuspLabel` and their `SL` versions:
  the cusp `[a : b]` corresponds to the label of `(a, b)`.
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
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace TauCeti.GL2K0

section CommRing

variable {A : Type*} [CommRing A] (𝔫 : Ideal A)

/-- **The cusp modulus** `𝔤_𝔡 = 𝔡 + (𝔫 : 𝔡)` of an ideal `𝔡` at the level `𝔫`, where `(𝔫 : 𝔡)`
is the colon ideal. Over a principal ideal domain it is `𝔡 + 𝔫 𝔡⁻¹` for a nonzero ideal `𝔡 ⊇ 𝔫`, and
the unit ideal for `𝔡 = 0`; there the cusps of `K₀(𝔫)` with denominator ideal `𝔡` are parametrised
by units modulo `𝔤_𝔡` up to the image of `Aˣ`, and those of the determinant-one part up to the image
of `(Aˣ)²` (`TauCeti.GL2K0.CuspResidueClass`). -/
def cuspModulus (𝔡 : Ideal A) : Ideal A :=
  𝔡 ⊔ 𝔫.colon (𝔡 : Set A)

theorem cuspModulus_def (𝔡 : Ideal A) : cuspModulus 𝔫 𝔡 = 𝔡 ⊔ 𝔫.colon (𝔡 : Set A) := by
  rw [cuspModulus]

/-- The cusp modulus of the unit ideal is the unit ideal. -/
@[simp]
theorem cuspModulus_top : cuspModulus 𝔫 ⊤ = ⊤ := by
  rw [cuspModulus, top_sup_eq]

/-- The cusp modulus of the zero ideal is the unit ideal, since `(𝔫 : 0) = A`. -/
@[simp]
theorem cuspModulus_bot : cuspModulus 𝔫 ⊥ = ⊤ := by
  rw [cuspModulus, Submodule.colon_bot, sup_top_eq]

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

/-- `TauCeti.GL2K0.mul_mem_sq_sup_iff` for an ideal `𝔡` with a generator `δ`: `δ x ∈ 𝔡² + 𝔫` exactly
when `x ∈ 𝔤_𝔡`. -/
private theorem mul_mem_sq_sup_iff_of_span_eq {δ x : A} {D : Ideal A} (hδ : span {δ} = D) :
    δ * x ∈ D ^ 2 ⊔ 𝔫 ↔ x ∈ cuspModulus 𝔫 D :=
  hδ ▸ mul_mem_sq_sup_iff 𝔫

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
  rw [Nat.card_congr (Equiv.sigmaUnique _ _), ← Set.coe_ofPred, Nat.card_coe_set_eq,
    Set.Ici_def, h𝔭.out.Ici_eq, Set.ncard_pair h𝔭.ne_top.symm]

/-- A cofactor `β` of the second coordinate `b` of `v` by a generator `δ` of `(b) + 𝔫`: an element
with `b = β δ`. -/
private noncomputable def cofactor (v : Fin 2 → A) {δ : A} (hδ : span {δ} = span {v 1} ⊔ 𝔫) : A :=
  (mem_span_singleton'.mp (hδ ▸ mem_sup_left (mem_span_singleton_self (v 1)))).choose

private theorem cofactor_mul (v : Fin 2 → A) {δ : A} (hδ : span {δ} = span {v 1} ⊔ 𝔫) :
    cofactor 𝔫 v hδ * δ = v 1 :=
  (mem_span_singleton'.mp (hδ ▸ mem_sup_left (mem_span_singleton_self (v 1)))).choose_spec

/-- For a coprime pair `(a, b)` with `b = β δ`, the product `a β` is a unit modulo `𝔤_𝔡`: `a` is a
unit modulo `δ`, and `δ ∈ (β δ) + 𝔫` makes `β` a unit modulo `(𝔫 : 𝔡)`. -/
private theorem isUnit_mk_mul_cofactor {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) {δ : A}
    (hδ : span {δ} = span {v 1} ⊔ 𝔫) :
    IsUnit (Ideal.Quotient.mk (cuspModulus 𝔫 (span {v 1} ⊔ 𝔫)) (v 0 * cofactor 𝔫 v hδ)) := by
  set D := span {v 1} ⊔ 𝔫
  have hδD : δ ∈ D := hδ ▸ mem_span_singleton_self δ
  have hβ := cofactor_mul 𝔫 v hδ
  rw [map_mul]
  refine IsUnit.mul ?_ ?_
  · obtain ⟨x, y, hxy⟩ := hv
    refine Quotient.isUnit_mk_iff.mpr ((eq_top_iff_one _).mpr
      (mem_span_singleton_sup.mpr ⟨x, y * v 1, ?_, hxy⟩))
    rw [cuspModulus]
    exact mem_sup_left (mul_mem_left _ _ (mem_sup_left (mem_span_singleton_self _)))
  · obtain ⟨r, n, hn, hrn⟩ := mem_span_singleton_sup.mp hδD
    refine Quotient.isUnit_mk_iff.mpr ((eq_top_iff_one _).mpr
      (mem_span_singleton_sup.mpr ⟨r, 1 - cofactor 𝔫 v hδ * r, mem_sup_right ?_, by ring⟩))
    rw [← hδ, mem_colon_span_singleton]
    have : (1 - cofactor 𝔫 v hδ * r) * δ = n := by rw [← hβ] at hrn; linear_combination -hrn
    rw [this]
    exact hn

/-- **The cusp residue** of a coprime pair `v = (a, b)` at a generator `δ` of the denominator ideal
`𝔡 = (b) + 𝔫`: the unit `a β` modulo the cusp modulus `𝔤_𝔡`, where `b = β δ`. Modulo `𝔤_𝔡` it does
not depend on the choice of `β` (`TauCeti.GL2K0.coe_cuspResidue_of_mul_eq`), and it is trivial for
`𝔡 = 0`, where `𝔤_𝔡` is the unit ideal. It is characterised by `δ x ≡ a b` modulo `𝔡² + 𝔫`
(`TauCeti.GL2K0.cuspResidue_eq_mk_iff`), and replacing `δ` by `u δ` for a unit `u` multiplies it by
`u⁻¹` (`TauCeti.GL2K0.cuspResidue_units_mul`). -/
noncomputable def cuspResidue (v : Fin 2 → A) (hv : IsCoprime (v 0) (v 1)) (δ : A)
    (hδ : span {δ} = span {v 1} ⊔ 𝔫) : (A ⧸ cuspModulus 𝔫 (span {v 1} ⊔ 𝔫))ˣ :=
  (isUnit_mk_mul_cofactor 𝔫 hv hδ).unit

/-- **The characterisation of the cusp residue.** The residue of `x` is the cusp residue of the
coprime pair `(a, b)` at `δ` exactly when `δ x ≡ a b` modulo `𝔡² + 𝔫`, for `𝔡 = (b) + 𝔫 = (δ)`. -/
theorem cuspResidue_eq_mk_iff {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) {δ : A}
    (hδ : span {δ} = span {v 1} ⊔ 𝔫) (x : A) :
    (cuspResidue 𝔫 v hv δ hδ : A ⧸ cuspModulus 𝔫 (span {v 1} ⊔ 𝔫)) = Ideal.Quotient.mk _ x ↔
      δ * x - v 0 * v 1 ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  have key := mul_mem_sq_sup_iff_of_span_eq 𝔫 hδ (x := x - v 0 * cofactor 𝔫 v hδ)
  have hx : δ * (x - v 0 * cofactor 𝔫 v hδ) = δ * x - v 0 * v 1 := by
    linear_combination (-v 0) * cofactor_mul 𝔫 v hδ
  rw [cuspResidue, IsUnit.unit_spec, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← key, hx]

/-- **The value of the cusp residue.** For every factorisation `b = β δ`, the cusp residue of the
coprime pair `(a, b)` at `δ` is the residue of `a β`. -/
theorem coe_cuspResidue_of_mul_eq {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) {δ β : A}
    (hδ : span {δ} = span {v 1} ⊔ 𝔫) (hβ : β * δ = v 1) :
    (cuspResidue 𝔫 v hv δ hδ : A ⧸ cuspModulus 𝔫 (span {v 1} ⊔ 𝔫)) =
      Ideal.Quotient.mk _ (v 0 * β) := by
  rw [cuspResidue_eq_mk_iff]
  have h : δ * (v 0 * β) - v 0 * v 1 = 0 := by linear_combination v 0 * hβ
  exact h ▸ zero_mem _

/-- **Replacing the generator `δ` by `u δ` multiplies the cusp residue by `u⁻¹`**, for a unit
`u`. -/
theorem cuspResidue_units_mul (u : Aˣ) {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) {δ : A}
    (hδ : span {δ} = span {v 1} ⊔ 𝔫) :
    cuspResidue 𝔫 v hv (u * δ) ((span_singleton_mul_left_unit u.isUnit δ).trans hδ) =
      Units.map (Ideal.Quotient.mk _).toMonoidHom u⁻¹ * cuspResidue 𝔫 v hv δ hδ := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (cuspResidue 𝔫 v hv δ hδ).val
  have ha' := (cuspResidue_eq_mk_iff 𝔫 hv hδ a).mp ha.symm
  ext
  rw [Units.val_mul, ← ha, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    ← map_mul, cuspResidue_eq_mk_iff]
  -- `(u δ) (u⁻¹ a) = δ a`.
  convert ha' using 1
  linear_combination (δ * a) * Units.mul_inv u

/-- If `𝔡 = (b) + 𝔫 = (b') + 𝔫 = (δ)` and `a' b' ≡ c a b` modulo `𝔡² + 𝔫`, then the cusp residue
of `(a', b')` at `δ` is `c` times that of `(a, b)`, after transport along the equality of the
ideals. -/
private theorem quotEquivOfEq_cuspResidue {v w : Fin 2 → A} (hv : IsCoprime (v 0) (v 1))
    (hw : IsCoprime (w 0) (w 1)) {δ : A} (hδ : span {δ} = span {v 1} ⊔ 𝔫)
    (h : span {w 1} ⊔ 𝔫 = span {v 1} ⊔ 𝔫) {c : A}
    (hc : w 0 * w 1 - c * (v 0 * v 1) ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫) :
    Ideal.quotEquivOfEq (congrArg (cuspModulus 𝔫) h) (cuspResidue 𝔫 w hw δ (hδ.trans h.symm)).val =
      Ideal.Quotient.mk _ c * (cuspResidue 𝔫 v hv δ hδ).val := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (cuspResidue 𝔫 v hv δ hδ).val
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (cuspResidue 𝔫 w hw δ (hδ.trans h.symm)).val
  have ha' := (cuspResidue_eq_mk_iff 𝔫 hv hδ a).mp ha.symm
  have hb' := (cuspResidue_eq_mk_iff 𝔫 hw _ b).mp hb.symm
  rw [h] at hb'
  rw [← ha, ← hb, Ideal.quotEquivOfEq_mk, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    ← mul_mem_sq_sup_iff_of_span_eq 𝔫 hδ]
  -- `δ (b - c a) = (δ b - w₀ w₁) + (w₀ w₁ - c v₀ v₁) - c (δ a - v₀ v₁)`.
  convert sub_mem (add_mem hb' hc) (mul_mem_left _ c ha') using 1
  ring

/-- **Rescaling a coprime pair by a unit `t` multiplies its cusp residue by `t²`**, after transport
along the equality `(t b) + 𝔫 = (b) + 𝔫` of the denominator ideals. -/
theorem quotEquivOfEq_cuspResidue_units_smul (t : Aˣ) {v : Fin 2 → A}
    (hv : IsCoprime (v 0) (v 1)) {δ : A} (hδ : span {δ} = span {v 1} ⊔ 𝔫) :
    Ideal.quotEquivOfEq (congrArg (cuspModulus 𝔫) (span_units_smul_apply_one_sup t v))
        (cuspResidue 𝔫 (t • v) ((isCoprime_group_smul t (v 0) (v 1)).2 hv) δ
          (hδ.trans (span_units_smul_apply_one_sup t v).symm)).val =
      Ideal.Quotient.mk _ (t : A) ^ 2 * (cuspResidue 𝔫 v hv δ hδ).val := by
  rw [← map_pow]
  refine quotEquivOfEq_cuspResidue 𝔫 hv _ hδ (span_units_smul_apply_one_sup t v) ?_
  have : (t • v) 0 * (t • v) 1 - (t : A) ^ 2 * (v 0 * v 1) = 0 := by
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  exact this ▸ zero_mem _

/-- **An element `γ` of `K₀(𝔫)` multiplies the cusp residue by `det γ`**, after transport along the
equality of the denominator ideals of `γ v` and `v`. -/
theorem quotEquivOfEq_cuspResidue_smul {γ : GL (Fin 2) A} (hγ : γ ∈ GL2K0 𝔫) {v : Fin 2 → A}
    (hv : IsCoprime (v 0) (v 1)) {δ : A} (hδ : span {δ} = span {v 1} ⊔ 𝔫) :
    Ideal.quotEquivOfEq (congrArg (cuspModulus 𝔫) (span_smul_apply_one_sup hγ v))
        (cuspResidue 𝔫 (γ • v) (Matrix.GeneralLinearGroup.isCoprime_smul γ hv) δ
          (hδ.trans (span_smul_apply_one_sup hγ v).symm)).val =
      Ideal.Quotient.mk _ (γ : Matrix (Fin 2) (Fin 2) A).det * (cuspResidue 𝔫 v hv δ hδ).val :=
  quotEquivOfEq_cuspResidue 𝔫 hv _ hδ (span_smul_apply_one_sup hγ v)
    (smul_mul_smul_sub_det_mem hγ v)

end CommRing

section PrincipalIdealRing

variable {A : Type*} [CommRing A] [IsPrincipalIdealRing A] (𝔫 : Ideal A)

/-- `TauCeti.GL2K0.mul_mem_sq_sup_iff` for the chosen generator `δ` of an ideal `𝔡`:
`δ x ∈ 𝔡² + 𝔫` exactly when `x ∈ 𝔤_𝔡`. -/
private theorem generator_mul_mem_sq_sup_iff (D : Ideal A) {x : A} :
    generator D * x ∈ D ^ 2 ⊔ 𝔫 ↔ x ∈ cuspModulus 𝔫 D :=
  mul_mem_sq_sup_iff_of_span_eq 𝔫 (Ideal.span_singleton_generator D)

/-- **The cusp label of a coprime pair** `(a, b)`: the denominator ideal `𝔡 = (b) + 𝔫` together
with the class of the cusp residue at the chosen generator of `𝔡` modulo the image of a subgroup `H`
of `Aˣ`. Rescaling the pair by
a unit `t` multiplies the residue by `t²`, so the label descends to the point `[a : b]` when `H`
contains the squares of the units. With `H = ⊤` it classifies the cusps of `K₀(𝔫)`
(`TauCeti.GL2K0.cuspEquiv`), with `H` the squares those of `K₀(𝔫) ∩ SL₂(A)`
(`TauCeti.GL2K0.cuspEquivSL`). -/
noncomputable def cuspLabel (H : Subgroup Aˣ) (v : Fin 2 → A) (hv : IsCoprime (v 0) (v 1)) :
    Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡 :=
  ⟨⟨span {v 1} ⊔ 𝔫, le_sup_right⟩,
    cuspResidue 𝔫 v hv (generator _) (Ideal.span_singleton_generator (span {v 1} ⊔ 𝔫))⟩

/-- The denominator ideal in the label of `(a, b)` is `(b) + 𝔫`. -/
@[simp]
theorem coe_cuspLabel_fst (H : Subgroup Aˣ) {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    ((cuspLabel 𝔫 H v hv).1 : Ideal A) = span {v 1} ⊔ 𝔫 :=
  (rfl)

/-- The label of `(a, b)` is the denominator ideal `(b) + 𝔫` together with the class of the cusp
residue of `(a, b)` at the chosen generator of `(b) + 𝔫`. -/
theorem cuspLabel_def (H : Subgroup Aˣ) {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    cuspLabel 𝔫 H v hv = ⟨⟨span {v 1} ⊔ 𝔫, le_sup_right⟩,
      cuspResidue 𝔫 v hv (generator _) (Ideal.span_singleton_generator (span {v 1} ⊔ 𝔫))⟩ :=
  (rfl)

/-- **Equality of cusp labels.** Two coprime pairs `(a, b)` and `(a', b')` have the same label
exactly when `(b) + 𝔫 = (b') + 𝔫 = 𝔡` and `a b ≡ u a' b'` modulo `𝔡² + 𝔫` for some `u ∈ H`. -/
theorem cuspLabel_eq_cuspLabel_iff (H : Subgroup Aˣ) {v w : Fin 2 → A}
    (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)) :
    cuspLabel 𝔫 H v hv = cuspLabel 𝔫 H w hw ↔ span {v 1} ⊔ 𝔫 = span {w 1} ⊔ 𝔫 ∧
      ∃ u ∈ H, v 0 * v 1 - u * (w 0 * w 1) ∈ (span {v 1} ⊔ 𝔫) ^ 2 ⊔ 𝔫 := by
  rw [cuspLabel_def, cuspLabel_def, Sigma.mk.inj_iff, Subtype.mk.injEq]
  refine and_congr_right fun h ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (cuspResidue 𝔫 v hv _ (Ideal.span_singleton_generator (span {v 1} ⊔ 𝔫))).val
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
    (cuspResidue 𝔫 w hw _ (Ideal.span_singleton_generator (span {w 1} ⊔ 𝔫))).val
  have ha' := (cuspResidue_eq_mk_iff 𝔫 hv _ a).mp ha.symm
  have hb' := (cuspResidue_eq_mk_iff 𝔫 hw _ b).mp hb.symm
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

/-- **Every pair `(𝔡, ū)` is a cusp label**, over a principal ideal ring whose nonzero primes are
maximal, such as a principal ideal domain. For `𝔡 = (δ) ⊇ 𝔫` with `δ ≠ 0`, a unit `x` modulo `𝔤_𝔡`
lifts to a unit modulo `δ`, that is to some `a` coprime to `δ`, and `(a, δ)` has label `(𝔡, [x])`.
For `δ = 0` the modulus is the unit ideal and `(1, 0)` has the label. -/
theorem exists_cuspLabel_eq [Ring.DimensionLEOne A] (H : Subgroup Aˣ)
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
        rw [← hD, hδ, span_singleton_eq_bot.mpr rfl, cuspModulus_bot]
      simp [this]
    have hle : span {δ} ≤ cuspModulus 𝔫 D := by
      rw [hD, cuspModulus]
      exact le_sup_left
    obtain ⟨u, rfl⟩ :=
      units_map_quotient_factor_surjective hle (by rwa [Ne, span_singleton_eq_bot]) x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : A ⧸ span {δ})
    refine ⟨a, ?_, (Quotient.isUnit_mk_span_singleton_iff.mp (ha ▸ u.isUnit)).symm⟩
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, hc, Units.coe_map, ← ha]
    simp
  have hv : IsCoprime (![a, δ] 0) (![a, δ] 1) := by
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hcop
  have hvD : span {![a, δ] 1} ⊔ 𝔫 = D := by
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, hD]
    exact sup_eq_left.mpr hD𝔫
  refine ⟨![a, δ], hv, ?_⟩
  rw [cuspLabel_def, Sigma.mk.inj_iff, Subtype.mk.injEq]
  refine ⟨hvD, ?_⟩
  -- The residue of `(a, δ)` at `δ` is `a` itself, since `δ a - a δ = 0`.
  have hres : (cuspResidue 𝔫 ![a, δ] hv _
      (Ideal.span_singleton_generator (span {![a, δ] 1} ⊔ 𝔫))).val = Ideal.Quotient.mk _ a := by
    rw [cuspResidue_eq_mk_iff, hvD, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_comm, sub_self]
    exact zero_mem _
  rw [heq_coe_cuspResidueClass_iff 𝔫 H hvD hres hc.symm]
  refine ⟨1, one_mem H, ?_⟩
  rwa [Units.val_one, mul_one, hvD]

variable {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

/-- The label of the coprime representative chosen for a point of `ℙ¹(K)`. -/
private noncomputable def repLabel (H : Subgroup Aˣ) (P : ℙ K (Fin 2 → K)) :
    Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡 :=
  cuspLabel 𝔫 H (exists_isCoprime_mk_algebraMap_comp_eq A P).choose
    (exists_isCoprime_mk_algebraMap_comp_eq A P).choose_spec.choose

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
  obtain ⟨hP, hP'⟩ := (exists_isCoprime_mk_algebraMap_comp_eq A P).choose_spec
  obtain ⟨hQ, hQ'⟩ := (exists_isCoprime_mk_algebraMap_comp_eq A Q).choose_spec
  unfold repLabel
  rw [← hΓ _ _ hP hQ, hP', hQ']
  exact ⟨(orbitRel Γ _).symm, (orbitRel Γ _).symm⟩

/-- The chosen representative of the point `[a : b]` has the same label as `(a, b)`. -/
private theorem repLabel_mk {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    repLabel 𝔫 H (mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero) = cuspLabel 𝔫 H v hv := by
  obtain ⟨hP, hP'⟩ := (exists_isCoprime_mk_algebraMap_comp_eq A
    (mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero)).choose_spec
  unfold repLabel
  rw [← hΓ _ _ hP hv, hP']

/-- A parametrisation of the orbits of a subgroup `Γ ≤ GL₂(K)` on `ℙ¹(K)` by cusp labels, given
that equality of labels decides when two points are in one orbit: the label of a chosen
representative. -/
private noncomputable def equivOfOrbitRelIff :
    orbitRel.Quotient Γ (ℙ K (Fin 2 → K)) ≃ Σ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, CuspResidueClass 𝔫 H 𝔡 :=
  Setoid.surjectiveKerEqEquiv _ ⟨repLabel 𝔫 H, fun l ↦ by
      have := IsDomain.of_faithfulSMul A K
      obtain ⟨v, hv, rfl⟩ := exists_cuspLabel_eq 𝔫 H l
      exact ⟨_, repLabel_mk Γ hΓ hv⟩,
    Setoid.ext fun P Q ↦ Setoid.ker_def.trans (repLabel_eq_repLabel_iff Γ hΓ P Q)⟩

private theorem equivOfOrbitRelIff_mk {v : Fin 2 → A} (hv : IsCoprime (v 0) (v 1)) :
    equivOfOrbitRelIff Γ hΓ ⟦mk K (algebraMap A K ∘ v) hv.algebraMap_comp_ne_zero⟧ =
      cuspLabel 𝔫 H v hv := by
  rw [equivOfOrbitRelIff, Setoid.surjectiveKerEqEquiv_apply_mk]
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
/-- **The number of cusps of `K₀(𝔫)`** over a principal ideal domain with finite quotient `A ⧸ 𝔫`:
`∑_{𝔡 ⊇ 𝔫} #((A ⧸ 𝔤_𝔡)ˣ / im Aˣ)`. -/
theorem card_orbitRel_quotient_map [Finite (A ⧸ 𝔫)] :
    Nat.card (orbitRel.Quotient ((GL2K0 𝔫).map (Matrix.GeneralLinearGroup.map (algebraMap A K)))
        (ℙ K (Fin 2 → K))) =
      ∑ᶠ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}, Nat.card (CuspResidueClass 𝔫 ⊤ 𝔡) := by
  have (𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}) := finite_cuspResidueClass 𝔫 ⊤ 𝔡
  rw [Nat.card_congr (cuspEquiv 𝔫 K), Nat.card_sigma_eq_finsum]

variable (K) in
/-- **The number of cusps of `K₀(𝔫) ∩ SL₂(A)`** over a principal ideal domain with finite quotient
`A ⧸ 𝔫`: `∑_{𝔡 ⊇ 𝔫} #((A ⧸ 𝔤_𝔡)ˣ / im (Aˣ)²)`. -/
theorem card_orbitRel_quotient_map_comap_toGL [Finite (A ⧸ 𝔫)] :
    Nat.card (orbitRel.Quotient (((GL2K0 𝔫).comap Matrix.SpecialLinearGroup.toGL).map
        ((Matrix.GeneralLinearGroup.map (algebraMap A K)).comp Matrix.SpecialLinearGroup.toGL))
        (ℙ K (Fin 2 → K))) =
      ∑ᶠ 𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡},
        Nat.card (CuspResidueClass 𝔫 (powMonoidHom 2 : Aˣ →* Aˣ).range 𝔡) := by
  have (𝔡 : {𝔡 : Ideal A // 𝔫 ≤ 𝔡}) :=
    finite_cuspResidueClass 𝔫 (powMonoidHom 2 : Aˣ →* Aˣ).range 𝔡
  rw [Nat.card_congr (cuspEquivSL 𝔫 K), Nat.card_sigma_eq_finsum]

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
