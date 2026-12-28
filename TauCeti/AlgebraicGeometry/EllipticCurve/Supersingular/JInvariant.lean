/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.HassePolynomial
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Supersingular

/-!
# Supersingular j-invariants

The supersingular j-invariants over a field are the j-invariants of its elliptic
Weierstrass curves that are supersingular. In characteristics two, three and five this
set is a singleton. In odd prime characteristic, a root of the Legendre Hasse polynomial
gives a j-invariant in the set over any algebraically closed field.

Over a separably closed field of odd characteristic `p` every elliptic curve is a change of
variables away from a Legendre curve `y² = x (x - 1) (x - λ)`, which is supersingular exactly when
`λ` is a root of the Legendre Hasse polynomial, of degree `(p - 1) / 2`. So the supersingular
j-invariants are the values of `j(λ) = 256 (λ² - λ + 1)³ / (λ² (1 - λ)²)` at these roots, and
there are at most `(p - 1) / 2` of them. This is the root count of the Hasse polynomial; the
exact number `⌊p / 12⌋ + ε` of Silverman V.4.1(c), which also uses that the roots are distinct and
the fibres of `λ ↦ j(λ)`, is `TauCeti.ncard_supersingularJInvariants` in
`TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular.Count`. Over an arbitrary field of
characteristic `p` the set embeds in the one over an algebraic closure, so it is finite with at
most `max 1 ((p - 1) / 2)` elements in every prime characteristic.

* `TauCeti.supersingularJInvariants` is the set of supersingular j-invariants.
* `WeierstrassCurve.isSupersingular_iff_j_mem_supersingularJInvariants`: supersingularity depends
  only on the j-invariant, over any field.
* `TauCeti.supersingularJInvariants_eq_singleton_of_char_two`,
  `TauCeti.supersingularJInvariants_eq_singleton_of_char_three` and
  `TauCeti.supersingularJInvariants_eq_singleton_of_char_five` compute the set in
  characteristics two, three and five.
* `TauCeti.supersingularJInvariants_nonempty` proves nonemptiness over an
  algebraically closed field of prime characteristic.
* `TauCeti.supersingularJInvariants_eq_image_legendreHassePolynomial`: over a separably
  closed field of odd characteristic, the set is the image of the roots of the Legendre Hasse
  polynomial under `λ ↦ j(λ)`.
* `TauCeti.finite_supersingularJInvariants` and `TauCeti.ncard_supersingularJInvariants_le`:
  over any field of prime characteristic `p` the set is finite, with at most
  `max 1 ((p - 1) / 2)` elements.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1.7 and V.4.1.
-/

public section

open Polynomial WeierstrassCurve

namespace TauCeti

variable (K : Type*) [Field K]

/-- The j-invariants of elliptic curves over `K` with trivial geometric `p`-torsion. This is the
supersingular j-locus when `p` is the positive characteristic of `K`. At `p = 0` the set is empty,
and at `p = 1` every elliptic curve over `K` contributes its j-invariant. -/
def supersingularJInvariants (p : ℕ) : Set K :=
  {j | ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.IsSupersingular p ∧ W.j = j}

variable {K} in
/-- A j-invariant belongs to the locus at `p` exactly when it is realized by an elliptic
curve over `K` that is supersingular at `p`. -/
@[simp]
theorem mem_supersingularJInvariants {p : ℕ} {j : K} :
    j ∈ supersingularJInvariants K p ↔
      ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.IsSupersingular p ∧ W.j = j :=
  Iff.rfl

variable {K} in
/-- The j-invariant of an elliptic curve supersingular at `p` belongs to the locus at `p`. -/
theorem _root_.WeierstrassCurve.IsSupersingular.j_mem_supersingularJInvariants
    {W : WeierstrassCurve K} {p : ℕ} [W.IsElliptic] (h : W.IsSupersingular p) :
    W.j ∈ supersingularJInvariants K p :=
  mem_supersingularJInvariants.mpr ⟨W, inferInstance, h, rfl⟩

private theorem supersingularJInvariants_eq_singleton_of_criterion {p : ℕ}
    (h : ∀ (W : WeierstrassCurve K) [W.IsElliptic], W.IsSupersingular p ↔ W.j = 0) :
    supersingularJInvariants K p = {0} := by
  classical
  ext j
  rw [mem_supersingularJInvariants, Set.mem_singleton_iff]
  constructor
  · rintro ⟨W, hW, hss, rfl⟩
    exact (h W).mp hss
  · rintro rfl
    have hj : (ofJ (0 : K)).j = 0 := ofJ_j 0
    exact ⟨ofJ 0, inferInstance, (h (ofJ 0)).mpr hj, hj⟩

/-- In characteristic two, the supersingular j-locus is the singleton `{0}`. -/
theorem supersingularJInvariants_eq_singleton_of_char_two [CharP K 2] :
    supersingularJInvariants K 2 = {0} :=
  supersingularJInvariants_eq_singleton_of_criterion K
    fun W _ ↦ W.isSupersingular_iff_j_eq_zero_of_char_two

/-- In characteristic three, the supersingular j-locus is the singleton `{0}`. -/
theorem supersingularJInvariants_eq_singleton_of_char_three [CharP K 3] :
    supersingularJInvariants K 3 = {0} :=
  supersingularJInvariants_eq_singleton_of_criterion K
    fun W _ ↦ W.isSupersingular_iff_j_eq_zero_of_char_three

section

variable {K}

private theorem legendre_char_five [CharP K 5] (l : K) [(legendre l).IsElliptic] :
    (legendre l).IsSupersingular 5 ↔ (legendre l).j = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h₂ : (2 : K) ≠ 0 := Ring.two_ne_zero (by norm_num [ringChar.eq K 5])
  obtain ⟨h₀, h₁⟩ := (isElliptic_legendre_iff_ne_zero l h₂).mp inferInstance
  have h₂₅₆ : (256 : K) ≠ 0 := by
    rw [show (256 : K) = 2 ^ 8 by norm_num]
    exact pow_ne_zero _ h₂
  have heval : (legendreHassePolynomial K 2).eval l = l ^ 2 - l + 1 := by
    norm_num [eval_legendreHassePolynomial, Finset.sum_range_succ]
    linear_combination l * CharP.ofNat_eq_zero K 5
  rw [isSupersingular_legendre_iff_eval_legendreHassePolynomial_eq_zero (p := 5) l (by decide),
    show (5 - 1) / 2 = (2 : ℕ) by decide, heval, legendre_j, div_eq_zero_iff]
  simp [h₀, sub_ne_zero.mpr h₁.symm, h₂₅₆]

/-- In characteristic five an elliptic curve is supersingular exactly when its
j-invariant vanishes. -/
theorem _root_.WeierstrassCurve.isSupersingular_iff_j_eq_zero_of_char_five [CharP K 5]
    {W : WeierstrassCurve K} [W.IsElliptic] : W.IsSupersingular 5 ↔ W.j = 0 := by
  have h₂ : (2 : K) ≠ 0 := Ring.two_ne_zero (by norm_num [ringChar.eq K 5])
  obtain ⟨L, _, _, _, _, C, B, hC⟩ :=
    W.exists_variableChange_smul_baseChange_eq_freyCurve_one h₂
  have : CharP L 5 := charP_of_injective_algebraMap (algebraMap K L).injective 5
  have : (W.baseChange L).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  rw [← neg_neg B, ← legendre_eq_freyCurve] at hC
  have : (legendre (-B)).IsElliptic := hC ▸ inferInstance
  have hj : (C • W.baseChange L).j = (legendre (-B)).j := by simp only [hC]
  have hmap : (W.baseChange L).j = algebraMap K L W.j := W.map_j _
  rw [← isSupersingular_baseChange_iff L, ← isSupersingular_variableChange_iff C,
    hC, legendre_char_five, ← hj, variableChange_j, hmap, FaithfulSMul.algebraMap_eq_zero_iff]

/-- In characteristic five an elliptic curve is ordinary exactly when its j-invariant
is nonzero. -/
theorem _root_.WeierstrassCurve.isOrdinary_iff_j_ne_zero_of_char_five [CharP K 5]
    {W : WeierstrassCurve K} [W.IsElliptic] : W.IsOrdinary 5 ↔ W.j ≠ 0 :=
  not_isSupersingular.symm.trans W.isSupersingular_iff_j_eq_zero_of_char_five.not

end

/-- In characteristic five the supersingular j-locus is the singleton `{0}`. -/
theorem supersingularJInvariants_eq_singleton_of_char_five
    [CharP K 5] : supersingularJInvariants K 5 = {0} :=
  supersingularJInvariants_eq_singleton_of_criterion K
    fun W _ ↦ W.isSupersingular_iff_j_eq_zero_of_char_five

/-- Over any algebraically closed field of prime characteristic there is a
supersingular j-invariant. -/
theorem supersingularJInvariants_nonempty {p : ℕ} [Fact p.Prime] [CharP K p] [IsAlgClosed K] :
    (supersingularJInvariants K p).Nonempty := by
  by_cases hp : p = 2
  · subst p
    rw [supersingularJInvariants_eq_singleton_of_char_two]
    exact Set.singleton_nonempty _
  · obtain ⟨l, hl, hss⟩ := exists_isSupersingular_legendre (K := K) hp
    exact ⟨(legendre l).j, hss.j_mem_supersingularJInvariants⟩

variable {K} in
/-- **Supersingularity depends only on the j-invariant.** An elliptic curve over any field is
supersingular at `p` exactly when its j-invariant is a supersingular j-invariant, because curves
with the same j-invariant become isomorphic over an algebraic closure. -/
theorem _root_.WeierstrassCurve.isSupersingular_iff_j_mem_supersingularJInvariants
    {W : WeierstrassCurve K} {p : ℕ} [W.IsElliptic] :
    W.IsSupersingular p ↔ W.j ∈ supersingularJInvariants K p := by
  refine ⟨fun h ↦ h.j_mem_supersingularJInvariants, ?_⟩
  rintro ⟨W', _, hss, hj⟩
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  have : (W'.baseChange (AlgebraicClosure K)).IsElliptic := inferInstanceAs (W'.map _).IsElliptic
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq (W'.baseChange (AlgebraicClosure K))
    (W.baseChange (AlgebraicClosure K)) ((W'.map_j _).trans (hj ▸ (W.map_j _).symm))
  rw [← isSupersingular_baseChange_iff (AlgebraicClosure K), ← hC,
    isSupersingular_variableChange_iff, isSupersingular_baseChange_iff]
  exact hss

variable {K} in
/-- A field extension carries supersingular j-invariants to supersingular j-invariants. -/
theorem mapsTo_algebraMap_supersingularJInvariants (L : Type*) [Field L] [Algebra K L] (p : ℕ) :
    Set.MapsTo (algebraMap K L) (supersingularJInvariants K p) (supersingularJInvariants L p) := by
  rintro _ ⟨W, _, hss, rfl⟩
  exact ⟨W.baseChange L, inferInstanceAs (W.map _).IsElliptic,
    (isSupersingular_baseChange_iff L).mpr hss, map_j W (algebraMap K L)⟩

variable {K} in
/-- Whether an element of `K` is a supersingular j-invariant may be tested over any field
extension. -/
theorem algebraMap_mem_supersingularJInvariants_iff (L : Type*) [Field L] [Algebra K L] {p : ℕ}
    {j : K} :
    algebraMap K L j ∈ supersingularJInvariants L p ↔ j ∈ supersingularJInvariants K p := by
  classical
  have : ((ofJ j).baseChange L).IsElliptic := inferInstanceAs ((ofJ j).map _).IsElliptic
  have hj : ((ofJ j).baseChange L).j = algebraMap K L j :=
    (map_j (ofJ j) (algebraMap K L)).trans (congrArg _ (ofJ_j j))
  rw [← hj, ← isSupersingular_iff_j_mem_supersingularJInvariants, isSupersingular_baseChange_iff,
    isSupersingular_iff_j_mem_supersingularJInvariants, ofJ_j]

/-- **Supersingular j-invariants from Legendre parameters** (Silverman V.4.1(b)). Over a
separably closed field of odd prime characteristic `p`, the supersingular j-invariants are the
values of `λ ↦ 256 (λ² - λ + 1)³ / (λ² (1 - λ)²)`, the j-invariant of `y² = x (x - 1) (x - λ)`, at
the roots of the Legendre Hasse polynomial. -/
theorem supersingularJInvariants_eq_image_legendreHassePolynomial {p : ℕ} [Fact p.Prime]
    [CharP K p] [IsSepClosed K] (hp : p ≠ 2) :
    supersingularJInvariants K p =
      (fun l : K ↦ 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (1 - l) ^ 2)) ''
        {l | (legendreHassePolynomial K ((p - 1) / 2)).eval l = 0} := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq K p])
  ext j
  constructor
  · -- put a supersingular curve in Legendre form
    rintro ⟨W, _, hss, rfl⟩
    obtain ⟨C, B, hC⟩ := W.exists_variableChange_smul_eq_freyCurve_one_of_isSepClosed h2
    rw [← neg_neg B, ← legendre_eq_freyCurve] at hC
    have : (legendre (-B)).IsElliptic := hC ▸ inferInstance
    rw [← isSupersingular_variableChange_iff C, hC,
      isSupersingular_legendre_iff_eval_legendreHassePolynomial_eq_zero _ hp] at hss
    refine ⟨-B, hss, ?_⟩
    have hj : (C • W).j = (legendre (-B)).j := by simp only [hC]
    beta_reduce
    rw [← legendre_j, ← hj, variableChange_j]
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨h0, h1⟩ := ne_zero_and_ne_one_of_eval_legendreHassePolynomial_eq_zero hl
    let : (legendre l).IsElliptic := (isElliptic_legendre_iff_ne_zero l h2).mpr ⟨h0, h1⟩
    beta_reduce
    rw [← legendre_j]
    exact ((isSupersingular_legendre_iff_eval_legendreHassePolynomial_eq_zero l hp).mpr
      hl).j_mem_supersingularJInvariants

/-- Over a separably closed field of prime characteristic `p`, there are finitely many
supersingular j-invariants, at most `max 1 ((p - 1) / 2)` of them. -/
private theorem finite_supersingularJInvariants_and_ncard_le_of_isSepClosed {p : ℕ}
    [Fact p.Prime] [CharP K p] [IsSepClosed K] :
    (supersingularJInvariants K p).Finite ∧
      (supersingularJInvariants K p).ncard ≤ max 1 ((p - 1) / 2) := by
  by_cases hp : p = 2
  · subst p
    rw [supersingularJInvariants_eq_singleton_of_char_two]
    simp
  -- the roots of the Hasse polynomial, at most its degree `(p - 1) / 2` of them
  have hroots : {l | (legendreHassePolynomial K ((p - 1) / 2)).eval l = 0} =
      (legendreHassePolynomial K ((p - 1) / 2)).rootSet K := by
    ext l
    simp [(monic_legendreHassePolynomial _).mem_rootSet]
  rw [supersingularJInvariants_eq_image_legendreHassePolynomial K hp, hroots]
  exact ⟨(rootSet_finite _ K).image _, (Set.ncard_image_le (rootSet_finite _ K)).trans <|
    (ncard_rootSet_le _ K).trans <| (natDegree_legendreHassePolynomial _).trans_le
      (le_max_right _ _)⟩

/-- **Finiteness of the supersingular j-invariants.** Over any field of prime characteristic, an
elliptic curve can be supersingular for only finitely many j-invariants. -/
theorem finite_supersingularJInvariants {p : ℕ} [Fact p.Prime] [CharP K p] :
    (supersingularJInvariants K p).Finite :=
  ((finite_supersingularJInvariants_and_ncard_le_of_isSepClosed (AlgebraicClosure K)).1.preimage
    (algebraMap K _).injective.injOn).subset
      (mapsTo_algebraMap_supersingularJInvariants _ p)

/-- **A bound on the number of supersingular j-invariants.** Over any field of prime
characteristic `p` there are at most `max 1 ((p - 1) / 2)` supersingular j-invariants: at most
`(p - 1) / 2` in odd characteristic, the degree of the Legendre Hasse polynomial, and only `j = 0`
in characteristic `2`. -/
theorem ncard_supersingularJInvariants_le {p : ℕ} [Fact p.Prime] [CharP K p] :
    (supersingularJInvariants K p).ncard ≤ max 1 ((p - 1) / 2) := by
  obtain ⟨hfin, hcard⟩ :=
    finite_supersingularJInvariants_and_ncard_le_of_isSepClosed (AlgebraicClosure K) (p := p)
  exact (Set.ncard_le_ncard_of_injOn _ (mapsTo_algebraMap_supersingularJInvariants _ p)
    (algebraMap K _).injective.injOn hfin).trans hcard

end TauCeti
