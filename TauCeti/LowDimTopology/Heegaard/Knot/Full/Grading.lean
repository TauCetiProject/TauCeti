/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Grading
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Basic
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Finsupp.LSum

/-!
# The Maslov grading of the full multi-pointed complex

The full complex of a multi-pointed Heegaard diagram with basepoints `z₁, …, z_b`
(`TauCeti.LowDimTopology.Heegaard.Knot.Full.Basic`) is the free module on the generators over the
polynomial ring `𝔽₂[X_{z₁}, …, X_{z_b}]` with one variable for each basepoint, and its integral
version (`TauCeti.LowDimTopology.Heegaard.Knot.Full.Signed.Basic`) is the free module over
`ℤ[X_{z₁}, …, X_{z_b}]`. For any commutative coefficient ring `R`, a Maslov grading
`gr` of the generators (`TauCeti.HeegaardRegionSystem.IsMaslovGrading`), whose differences are
`gr(x) - gr(y) = μ(D) - 2 ∑ᵢ n_{zᵢ}(D)` along every domain `D` from `x` to `y`, grades the free
module over `R[X_{z₁}, …, X_{z_b}]`: the chain `X^m x = ∏ᵢ X_{zᵢ} ^ m(zᵢ) · x` has degree
`gr(x) - 2 ∑ᵢ m(zᵢ)`
(`TauCeti.HeegaardRegionSystem.fullGradedPiece`, `TauCeti.HeegaardRegionSystem.fullGrading`).
This is the grading of the polynomial version of the multi-pointed complex in which **each
variable `X_{zᵢ}` lowers the degree by two** (`X_smul_mem_fullGradedPiece`), and more generally
a homogeneous polynomial of degree `d` lowers it by `2 d`
(`smul_mem_fullGradedPiece_of_isHomogeneous`), also on the homology of any homogeneous square-zero
differential (`smul_mem_fullGrading_homology_piece_of_isHomogeneous`,
`X_smul_mem_fullGrading_homology_piece`). Changing the coefficient ring along a ring homomorphism,
such as reduction modulo two from `ℤ` to `𝔽₂`, preserves the degree
(`mapRange_map_mem_fullGradedPiece`).

The degree of a differential depends only on which of its matrix coefficients vanish: a linear map
whose coefficient from `x` to `y` involves `X^m` only when `gr(x) - gr(y) = 1 - 2 ∑ᵢ m(zᵢ)` has
degree `-1` (`TauCeti.HeegaardRegionSystem.isHomogeneous_full_of_coeff_apply_single_ne_zero`).
So **the full differential over `𝔽₂` has degree `-1`**
(`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_fullDifferential`), and so does the
signed full differential over `ℤ` (`TauCeti.LowDimTopology.Heegaard.Knot.Full.Signed.Grading`): a
counted domain
`D` from `x` to `y` has Maslov index one and contributes the term `X^{n(D)} y` to the differential
of `x`, where `n(D)` records the multiplicities `n_{zᵢ}(D)`, so it sends `X^m x`, of degree
`gr(x) - 2 ∑ᵢ m(zᵢ)`, to `X^{m + n(D)} y`, of degree
`gr(y) - 2 ∑ᵢ (m(zᵢ) + n_{zᵢ}(D)) = gr(x) - 2 ∑ᵢ m(zᵢ) - 1`.

The same holds for a Maslov grading modulo a subgroup `Λ` of `ℚ`
(`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod`) after coarsening the grading along
`ℚ → ℚ ⧸ Λ` (`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_fullDifferential`,
`X_smul_mem_coarsenGrading_fullGradedPiece`). For `Λ` the multiples of a natural number `d` this
is a relative `ℤ / d` grading, as in a non-torsion spin^c sector.

The specializations of the variables relating the full complex to the singly pointed flavors
(`TauCeti.HeegaardRegionSystem.mapRange_aeval_X_fullDifferential`,
`TauCeti.HeegaardRegionSystem.mapRange_constantCoeff_fullDifferential`) preserve the degree:
setting every variable to `U` maps the full complex to `CF⁻` with its grading
`TauCeti.HeegaardRegionSystem.minusGradedPiece`
(`isHomogeneous_mapRange_aeval_X_fullGradedPiece`, `mapRange_aeval_X_mem_minusGradedPiece`),
and setting every variable to `0` maps it to `CF̂`
(`isHomogeneous_mapRange_constantCoeff_fullGradedPiece`,
`mapRange_constantCoeff_mem_hatGrading_piece_of_mem_fullGradedPiece`).

As for the other differentials, the full differential counts domains rather than holomorphic
disks, and the combinatorial Maslov index is not compared here with the analytic one.

## Main definitions

* `TauCeti.HeegaardRegionSystem.fullGradedPiece`: the span of the chains `X^m x` of degree
  `gr(x) - 2 ∑ᵢ m(zᵢ) = q`.
* `TauCeti.HeegaardRegionSystem.fullGrading`: the internal grading of the full complex by these
  pieces.

## Main results

* `TauCeti.HeegaardRegionSystem.X_smul_mem_fullGradedPiece`: each variable lowers the degree by
  two.
* `TauCeti.HeegaardRegionSystem.mapRange_map_mem_fullGradedPiece`: changing the coefficient ring
  preserves the degree.
* `TauCeti.HeegaardRegionSystem.isHomogeneous_full_of_coeff_apply_single_ne_zero`: a linear map
  whose matrix coefficients satisfy the degree condition has degree `-1`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_fullDifferential` and
  `TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_fullDifferential`: the full
  differential has degree `-1`.
* `TauCeti.HeegaardRegionSystem.isHomogeneous_mapRange_aeval_X_fullGradedPiece` and
  `TauCeti.HeegaardRegionSystem.isHomogeneous_mapRange_constantCoeff_fullGradedPiece`: the
  specializations to `CF⁻` and `CF̂` have degree `0`.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830):
  multi-pointed Heegaard diagrams, with the Maslov grading `μ - 2 ∑ᵢ n_{zᵢ}`.
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3: multi-pointed diagrams of links
  and their complexes.
-/

public section

open MvPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section ChainGrading

variable (H) (R : Type*) [CommRing R] (gr : H.Generator → ℚ)

/-- The degree-`q` piece of the full multi-pointed complex for a grading `gr` of the generators:
the span of the chains `X^m x = ∏_b X_b ^ m b · x` with `gr(x) - 2 ∑_b m b = q`. -/
noncomputable def fullGradedPiece (q : ℚ) :
    Submodule R (H.Generator →₀ MvPolynomial Basepoint R) :=
  Submodule.span R
    (Finsupp.basis (fun _ : H.Generator => basisMonomials Basepoint R) ''
      {i | gr i.1 - 2 * (i.2.degree : ℚ) = q})

/-- The grading of the full multi-pointed complex by a grading `gr` of the generators, in which
the chain `X^m x = ∏_b X_b ^ m b · x` has degree `gr(x) - 2 ∑_b m b`: the grading of its
basis of these chains over `R[X_b : b]` by these degrees. -/
noncomputable def fullGrading :
    InternalGrading R (H.Generator →₀ MvPolynomial Basepoint R) ℚ where
  piece := H.fullGradedPiece R gr
  isInternal := (Finsupp.basis fun _ : H.Generator => basisMonomials Basepoint R)
    |>.isInternal_span_image_fiber fun i => gr i.1 - 2 * (i.2.degree : ℚ)

variable {H R gr}

@[simp]
theorem fullGrading_piece : (H.fullGrading R gr).piece = H.fullGradedPiece R gr :=
  (rfl)

/-- A chain of the full complex lies in the piece of degree `k` of the grading coarsened along
`f : ℚ → κ` exactly when each of its terms `X^m x` has `f (gr(x) - 2 ∑_b m b) = k`. -/
@[simp]
theorem mem_coarsenGrading_fullGradedPiece_iff {κ : Type*} {f : ℚ → κ} {k : κ}
    {c : H.Generator →₀ MvPolynomial Basepoint R} :
    c ∈ coarsenGrading (H.fullGradedPiece R gr) f k ↔
      ∀ x (m : Basepoint →₀ ℕ), (c x).coeff m ≠ 0 → f (gr x - 2 * (m.degree : ℚ)) = k := by
  have h := coarsenGrading_span_image_fiber (R := R) f
    (Finsupp.basis fun _ : H.Generator => basisMonomials Basepoint R)
    fun i : (Σ _ : H.Generator, Basepoint →₀ ℕ) => gr i.1 - 2 * (i.2.degree : ℚ)
  unfold fullGradedPiece
  simp only [h, Module.Basis.mem_span_image]
  simp [Set.subset_def, basisMonomials, Sigma.forall]

/-- A chain of the full complex has degree `q` exactly when each of its terms `X^m x` has
`gr(x) - 2 ∑_b m b = q`. -/
@[simp]
theorem mem_fullGradedPiece_iff {q : ℚ} {c : H.Generator →₀ MvPolynomial Basepoint R} :
    c ∈ H.fullGradedPiece R gr q ↔
      ∀ x (m : Basepoint →₀ ℕ), (c x).coeff m ≠ 0 → gr x - 2 * (m.degree : ℚ) = q := by
  simpa using mem_coarsenGrading_fullGradedPiece_iff (f := id) (k := q) (c := c)

/-- The chain `X^m x = ∏_b X_b ^ m b · x` of the full complex has degree `gr(x) - 2 ∑_b m b`. -/
theorem single_monomial_mem_fullGradedPiece (x : H.Generator) (m : Basepoint →₀ ℕ) :
    Finsupp.single x (monomial m 1 : MvPolynomial Basepoint R) ∈
      H.fullGradedPiece R gr (gr x - 2 * (m.degree : ℚ)) :=
  Submodule.subset_span ⟨⟨x, m⟩, rfl, by simp⟩

/-- **A homogeneous polynomial of degree `d` lowers the degree of the full complex by `2 d`**: each
of its monomials `X^m` has `∑_b m b = d`. -/
theorem smul_mem_fullGradedPiece_of_isHomogeneous {p : MvPolynomial Basepoint R} {d : ℕ}
    (hp : p.IsHomogeneous d) {q : ℚ} {c : H.Generator →₀ MvPolynomial Basepoint R}
    (hc : c ∈ H.fullGradedPiece R gr q) : p • c ∈ H.fullGradedPiece R gr (q - 2 * d) := by
  classical
  rw [mem_fullGradedPiece_iff] at hc ⊢
  intro x m hm
  rw [Finsupp.smul_apply, smul_eq_mul, coeff_mul] at hm
  -- A nonzero coefficient of `p * c x` at `m` comes from `m = a + b` with `a` a monomial of `p`,
  -- of degree `d`, and `b` a monomial of `c x`.
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hab
  have ha : a.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (left_ne_zero_of_mul hne)
  rw [← hab, map_add, ha, ← hc x b (right_ne_zero_of_mul hne), Nat.cast_add]
  ring

/-- **The monomial `X^m` lowers the degree of the full complex by `2 ∑_b m b`.** -/
theorem monomial_smul_mem_fullGradedPiece (m : Basepoint →₀ ℕ) {q : ℚ}
    {c : H.Generator →₀ MvPolynomial Basepoint R} (hc : c ∈ H.fullGradedPiece R gr q) :
    (monomial m 1 : MvPolynomial Basepoint R) • c ∈
      H.fullGradedPiece R gr (q - 2 * (m.degree : ℚ)) :=
  smul_mem_fullGradedPiece_of_isHomogeneous (isHomogeneous_monomial 1 rfl) hc

/-- **Each variable `X_b` lowers the degree of the full complex by two.** -/
theorem X_smul_mem_fullGradedPiece (b : Basepoint) {q : ℚ}
    {c : H.Generator →₀ MvPolynomial Basepoint R} (hc : c ∈ H.fullGradedPiece R gr q) :
    (X b : MvPolynomial Basepoint R) • c ∈ H.fullGradedPiece R gr (q - 2) := by
  have h := monomial_smul_mem_fullGradedPiece (Finsupp.single b 1) hc
  rwa [← X_pow_eq_monomial, pow_one, Finsupp.degree_single, Nat.cast_one, mul_one] at h

/-- **Each variable `X_b` lowers the degree of the full complex by two after coarsening** along an
additive map `f`, for instance modulo a subgroup of `ℚ`. -/
theorem X_smul_mem_coarsenGrading_fullGradedPiece {κ : Type*} [AddMonoid κ] (f : ℚ →+ κ)
    (b : Basepoint) {k : κ} {c : H.Generator →₀ MvPolynomial Basepoint R}
    (hc : c ∈ coarsenGrading (H.fullGradedPiece R gr) f k) :
    (X b : MvPolynomial Basepoint R) • c ∈
      coarsenGrading (H.fullGradedPiece R gr) f (k + f (-2)) :=
  smul_mem_coarsenGrading (fun _ _ hc => by
    rw [← sub_eq_add_neg]
    exact X_smul_mem_fullGradedPiece b hc) f hc

/-- **Setting every variable to `U` has degree `0`**: it maps the degree-`q` piece of the full
complex to the degree-`q` piece of `CF⁻`, since it sends `X^m x` to `U ^ (∑_b m b) x`. -/
theorem isHomogeneous_mapRange_aeval_X_fullGradedPiece :
    LinearMap.IsHomogeneous
      (Finsupp.mapRange.linearMap
        (aeval fun _ : Basepoint => (Polynomial.X : Polynomial R)).toLinearMap)
      (H.fullGradedPiece R gr) (H.minusGradedPiece R gr) 0 := by
  refine LinearMap.isHomogeneous_span_iff.2 ?_
  rintro q _ ⟨⟨x, m⟩, hm, rfl⟩
  have haeval : aeval (fun _ : Basepoint => (Polynomial.X : Polynomial R))
      (monomial m (1 : R)) = Polynomial.X ^ m.degree := by
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_apply]
  rw [Set.mem_ofPred_eq] at hm
  rw [add_zero, ← hm]
  simpa [haeval] using single_X_pow_mem_minusGradedPiece (H := H) (gr := gr) x m.degree

/-- **Setting every variable to `0` has degree `0`**: taking constant coefficients maps the
degree-`q` piece of the full complex to the degree-`q` piece of `CF̂`. -/
theorem isHomogeneous_mapRange_constantCoeff_fullGradedPiece :
    LinearMap.IsHomogeneous (Finsupp.mapRange.linearMap (lcoeff R 0))
      (H.fullGradedPiece R gr) (H.hatGrading R gr).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [mem_fullGradedPiece_iff] at hc
  rw [add_zero, InternalGrading.mem_finsupp_piece_iff]
  intro x hx
  simpa using hc x 0 (by simpa using hx)

/-- **Setting every variable to `U` preserves the degree**: it maps the degree-`q` piece of the
full complex to the degree-`q` piece of `CF⁻`. -/
theorem mapRange_aeval_X_mem_minusGradedPiece {q : ℚ}
    {c : H.Generator →₀ MvPolynomial Basepoint R} (hc : c ∈ H.fullGradedPiece R gr q) :
    Finsupp.mapRange (aeval fun _ => (Polynomial.X : Polynomial R)) (map_zero _) c ∈
      H.minusGradedPiece R gr q := by
  simpa using isHomogeneous_mapRange_aeval_X_fullGradedPiece.map_mem hc

/-- **Setting every variable to `0` preserves the degree**: taking constant coefficients maps the
degree-`q` piece of the full complex to the degree-`q` piece of `CF̂`. -/
theorem mapRange_constantCoeff_mem_hatGrading_piece_of_mem_fullGradedPiece {q : ℚ}
    {c : H.Generator →₀ MvPolynomial Basepoint R} (hc : c ∈ H.fullGradedPiece R gr q) :
    Finsupp.mapRange constantCoeff (map_zero _) c ∈ (H.hatGrading R gr).piece q := by
  simpa [constantCoeff_eq] using
    isHomogeneous_mapRange_constantCoeff_fullGradedPiece.map_mem hc

/-- **Changing the coefficient ring preserves the degree**: applying a ring homomorphism `f` to
the coefficients of the polynomials of a chain maps the degree-`q` piece of the full complex over
`R` to the degree-`q` piece of the full complex over `S`, since it can only remove terms `X^m x`. -/
theorem mapRange_map_mem_fullGradedPiece {S : Type*} [CommRing S] (f : R →+* S) {q : ℚ}
    {c : H.Generator →₀ MvPolynomial Basepoint R} (hc : c ∈ H.fullGradedPiece R gr q) :
    Finsupp.mapRange (map f) (map_zero _) c ∈ H.fullGradedPiece S gr q := by
  rw [mem_fullGradedPiece_iff] at hc ⊢
  intro x m hm
  rw [Finsupp.mapRange_apply, coeff_map] at hm
  exact hc x m fun h => hm (by rw [h, map_zero])

/-- **A homogeneous polynomial of degree `k` lowers the degree of the homology of the full complex
by `2 k`**, for any homogeneous square-zero differential `d` linear over the polynomial ring. -/
theorem smul_mem_fullGrading_homology_piece_of_isHomogeneous {r : ℚ}
    {d : (H.Generator →₀ MvPolynomial Basepoint R) →ₗ[MvPolynomial Basepoint R]
      H.Generator →₀ MvPolynomial Basepoint R}
    (hhom : LinearMap.IsHomogeneous d (H.fullGrading R gr).piece (H.fullGrading R gr).piece r)
    (hd : d ∘ₗ d = 0) {p : MvPolynomial Basepoint R} {k : ℕ} (hp : p.IsHomogeneous k) {q : ℚ}
    {y : d.homology hd} (hy : y ∈ ((H.fullGrading R gr).homology hhom hd).piece q) :
    p • y ∈ ((H.fullGrading R gr).homology hhom hd).piece (q - 2 * k) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  rw [fullGrading_piece] at hc ⊢
  rw [← sub_eq_add_neg]
  exact smul_mem_fullGradedPiece_of_isHomogeneous hp hc

/-- **Each variable `X_b` lowers the degree of the homology of the full complex by two**, for any
homogeneous square-zero differential `d` linear over the polynomial ring. -/
theorem X_smul_mem_fullGrading_homology_piece {r : ℚ}
    {d : (H.Generator →₀ MvPolynomial Basepoint R) →ₗ[MvPolynomial Basepoint R]
      H.Generator →₀ MvPolynomial Basepoint R}
    (hhom : LinearMap.IsHomogeneous d (H.fullGrading R gr).piece (H.fullGrading R gr).piece r)
    (hd : d ∘ₗ d = 0) (b : Basepoint) {q : ℚ} {y : d.homology hd}
    (hy : y ∈ ((H.fullGrading R gr).homology hhom hd).piece q) :
    (X b : MvPolynomial Basepoint R) • y ∈
      ((H.fullGrading R gr).homology hhom hd).piece (q - 2) := by
  simpa using smul_mem_fullGrading_homology_piece_of_isHomogeneous hhom hd
    (isHomogeneous_X R b) hy

/-! ### Any coefficients and any matrix

As for the singly pointed flavors (`TauCeti.LowDimTopology.Heegaard.Grading`), the degree of a
differential of the full complex depends only on which of its matrix coefficients vanish. So it is
proved here for any linear map, and the full differential over `𝔽₂` below and the signed full
differential over `ℤ` (`TauCeti.LowDimTopology.Heegaard.Knot.Full.Signed.Grading`) are instances.
-/

/-- **A differential of the full complex of degree `-1` modulo `Λ`.** A linear map of the full
complex over `R` whose matrix coefficient from `x` to `y` involves the monomial `X^m` only when
`gr(x) - gr(y) ≡ 1 - 2 ∑_b m b (mod Λ)` has degree `-1` modulo `Λ`. -/
theorem isHomogeneous_full_of_coeff_apply_single_ne_zero {Λ : AddSubgroup ℚ}
    {d : (H.Generator →₀ MvPolynomial Basepoint R) →ₗ[MvPolynomial Basepoint R]
      H.Generator →₀ MvPolynomial Basepoint R}
    (hd : ∀ x y (m : Basepoint →₀ ℕ), (d (Finsupp.single x 1) y).coeff m ≠ 0 →
      ((gr x - gr y : ℚ) : ℚ ⧸ Λ) = ((1 - 2 * (m.degree : ℚ) : ℚ) : ℚ ⧸ Λ)) :
    LinearMap.IsHomogeneous d
      (coarsenGrading (H.fullGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.fullGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) := by
  classical
  -- Check the degree on the basis `X^m x` of the full complex, which spans its pieces.
  refine LinearMap.isHomogeneous_coarsenGrading_span_iff.2 ?_
  rintro ⟨x, m⟩
  rw [mem_coarsenGrading_fullGradedPiece_iff]
  intro y p hp
  simp only [Finsupp.coe_basis, coe_basisMonomials] at hp
  rw [d.apply_single_apply_eq_mul, RingHom.id_apply, coeff_monomial_mul', one_mul] at hp
  split_ifs at hp with hle
  · -- The term `X^e y` of `d x` sends `X^m x` to `X^(m + e) y`.
    obtain ⟨e, rfl⟩ := exists_add_of_le hle
    rw [add_tsub_cancel_left] at hp
    exact QuotientAddGroup.mk'_eq_mk'_add_of_coe_sub_eq (hd x y e hp)
      (by push_cast [map_add]; ring)
  · exact absurd rfl hp

end ChainGrading

section Differential

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ} {gr : H.Generator → ℚ} {Λ : AddSubgroup ℚ} {x y : H.Generator}

namespace IsMaslovGradingMod

/-- **The full differential lowers a Maslov grading modulo `Λ` by one.** A term `X^m y` of the
full differential of `x` has `gr(x) - gr(y) ≡ 1 - 2 ∑_b m b (mod Λ)`. -/
theorem coe_sub_eq_one_sub_two_mul_of_coeff_fullCoefficient_ne_zero
    (h : H.IsMaslovGradingMod Λ χ gr) {m : Basepoint →₀ ℕ}
    (hc : (H.fullCoefficient χ x y).coeff m ≠ 0) :
    ((gr x - gr y : ℚ) : ℚ ⧸ Λ) = ((1 - 2 * (m.degree : ℚ) : ℚ) : ℚ ⧸ Λ) := by
  obtain ⟨D, hD, hm⟩ := exists_mem_minusDomains_of_coeff_fullCoefficient_ne_zero hc
  obtain ⟨hD, -, hμ⟩ := mem_minusDomains_iff.mp hD
  rw [h.coe_sub_eq hD, hμ, Finsupp.degree_eq_sum]
  simp only [hm, Int.cast_natCast, ← Nat.cast_sum]

/-- **The full differential has degree `-1` modulo `Λ`** for a Maslov grading modulo `Λ`. -/
theorem isHomogeneous_fullDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.fullDifferential χ)
      (coarsenGrading (H.fullGradedPiece (ZMod 2) gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.fullGradedPiece (ZMod 2) gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_full_of_coeff_apply_single_ne_zero fun x y _ hm => by
    rw [fullDifferential_single_apply, one_mul] at hm
    exact h.coe_sub_eq_one_sub_two_mul_of_coeff_fullCoefficient_ne_zero hm

end IsMaslovGradingMod

namespace IsMaslovGrading

/-- **The full differential lowers a Maslov grading by one.** A term `X^m y` of the full
differential of `x` has `gr(x) - gr(y) = 1 - 2 ∑_b m b`. -/
theorem sub_eq_one_sub_two_mul_of_coeff_fullCoefficient_ne_zero (h : H.IsMaslovGrading χ gr)
    {m : Basepoint →₀ ℕ} (hc : (H.fullCoefficient χ x y).coeff m ≠ 0) :
    gr x - gr y = 1 - 2 * (m.degree : ℚ) :=
  QuotientAddGroup.mk'_bot_injective
    ((h.isMaslovGradingMod ⊥).coe_sub_eq_one_sub_two_mul_of_coeff_fullCoefficient_ne_zero hc)

/-- **The full differential has degree `-1`** for a Maslov grading: it sends the degree-`q` piece
of the full complex into the degree-`(q - 1)` piece. -/
theorem isHomogeneous_fullDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.fullDifferential χ) (H.fullGradedPiece (ZMod 2) gr)
      (H.fullGradedPiece (ZMod 2) gr) (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_fullDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

end IsMaslovGrading

end Differential

end HeegaardRegionSystem

end TauCeti
