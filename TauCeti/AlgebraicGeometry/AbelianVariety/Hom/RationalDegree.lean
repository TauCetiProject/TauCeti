/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
import Mathlib.Algebra.Module.LocalizedModule.Int
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.LineBundle
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Equivariant
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Ample
import TauCeti.LinearAlgebra.Multilinear.QuadraticMap
import TauCeti.RingTheory.MvPolynomial.Evaluation.IntegerLattice
import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# The degree of homomorphisms with rational coefficients

The degree `deg f` of a homomorphism `f : A ⟶ B` of abelian varieties (the rank of `f` if it is an
isogeny, and zero otherwise) extends to homomorphisms with rational coefficients
`q ∈ Hom⁰(A, B) = ℚ ⊗ Hom(A, B)`: if `n • q` is the image of an integral homomorphism `g` for a
nonzero integer `n`, then `deg q = deg g / deg [n]`, where `[n]` is multiplication by `n` on `A`.
Since `deg [n] = n ^ (2 dim A)` (`AbelianVariety.deg_mulBy_of_dim_eq`), this is the classical
formula `deg q = deg (n q) / n ^ (2 dim A)`; the definition uses `deg [n]` itself, which is nonzero
because `[n]` is an isogeny. The value does not depend on the choice of `n` and `g`, because the
degree is multiplicative and `Hom(A, B)` embeds into `Hom⁰(A, B)`.

The rational degree `CoefficientHom.degRat` restricts to the degree on integral homomorphisms,
scales by `deg [n]` under multiplication by an integer `n`, is unchanged by negation and by
extension of the ground field, and is multiplicative on composites `A ⟶ B ⟶ C` with
`dim B ≤ dim A`. On the rational endomorphism algebra `End⁰(A)` it is a
multiplicative map `AbelianVariety.End.degRat A : End⁰(A) →* ℚ` whose nonzero values are exactly
its values on units: an element of `End⁰(A)` is a unit if and only if its degree is nonzero. The
degree is preserved by the isomorphism `End⁰(A) ≃ End⁰(B)` induced by an isogeny `A ⟶ B`
(`IsIsogeny.degRat_end0AlgEquiv`).

## The degree is a homogeneous polynomial function

Let `A` have dimension `g`. For every finite family `q₁, …, q_n` in `Hom⁰(A, B)`, the degree of
`x₁ q₁ + ⋯ + x_n q_n` is given by a homogeneous polynomial of degree `2g` in the rational numbers
`xₖ`, with rational coefficients (`CoefficientHom.exists_isHomogeneous_eval_eq_degRat`). The same
holds on `End⁰(A)` (`End.exists_isHomogeneous_eval_eq_degRat`), and for the integral combinations
of a finite family in `Hom(A, B)` (`exists_isHomogeneous_eval_eq_deg`). The polynomial is unique,
since a polynomial over `ℚ` is determined by its values at the integral points
(`TauCeti.latticeEval_injective`). Because the degree is multiplicative, a polynomial which
computes it on the integral combinations of a family in `Hom(A, B)` also computes it on the
rational ones (`CoefficientHom.eval_eq_degRat_sum_smul_ofHom`).

If `B` does not have dimension `g`, no homomorphism `A ⟶ B` is an isogeny and the degree is zero.
Otherwise let `c` be a symmetric ample class on `B`. By the theorem of the cube, `f ↦ f^* c` is a
quadratic map on `Hom(A, B)`, and the intersection number of `g` classes on `A` is multilinear. So
on the integral combinations of a finite family the self-intersection number `((f^* c)^g)` is a
homogeneous polynomial of degree `2g` with integer coefficients. By the projection formula it
equals `deg f · (c^g)`, and `(c^g) > 0` because `c` is ample. Rational homomorphisms and
coordinates follow by clearing denominators. This uses that the degree is multiplicative and that
`deg [n]` is nonzero for `n ≠ 0`, but not the value of `deg [n]`.

Milne deduces the statement from the formula for `deg [n]` and from polynomiality on lines, by his
Lemma 10.12, whose homogeneous form is
`TauCeti.exists_isHomogeneous_forall_eval_eq_of_line_of_smul_eq_pow_mul`. The quadratic map
`f ↦ f^* c` gives the polynomial in all coordinates at once.

## References

* J. S. Milne, [*Abelian Varieties*, course notes, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52),
  for the degree on `End⁰(A)`, and Proposition 10.13 there, for its polynomiality.
* J. S. Milne, [*Abelian Varieties*, §8](https://www.jmilne.org/math/xnotes/AVs.pdf#page=12),
  Theorem 8.2, for `deg [n] = n ^ (2 dim A)`.
* D. Mumford, *Abelian Varieties*, §19, Theorem 2, for the polynomiality of the degree.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

open scoped Hom

open LineBundleClass in
/-- **The degree is a homogeneous polynomial function on `Hom(A, B)`.** If `A` has dimension `g`,
then for every finite family `f` of homomorphisms `A ⟶ B` there is a homogeneous polynomial `P` of
degree `2g` with rational coefficients such that `deg (∑ₖ xₖ fₖ) = P(x)` for all integers `xₖ`,
where the group of homomorphisms is written multiplicatively in the statement. -/
theorem exists_isHomogeneous_eval_eq_deg {g : ℕ} {κ : Type*} [Fintype κ] (hg : A.dim = g)
    (f : κ → (A ⟶ B)) :
    ∃ P : MvPolynomial κ ℚ, P.IsHomogeneous (2 * g) ∧
      ∀ x : κ → ℤ, P.eval (fun k ↦ (x k : ℚ)) = deg (∏ k, f k ^ x k) := by
  by_cases hB : B.dim = g
  swap
  · refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun x ↦ ?_⟩
    rw [(deg_eq_zero_iff _).2 fun h : IsIsogeny _ ↦ hB (h.dim_eq.symm.trans hg), map_zero,
      Nat.cast_zero]
  obtain ⟨c, hample, hsym⟩ := B.exists_isAmple_and_pullback_inv_eq
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : IsProper (B.toScheme ↘ Spec (.of K)) := B.isProper
  have hcard : (Fintype.card (Fin g) : WithBot ℕ∞) = g := by rw [Fintype.card_fin]
  have hpos : 0 < eulerIntersectionNumber K fun _ : Fin g ↦ c :=
    hample.eulerIntersectionNumber_pos K (hB.trans hcard.symm)
  -- The self-intersection number of `(∏ₖ fₖ ^ xₖ)^* c` is a polynomial in `x`.
  obtain ⟨P, hP, hPx⟩ := (eulerIntersectionForm K (hg.trans hcard.symm).le)
    |>.exists_isHomogeneous_eval_eq_apply_quadraticMap
      (fun _ : Fin g ↦ pullbackQuadraticMap A hsym) fun _ k ↦ .ofMul (f k)
  rw [Fintype.card_fin] at hP
  refine ⟨.C (eulerIntersectionNumber K fun _ : Fin g ↦ c : ℚ)⁻¹ * P.map (Int.castRingHom ℚ),
    (hP.map _).C_mul _, fun x ↦ ?_⟩
  -- By the projection formula it is `deg (∏ₖ fₖ ^ xₖ)` times the self-intersection number of `c`.
  have h := hPx x
  simp only [← ofMul_zpow, ← ofMul_prod, pullbackQuadraticMap_apply, eulerIntersectionForm_apply,
    toMul_ofMul] at h
  rw [eulerIntersectionNumber_pullback_toSchemeHom _ (hg.trans hcard.symm).le
    (hB.trans hcard.symm).le] at h
  have hx : (P.map (Int.castRingHom ℚ)).eval (fun k ↦ (x k : ℚ)) = (P.eval x : ℤ) :=
    (MvPolynomial.map_eval (Int.castRingHom ℚ) x P).symm
  have hne : (eulerIntersectionNumber K fun _ : Fin g ↦ c : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp [hx, h, field]

namespace CoefficientHom

/-- If `m • q` and `n • q` are the images of integral homomorphisms `f` and `g`, then
`deg f · deg [n] = deg g · deg [m]`. -/
private lemma deg_mul_deg_mulBy_eq {q : CoefficientHom ℚ A B} {m n : ℤ} {f g : A ⟶ B}
    (hf : m • q = ofHom ℚ f) (hg : n • q = ofHom ℚ g) :
    deg f * deg (mulBy A n) = deg g * deg (mulBy A m) := by
  have h : f ^ n = g ^ m := ofHom_injective <| by
    rw [ofHom_zpow, ofHom_zpow, ← hf, ← hg, smul_comm]
  simpa only [deg_zpow, mul_comm] using congrArg deg h

/-- The degree of a homomorphism `q` of abelian varieties with rational coefficients. If `n • q`
is the image of an integral homomorphism `g` for a nonzero integer `n`, it is `deg g / deg [n]`,
where `[n]` is multiplication by `n` on the source (`degRat_eq_of_zsmul_eq_ofHom`); this does not
depend on the choice of `n` and `g`. It extends the degree of integral homomorphisms
(`degRat_ofHom`). As `deg [n] = n ^ (2 dim A)`, it is the classical `deg (n q) / n ^ (2 dim A)`. -/
noncomputable def degRat (q : CoefficientHom ℚ A B) : ℚ :=
  (deg (exists_zsmul_eq_ofHom q).choose_spec.choose : ℚ) /
    deg (mulBy A (exists_zsmul_eq_ofHom q).choose)

/-- The rational degree of `q` is `deg g / deg [n]` whenever `n • q` is the image of the integral
homomorphism `g` for a nonzero integer `n`. -/
theorem degRat_eq_of_zsmul_eq_ofHom {q : CoefficientHom ℚ A B} {n : ℤ} {g : A ⟶ B} (hn : n ≠ 0)
    (hg : n • q = ofHom ℚ g) : degRat q = deg g / deg (mulBy A n) := by
  obtain ⟨hm, hf⟩ := (exists_zsmul_eq_ofHom q).choose_spec.choose_spec
  rw [degRat, div_eq_div_iff (Nat.cast_ne_zero.mpr (deg_pos (isIsogeny_mulBy A hm)).ne')
    (Nat.cast_ne_zero.mpr (deg_pos (isIsogeny_mulBy A hn)).ne')]
  exact_mod_cast deg_mul_deg_mulBy_eq hf hg

/-- The rational degree of an integral homomorphism is its degree. -/
@[simp]
theorem degRat_ofHom (f : A ⟶ B) : degRat (ofHom ℚ f) = deg f := by
  rw [degRat_eq_of_zsmul_eq_ofHom one_ne_zero (one_smul ℤ _), mulBy_one,
    deg_eq_one_of_isIso (𝟙 A), Nat.cast_one, div_one]

/-- The coefficient identity has rational degree one. -/
@[simp]
theorem degRat_id (A : AbelianVariety K) : degRat (id ℚ A) = 1 := by
  rw [← ofHom_id, degRat_ofHom, deg_eq_one_of_isIso (𝟙 A), Nat.cast_one]

/-- The zero rational homomorphism has the degree of the zero homomorphism `1 : A ⟶ B` of the
pointwise group law. -/
@[simp]
theorem degRat_zero (A B : AbelianVariety K) :
    degRat (0 : CoefficientHom ℚ A B) = deg (1 : A ⟶ B) := by
  rw [← ofHom_one, degRat_ofHom]

/-- The rational degree is nonnegative. -/
theorem degRat_nonneg (q : CoefficientHom ℚ A B) : 0 ≤ degRat q := by
  rw [degRat]
  positivity

/-- Multiplying by an integer `n` multiplies the rational degree by the degree of `[n]`. -/
@[simp]
theorem degRat_zsmul (n : ℤ) (q : CoefficientHom ℚ A B) :
    degRat (n • q) = deg (mulBy A n) * degRat q := by
  obtain ⟨m, f, hm, hf⟩ := exists_zsmul_eq_ofHom q
  have h : m • n • q = ofHom ℚ (f ^ n) := by rw [smul_comm, hf, ofHom_zpow]
  rw [degRat_eq_of_zsmul_eq_ofHom hm h, degRat_eq_of_zsmul_eq_ofHom hm hf, deg_zpow, Nat.cast_mul,
    mul_div_assoc]

/-- Negation does not change the rational degree, since multiplication by `-1` is an
isomorphism. -/
@[simp]
theorem degRat_neg (q : CoefficientHom ℚ A B) : degRat (-q) = degRat q := by
  have := isIso_mulBy_neg_one A
  rw [← neg_one_zsmul, degRat_zsmul, deg_eq_one_of_isIso, Nat.cast_one, one_mul]

/-- The rational degree is multiplicative on a composite `A ⟶ B ⟶ C` whose middle variety has
dimension at most that of the source, in particular on composites of homomorphisms between
abelian varieties of equal dimension. -/
theorem degRat_comp (q : CoefficientHom ℚ A B) (r : CoefficientHom ℚ B C) (hdim : B.dim ≤ A.dim) :
    degRat (comp q r) = degRat q * degRat r := by
  obtain ⟨m, f, hm, hf⟩ := exists_zsmul_eq_ofHom q
  obtain ⟨n, g, hn, hg⟩ := exists_zsmul_eq_ofHom r
  have h : (m * n) • comp q r = ofHom ℚ (f ≫ g) := by
    rw [← comp_ofHom, ← hf, ← hg]
    simp only [map_zsmul, LinearMap.smul_apply, smul_smul, mul_comm n m]
  rw [degRat_eq_of_zsmul_eq_ofHom (mul_ne_zero hm hn) h, degRat_eq_of_zsmul_eq_ofHom hm hf,
    degRat_eq_of_zsmul_eq_ofHom hn hg, deg_comp f g hdim, deg_mulBy_mul]
  by_cases hfi : IsIsogeny f
  · rw [hfi.deg_mulBy_eq n]
    push_cast
    exact mul_div_mul_comm _ _ _ _
  · simp [(deg_eq_zero_iff f).mpr hfi]

/-- The rational degree is unchanged by any extension of the ground field. -/
@[simp]
theorem degRat_baseChange (q : CoefficientHom ℚ A B) (L : Type u) [Field L] [Algebra K L] :
    degRat (baseChange L q) = degRat q := by
  obtain ⟨n, g, hn, hg⟩ := exists_zsmul_eq_ofHom q
  have h : n • baseChange L q = ofHom ℚ (Hom.baseChange g L) := by
    rw [← map_zsmul, hg, baseChange_ofHom]
  rw [degRat_eq_of_zsmul_eq_ofHom hn h, degRat_eq_of_zsmul_eq_ofHom hn hg, deg_baseChange,
    ← baseChange_mulBy, deg_baseChange]

section Polynomial

open scoped nonZeroDivisors

variable {g : ℕ} {κ : Type*} [Fintype κ]

/-- If a polynomial `P` computes the degree on the integral combinations of the homomorphisms
`fₖ`, then `P (n x) = deg [n] · P(x)` for all integers `n` and all rational points `x`: both sides
are polynomials in `x`, and they agree at the integral points because the degree is
multiplicative. -/
private theorem eval_intCast_smul_eq {P : MvPolynomial κ ℚ} {f : κ → (A ⟶ B)}
    (hP : ∀ x : κ → ℤ, P.eval (fun k ↦ (x k : ℚ)) = deg (∏ k, f k ^ x k)) (n : ℤ) (x : κ → ℚ) :
    P.eval ((n : ℚ) • x) = deg (mulBy A n) * P.eval x := by
  have he (y : κ → ℚ) : (P.rescale fun _ ↦ (n : ℚ)).eval y = P.eval ((n : ℚ) • y) := by
    simp [MvPolynomial.eval_rescale, Pi.smul_def]
  suffices h : P.rescale (fun _ ↦ (n : ℚ)) = .C (deg (mulBy A n) : ℚ) * P by
    rw [← he, h, map_mul, MvPolynomial.eval_C]
  refine latticeEval_injective (funext fun m ↦ ?_)
  have hnm : (n : ℚ) • (fun k ↦ (m k : ℚ)) = fun k ↦ ((n * m k : ℤ) : ℚ) := by
    ext k
    simp
  rw [latticeEval_apply, latticeEval_apply, he, hnm, hP, map_mul, MvPolynomial.eval_C, hP]
  simp [zpow_mul', Finset.prod_zpow]

/-- A polynomial which computes the degree on the integral combinations of the homomorphisms `fₖ`
computes the rational degree on their rational combinations. -/
theorem eval_eq_degRat_sum_smul_ofHom {P : MvPolynomial κ ℚ} {f : κ → (A ⟶ B)}
    (hP : ∀ x : κ → ℤ, P.eval (fun k ↦ (x k : ℚ)) = deg (∏ k, f k ^ x k)) (x : κ → ℚ) :
    P.eval x = degRat (∑ k, x k • ofHom ℚ (f k)) := by
  -- Clear the denominators of the coordinates: `D xₖ` is an integer `mₖ`.
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ x
  choose m hm using hD
  replace hm (k : κ) : (m k : ℚ) = (D : ℤ) * x k := by simpa using hm k
  have hdeg : (deg (mulBy A D) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (deg_pos (isIsogeny_mulBy A (nonZeroDivisors.ne_zero D.property))).ne'
  have hsum : (D : ℤ) • ∑ k, x k • ofHom ℚ (f k) = ofHom ℚ (∏ k, f k ^ m k) := by
    simp only [ofHom_finset_prod, ofHom_zpow, Finset.smul_sum, ← Int.cast_smul_eq_zsmul ℚ,
      smul_smul, hm]
  refine mul_left_cancel₀ hdeg ?_
  rw [← eval_intCast_smul_eq hP, ← degRat_zsmul, hsum, degRat_ofHom, ← hP]
  congr 2
  ext k
  simp [hm]

/-- **The degree is a homogeneous polynomial function on `Hom⁰(A, B)`.** If `A` has dimension `g`,
then for every finite family `q` of homomorphisms `A ⟶ B` with rational coefficients there is a
homogeneous polynomial `P` of degree `2g` with rational coefficients such that
`deg (∑ₖ xₖ qₖ) = P(x)` for all rational numbers `xₖ`. -/
theorem exists_isHomogeneous_eval_eq_degRat (hg : A.dim = g) (q : κ → CoefficientHom ℚ A B) :
    ∃ P : MvPolynomial κ ℚ, P.IsHomogeneous (2 * g) ∧
      ∀ x : κ → ℚ, P.eval x = degRat (∑ k, x k • q k) := by
  -- Clear the denominators of the `qₖ`: `N • qₖ` is the image of an integral homomorphism `fₖ`.
  obtain ⟨N, hN⟩ := IsLocalizedModule.exist_integer_multiples_of_finite ℤ⁰
    (TensorProduct.mk ℤ ℚ (Additive (A ⟶ B)) 1) q
  choose f hf using hN
  replace hf (k : κ) : (N : ℤ) • q k = ofHom ℚ (f k).toMul := by
    simpa [ofHom_def, Submonoid.smul_def] using (hf k).symm
  have hdeg : (deg (mulBy A N) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (deg_pos (isIsogeny_mulBy A (nonZeroDivisors.ne_zero N.property))).ne'
  obtain ⟨P, hP, hPx⟩ := exists_isHomogeneous_eval_eq_deg hg fun k ↦ (f k).toMul
  refine ⟨.C (deg (mulBy A N) : ℚ)⁻¹ * P, hP.C_mul _, fun x ↦ ?_⟩
  have hsum : (N : ℤ) • ∑ k, x k • q k = ∑ k, x k • ofHom ℚ (f k).toMul := by
    simp only [← hf, Finset.smul_sum, smul_comm (N : ℤ)]
  rw [map_mul, MvPolynomial.eval_C, inv_mul_eq_iff_eq_mul₀ hdeg, ← degRat_zsmul, hsum,
    eval_eq_degRat_sum_smul_ofHom hPx]

end Polynomial

end CoefficientHom

namespace End

/-- The degree on the rational endomorphism algebra `End⁰(A) = ℚ ⊗ End A`, a multiplicative map
extending the degree of endomorphisms (`End.degRat_one_tmul`). An element of `End⁰(A)` is a unit
exactly when its degree is nonzero (`End.degRat_ne_zero_iff`). -/
noncomputable def degRat (A : AbelianVariety K) : End0 A →* ℚ where
  toFun x := CoefficientHom.degRat ((CoefficientHom.endEquiv ℚ A).symm x)
  map_one' := by rw [CoefficientHom.endEquiv_symm_one, CoefficientHom.degRat_id]
  map_mul' x y := by
    rw [CoefficientHom.endEquiv_symm_mul, CoefficientHom.degRat_comp _ _ le_rfl, mul_comm]

/-- The degree on `End⁰(A)` is the rational degree of the corresponding rational
self-homomorphism. -/
theorem degRat_apply (x : End0 A) :
    degRat A x = CoefficientHom.degRat ((CoefficientHom.endEquiv ℚ A).symm x) :=
  (rfl)

/-- The degree on `End⁰(A)` by clearing denominators: if `n • x` is the image of the integral
endomorphism `g` for a nonzero integer `n`, the degree of `x` is `deg g / deg [n]`. -/
theorem degRat_eq_of_zsmul_eq {x : End0 A} {n : ℤ} {g : A ⟶ A} (hn : n ≠ 0)
    (hg : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom g = n • x) : degRat A x = deg g / deg (mulBy A n) := by
  rw [degRat_apply, CoefficientHom.degRat_eq_of_zsmul_eq_ofHom hn
    (CoefficientHom.one_tmul_ofHom_eq_zsmul_iff.mp hg)]

/-- The degree on `End⁰(A)` is nonnegative. -/
theorem degRat_nonneg (x : End0 A) : 0 ≤ degRat A x := by
  rw [degRat_apply]
  exact CoefficientHom.degRat_nonneg _

/-- The degree on `End⁰(A)` extends the degree of endomorphisms. -/
@[simp]
theorem degRat_one_tmul (f : End A) : degRat A (1 ⊗ₜ f) = deg f.toHom := by
  rw [degRat_apply, ← End.ofHom_toHom f, CoefficientHom.endEquiv_symm_one_tmul,
    CoefficientHom.degRat_ofHom, End.toHom_ofHom]

/-- The degree on `End⁰(A)` of an integer `n` is the degree of multiplication by `n`. Together
with multiplicativity this computes the degree of `n • x = n * x`. -/
@[simp]
theorem degRat_intCast (n : ℤ) : degRat A n = deg (mulBy A n) := by
  rw [← zsmul_one, degRat_apply, map_zsmul, CoefficientHom.degRat_zsmul,
    CoefficientHom.endEquiv_symm_one, CoefficientHom.degRat_id, mul_one]

/-- The degree on `End⁰(A)` of the zero endomorphism is zero in positive dimension and one in
dimension zero, where zero is also the identity. -/
@[simp]
theorem degRat_zero (A : AbelianVariety K) : degRat A 0 = if A.dim = 0 then 1 else 0 := by
  simp [degRat_apply]

/-- An element of the rational endomorphism algebra is a unit exactly when its degree is
nonzero. -/
theorem degRat_ne_zero_iff {x : End0 A} : degRat A x ≠ 0 ↔ IsUnit x := by
  obtain ⟨n, g, hn, hg⟩ :=
    CoefficientHom.exists_zsmul_eq_ofHom ((CoefficientHom.endEquiv ℚ A).symm x)
  -- Clearing the denominator `n` turns `x` into the image of the integral endomorphism `g`.
  have hg' := CoefficientHom.one_tmul_ofHom_eq_zsmul_iff.mpr hg
  let u : ℚˣ := Units.mk0 n (Int.cast_ne_zero.mpr hn)
  have hx : u • x = Algebra.TensorProduct.includeRight (End.ofHom g) := by
    rw [Algebra.TensorProduct.includeRight_apply, hg', Units.smul_def, Units.val_mk0,
      Int.cast_smul_eq_zsmul]
  rw [← isUnit_smul_iff u x, hx, isUnit_includeRight_iff_isIso_coefficientFunctor_map,
    isIso_rat_coefficientFunctor_map_iff_isIsogeny, degRat_eq_of_zsmul_eq hn hg']
  simp [(deg_pos (isIsogeny_mulBy A hn)).ne']

/-- An element of the rational endomorphism algebra has degree zero exactly when it is not a
unit. -/
@[simp]
theorem degRat_eq_zero_iff {x : End0 A} : degRat A x = 0 ↔ ¬IsUnit x := by
  rw [← degRat_ne_zero_iff, not_not]

/-- Negation does not change the degree on `End⁰(A)`. -/
@[simp]
theorem degRat_neg (x : End0 A) : degRat A (-x) = degRat A x := by
  rw [degRat_apply, degRat_apply, map_neg, CoefficientHom.degRat_neg]

/-- The degree on `End⁰(A)` is unchanged by any extension `L` of the ground field, along the map
`End⁰(A) → End⁰(A_L)` induced by base change of endomorphisms
(`AbelianVariety.tensorEndBaseChange`). -/
@[simp]
theorem degRat_baseChange (x : End0 A) (L : Type u) [Field L] [Algebra K L] :
    degRat (A.baseChange L) (tensorEndBaseChange ℚ A L x) = degRat A x := by
  obtain ⟨q, rfl⟩ := (CoefficientHom.endEquiv ℚ A).surjective x
  rw [← CoefficientHom.endEquiv_baseChange, degRat_apply, degRat_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, CoefficientHom.degRat_baseChange]

/-- The isomorphism `End⁰(A) ≃ End⁰(B)` induced by an isogeny `A ⟶ B` preserves the degree. -/
@[simp]
theorem _root_.TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.degRat_end0AlgEquiv {f : A ⟶ B}
    (hf : IsIsogeny f) (x : End0 A) : degRat B (hf.end0AlgEquiv x) = degRat A x := by
  have h := congr(CoefficientHom.degRat
    $(CoefficientHom.intertwines_iff.mp (hf.intertwines_iff_end0AlgEquiv_eq (α := x).mpr rfl)))
  rw [CoefficientHom.degRat_comp _ _ le_rfl, CoefficientHom.degRat_comp _ _ hf.dim_eq.ge,
    CoefficientHom.degRat_ofHom, mul_comm] at h
  rw [degRat_apply, degRat_apply]
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (deg_pos hf).ne') h).symm

/-- **The degree is a homogeneous polynomial function on `End⁰(A)`.** If `A` has dimension `g`, then
for every finite family `e` in the rational endomorphism algebra of `A` there is a homogeneous
polynomial `P` of degree `2g` with rational coefficients such that `deg (∑ₖ xₖ eₖ) = P(x)` for all
rational numbers `xₖ`. -/
theorem exists_isHomogeneous_eval_eq_degRat {g : ℕ} {κ : Type*} [Fintype κ] (hg : A.dim = g)
    (e : κ → End0 A) :
    ∃ P : MvPolynomial κ ℚ, P.IsHomogeneous (2 * g) ∧
      ∀ x : κ → ℚ, P.eval x = degRat A (∑ k, x k • e k) := by
  simpa [degRat_apply] using CoefficientHom.exists_isHomogeneous_eval_eq_degRat hg
    fun k ↦ (CoefficientHom.endEquiv ℚ A).symm (e k)

end End

end TauCeti.AlgebraicGeometry.AbelianVariety
