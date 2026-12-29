/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient

/-!
# The degree of homomorphisms with rational coefficients

The degree `deg f` of a homomorphism `f : A ⟶ B` of abelian varieties (the rank of `f` if it is an
isogeny, and zero otherwise) extends to homomorphisms with rational coefficients
`q ∈ Hom⁰(A, B) = ℚ ⊗ Hom(A, B)`: if `n • q` is the image of an integral homomorphism `g` for a
nonzero integer `n`, then `deg q = deg g / deg [n]`, where `[n]` is multiplication by `n` on `A`.
Since `deg [n] = n ^ (2 dim A)` (Milne, Theorem 8.2), this is the classical formula
`deg q = deg (n q) / n ^ (2 dim A)`; the definition uses `deg [n]` itself, which is nonzero because
`[n]` is an isogeny. The value does not depend on the choice of `n` and `g`, because the degree is
multiplicative and `Hom(A, B)` embeds into `Hom⁰(A, B)`.

The rational degree `CoefficientHom.degRat` restricts to the degree on integral homomorphisms,
scales by `deg [n]` under multiplication by an integer `n`, is unchanged by negation and by
extension of the ground field, and is multiplicative on composites `A ⟶ B ⟶ C` with
`dim B ≤ dim A`. On the rational endomorphism algebra `End⁰(A)` it is a
multiplicative map `AbelianVariety.End.degRat A : End⁰(A) →* ℚ` whose nonzero values are exactly
its values on units: an element of `End⁰(A)` is a unit if and only if its degree is nonzero.

## References

* J. S. Milne, [*Abelian Varieties*, course notes, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52),
  for the degree on `End⁰(A)`.
* J. S. Milne, [*Abelian Varieties*, §8](https://www.jmilne.org/math/xnotes/AVs.pdf#page=12),
  Theorem 8.2, for `deg [n] = n ^ (2 dim A)`.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

open scoped Hom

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
`End⁰(A) → End⁰(A_L)` induced by base change of endomorphisms. -/
@[simp]
theorem degRat_baseChange (x : End0 A) (L : Type u) [Field L] [Algebra K L] :
    degRat (A.baseChange L)
      (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (End.baseChange A L).toIntAlgHom x) =
        degRat A x := by
  obtain ⟨q, rfl⟩ := (CoefficientHom.endEquiv ℚ A).surjective x
  rw [← CoefficientHom.endEquiv_baseChange, degRat_apply, degRat_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, CoefficientHom.degRat_baseChange]

end End

end TauCeti.AlgebraicGeometry.AbelianVariety
