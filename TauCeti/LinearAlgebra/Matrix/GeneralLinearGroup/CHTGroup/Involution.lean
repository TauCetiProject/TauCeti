/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CHTGroup
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Inverse

/-!
# Elements of `𝒢_n` off the identity component: conjugacy and the norm test

An element `(A, m) j` of `𝒢_n(R)` off the identity component is an involution of multiplier `-1`
exactly when `m = 1` and `A` is symmetric
(`TauCeti.CHTGroup.inl_mul_j_sq_eq_one_and_multiplier_eq_neg_one_iff`). Such elements are the
images of complex conjugations under odd polarized Galois representations, and at `p = 2` two
properties of them enter polarized deformation theory. This file proves both.

**Conjugacy.** Conjugation by `(g, a)` replaces the `GL_n`-component `A` by `a⁻¹ g A gᵀ`, and
conjugation by `j` replaces it by `m (A⁻¹)ᵀ`; both preserve whether the bilinear form
`(x, y) ↦ xᵀ A y` is alternating, over every commutative ring
(`TauCeti.CHTGroup.isAlt_toBilin'_left_conj_iff`). Over a field in which every element is a square,
for instance a perfect field of characteristic two, this is the only invariant: for symmetric `A`
and `A'`, the elements `(A, m) j` and `(A', m) j` are conjugate under `GL_n(K)`, and equivalently
under all of `𝒢_n(K)`, exactly when `A` and `A'` are both alternating or both not
(`TauCeti.CHTGroup.exists_inl_conj_eq_iff`, `TauCeti.CHTGroup.isConj_inl_mul_j_iff`). This is the
classification of nondegenerate symmetric bilinear forms over such fields
(`LinearMap.BilinForm.IsSymm.equivalent_of_finrank_eq_of_isAlt_iff`) read through the congruence
action. In particular `(A, m) j` is conjugate to `(1, m) j` exactly when `A` is not alternating
(`TauCeti.CHTGroup.exists_inl_conj_eq_one_mul_j_iff`). Since a nonzero symmetric alternating form
exists only in characteristic two, this dichotomy is a phenomenon of `p = 2`: over a perfect field
of characteristic two and for `n` nonempty, the image of a complex conjugation is conjugate either
to `(1, 1) j` or to `(Ψ, 1) j` for any invertible symmetric alternating `Ψ`, never to both. Thorne
calls a polarized residual representation *strongly residually odd* at a real place when the image
of the complex conjugation there is in the first class.

**The norm test.** For `c = (B, b) j`, the endomorphism `1 + ad(c)` of `Mₙ(R)` is the norm map of
the group `{1, c}` when `c` is an involution, and its image contains the scalar matrix `1` exactly
when `B` is alternating, for symmetric `B` over every commutative ring
(`TauCeti.CHTGroup.one_mem_range_one_add_adjoint_iff`). Indeed `ad(c) X = -B Xᵀ B⁻¹`, so
`X + ad(c) X = 1` says that `B = Z - Zᵀ` with `Z = X B`. In characteristic two the scalars are
invariant, and this decides whether the class of `1` vanishes in the Tate cohomology of `{1, c}`
in degree zero with coefficients `Mₙ(R)`.
Over a field in which every element is a square it therefore detects the class of `c`: `1` lies
outside the image of `1 + ad(c)` exactly when `c` is `GL_n(K)`-conjugate to `(1, b) j`
(`TauCeti.CHTGroup.one_notMem_range_one_add_adjoint_iff`). This is the local computation at a real
place behind the surjectivity of restriction from the Galois cohomology of `F⁺` to the
conjugate-invariant cohomology of `F` with adjoint coefficients.

## Main results

* `TauCeti.CHTGroup.isAlt_toBilin'_left_conj_iff`: alternation of the `GL_n`-component is invariant
  under conjugation, for elements off the identity component.
* `TauCeti.CHTGroup.exists_inl_conj_eq_iff` and `TauCeti.CHTGroup.isConj_inl_mul_j_iff`: over a
  field in which every element is a square, `(A, m) j` and `(A', m) j` with `A`, `A'` symmetric are
  conjugate under `GL_n(K)`, or under `𝒢_n(K)`, exactly when `A` and `A'` have the same alternation
  type.
* `TauCeti.CHTGroup.exists_inl_conj_eq_one_mul_j_iff`: `(A, m) j` is conjugate to `(1, m) j`
  exactly when `A` is not alternating.
* `TauCeti.CHTGroup.one_mem_range_one_add_adjoint_iff`: the image of `1 + ad((B, b) j)` contains
  `1` exactly when `B` is alternating.
* `TauCeti.CHTGroup.one_notMem_range_one_add_adjoint_iff`: over a field in which every element is a
  square, `1` lies outside that image exactly when `(B, b) j` is conjugate to `(1, b) j`.

## References

* J. Thorne, *A 2-adic automorphy lifting theorem for unitary groups over CM fields*, Math. Z. 285
  (2017), Lemmas 2.16–2.17 and Definition 3.3.
* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  arXiv:2502.20645, Remark 5.4.4.
* J. Milnor, D. Husemoller, *Symmetric Bilinear Forms*, Chapter I, §3 (symmetric forms in
  characteristic two).
-/

public section

open Matrix SemidirectProduct

namespace TauCeti

namespace CHTGroup

open GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable {R : Type*} [CommRing R]

/-- Conjugation by an element `(g, a)` of the identity component preserves alternation of the
`GL_n`-component of an element `(A, m) j`. -/
private theorem isAlt_toBilin'_left_inl_conj {A : GL n R}
    (hA : (toBilin' (A : Matrix n n R)).IsAlt) (m : Rˣ) (w : GL n R × Rˣ) :
    (toBilin' ((inl w * (inl (A, m) * j n R) * (inl w)⁻¹).left.1 : Matrix n n R)).IsAlt := by
  rw [inl_mul_inl_mul_j_mul_inv]
  simp only [mul_left, left_inl, right_inl, map_one, left_j, mul_one]
  rw [Units.val_smul, isAlt_toBilin'_units_smul_iff, coe_mul, coe_mul, coe_inverseTranspose,
    inv_inv]
  simpa using isAlt_toBilin'_transpose_mul_mul hA ((w.1 : Matrix n n R)ᵀ)

/-- Conjugation preserves alternation of the `GL_n`-component of an element off the identity
component. -/
private theorem isAlt_toBilin'_left_conj {x : CHTGroup n R} (hx : x.right ≠ 1)
    (hA : (toBilin' (x.left.1 : Matrix n n R)).IsAlt) (z : CHTGroup n R) :
    (toBilin' ((z * x * z⁻¹).left.1 : Matrix n n R)).IsAlt := by
  obtain ⟨⟨A, m⟩, rfl⟩ : ∃ w, x = inl w * j n R :=
    ⟨x.left, (eq_inl_or_eq_inl_mul_j x).resolve_left fun h ↦ hx (by rw [h, right_inl])⟩
  simp only [mul_left, left_inl, right_inl, map_one, left_j, mul_one] at hA
  rcases eq_inl_or_eq_inl_mul_j z with hz | hz
  · rw [hz]
    exact isAlt_toBilin'_left_inl_conj hA _ _
  · -- Conjugating by `j` first replaces `A` by the unit multiple `m (A⁻¹)ᵀ` of its dual form.
    have hdual : (toBilin' ((m • inverseTranspose A : GL n R) : Matrix n n R)).IsAlt := by
      rw [Units.val_smul, isAlt_toBilin'_units_smul_iff, coe_inverseTranspose, coe_units_inv]
      exact isAlt_toBilin'_inv_transpose hA
    have hconj : z * (inl (A, m) * j n R) * z⁻¹ =
        inl z.left * (inl (m • inverseTranspose A, m) * j n R) * (inl z.left)⁻¹ := by
      have hj := j_mul_inl (n := n) (A, m)
      calc z * (inl (A, m) * j n R) * z⁻¹
          = inl z.left * (j n R * inl (A, m)) * (j n R * (j n R)⁻¹) * (inl z.left)⁻¹ := by
            conv_lhs => rw [hz]
            group
        _ = _ := by rw [hj, mul_inv_cancel, mul_one]
    rw [hconj]
    exact isAlt_toBilin'_left_inl_conj hdual _ _

/-- **Alternation is a conjugacy invariant off the identity component.** For `x = (A, m) j` and
any `z` in `𝒢_n(R)`, the `GL_n`-component of `z x z⁻¹` defines an alternating bilinear form
exactly when `A` does. -/
theorem isAlt_toBilin'_left_conj_iff {x : CHTGroup n R} (hx : x.right ≠ 1) (z : CHTGroup n R) :
    (toBilin' ((z * x * z⁻¹).left.1 : Matrix n n R)).IsAlt ↔
      (toBilin' (x.left.1 : Matrix n n R)).IsAlt := by
  refine ⟨fun h ↦ ?_, fun h ↦ isAlt_toBilin'_left_conj hx h z⟩
  have hx' : (z * x * z⁻¹).right ≠ 1 := by
    rwa [mul_right, mul_right, inv_right, mul_inv_cancel_comm]
  simpa [mul_assoc] using isAlt_toBilin'_left_conj hx' h z⁻¹

/-- **The norm test.** For `B` symmetric, the image of `1 + ad((B, b) j)` on `Mₙ(R)` contains the
identity matrix exactly when `B` is alternating. Here `ad((B, b) j) X = -B Xᵀ B⁻¹`, so a preimage
`X` of `1` gives `B = Z - Zᵀ` with `Z = X B`, and conversely `B = Z - Zᵀ` gives the preimage
`Z B⁻¹`. -/
theorem one_mem_range_one_add_adjoint_iff {B : GL n R} (hB : (B : Matrix n n R).IsSymm) (b : Rˣ) :
    1 ∈ LinearMap.range (1 + adjoint n R (inl (B, b) * j n R)) ↔
      (toBilin' (B : Matrix n n R)).IsAlt := by
  have hBinv : ((B⁻¹ : GL n R) : Matrix n n R)ᵀ = ((B⁻¹ : GL n R) : Matrix n n R) := by
    rw [coe_units_inv, transpose_nonsing_inv, hB.eq]
  have happly (X : Matrix n n R) : (1 + adjoint n R (inl (B, b) * j n R)) X =
      X - (B : Matrix n n R) * Xᵀ * ((B⁻¹ : GL n R) : Matrix n n R) := by
    simp [sub_eq_add_neg]
  simp only [LinearMap.mem_range, happly]
  constructor
  · rintro ⟨X, hX⟩
    -- Multiplying `X - B Xᵀ B⁻¹ = 1` on the right by `B` gives `B = Z - Zᵀ` with `Z = X B`.
    have hZ : (B : Matrix n n R) = X * (B : Matrix n n R) - (X * (B : Matrix n n R))ᵀ := by
      rw [transpose_mul, hB.eq]
      calc (B : Matrix n n R)
          = (X - (B : Matrix n n R) * Xᵀ * ((B⁻¹ : GL n R) : Matrix n n R)) * B := by
            rw [hX, Matrix.one_mul]
        _ = X * B - (B : Matrix n n R) * Xᵀ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc _ ((B⁻¹ : GL n R) : Matrix n n R), ← coe_mul,
              inv_mul_cancel, coe_one, Matrix.mul_one]
    rw [hZ, isAlt_toBilin'_iff]
    exact ⟨by rw [transpose_sub, transpose_transpose, neg_sub], fun i ↦ by
      rw [Matrix.sub_apply, transpose_apply, sub_self]⟩
  · intro hA
    obtain ⟨Z, hZ⟩ := LinearMap.BilinForm.exists_toMatrix_eq_sub_transpose_of_isAlt
      (Pi.basisFun R n) hA
    rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin'] at hZ
    refine ⟨Z * ((B⁻¹ : GL n R) : Matrix n n R), ?_⟩
    rw [transpose_mul, hBinv, ← Matrix.mul_assoc, ← coe_mul, mul_inv_cancel, coe_one,
      Matrix.one_mul, ← Matrix.sub_mul, ← hZ, ← coe_mul, mul_inv_cancel,
      coe_one]

end CommRing

section Field

variable {K : Type*} [Field K]

variable (hsq : ∀ a : K, IsSquare a)
include hsq

/-- **Conjugacy of `(A, m) j` under `GL_n(K)`.** Over a field in which every element is a square,
for instance a perfect field of characteristic two, and for symmetric `A` and `A'`, the elements
`(A, m) j` and `(A', m) j` of `𝒢_n(K)` are conjugate by an element `(g, 1)` exactly when `A` and
`A'` are both alternating or both not. -/
theorem exists_inl_conj_eq_iff {A A' : GL n K} (hA : (A : Matrix n n K).IsSymm)
    (hA' : (A' : Matrix n n K).IsSymm) (m : Kˣ) :
    (∃ g : GL n K, inl (g, 1) * (inl (A, m) * j n K) * (inl (g, 1))⁻¹ = inl (A', m) * j n K) ↔
      ((toBilin' (A : Matrix n n K)).IsAlt ↔ (toBilin' (A' : Matrix n n K)).IsAlt) := by
  constructor
  · rintro ⟨g, hg⟩
    have h := isAlt_toBilin'_left_conj_iff (x := inl (A, m) * j n K) (by simp) (inl (g, 1))
    simpa [hg, Iff.comm] using h
  · intro halt
    have hnd (M : GL n K) : (toBilin' (M : Matrix n n K)).Nondegenerate :=
      LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
        (M.isUnit.map detMonoidHom).ne_zero
    obtain ⟨g, hg⟩ := equivalent_toBilin'_iff_exists_mul_mul_transpose_eq.mp <|
      (isSymm_toBilin'_iff_isSymm.mpr hA).equivalent_of_finrank_eq_of_isAlt_iff
        (isSymm_toBilin'_iff_isSymm.mpr hA') hsq (hnd A) (hnd A') rfl halt
    refine ⟨g, ?_⟩
    rw [inl_mul_inl_mul_j_mul_inv, inv_one, one_smul]
    congr 3
    ext : 1
    rw [coe_mul, coe_mul, coe_inverseTranspose, inv_inv, hg]

/-- **Conjugacy of `(A, m) j` in `𝒢_n(K)`.** Over a field in which every element is a square,
and for symmetric `A` and `A'`, the elements `(A, m) j` and `(A', m) j` are conjugate in `𝒢_n(K)`
exactly when `A` and `A'` are both alternating or both not; so conjugacy in `𝒢_n(K)` and under
`GL_n(K)` agree for them (`TauCeti.CHTGroup.exists_inl_conj_eq_iff`). -/
theorem isConj_inl_mul_j_iff {A A' : GL n K} (hA : (A : Matrix n n K).IsSymm)
    (hA' : (A' : Matrix n n K).IsSymm) (m : Kˣ) :
    IsConj (inl (A, m) * j n K) (inl (A', m) * j n K) ↔
      ((toBilin' (A : Matrix n n K)).IsAlt ↔ (toBilin' (A' : Matrix n n K)).IsAlt) := by
  rw [isConj_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h := isAlt_toBilin'_left_conj_iff (x := inl (A, m) * j n K) (by simp) z
    simpa [hz, Iff.comm] using h
  · obtain ⟨g, hg⟩ := (exists_inl_conj_eq_iff hsq hA hA' m).mpr h
    exact ⟨_, hg⟩

/-- **The class of `(1, m) j`.** Over a field in which every element is a square and for `n`
nonempty, an element `(A, m) j` with `A` symmetric is conjugate under `GL_n(K)` to `(1, m) j`
exactly when the form of `A` is not alternating. -/
theorem exists_inl_conj_eq_one_mul_j_iff [Nonempty n] {A : GL n K}
    (hA : (A : Matrix n n K).IsSymm) (m : Kˣ) :
    (∃ g : GL n K, inl (g, 1) * (inl (A, m) * j n K) * (inl (g, 1))⁻¹ = inl (1, m) * j n K) ↔
      ¬(toBilin' (A : Matrix n n K)).IsAlt := by
  rw [exists_inl_conj_eq_iff hsq hA (by simp) m, coe_one, isAlt_toBilin'_one_iff,
    iff_false_right (not_isEmpty_of_nonempty n)]

/-- **The norm test detects the class of `(1, b) j`.** Over a field in which every element is a
square and for `n` nonempty, the identity matrix lies outside the image of `1 + ad((B, b) j)`, for
`B` symmetric, exactly when `(B, b) j` is conjugate under `GL_n(K)` to `(1, b) j`. -/
theorem one_notMem_range_one_add_adjoint_iff [Nonempty n] {B : GL n K}
    (hB : (B : Matrix n n K).IsSymm) (b : Kˣ) :
    1 ∉ LinearMap.range (1 + adjoint n K (inl (B, b) * j n K)) ↔
      ∃ g : GL n K, inl (g, 1) * (inl (B, b) * j n K) * (inl (g, 1))⁻¹ = inl (1, b) * j n K := by
  rw [one_mem_range_one_add_adjoint_iff hB, exists_inl_conj_eq_one_mul_j_iff hsq hB]

end Field

end CHTGroup

end TauCeti
