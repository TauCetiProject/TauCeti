/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CHTGroup
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.Matrix.BilinearForm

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
(`TauCeti.CHTGroup.isAlt_toBilin'_left_conj_iff`). Over a field in which every element is a
square, for instance a perfect field of characteristic two, this is the only invariant: for
symmetric `A` and `A'`, the elements `(A, m) j` and `(A', m) j` are conjugate under `GL_n(K)`, and
equivalently under all of `𝒢_n(K)`, exactly when `A` and `A'` are both alternating or both not
(`TauCeti.CHTGroup.exists_inl_conj_eq_iff`, `TauCeti.CHTGroup.isConj_inl_mul_j_iff`). This is the
classification of nondegenerate symmetric bilinear forms over such fields
(`LinearMap.BilinForm.IsSymm.equivalent_of_finrank_eq_of_isAlt_iff`) read through the congruence
action: over every commutative ring, `(A, m) j` and `(A', m) j` are conjugate under `GL_n(R)`
exactly when the forms of `A` and `A'` are isometric
(`TauCeti.CHTGroup.exists_inl_conj_eq_iff_equivalent`). In particular, for `n` nonempty, `(A, m) j`
is conjugate to `(1, m) j` exactly when `A` is not alternating
(`TauCeti.CHTGroup.exists_inl_conj_eq_one_mul_j_iff`). Since a nonzero symmetric alternating form
exists only in characteristic two, this dichotomy is a phenomenon of `p = 2`: over a perfect field
of characteristic two and for `n` nonempty, the image of a complex conjugation is conjugate either
to `(1, 1) j` or to `(Ψ, 1) j` for any invertible symmetric alternating `Ψ`, never to both. Thorne
calls a polarized residual representation *strongly residually odd* at a real place when the image
of the complex conjugation there is in the first class.

**The norm test.** For `c = (B, b) j`, the endomorphism `1 + ad(c)` of `Mₙ(R)` is the norm map of
the group `{1, c}` when `c` is an involution. For symmetric `B` over every commutative ring, its
image consists of the matrices `Y` for which `Y B` is alternating
(`TauCeti.CHTGroup.mem_range_one_add_adjoint_iff`); indeed `ad(c) X = -B Xᵀ B⁻¹`, so
`X + ad(c) X = Y` says that `Y B = Z - Zᵀ` with `Z = X B`. In particular the image contains the
scalar matrix `1` exactly when `B` is alternating
(`TauCeti.CHTGroup.one_mem_range_one_add_adjoint_iff`). In characteristic two the scalars are
invariant, and this decides whether the class of `1` vanishes in the Tate cohomology of `{1, c}`
in degree zero with coefficients `Mₙ(R)`.
Over a field in which every element is a square, for `n` nonempty and `B` symmetric, it therefore
detects the class of `c`: `1` lies outside the image of `1 + ad(c)` exactly when `c` is
`GL_n(K)`-conjugate to `(1, b) j` (`TauCeti.CHTGroup.one_notMem_range_one_add_adjoint_iff`). This
is the local computation at a real place behind the surjectivity of restriction from the Galois
cohomology of `F⁺` to the conjugate-invariant cohomology of `F` with adjoint coefficients.

## Main results

* `TauCeti.CHTGroup.isAlt_toBilin'_left_conj_iff`: alternation of the `GL_n`-component is invariant
  under conjugation, for elements off the identity component.
* `TauCeti.CHTGroup.exists_inl_conj_eq_iff_equivalent`: over every commutative ring, `(A, m) j` and
  `(A', m) j` are conjugate under `GL_n(R)` exactly when the forms of `A` and `A'` are isometric.
* `TauCeti.CHTGroup.exists_inl_conj_eq_iff` and `TauCeti.CHTGroup.isConj_inl_mul_j_iff`: over a
  field in which every element is a square, `(A, m) j` and `(A', m) j` with `A`, `A'` symmetric are
  conjugate under `GL_n(K)`, or under `𝒢_n(K)`, exactly when `A` and `A'` have the same alternation
  type.
* `TauCeti.CHTGroup.exists_inl_conj_eq_one_mul_j_iff`: over such a field, for `n` nonempty and `A`
  symmetric, `(A, m) j` is conjugate to `(1, m) j` exactly when `A` is not alternating.
* `TauCeti.CHTGroup.mem_range_one_add_adjoint_iff`: for `B` symmetric over any commutative ring,
  the image of `1 + ad((B, b) j)` consists of the matrices `Y` with `Y B` alternating.
* `TauCeti.CHTGroup.one_mem_range_one_add_adjoint_iff`: in particular, that image contains `1`
  exactly when `B` is alternating.
* `TauCeti.CHTGroup.one_notMem_range_one_add_adjoint_iff`: over a field in which every element is a
  square, for `n` nonempty and `B` symmetric, `1` lies outside that image exactly when `(B, b) j` is
  conjugate to `(1, b) j`.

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
  obtain ⟨w, hw⟩ := exists_conj_eq_inl_conj hx z
  obtain ⟨⟨A, m⟩, rfl⟩ : ∃ w, x = inl w * j n R :=
    ⟨x.left, (eq_inl_or_eq_inl_mul_j x).resolve_left fun h ↦ hx (by rw [h, right_inl])⟩
  simp only [mul_left, left_inl, right_inl, map_one, left_j, mul_one] at hA
  rw [hw]
  exact isAlt_toBilin'_left_inl_conj hA _ _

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

/-- **The image of `1 + ad((B, b) j)`.** For `B` symmetric, a matrix `Y` lies in the image of
`1 + ad((B, b) j)` on `Mₙ(R)` exactly when `Y B` defines an alternating bilinear form. Here
`ad((B, b) j) X = -B Xᵀ B⁻¹`, so a preimage `X` of `Y` gives `Y B = Z - Zᵀ` with `Z = X B`, and
conversely `Y B = Z - Zᵀ` gives the preimage `Z B⁻¹`. -/
theorem mem_range_one_add_adjoint_iff {B : GL n R} (hB : (B : Matrix n n R).IsSymm) (b : Rˣ)
    (Y : Matrix n n R) :
    Y ∈ LinearMap.range (1 + adjoint n R (inl (B, b) * j n R)) ↔
      (toBilin' (Y * (B : Matrix n n R))).IsAlt := by
  have hBinv : ((B⁻¹ : GL n R) : Matrix n n R)ᵀ = ((B⁻¹ : GL n R) : Matrix n n R) := by
    rw [coe_units_inv, transpose_nonsing_inv, hB.eq]
  have hBB : (B : Matrix n n R) * ((B⁻¹ : GL n R) : Matrix n n R) = 1 := Units.mul_inv B
  have hBB' : ((B⁻¹ : GL n R) : Matrix n n R) * (B : Matrix n n R) = 1 := Units.inv_mul B
  have happly (X : Matrix n n R) : (1 + adjoint n R (inl (B, b) * j n R)) X =
      X - (B : Matrix n n R) * Xᵀ * ((B⁻¹ : GL n R) : Matrix n n R) := by
    simp [sub_eq_add_neg]
  simp only [LinearMap.mem_range, happly]
  constructor
  · rintro ⟨X, hX⟩
    -- Multiplying `X - B Xᵀ B⁻¹ = Y` on the right by `B` gives `Y B = Z - Zᵀ` with `Z = X B`.
    have hZ : Y * (B : Matrix n n R) =
        X * (B : Matrix n n R) - (X * (B : Matrix n n R))ᵀ := by
      rw [transpose_mul, hB.eq, ← hX, Matrix.sub_mul,
        Matrix.mul_assoc _ ((B⁻¹ : GL n R) : Matrix n n R), hBB', Matrix.mul_one]
    rw [hZ, isAlt_toBilin'_iff]
    exact ⟨by rw [transpose_sub, transpose_transpose, neg_sub], fun i ↦ by
      rw [Matrix.sub_apply, transpose_apply, sub_self]⟩
  · intro hA
    obtain ⟨Z, hZ⟩ := LinearMap.BilinForm.exists_toMatrix_eq_sub_transpose_of_isAlt
      (Pi.basisFun R n) hA
    rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin'] at hZ
    refine ⟨Z * ((B⁻¹ : GL n R) : Matrix n n R), ?_⟩
    rw [transpose_mul, hBinv, ← Matrix.mul_assoc, hBB, Matrix.one_mul, ← Matrix.sub_mul, ← hZ,
      Matrix.mul_assoc, hBB, Matrix.mul_one]

/-- **The norm test.** For `B` symmetric, the image of `1 + ad((B, b) j)` on `Mₙ(R)` contains the
identity matrix exactly when `B` is alternating: the case `Y = 1` of
`TauCeti.CHTGroup.mem_range_one_add_adjoint_iff`. -/
theorem one_mem_range_one_add_adjoint_iff {B : GL n R} (hB : (B : Matrix n n R).IsSymm) (b : Rˣ) :
    1 ∈ LinearMap.range (1 + adjoint n R (inl (B, b) * j n R)) ↔
      (toBilin' (B : Matrix n n R)).IsAlt := by
  rw [mem_range_one_add_adjoint_iff hB, Matrix.one_mul]

/-- **Conjugacy under `GL_n(R)` is isometry of forms.** Over every commutative ring, the elements
`(A, m) j` and `(A', m) j` of `𝒢_n(R)` are conjugate by an element `(g, 1)` exactly when the
bilinear forms `(x, y) ↦ xᵀ A y` and `(x, y) ↦ xᵀ A' y` are isometric, since conjugation by
`(g, 1)` replaces `A` by `g A gᵀ`. -/
theorem exists_inl_conj_eq_iff_equivalent (A A' : GL n R) (m : Rˣ) :
    (∃ g : GL n R, inl (g, 1) * (inl (A, m) * j n R) * (inl (g, 1))⁻¹ = inl (A', m) * j n R) ↔
      (toBilin' (A : Matrix n n R)).Equivalent (toBilin' (A' : Matrix n n R)) := by
  rw [equivalent_toBilin'_iff_exists_mul_mul_transpose_eq]
  refine exists_congr fun g ↦ ?_
  rw [inl_mul_inl_mul_j_mul_inv, inv_one, one_smul, mul_left_inj, inl_inj, Prod.mk.injEq,
    and_iff_left rfl, Units.ext_iff, coe_mul, coe_mul, coe_inverseTranspose, inv_inv]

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
      LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ M.det_ne_zero
    exact (exists_inl_conj_eq_iff_equivalent A A' m).mpr <|
      (isSymm_toBilin'_iff_isSymm.mpr hA).equivalent_of_finrank_eq_of_isAlt_iff
        (isSymm_toBilin'_iff_isSymm.mpr hA') hsq (hnd A) (hnd A') rfl halt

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
