/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame

/-!
# The space of maps between two hermitian spaces with an adelic frame

Let `E` be a CM field, `S = (J_S, x_S)` a hermitian space with an adelic frame of signs `s` on a
finite index set `n` and `T = (J_T, x_T)` one of signs `s′` on `n′`
(`TauCeti.FramedHermitianSpace`). The maps from `S` to `T` are the `n′ × n` matrices, read as
vectors indexed by the pairs `(i, j)` (row, column). They form a hermitian space `Hom(S, T)` with
an adelic frame on `n′ × n`: its Gram matrix is `J_T ⊗ (J_S⁻¹)ᵀ`, its frame is `x_T ⊗ (x_S⁻¹)ᵀ`,
componentwise at the infinite and at the finite places, and its signs are `(i, j) ↦ s′_i s_j`.
The frame equations of `Hom(S, T)` are the Kronecker products of those of `T` with the inverse
transposes of those of `S`.

The pair `G(s) × G(s′)` of adelic unitary groups acts on `Hom(S, T)` by `x ↦ h x g⁻¹`, which in
the coordinates of `n′ × n` is the Kronecker product `h ⊗ (g⁻¹)ᵀ`; it preserves the form of signs
`(i, j) ↦ s′_i s_j`, giving a homomorphism `G(s) × G(s′) → G((i, j) ↦ s′_i s_j)`.

## Main definitions

* `TauCeti.homSigns s s'`: the signs `(i, j) ↦ s′_i s_j` on `n′ × n`.
* `TauCeti.FramedHermitianSpace.hom S T`: the space `Hom(S, T)`.
* `TauCeti.adelicUnitaryGroup.onHom`: the homomorphism `G(s) × G(s′) →* G(homSigns s s′)`,
  `(g, h) ↦ h ⊗ (g⁻¹)ᵀ`, that is `x ↦ h x g⁻¹`.

## Main results

* `TauCeti.diagonal_homSigns`: `diag(homSigns s s′) = diag(s′) ⊗ diag(s)`.
* `TauCeti.adelicUnitaryGroup.coe_onHom_fst`, `TauCeti.adelicUnitaryGroup.coe_onHom_snd`: the
  components of `onHom (g, h)` are `h_∞ ⊗ (g_∞⁻¹)ᵀ` and `h_f ⊗ (g_f⁻¹)ᵀ`.

## Attribution

Adapted from `New.homSigns`, `New.stdForm_homSigns`, `New.G.onHom` and `New.Space.hom` in
`grh/src/Lib/Weil/DualPair/Defs.lean` of grh-lean
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over TauCeti's
`TauCeti.FramedHermitianSpace`, `TauCeti.adelicUnitaryGroup` and
`Matrix.kroneckerHom_mem_unitaryGroupOf`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

/-! ### The signs of the space of maps -/

section Signs

variable {n n' : Type*}

/-- For sign vectors `s` on `n` and `s′` on `n′`, the sign vector `(i, j) ↦ s′_i s_j` on
`n′ × n`, the signs of the space of maps from a space of signs `s` to one of signs `s′`. -/
def homSigns (s : n → ℤˣ) (s' : n' → ℤˣ) : n' × n → ℤˣ :=
  fun p ↦ s' p.1 * s p.2

/-- The sign of `homSigns s s'` at `(i, j)` is `s′_i s_j`. -/
@[simp]
theorem homSigns_apply (s : n → ℤˣ) (s' : n' → ℤˣ) (p : n' × n) :
    homSigns s s' p = s' p.1 * s p.2 :=
  (rfl)

/-- The diagonal matrix of the signs `homSigns s s'` is the Kronecker product of the diagonal
matrices of `s′` and of `s`. -/
theorem diagonal_homSigns {R : Type*} [Ring R] [DecidableEq n] [DecidableEq n']
    (s : n → ℤˣ) (s' : n' → ℤˣ) :
    diagonal (fun p ↦ ((homSigns s s' p : ℤ) : R)) =
      diagonal (fun i ↦ ((s' i : ℤ) : R)) ⊗ₖ diagonal (fun j ↦ ((s j : ℤ) : R)) := by
  rw [diagonal_kronecker_diagonal]
  congr 1
  ext p
  rw [homSigns_apply, Units.val_mul, Int.cast_mul]

/-- The diagonal matrix of a sign vector is its own inverse. -/
theorem diagonal_signs_mul_self {R : Type*} [Ring R] [Fintype n] [DecidableEq n] (s : n → ℤˣ) :
    diagonal (fun i ↦ ((s i : ℤ) : R)) * diagonal (fun i ↦ ((s i : ℤ) : R)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

end Signs

/-! ### Matrix identities -/

section MatrixLemmas

variable {R m n : Type*} [CommRing R]

/-- If `x* B x = D` with `B K = 1` and `D D′ = 1`, then the inverse transpose `y = (x⁻¹)ᵀ` of `x`
satisfies `y* Kᵀ y = D′ᵀ`. -/
private theorem star_inverseTranspose_mul_mul [StarRing R] [Fintype m] [DecidableEq m]
    (x : GL m R) {B K D D' : Matrix m m R}
    (hBK : B * K = 1) (hDD' : D * D' = 1) (h : star (x : Matrix m m R) * B * x = D) :
    star (GeneralLinearGroup.inverseTranspose x : Matrix m m R) * Kᵀ *
        (GeneralLinearGroup.inverseTranspose x : Matrix m m R) = D'ᵀ := by
  have hX : D * ((x⁻¹ : GL m R) * K * star ((x⁻¹ : GL m R) : Matrix m m R)) = 1 := by
    rw [← h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (x : Matrix m m R), Units.mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc B K, hBK, Matrix.one_mul, ← star_mul, Units.inv_mul, star_one]
  have hX' : ((x⁻¹ : GL m R) : Matrix m m R) * K * star ((x⁻¹ : GL m R) : Matrix m m R) = D' := by
    calc _ = D' * D * ((x⁻¹ : GL m R) * K * star ((x⁻¹ : GL m R) : Matrix m m R)) := by
          rw [mul_eq_one_comm.mp hDD', Matrix.one_mul]
      _ = D' := by rw [Matrix.mul_assoc, hX, Matrix.mul_one]
  rw [← hX', GeneralLinearGroup.coe_inverseTranspose, transpose_mul, transpose_mul,
    star_eq_conjTranspose, conjTranspose_transpose_eq_transpose_conjTranspose,
    ← star_eq_conjTranspose, Matrix.mul_assoc]

/-- Conjugating a Kronecker product of forms by a Kronecker product of matrices. -/
private theorem star_kronecker_mul_kronecker_mul_kronecker [StarRing R] [Fintype m] [Fintype n]
    (a B : Matrix m m R) (b C : Matrix n n R) :
    star (a ⊗ₖ b) * (B ⊗ₖ C) * (a ⊗ₖ b) = (star a * B * a) ⊗ₖ (star b * C * b) := by
  simp only [star_eq_conjTranspose]
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- A ring homomorphism applied entrywise to a Kronecker product. -/
private theorem map_kronecker' {S : Type*} [CommRing S] (f : S →+* R) (A : Matrix m m S)
    (B : Matrix n n S) : (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [map_apply, kronecker_apply, map_mul]

end MatrixLemmas

/-! ### The space of maps -/

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- Over any ring receiving `E`, the image of the Gram matrix of a space times the image of its
inverse is `1`. -/
private theorem map_gram_mul_map_inv {R : Type*} [CommRing R] (f : E →+* R)
    (S : FramedHermitianSpace E s) : S.gram.map f * S.gram⁻¹.map f = 1 := by
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 S.isUnit_gram),
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- The **space of maps** `Hom(S, T)` from a space `S` of signs `s` on `n` to a space `T` of signs
`s′` on `n′`: the `n′ × n` matrices, indexed by the pairs `(i, j)`, with Gram matrix
`J_T ⊗ (J_S⁻¹)ᵀ`, frame `x_T ⊗ (x_S⁻¹)ᵀ` at the infinite and at the finite places, and signs
`(i, j) ↦ s′_i s_j`. -/
def hom (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') :
    FramedHermitianSpace E (homSigns s s') where
  gram := T.gram ⊗ₖ S.gram⁻¹ᵀ
  frame := (GeneralLinearGroup.kroneckerHom
      (T.frame.1, GeneralLinearGroup.inverseTranspose S.frame.1),
    GeneralLinearGroup.kroneckerHom (T.frame.2, GeneralLinearGroup.inverseTranspose S.frame.2))
  star_mul_gram_mul_fst := by
    simp only [GeneralLinearGroup.coe_kroneckerHom]
    rw [map_kronecker', transpose_map,
      star_kronecker_mul_kronecker_mul_kronecker, T.star_mul_gram_mul_fst,
      star_inverseTranspose_mul_mul _ (map_gram_mul_map_inv _ S) (diagonal_signs_mul_self s)
        S.star_mul_gram_mul_fst, diagonal_transpose, diagonal_homSigns]
  star_mul_gram_mul_snd := by
    simp only [GeneralLinearGroup.coe_kroneckerHom]
    rw [map_kronecker', transpose_map,
      star_kronecker_mul_kronecker_mul_kronecker, T.star_mul_gram_mul_snd,
      star_inverseTranspose_mul_mul _ (map_gram_mul_map_inv _ S) (Matrix.mul_one 1)
        S.star_mul_gram_mul_snd, transpose_one, one_kronecker_one]

variable (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- The Gram matrix of `Hom(S, T)` is `J_T ⊗ (J_S⁻¹)ᵀ`. -/
@[simp]
theorem gram_hom : (S.hom T).gram = T.gram ⊗ₖ S.gram⁻¹ᵀ :=
  (rfl)

/-- The infinite component of the frame of `Hom(S, T)` is `x_{T,∞} ⊗ (x_{S,∞}⁻¹)ᵀ`. -/
@[simp]
theorem coe_frame_fst_hom :
    ((S.hom T).frame.1 : Matrix (n' × n) (n' × n) (InfiniteAdeleRing E)) =
      (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ
        ((S.frame.1⁻¹ : GL n (InfiniteAdeleRing E)) : Matrix n n (InfiniteAdeleRing E))ᵀ := by
  rw [hom, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]

/-- The finite component of the frame of `Hom(S, T)` is `x_{T,f} ⊗ (x_{S,f}⁻¹)ᵀ`. -/
@[simp]
theorem coe_frame_snd_hom :
    ((S.hom T).frame.2 : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ ((S.frame.2⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])ᵀ := by
  rw [hom, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]

end FramedHermitianSpace

/-! ### The action of a pair of adelic unitary groups on the space of maps -/

namespace adelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (s : n → ℤˣ) (s' : n' → ℤˣ)

/-- The pair `((g_∞, g_f), (h_∞, h_f)) ↦ (h_∞ ⊗ (g_∞⁻¹)ᵀ, h_f ⊗ (g_f⁻¹)ᵀ)` of Kronecker products,
on pairs of adelic matrices. -/
private def onHomGL :
    (GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) × (GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]) →*
      GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E] where
  toFun p := (GeneralLinearGroup.kroneckerHom (p.2.1, GeneralLinearGroup.inverseTranspose p.1.1),
    GeneralLinearGroup.kroneckerHom (p.2.2, GeneralLinearGroup.inverseTranspose p.1.2))
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, map_one, Prod.mk_one_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, ← Prod.mk_mul_mk]

/-- The **action of `G(s) × G(s′)` on the space of maps**: the homomorphism
`G(s) × G(s′) →* G(homSigns s s′)` sending `(g, h)` to `h ⊗ (g⁻¹)ᵀ`, componentwise at the infinite
and at the finite places, which in the coordinates of `n′ × n` matrices is `x ↦ h x g⁻¹`. -/
def onHom : adelicUnitaryGroup E s × adelicUnitaryGroup E s' →*
    adelicUnitaryGroup E (homSigns s s') :=
  ((onHomGL E).comp ((adelicUnitaryGroup E s).subtype.prodMap
    (adelicUnitaryGroup E s').subtype)).codRestrict _ fun p ↦ by
    refine ⟨?_, ?_⟩
    · have h := kroneckerHom_mem_unitaryGroupOf p.2.property.1
        (inverseTranspose_mem_unitaryGroupOf
          (diagonal_signs_mul_self (R := InfiniteAdeleRing E) s) p.1.property.1)
      rwa [diagonal_transpose, ← diagonal_homSigns] at h
    · have h := kroneckerHom_mem_unitaryGroupOf (unitaryGroupOf_one.ge p.2.property.2)
        (inverseTranspose_mem_unitaryGroupOf (Matrix.mul_one 1)
          (unitaryGroupOf_one.ge p.1.property.2))
      rw [transpose_one, one_kronecker_one, unitaryGroupOf_one] at h
      exact h

variable {E s s'}

/-- The value of `onHom` at `(g, h)` is `(h_∞ ⊗ (g_∞⁻¹)ᵀ, h_f ⊗ (g_f⁻¹)ᵀ)`, as Kronecker products of
invertible matrices. -/
theorem coe_onHom (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]) =
      (GeneralLinearGroup.kroneckerHom ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1,
          GeneralLinearGroup.inverseTranspose (p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1),
        GeneralLinearGroup.kroneckerHom ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2,
          GeneralLinearGroup.inverseTranspose (p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2)) :=
  (rfl)

/-- The infinite component of `onHom (g, h)` is the matrix `h_∞ ⊗ (g_∞⁻¹)ᵀ`. -/
@[simp]
theorem coe_onHom_fst (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (((onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]).1 :
        GL (n' × n) (InfiniteAdeleRing E)) : Matrix (n' × n) (n' × n) (InfiniteAdeleRing E)) =
      ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) ⊗ₖ
        (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _)ᵀ := by
  rw [coe_onHom, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]

/-- The finite component of `onHom (g, h)` is the matrix `h_f ⊗ (g_f⁻¹)ᵀ`. -/
@[simp]
theorem coe_onHom_snd (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (((onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]).2 :
        GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) ⊗ₖ
        (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)ᵀ := by
  rw [coe_onHom, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]

end adelicUnitaryGroup

end TauCeti
