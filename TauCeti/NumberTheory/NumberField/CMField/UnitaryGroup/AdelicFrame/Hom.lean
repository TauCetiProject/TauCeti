/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec.Uncurry
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Kronecker

/-!
# The space of maps between two hermitian spaces with an adelic frame

Let `E` be a CM field, `S = (J_S, x_S)` a hermitian space with an adelic frame of signs `s` on a
finite index set `n` and `T = (J_T, x_T)` one of signs `s′` on `n′`
(`TauCeti.FramedHermitianSpace`). The maps from `S` to `T` are the `n′ × n` matrices, read as
vectors indexed by the pairs `(i, j)` (row, column). They form a hermitian space `Hom(S, T)` with
an adelic frame on `n′ × n`: its Gram matrix is `J_T ⊗ (J_S⁻¹)ᵀ`, its frame is `x_T ⊗ (x_S⁻¹)ᵀ`,
componentwise at the infinite and at the finite places, and its signs are `(i, j) ↦ s′_i s_j`
(`TauCeti.pairSigns s' s`), the row index `i ∈ n′` being a coordinate of the target and the column
index `j ∈ n` a coordinate of the source.
The frame equations of `Hom(S, T)` are the Kronecker products of those of `T` with the inverse
transposes of those of `S`.

The pair `G(s) × G(s′)` of adelic unitary groups acts on `Hom(S, T)` by `x ↦ h x g⁻¹`, which in
the coordinates of `n′ × n` is the Kronecker product `h ⊗ (g⁻¹)ᵀ`; it preserves the form of signs
`(i, j) ↦ s′_i s_j`, giving a homomorphism `G(s) × G(s′) → G((i, j) ↦ s′_i s_j)`.

## Main definitions

* `TauCeti.FramedHermitianSpace.hom S T`: the space `Hom(S, T)`.
* `TauCeti.FramedHermitianSpace.homScaling`: the point `t = (x_T*)⁻¹ ⊗ 1` of `GL_{n′ × p}(𝔸)`, by
  archimedean and finite components, acting on adelic `n′ × p` matrices.
* `TauCeti.FramedHermitianSpace.homTargetScaling`: the point `t = 1 ⊗ (x_T*)ᵀ` of
  `GL_{p × n′}(𝔸)`, the scaling of the splittings of maps out of `T`.
* `TauCeti.adelicUnitaryGroup.onHom`: the homomorphism `G(s) × G(s′) →* G(pairSigns s′ s)`,
  `(g, h) ↦ h ⊗ (g⁻¹)ᵀ`, that is `x ↦ h x g⁻¹`.

## Main results

* `TauCeti.adelicUnitaryGroup.coe_onHom_fst`, `TauCeti.adelicUnitaryGroup.coe_onHom_snd`: the
  components of `onHom (g, h)` are `h_∞ ⊗ (g_∞⁻¹)ᵀ` and `h_f ⊗ (g_f⁻¹)ᵀ`.
* `TauCeti.FramedHermitianSpace.coe_inv_frame_fst_hom`,
  `TauCeti.FramedHermitianSpace.coe_inv_frame_snd_hom`: the inverse frame of `Hom(S, T)` is
  `x_T⁻¹ ⊗ x_Sᵀ`.
* `TauCeti.FramedHermitianSpace.mulVec_inv_frame_hom_mul_kronecker`,
  `TauCeti.FramedHermitianSpace.mulVec_inv_frame_hom_mul_map_kronecker`: read through this inverse
  frame, `P ⊗ Qᵀ` acts on adelic `n′ × n` matrices as `X ↦ x_T⁻¹ P X Q x_S`.
* `TauCeti.FramedHermitianSpace.smul_onHom_hom`: moving `Hom(S, T)` by `x ↦ h x g⁻¹` gives
  `Hom(S · g, T · h)`.
* `TauCeti.FramedHermitianSpace.rationalCoords_hom_onHom_fst`,
  `TauCeti.FramedHermitianSpace.rationalCoords_hom_onHom_snd`: the rational coordinates of
  `x ↦ h x g⁻¹` are `B ⊗ (A⁻¹)ᵀ`, for the rational coordinates `A` of `g` and `B` of `h`.
* `TauCeti.adelicUnitaryGroup.continuous_onHom`: the action is continuous.
* `TauCeti.adelicUnitaryGroup.finitePart_onHom_eq_finitePart_onHom_ofFinite`: the finite part of
  `x ↦ h x g⁻¹` depends only on the finite parts of `g` and `h`.
* `TauCeti.adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite`,
  `TauCeti.adelicUnitaryGroup.ofFinite_finitePart_onHom_mk_ofFinite_one`: for finite points
  `(1, k)`, `(1, k′)`, the action `x ↦ k′ x k⁻¹` is a finite point.
* `TauCeti.adelicUnitaryGroup.coe_finitePart_onHom_ofFinite`: for finite points `(1, k)`, `(1, k′)`,
  the finite part of `x ↦ k′ x k⁻¹` is `k′ ⊗ (k⁻¹)ᵀ`, and
  `TauCeti.adelicUnitaryGroup.coe_finitePart_onHom_ofFinite_eq_kroneckerHom` states it as a
  Kronecker product in the general linear group.
* `TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_smul`,
  `TauCeti.adelicUnitaryGroup.map_of_curry_finitePart_onHom_ofFinite_smul`: this finite part acts on
  `n′ × n` matrices by `x ↦ k′ x k⁻¹`, and on their components at a finite place `w` by
  `x_w ↦ k′_w x_w k_w⁻¹`.
* `TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup`: for
  `k, k′ ∈ K₀`, `x ↦ k′ x k⁻¹` lies in `K₀`.
* `TauCeti.adelicUnitaryGroup.finitePart_onHom_inv_smul_uncurry`: the inverse of the finite part of
  `x ↦ h x g⁻¹` acts as `X ↦ h_f⁻¹ X g_f`, and
  `TauCeti.adelicUnitaryGroup.finitePart_onHom_inv_smul_eq_uncurry`: the same for a vector `x`
  on `n′ × n`, read as the matrix `Matrix.of (Function.curry x)`.
* `TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_inv_smul_eq_uncurry`: for finite points
  `(1, k)`, `(1, k′)`, the same action is `X ↦ k′⁻¹ X k`.
* `TauCeti.FramedHermitianSpace.homIsometry`: the homomorphism sending `(γ, γ′)` to the rational
  isometry `x ↦ γ′ x γ⁻¹` of `Hom(S, T)`, the Kronecker product `γ′ ⊗ (γ⁻¹)ᵀ`.
* `TauCeti.FramedHermitianSpace.rationalEmbedding_homIsometry`,
  `TauCeti.FramedHermitianSpace.onHom_mem_rationalPoints_hom`: for rational points `g ∈ Γ_S`
  and `h ∈ Γ_T`, the action `x ↦ h x g⁻¹` is a rational point of `Hom(S, T)`.
* `TauCeti.adelicUnitaryGroup.det_onHom`: the determinant of `x ↦ h x g⁻¹` is
  `(det h)^{|n|} (det g)^{-|n′|}`.
* `TauCeti.adelicUnitaryGroup.mul_mul_inv_apply_eq_sum_onHom_fst`,
  `TauCeti.adelicUnitaryGroup.mul_mul_inv_apply_eq_sum_onHom_snd`: on matrices read as vectors
  indexed by `n′ × n`, these components act as `X ↦ h X g⁻¹`.
* `TauCeti.adelicUnitaryGroup.onHom_smul_adelicUncurry`: on the adelic vector of an adelic
  `n′ × n` matrix `X`, the action of `(g, h)` is `X ↦ h X g⁻¹`, componentwise.

## Attribution

Adapted from `New.homSigns`, `New.stdForm_homSigns`, `New.G.onHom` and `New.Space.hom` in
`grh/src/Lib/Weil/DualPair/Defs.lean` of grh-lean
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over TauCeti's
`TauCeti.FramedHermitianSpace`, `TauCeti.adelicUnitaryGroup` and
`Matrix.kroneckerHom_mem_unitaryGroupOf`.

`TauCeti.adelicUnitaryGroup.continuous_onHom` and `TauCeti.adelicUnitaryGroup.det_onHom` are
ported from `New.G.continuous_onHom` and `New.G.det_onHom` in
`src/Lib/Weil/DualPair/WeilAction.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
`TauCeti.FramedHermitianSpace.smul_onHom_hom` is the frame form of `New.coordMatrix_rankOneMaps` in
`src/Lib/Weil/DualPair/KernelDecay.lean` of the same repository and commit.
`TauCeti.FramedHermitianSpace.homScaling` is the scaling of `New.Exchange.adaptedHomBasis` in
`src/Lib/Weil/MixedModel/AdaptedSplitting.lean` of the same repository and commit;
`TauCeti.FramedHermitianSpace.homTargetScaling`, its counterpart for the splittings of maps out of
`T`, is added here.

`TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_smul` and its form at a place are adapted
from `New.leftMul` in `src/New/OneLift/FalseLifts/BottomOfTower.lean` of the same repository and
commit (Copyright 2026 Anthropic, PBC). There the action is a representation `leftMul`; here it is
that of `TauCeti.adelicUnitaryGroup.finitePart` and `TauCeti.adelicUnitaryGroup.onHom`.

`TauCeti.adelicUnitaryGroup.finitePart_onHom_inv_smul_uncurry` is adapted from
`New.onHom_snd_inv_mulVec` in `grh/src/Lib/Weil/DualPair/FiniteAction.lean` of grh-lean (commit
`72fead102f`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

/-! ### The space of maps -/

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- Over any ring receiving `E`, the image of the Gram matrix of a space times the image of its
inverse is `1`. -/
private theorem map_gram_mul_map_inv {R : Type*} [CommRing R] (f : E →+* R)
    (S : FramedHermitianSpace E s) : S.gram.map f * S.gram⁻¹.map f = 1 :=
  GeneralLinearGroup.coe_map_mul_map_inv f S.isUnit_gram.unit

/-- Over any ring receiving `E`, a matrix times the image of the inverse of the Gram matrix of a
space times the image of the Gram matrix is the matrix: `M J⁻¹ J = M`. -/
theorem mul_inv_gram_map_mul_gram_map {R : Type*} [CommRing R] (φ : E →+* R)
    (S : FramedHermitianSpace E s) {a : Type*} (M : Matrix a n R) :
    M * S.gram⁻¹.map φ * S.gram.map φ = M := by
  rw [Matrix.mul_assoc, ← Matrix.map_mul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp S.isUnit_gram),
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.mul_one]

/-- The **space of maps** `Hom(S, T)` from a space `S` of signs `s` on `n` to a space `T` of signs
`s′` on `n′`: the `n′ × n` matrices, indexed by the pairs `(i, j)`, with Gram matrix
`J_T ⊗ (J_S⁻¹)ᵀ`, frame `x_T ⊗ (x_S⁻¹)ᵀ` at the infinite and at the finite places, and signs
`(i, j) ↦ s′_i s_j`. -/
def hom (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') :
    FramedHermitianSpace E (pairSigns s' s) where
  gram := T.gram ⊗ₖ S.gram⁻¹ᵀ
  frame := (GeneralLinearGroup.kroneckerHom
      (T.frame.1, GeneralLinearGroup.inverseTranspose S.frame.1),
    GeneralLinearGroup.kroneckerHom (T.frame.2, GeneralLinearGroup.inverseTranspose S.frame.2))
  star_mul_gram_mul_fst := by
    simp only [GeneralLinearGroup.coe_kroneckerHom]
    rw [map_kronecker, transpose_map,
      star_kronecker_mul_kronecker_mul_kronecker, T.star_mul_gram_mul_fst,
      GeneralLinearGroup.star_inverseTranspose_mul_transpose_mul_eq _ (map_gram_mul_map_inv _ S)
        (diagonal_intCast_units_mul_self s) S.star_mul_gram_mul_fst, diagonal_transpose,
      diagonal_pairSigns]
  star_mul_gram_mul_snd := by
    simp only [GeneralLinearGroup.coe_kroneckerHom]
    rw [map_kronecker, transpose_map,
      star_kronecker_mul_kronecker_mul_kronecker, T.star_mul_gram_mul_snd,
      GeneralLinearGroup.star_inverseTranspose_mul_transpose_mul_eq _ (map_gram_mul_map_inv _ S)
        (Matrix.mul_one 1) S.star_mul_gram_mul_snd, transpose_one, one_kronecker_one]

variable (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- The Gram matrix of `Hom(S, T)` is `J_T ⊗ (J_S⁻¹)ᵀ`. -/
@[simp]
theorem gram_hom : (S.hom T).gram = T.gram ⊗ₖ S.gram⁻¹ᵀ :=
  (rfl)

-- Not `@[simp]`: it would rewrite the frame before `coe_frame_fst_hom` and `coe_frame_snd_hom`
-- can fire.
/-- The frame of `Hom(S, T)` is `x_T ⊗ (x_S⁻¹)ᵀ` at the infinite and at the finite places. -/
theorem frame_hom : (S.hom T).frame =
    (GeneralLinearGroup.kroneckerHom (T.frame.1, GeneralLinearGroup.inverseTranspose S.frame.1),
      GeneralLinearGroup.kroneckerHom (T.frame.2, GeneralLinearGroup.inverseTranspose S.frame.2)) :=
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

-- Not `@[simp]`: `simp` first rewrites the left side by `Matrix.coe_units_inv` and
-- `coe_frame_fst_hom`, so the lemma would never fire.
/-- The inverse of the infinite component of the frame of `Hom(S, T)` is
`x_{T,∞}⁻¹ ⊗ x_{S,∞}ᵀ`. -/
theorem coe_inv_frame_fst_hom :
    (((S.hom T).frame.1⁻¹ : GL (n' × n) (InfiniteAdeleRing E)) :
        Matrix (n' × n) (n' × n) (InfiniteAdeleRing E)) =
      ((T.frame.1⁻¹ : GL n' (InfiniteAdeleRing E)) : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ
        (S.frame.1 : Matrix n n (InfiniteAdeleRing E))ᵀ := by
  rw [hom, ← map_inv, Prod.inv_mk, ← map_inv, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose, inv_inv]

-- Not `@[simp]`: `simp` first rewrites the left side by `Matrix.coe_units_inv` and
-- `coe_frame_snd_hom`, so the lemma would never fire.
/-- The inverse of the finite component of the frame of `Hom(S, T)` is `x_{T,f}⁻¹ ⊗ x_{S,f}ᵀ`. -/
theorem coe_inv_frame_snd_hom :
    (((S.hom T).frame.2⁻¹ : GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      ((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ (S.frame.2 : Matrix n n 𝔸ᶠ[E])ᵀ := by
  rw [hom, ← map_inv, Prod.inv_mk, ← map_inv, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose, inv_inv]

/-- **The Kronecker product in the frame of `Hom(S, T)`**: read through the inverse frame
`x_T⁻¹ ⊗ x_Sᵀ` of `Hom(S, T)`, the matrix `P ⊗ Qᵀ` acts on adelic matrices as
`X ↦ x_T⁻¹ P X Q x_S`. -/
theorem mulVec_inv_frame_hom_mul_kronecker {a b : Type*} [Fintype a] [Fintype b]
    (P₁ : Matrix n' a (InfiniteAdeleRing E)) (Q₁ : Matrix b n (InfiniteAdeleRing E))
    (P₂ : Matrix n' a 𝔸ᶠ[E]) (Q₂ : Matrix b n 𝔸ᶠ[E])
    (X : Matrix a b (InfiniteAdeleRing E) × Matrix a b 𝔸ᶠ[E]) :
    (((((S.hom T).frame.1⁻¹ : GL (n' × n) _) : Matrix (n' × n) (n' × n) _) * (P₁ ⊗ₖ Q₁ᵀ)) *ᵥ
        (adelicUncurry E a b X).1,
      ((((S.hom T).frame.2⁻¹ : GL (n' × n) _) : Matrix (n' × n) (n' × n) _) * (P₂ ⊗ₖ Q₂ᵀ)) *ᵥ
        (adelicUncurry E a b X).2) =
      adelicUncurry E n' n
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * P₁ * X.1 * (Q₁ * (S.frame.1 : Matrix n n _)),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * P₂ * X.2 *
            (Q₂ * (S.frame.2 : Matrix n n _))) := by
  have h := adelicMulVec_kronecker_adelicUncurry
    (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * P₁) (Q₁ * (S.frame.1 : Matrix n n _))ᵀ
    (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * P₂) (Q₂ * (S.frame.2 : Matrix n n _))ᵀ X
  simp only [Prod.adelicMulVec_apply, transpose_transpose] at h
  -- `(x_T⁻¹ ⊗ x_Sᵀ) (P ⊗ Qᵀ) = (x_T⁻¹ P) ⊗ (Q x_S)ᵀ`.
  rw [coe_inv_frame_fst_hom, coe_inv_frame_snd_hom, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← transpose_mul, ← transpose_mul, h]

/-- The rational matrix `P ⊗ Qᵀ`, read through the inverse frame `x_T⁻¹ ⊗ x_Sᵀ` of `Hom(S, T)`,
acts on adelic matrices as `X ↦ x_T⁻¹ P X Q x_S`. -/
theorem mulVec_inv_frame_hom_mul_map_kronecker {a b : Type*} [Fintype a] [Fintype b]
    (P : Matrix n' a E) (Q : Matrix b n E)
    (X : Matrix a b (InfiniteAdeleRing E) × Matrix a b 𝔸ᶠ[E]) :
    ((((S.hom T).frame.1 : Matrix (n' × n) (n' × n) _)⁻¹ * (P ⊗ₖ Qᵀ).map (algebraMap E _)) *ᵥ
        (adelicUncurry E a b X).1,
      (((S.hom T).frame.2 : Matrix (n' × n) (n' × n) _)⁻¹ * (P ⊗ₖ Qᵀ).map (algebraMap E _)) *ᵥ
        (adelicUncurry E a b X).2) =
      adelicUncurry E n' n
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * P.map (algebraMap E _) * X.1 *
            (Q.map (algebraMap E _) * (S.frame.1 : Matrix n n _)),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * P.map (algebraMap E _) * X.2 *
            (Q.map (algebraMap E _) * (S.frame.2 : Matrix n n _))) := by
  rw [← coe_units_inv (S.hom T).frame.1, ← coe_units_inv (S.hom T).frame.2, map_kronecker,
    map_kronecker, transpose_map, transpose_map, mulVec_inv_frame_hom_mul_kronecker]

/-! ### The scaling of a space of maps -/

section HomScaling

variable {p : Type*} [Fintype p] [DecidableEq p]

variable (p) in
/-- The **scaling of the space of maps** `t = (x_T*)⁻¹ ⊗ 1` in `GL_{n′ × p}(𝔸)`, by archimedean and
finite components. -/
def homScaling : GL (n' × p) (InfiniteAdeleRing E) × GL (n' × p) 𝔸ᶠ[E] :=
  (GeneralLinearGroup.kroneckerHom ((star T.frame.1)⁻¹, 1),
    GeneralLinearGroup.kroneckerHom ((star T.frame.2)⁻¹, 1))

/-- The scaling `t = (x_T*)⁻¹ ⊗ 1` is the pair of Kronecker products of `(x_T*)⁻¹` with `1`. -/
theorem homScaling_def : T.homScaling p =
    (GeneralLinearGroup.kroneckerHom ((star T.frame.1)⁻¹, 1),
      GeneralLinearGroup.kroneckerHom ((star T.frame.2)⁻¹, 1)) :=
  (rfl)

/-- The archimedean component of the inverse of the scaling `t = (x_T*)⁻¹ ⊗ 1` is
`x_{T,∞}* ⊗ 1`. -/
theorem coe_inv_homScaling_fst :
    (((T.homScaling p).1⁻¹ : GL (n' × p) (InfiniteAdeleRing E)) :
        Matrix (n' × p) (n' × p) (InfiniteAdeleRing E)) =
      star (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ (1 : Matrix p p _) := by
  rw [homScaling_def, ← map_inv, Prod.inv_mk, inv_inv, inv_one, GeneralLinearGroup.coe_kroneckerHom,
    Units.coe_star, Units.val_one]

/-- The finite component of the inverse of the scaling `t = (x_T*)⁻¹ ⊗ 1` is `x_{T,f}* ⊗ 1`. -/
theorem coe_inv_homScaling_snd :
    (((T.homScaling p).2⁻¹ : GL (n' × p) 𝔸ᶠ[E]) : Matrix (n' × p) (n' × p) 𝔸ᶠ[E]) =
      star (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ (1 : Matrix p p _) := by
  rw [homScaling_def, ← map_inv, Prod.inv_mk, inv_inv, inv_one, GeneralLinearGroup.coe_kroneckerHom,
    Units.coe_star, Units.val_one]

/-- The archimedean component of the scaling `t = (x_T*)⁻¹ ⊗ 1`. -/
@[simp]
theorem coe_homScaling_fst :
    (((T.homScaling p).1 : GL (n' × p) (InfiniteAdeleRing E)) :
        Matrix (n' × p) (n' × p) (InfiniteAdeleRing E)) =
      (star (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)))⁻¹ ⊗ₖ (1 : Matrix p p _) := by
  rw [homScaling_def, GeneralLinearGroup.coe_kroneckerHom, coe_units_inv, Units.coe_star,
    Units.val_one]

/-- The finite component of the scaling `t = (x_T*)⁻¹ ⊗ 1`. -/
@[simp]
theorem coe_homScaling_snd :
    (((T.homScaling p).2 : GL (n' × p) 𝔸ᶠ[E]) : Matrix (n' × p) (n' × p) 𝔸ᶠ[E]) =
      (star (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]))⁻¹ ⊗ₖ (1 : Matrix p p _) := by
  rw [homScaling_def, GeneralLinearGroup.coe_kroneckerHom, coe_units_inv, Units.coe_star,
    Units.val_one]

variable (p) in
/-- The **target scaling of the space of maps** `t = 1 ⊗ (x_T*)ᵀ` in `GL_{p × n′}(𝔸)`, by
archimedean and finite components. -/
def homTargetScaling : GL (p × n') (InfiniteAdeleRing E) × GL (p × n') 𝔸ᶠ[E] :=
  (GeneralLinearGroup.kroneckerHom (1, GeneralLinearGroup.inverseTranspose (star T.frame.1)⁻¹),
    GeneralLinearGroup.kroneckerHom (1, GeneralLinearGroup.inverseTranspose (star T.frame.2)⁻¹))

/-- The target scaling `t = 1 ⊗ (x_T*)ᵀ` is the pair of Kronecker products of `1` with the
inverse transpose of `(x_T*)⁻¹`. -/
theorem homTargetScaling_def : T.homTargetScaling p =
    (GeneralLinearGroup.kroneckerHom (1, GeneralLinearGroup.inverseTranspose (star T.frame.1)⁻¹),
      GeneralLinearGroup.kroneckerHom
        (1, GeneralLinearGroup.inverseTranspose (star T.frame.2)⁻¹)) :=
  (rfl)

/-- The archimedean component of the target scaling is `1 ⊗ (x_{T,∞}*)ᵀ`. -/
@[simp]
theorem coe_homTargetScaling_fst :
    (((T.homTargetScaling p).1 : GL (p × n') (InfiniteAdeleRing E)) :
        Matrix (p × n') (p × n') (InfiniteAdeleRing E)) =
      (1 : Matrix p p _) ⊗ₖ (star (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)))ᵀ := by
  rw [homTargetScaling_def, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose, inv_inv, Units.coe_star, Units.val_one]

/-- The finite component of the target scaling is `1 ⊗ (x_{T,f}*)ᵀ`. -/
@[simp]
theorem coe_homTargetScaling_snd :
    (((T.homTargetScaling p).2 : GL (p × n') 𝔸ᶠ[E]) : Matrix (p × n') (p × n') 𝔸ᶠ[E]) =
      (1 : Matrix p p _) ⊗ₖ (star (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]))ᵀ := by
  rw [homTargetScaling_def, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose, inv_inv, Units.coe_star, Units.val_one]

/-- The archimedean component of the inverse of the target scaling is
`1 ⊗ ((x_{T,∞}*)⁻¹)ᵀ`. -/
theorem coe_inv_homTargetScaling_fst :
    (((T.homTargetScaling p).1⁻¹ : GL (p × n') (InfiniteAdeleRing E)) :
        Matrix (p × n') (p × n') (InfiniteAdeleRing E)) =
      (1 : Matrix p p _) ⊗ₖ (star (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)))⁻¹ᵀ := by
  rw [homTargetScaling_def, ← map_inv, Prod.inv_mk, inv_one, ← map_inv,
    GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose, inv_inv,
    coe_units_inv, Units.coe_star, Units.val_one]

/-- The finite component of the inverse of the target scaling is `1 ⊗ ((x_{T,f}*)⁻¹)ᵀ`. -/
theorem coe_inv_homTargetScaling_snd :
    (((T.homTargetScaling p).2⁻¹ : GL (p × n') 𝔸ᶠ[E]) : Matrix (p × n') (p × n') 𝔸ᶠ[E]) =
      (1 : Matrix p p _) ⊗ₖ (star (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]))⁻¹ᵀ := by
  rw [homTargetScaling_def, ← map_inv, Prod.inv_mk, inv_one, ← map_inv,
    GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose, inv_inv,
    coe_units_inv, Units.coe_star, Units.val_one]

end HomScaling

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
`G(s) × G(s′) →* G(pairSigns s′ s)` sending `(g, h)` to `h ⊗ (g⁻¹)ᵀ`, componentwise at the
infinite and at the finite places, which in the coordinates of `n′ × n` matrices is
`x ↦ h x g⁻¹`. -/
def onHom : adelicUnitaryGroup E s × adelicUnitaryGroup E s' →*
    adelicUnitaryGroup E (pairSigns s' s) :=
  ((onHomGL E).comp ((adelicUnitaryGroup E s).subtype.prodMap
    (adelicUnitaryGroup E s').subtype)).codRestrict _ fun p ↦ by
    refine ⟨?_, ?_⟩
    · have h := kroneckerHom_mem_unitaryGroupOf p.2.property.1
        (inverseTranspose_mem_unitaryGroupOf
          (diagonal_intCast_units_mul_self (R := InfiniteAdeleRing E) s) p.1.property.1)
      rwa [diagonal_transpose, ← diagonal_pairSigns] at h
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

/-- `x ↦ h x g⁻¹` for finite points `g = (1, k)`, `h = (1, k′)` has archimedean part `1`. -/
@[simp]
theorem infinitePart_onHom_ofFinite (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    infinitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) = 1 :=
  Subtype.ext <| Units.ext <| by simp

/-- The finite part of `x ↦ h x g⁻¹` depends only on the finite parts of `g` and `h`. -/
theorem finitePart_onHom_eq_finitePart_onHom_ofFinite
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s') :
    finitePart E (pairSigns s' s) (onHom E s s' (g, h)) =
      finitePart E (pairSigns s' s) (onHom E s s'
        (ofFinite E s (finitePart E s g), ofFinite E s' (finitePart E s' h))) :=
  Subtype.ext <| Units.ext <| by simp

/-- `x ↦ h x g⁻¹` for finite points `g = (1, k)`, `h = (1, k′)` is the finite point `(1, k₀)`,
where `k₀` is its finite part. -/
@[simp]
theorem ofFinite_finitePart_onHom_ofFinite (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    ofFinite E (pairSigns s' s)
        (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k'))) =
      onHom E s s' (ofFinite E s k, ofFinite E s' k') := by
  conv_rhs => rw [← ofFinite_finitePart_mul_ofInfinite_infinitePart (onHom E s s' _)]
  rw [infinitePart_onHom_ofFinite, map_one, mul_one]

/-- `x ↦ x g⁻¹` for a finite point `g = (1, k)` is the finite point `(1, k₀)`, where `k₀` is its
finite part. -/
@[simp]
theorem ofFinite_finitePart_onHom_mk_ofFinite_one (k : finiteAdelicUnitaryGroup E n) :
    ofFinite E (pairSigns s' s)
        (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, 1))) =
      onHom E s s' (ofFinite E s k, 1) := by
  rw [← map_one (ofFinite E s'), ofFinite_finitePart_onHom_ofFinite]

/-- The finite part of `x ↦ h x g⁻¹` for finite points `g = (1, k)`, `h = (1, k′)` is the matrix
`k′ ⊗ (k⁻¹)ᵀ`. -/
theorem coe_finitePart_onHom_ofFinite (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    ((finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) :
        GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      ((k' : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ
        (((k⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])ᵀ := by
  rw [coe_finitePart, coe_onHom_snd, coe_ofFinite, coe_ofFinite, InvMemClass.coe_inv]

/-- The finite part of `x ↦ x σ⁻¹` for the finite point `σ` of `G(s)` with `σ` the scalar `z` is
the scalar `z⁻¹`. -/
theorem coe_finitePart_onHom_ofFinite_of_eq_scalar {σ : finiteAdelicUnitaryGroup E n}
    {z : (𝔸ᶠ[E])ˣ} (hσ : (σ : GL n 𝔸ᶠ[E]) = GeneralLinearGroup.scalar n z) :
    (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s σ, ofFinite E s' 1)) :
        GL (n' × n) 𝔸ᶠ[E]) = GeneralLinearGroup.scalar (n' × n) z⁻¹ := by
  refine Units.ext ?_
  rw [coe_finitePart_onHom_ofFinite, InvMemClass.coe_inv, hσ, ← map_inv, OneMemClass.coe_one,
    Units.val_one, GeneralLinearGroup.coe_scalar, GeneralLinearGroup.coe_scalar, scalar_apply,
    scalar_apply, diagonal_transpose, ← diagonal_one, diagonal_kronecker_diagonal]
  simp only [one_mul]

/-- The finite part of `x ↦ h x g⁻¹` at the finite points `g = (1, k)`, `h = (1, k′)` is
`k′ ⊗ (k⁻¹)ᵀ`. -/
theorem coe_finitePart_onHom_ofFinite_eq_kroneckerHom (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) :
        GL (n' × n) 𝔸ᶠ[E]) =
      GeneralLinearGroup.kroneckerHom
        ((k' : GL n' 𝔸ᶠ[E]), GeneralLinearGroup.inverseTranspose (k : GL n 𝔸ᶠ[E])) := by
  ext : 1
  rw [coe_finitePart_onHom_ofFinite, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose, Subgroup.coe_inv]

/-- The finite part of the action of the finite points `(1, k)`, `(1, k′)` on `n′ × n` matrices is
`x ↦ k′ x k⁻¹`. -/
theorem finitePart_onHom_ofFinite_smul (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') (x : n' × n → 𝔸ᶠ[E]) :
    Matrix.of (Function.curry
        (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) • x)) =
      ((k' : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) * Matrix.of (Function.curry x) *
        (((k⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) := by
  rw [Subgroup.smul_def, coe_finitePart_onHom_ofFinite_eq_kroneckerHom,
    GeneralLinearGroup.of_curry_kroneckerHom_smul, GeneralLinearGroup.coe_inverseTranspose,
    transpose_transpose, Subgroup.coe_inv]

/-- At a finite place `w`, the action of the finite points `(1, k)`, `(1, k′)` on `n′ × n` matrices
is `x_w ↦ k′_w x_w k_w⁻¹`, where `x_w` is the component at `w` of the matrix of `x`. -/
theorem map_of_curry_finitePart_onHom_ofFinite_smul (w : HeightOneSpectrum (𝓞 E))
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n')
    (x : n' × n → 𝔸ᶠ[E]) :
    (Matrix.of (Function.curry
        (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) • x))).map
        (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E) =
      (finiteAdelicUnitaryGroup.proj E n' w k' : Matrix n' n' (w.adicCompletion E)) *
        (Matrix.of (Function.curry x)).map
          (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E) *
          (finiteAdelicUnitaryGroup.proj E n w k⁻¹ : Matrix n n (w.adicCompletion E)) := by
  rw [finitePart_onHom_ofFinite_smul, Matrix.map_mul, Matrix.map_mul,
    finiteAdelicUnitaryGroup.proj_eq_map, finiteAdelicUnitaryGroup.proj_eq_map,
    GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply]

/-- `x ↦ h x g⁻¹` for integral finite points `g = (1, k)`, `h = (1, k′)`, `k, k′ ∈ K₀`, is
integral: its finite part `k′ ⊗ (k⁻¹)ᵀ` lies in `K₀`. -/
theorem finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup
    {k : finiteAdelicUnitaryGroup E n} (hk : k ∈ integralAdelicUnitaryGroup E n)
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ integralAdelicUnitaryGroup E n') :
    finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) ∈
      integralAdelicUnitaryGroup E (n' × n) := by
  refine mem_integralAdelicUnitaryGroup_iff.2 fun i j ↦ ?_
  rw [coe_finitePart_onHom_ofFinite, kronecker_apply, transpose_apply]
  exact mul_mem (mem_integralAdelicUnitaryGroup_iff.1 hk' _ _)
    (mem_integralAdelicUnitaryGroup_iff.1 (inv_mem hk) _ _)

/-- The inverse of the finite part of `x ↦ h x g⁻¹` acts on an `n′ × n` matrix `X`, read as a
vector, by `X ↦ h_f⁻¹ X g_f`. -/
theorem finitePart_onHom_inv_smul_uncurry (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (X : Matrix n' n 𝔸ᶠ[E]) :
    (finitePart E (pairSigns s' s) (onHom E s s' p))⁻¹ • Function.uncurry X = Function.uncurry
      ((((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' 𝔸ᶠ[E]) :
          Matrix n' n' 𝔸ᶠ[E]) * X * ((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 :
            Matrix n n 𝔸ᶠ[E])) := by
  simp only [← map_inv, Subgroup.smul_def, Units.smul_def]
  rw [coe_finitePart, coe_onHom_snd, Matrix.smul_eq_mulVec, kronecker_mulVec_uncurry]
  simp only [Prod.fst_inv, Prod.snd_inv, InvMemClass.coe_inv, inv_inv, transpose_transpose]

/-- The inverse of the finite part of `x ↦ h x g⁻¹` acts on a vector `x` on `n′ × n`, read as the
matrix `X = Matrix.of (Function.curry x)`, by `X ↦ h_f⁻¹ X g_f`. -/
theorem finitePart_onHom_inv_smul_eq_uncurry
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') (x : n' × n → 𝔸ᶠ[E]) :
    (finitePart E (pairSigns s' s) (onHom E s s' p))⁻¹ • x = Function.uncurry
      ((((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' 𝔸ᶠ[E]) :
          Matrix n' n' 𝔸ᶠ[E]) * Matrix.of (Function.curry x) *
            ((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E])) := by
  have hx : Function.uncurry (Matrix.of (Function.curry x)) = x :=
    funext fun ij ↦ Matrix.of_apply (Function.curry x) ij.1 ij.2
  rw [← finitePart_onHom_inv_smul_uncurry, hx]

/-- For finite points `(1, k)` and `(1, k′)`, the inverse of the finite part of
`x ↦ (1, k′) x (1, k)⁻¹` acts on a vector on `n′ × n`, read as a matrix `X`, by `X ↦ k′⁻¹ X k`. -/
theorem finitePart_onHom_ofFinite_inv_smul_eq_uncurry
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n')
    (x : n' × n → 𝔸ᶠ[E]) :
    (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')))⁻¹ • x =
      Function.uncurry ((((k' : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
        Matrix.of (Function.curry x) * ((k : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])) := by
  simp only [finitePart_onHom_inv_smul_eq_uncurry, coe_ofFinite]

/-- `x ↦ h x g⁻¹` for real points `g = (x, 1)`, `h = (y, 1)` has finite part `1`. -/
@[simp]
theorem finitePart_onHom_ofInfinite (x : infiniteAdelicUnitaryGroup E s)
    (y : infiniteAdelicUnitaryGroup E s') :
    finitePart E (pairSigns s' s) (onHom E s s' (ofInfinite E s x, ofInfinite E s' y)) = 1 :=
  Subtype.ext <| Units.ext <| by simp

/-- The homomorphism `(g, h) ↦ (x ↦ h x g⁻¹)` from `G(s) × G(s′)` to `G(pairSigns s′ s)` is
continuous. -/
@[fun_prop]
theorem continuous_onHom : Continuous (onHom E s s') := by
  -- Both components of `onHom (g, h)` are `h ⊗ (g⁻¹)ᵀ`, at the infinite and the finite places.
  have h₁ : Continuous fun p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' ↦
      (p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) := continuous_subtypeVal.comp continuous_fst
  have h₂ : Continuous fun p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' ↦
      (p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]) := continuous_subtypeVal.comp continuous_snd
  exact Continuous.subtype_mk
    ((GeneralLinearGroup.continuous_kroneckerHom.comp
        (h₂.fst.prodMk (GeneralLinearGroup.continuous_inverseTranspose.comp h₁.fst))).prodMk
      (GeneralLinearGroup.continuous_kroneckerHom.comp
        (h₂.snd.prodMk (GeneralLinearGroup.continuous_inverseTranspose.comp h₁.snd)))) _

/-- The determinant of `x ↦ h x g⁻¹` on `n′ × n` matrices is `(det h)^{|n|} (det g)^{-|n′|}`. -/
theorem det_onHom (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    det E (pairSigns s' s) (onHom E s s' p) =
      det E s' p.2 ^ Fintype.card n * (det E s p.1)⁻¹ ^ Fintype.card n' := by
  -- Compare the infinite and the finite components, where `det (A ⊗ B) = det A ^ |n| det B ^ |n′|`.
  rw [← map_inv]
  have h₁ : Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E])
      (det E (pairSigns s' s) (onHom E s s' p) : IdeleGroup (𝓞 E) E) =
        Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E])
          ((det E s' p.2 ^ Fintype.card n * det E s p.1⁻¹ ^ Fintype.card n' :
            normOneIdeles (maximalRealSubfield E) E) : IdeleGroup (𝓞 E) E) := by
    simp only [Subgroup.coe_mul, SubgroupClass.coe_pow, map_mul, map_pow, units_map_fst_det]
    ext1
    simp [coe_onHom_fst, det_kronecker, det_transpose]
  have h₂ : IdeleGroup.toFiniteIdele (𝓞 E) E
      (det E (pairSigns s' s) (onHom E s s' p) : IdeleGroup (𝓞 E) E) =
        IdeleGroup.toFiniteIdele (𝓞 E) E
          ((det E s' p.2 ^ Fintype.card n * det E s p.1⁻¹ ^ Fintype.card n' :
            normOneIdeles (maximalRealSubfield E) E) : IdeleGroup (𝓞 E) E) := by
    simp only [Subgroup.coe_mul, SubgroupClass.coe_pow, map_mul, map_pow, toFiniteIdele_det]
    ext1
    simp [coe_onHom_snd, det_kronecker, det_transpose]
  refine Subtype.ext (Units.ext (Prod.ext (congrArg Units.val h₁) ?_))
  rw [← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, h₂]

/-- At the infinite places, `onHom (g, h)` acts on an `n′ × n` matrix `X`, read as the vector
`(i, j) ↦ X i j`, as `X ↦ h_∞ X g_∞⁻¹`. -/
theorem mul_mul_inv_apply_eq_sum_onHom_fst (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (X : Matrix n' n (InfiniteAdeleRing E)) (i : n') (j : n) :
    ((((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * X *
        (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _) :
          Matrix n' n (InfiniteAdeleRing E))) i j =
      ∑ k : n' × n,
        ((onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]).1 :
          Matrix (n' × n) (n' × n) _) (i, j) k * X k.1 k.2 := by
  rw [coe_onHom_fst, mul_mul_apply_eq_sum_kronecker_transpose]

/-- At the finite places, `onHom (g, h)` acts on an `n′ × n` matrix `X`, read as the vector
`(i, j) ↦ X i j`, as `X ↦ h_f X g_f⁻¹`. -/
theorem mul_mul_inv_apply_eq_sum_onHom_snd (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (X : Matrix n' n 𝔸ᶠ[E]) (i : n') (j : n) :
    ((((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * X *
        (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _) :
          Matrix n' n 𝔸ᶠ[E])) i j =
      ∑ k : n' × n,
        ((onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]).2 :
          Matrix (n' × n) (n' × n) _) (i, j) k * X k.1 k.2 := by
  rw [coe_onHom_snd, mul_mul_apply_eq_sum_kronecker_transpose]

/-- On the adelic vector of an adelic `n′ × n` matrix `X`, the action `x ↦ h x g⁻¹` of `(g, h)` is
`X ↦ h X g⁻¹`, componentwise. -/
theorem onHom_smul_adelicUncurry (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (X : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) :
    onHom E s s' p • adelicUncurry E n' n X = adelicUncurry E n' n
      (((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * X.1 *
          (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _),
        ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * X.2 *
          (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)) := by
  have h := adelicMulVec_kronecker_adelicUncurry
    ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _)
    (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _)ᵀ
    ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _)
    (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)ᵀ X
  rw [Prod.adelicMulVec_apply, transpose_transpose, transpose_transpose] at h
  rw [smul_eq_mulVec, coe_onHom_fst, coe_onHom_snd, h]

end adelicUnitaryGroup

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- **Moving the space of maps.** Moving `Hom(S, T)` by `x ↦ h x g⁻¹` gives the space of maps
between the moved spaces: `Hom(S, T) · (h ⊗ (g⁻¹)ᵀ) = Hom(S · g, T · h)`. -/
theorem smul_onHom_hom (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    MulOpposite.op (adelicUnitaryGroup.onHom E s s' p) • S.hom T =
      (MulOpposite.op p.1 • S).hom (MulOpposite.op p.2 • T) := by
  -- Both frames are values of the homomorphism `(a, b) ↦ a ⊗ (b⁻¹)ᵀ`, at `(x_T h, x_S g)`.
  refine FramedHermitianSpace.ext (by simp only [hom, gram_smul]) ?_
  rw [frame_smul, MulOpposite.unop_op, adelicUnitaryGroup.coe_onHom]
  simp only [hom, frame_smul, MulOpposite.unop_op, Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul,
    ← map_mul]

/-- At the infinite places, the rational coordinates of `x ↦ h x g⁻¹` on `Hom(S, T)` are
`B ⊗ (A⁻¹)ᵀ`, where `A` and `B` are those of `g` and `h`. -/
@[simp]
theorem rationalCoords_hom_onHom_fst (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    ((S.hom T).rationalCoords (adelicUnitaryGroup.onHom E s s' p)).1 =
      (T.rationalCoords p.2).1 ⊗ₖ ((S.rationalCoords p.1).1⁻¹)ᵀ := by
  rw [← rationalCoords_inv_fst]
  simp only [rationalCoords_fst, coe_frame_fst_hom, adelicUnitaryGroup.coe_onHom_fst,
    inv_kronecker, ← mul_kronecker_mul, transpose_mul, ← transpose_nonsing_inv]
  simp [Matrix.mul_assoc]

/-- At the finite places, the rational coordinates of `x ↦ h x g⁻¹` on `Hom(S, T)` are
`B ⊗ (A⁻¹)ᵀ`, where `A` and `B` are those of `g` and `h`. -/
@[simp]
theorem rationalCoords_hom_onHom_snd (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    ((S.hom T).rationalCoords (adelicUnitaryGroup.onHom E s s' p)).2 =
      (T.rationalCoords p.2).2 ⊗ₖ ((S.rationalCoords p.1).2⁻¹)ᵀ := by
  rw [← rationalCoords_inv_snd]
  simp only [rationalCoords_snd, coe_frame_snd_hom, adelicUnitaryGroup.coe_onHom_snd,
    inv_kronecker, ← mul_kronecker_mul, transpose_mul, ← transpose_nonsing_inv]
  simp [Matrix.mul_assoc]

/-- The rational isometries `x ↦ γ′ x γ⁻¹` of `Hom(S, T)` attached to pairs `(γ, γ′)` of
`γ ∈ U(J_S)` and `γ′ ∈ U(J_T)`, as a homomorphism to `U(J_{Hom(S, T)})`: the Kronecker product
`γ′ ⊗ (γ⁻¹)ᵀ`, that is `Matrix.unitaryGroupOf.dualPairHom`, whose target `U(J_T ⊗ (J_S⁻¹)ᵀ)` is
`U(J_{Hom(S, T)})` by `gram_hom`. -/
def homIsometry :
    unitaryGroupOf S.gram × unitaryGroupOf T.gram →* unitaryGroupOf (S.hom T).gram :=
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf (gram_hom S T).symm)).toMonoidHom.comp
    (unitaryGroupOf.dualPairHom (T := T.gram)
      (S.gram.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).1 S.isUnit_gram)))

/-- The underlying element of `GL (n′ × n) E` of `homIsometry (γ, γ′)` is `γ′ ⊗ (γ⁻¹)ᵀ`. -/
@[simp]
theorem coe_homIsometry (p : unitaryGroupOf S.gram × unitaryGroupOf T.gram) :
    (S.homIsometry T p : GL (n' × n) E) =
      GeneralLinearGroup.kroneckerHom
        ((p.2 : GL n' E), GeneralLinearGroup.inverseTranspose p.1) := by
  simp [homIsometry, unitaryGroupOf.coe_dualPairHom]

/-- **Rational points of the space of maps.** The rational embedding of `homIsometry (γ, γ′)`, the
Kronecker product `γ′ ⊗ (γ⁻¹)ᵀ` of `γ ∈ U(J_S)` and `γ′ ∈ U(J_T)`, is the action `x ↦ h x g⁻¹` of
the rational embeddings `g` of `γ` and `h` of `γ′`. -/
theorem rationalEmbedding_homIsometry (p : unitaryGroupOf S.gram × unitaryGroupOf T.gram) :
    (S.hom T).rationalEmbedding (S.homIsometry T p) =
      adelicUnitaryGroup.onHom E s s' (S.rationalEmbedding p.1, T.rationalEmbedding p.2) := by
  -- `GeneralLinearGroup.map_eq_unitsMap` puts the entrywise maps in the `Units.map` form of
  -- `RingHom.map_inverseTranspose` and `RingHom.map_kroneckerHom`.
  -- Both sides are values of the homomorphism `(a, b) ↦ a ⊗ (b⁻¹)ᵀ`.
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
  simp only [coe_rationalEmbedding, frame_hom, coe_homIsometry, adelicUnitaryGroup.coe_onHom,
    GeneralLinearGroup.map_eq_unitsMap, RingHom.map_kroneckerHom,
    RingHom.map_inverseTranspose, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk]

/-- The action `x ↦ h x g⁻¹` of rational points `g ∈ Γ_S` and `h ∈ Γ_T` is a rational point of
`Hom(S, T)`. -/
theorem onHom_mem_rationalPoints_hom {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'}
    (hg : g ∈ S.rationalPoints) (hh : h ∈ T.rationalPoints) :
    adelicUnitaryGroup.onHom E s s' (g, h) ∈ (S.hom T).rationalPoints := by
  rw [rationalPoints_def] at hg hh ⊢
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hg
  obtain ⟨γ', rfl⟩ := MonoidHom.mem_range.1 hh
  exact ⟨S.homIsometry T (γ, γ'), S.rationalEmbedding_homIsometry T (γ, γ')⟩

end FramedHermitianSpace

end TauCeti
