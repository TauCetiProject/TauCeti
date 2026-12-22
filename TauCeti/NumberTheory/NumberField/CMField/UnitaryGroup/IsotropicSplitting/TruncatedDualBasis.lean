/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DualBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.IsotropicFrame
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Isotropic frames in a truncated dual basis

Let `V` be a framed hermitian space over a CM field `E` with Gram matrix `J`, and let `D` be an
isotropic splitting of `V` along `p`, with isotropic frame `k`. Let `M` be a rational basis of
`E^n` whose columns indexed by a finset `t` span an isotropic subspace
(`TauCeti.FramedHermitianSpace.IsNondegenerateIsotropicOn`), and let `W_t` be its dual basis with
the columns in `t` replaced by zero (`TauCeti.FramedHermitianSpace.formDualOff`).

The nonzero columns of `W_t` span the orthogonal of the columns `t` of `M`, and by Witt's theorem
this orthogonal contains `γ k E^p` for some `γ ∈ U(J)(E⁺)`. Hence `γ k = W_t R` for some `R`. In
reduction theory `W_t` is bounded at a given adelic point while its Gram matrix `W_tᴴ J W_t` takes
finitely many values. The conditions on `R` involve only `t` and that Gram matrix
(`TauCeti.FramedHermitianSpace.IsTruncatedFrame`), so finitely many `R` suffice for all adelic
points; this is how the exponents in a Siegel set are bounded on one side.

## Main definitions

* `TauCeti.FramedHermitianSpace.IsTruncatedFrame`: the coefficient matrices `R` which are isotropic
  for a Gram matrix `G` and remain left invertible after the rows in `t` are replaced by zero.

## Main results

* `TauCeti.FramedHermitianSpace.IsNondegenerateIsotropicOn.exists_formDualOff_mul_eq`: some
  translate `γ k` of the isotropic frame is `W_t R`.
* `TauCeti.FramedHermitianSpace.IsNondegenerateIsotropicOn.exists_isTruncatedFrame`: there is a
  truncated frame for `t` and the Gram matrix of `W_t`.
* `TauCeti.FramedHermitianSpace.IsTruncatedFrame.exists_mul_k_eq_formDualOff_mul`: for every
  truncated frame `R` for `t` and the Gram matrix of `W_t`, the matrix `W_t R` is `γ k` for some
  rational isometry `γ`.

## Attribution

Adapted from `New.SiegelWeil.exists_hasLeftInv_projectionOff_mul_isotropic`, `IsProjectedFrame`
and a step of the proof of `exists_siegel_set` in `src/Lib/SiegelWeil/Formula/WeilRange.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There the
splitting is complete; here its core is arbitrary.
-/

public section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E n n₀ p : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {V : FramedHermitianSpace E s} {A₀ : Matrix n₀ n₀ E} {M : Matrix n n E} {t : Finset n}

/-- An `n × p` matrix `R` is a **truncated frame** for a finset `t` and a matrix `G` if it is
isotropic for `G` and if replacing its rows in `t` by zero leaves a left invertible matrix. When
`G` is the Gram matrix of the truncated dual basis `V.formDualOff M t`, the columns of
`V.formDualOff M t * R` then form a basis of a totally isotropic subspace of `V`. -/
structure IsTruncatedFrame (t : Finset n) (G : Matrix n n E) (R : Matrix n p E) : Prop where
  /-- Replacing the rows of `R` in `t` by zero leaves a left invertible matrix. -/
  exists_mul_eq_one :
    ∃ L : Matrix p n E, L * (diagonal ((↑t : Set n)ᶜ.indicator (1 : n → E)) * R) = 1
  /-- `R` is isotropic for `G`. -/
  isotropic : Rᴴ * G * R = 0

namespace IsNondegenerateIsotropicOn

/-- **A translate of `k` in the span of the truncated dual basis.** Let the columns of `M` indexed
by `t` be isotropic and `D` a splitting of `V` with isotropic frame `k`. Then `γ k = W_t R` for some
rational isometry `γ` and some `R`, where `W_t` is the basis dual to `M` with its columns in `t`
replaced by zero. -/
theorem exists_formDualOff_mul_eq (h : V.IsNondegenerateIsotropicOn M t)
    (D : IsotropicSplitting V.gram A₀ p) :
    ∃ (γ : unitaryGroupOf V.gram) (R : Matrix n p E),
      V.formDualOff M t * R = ((γ : GL n E) : Matrix n n E) * D.k := by
  have hM : IsUnit M.det := by
    have hdet := h.unit_det
    rw [det_mul, IsUnit.mul_iff, star_eq_conjTranspose, det_conjTranspose] at hdet
    exact isUnit_star.1 hdet.1
  -- The columns of `M` in `t` are an isotropic frame, so orthogonal to some `γ k`.
  let X : Matrix n t E := M.submatrix id (↑)
  have hX : M⁻¹.submatrix (Subtype.val : t → n) id * X = 1 := by
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, nonsing_inv_mul _ hM,
      submatrix_one _ Subtype.val_injective]
  have hXX : Xᴴ * V.gram * X = 0 := by
    ext i j
    rw [conjTranspose_mul_mul_apply, Matrix.zero_apply]
    exact (V.gramForm_apply _ _).symm.trans (h.isotropic i i.property j j.property)
  obtain ⟨γ, hγ⟩ := D.exists_conjTranspose_mul_mul_mul_k_eq_zero
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E) (mulVec_injective_of_mul_eq_one hX) hXX
  have hγt : (star M * V.gram * (((γ : GL n E) : Matrix n n E) * D.k)).submatrix
      (Subtype.val : t → n) id = 0 :=
    (conjTranspose_submatrix_id_mul_mul ..).symm.trans hγ
  -- The coordinates of `γ k` in the dual basis are `Mᴴ J γ k`; those in `t` vanish.
  refine ⟨γ, star M * V.gram * (((γ : GL n E) : Matrix n n E) * D.k), ?_⟩
  have hzero : diagonal ((↑t : Set n)ᶜ.indicator (1 : n → E)) *
      (star M * V.gram * (((γ : GL n E) : Matrix n n E) * D.k)) =
        star M * V.gram * (((γ : GL n E) : Matrix n n E) * D.k) := by
    ext i j
    rw [diagonal_mul]
    by_cases hi : i ∈ t
    · have hij : (star M * V.gram * (((γ : GL n E) : Matrix n n E) * D.k)) i j = 0 :=
        congrFun₂ hγt ⟨i, hi⟩ j
      rw [hij, mul_zero]
    · simp [hi]
  rw [formDualOff_def, Matrix.mul_assoc, hzero, formDual_def,
    nonsing_inv_mul_cancel_left _ _ h.unit_det]

/-- If the columns of `M` indexed by `t` are isotropic and `V` has an isotropic splitting along `p`,
there is an `n × p` truncated frame for `t` and the Gram matrix of the truncated dual basis. -/
theorem exists_isTruncatedFrame (h : V.IsNondegenerateIsotropicOn M t)
    (D : IsotropicSplitting V.gram A₀ p) :
    ∃ R : Matrix n p E,
      IsTruncatedFrame t ((V.formDualOff M t)ᴴ * V.gram * V.formDualOff M t) R := by
  obtain ⟨γ, R, hR⟩ := h.exists_formDualOff_mul_eq D
  have hγ : ((γ : GL n E) : Matrix n n E)ᴴ * V.gram * ((γ : GL n E) : Matrix n n E) = V.gram :=
    mem_unitaryGroupOf_iff.1 γ.property
  refine ⟨R, ⟨D.kCoord * ((γ⁻¹ : GL n E) : Matrix n n E) * V.formDual M, ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc _ (V.formDual M), ← Matrix.mul_assoc (V.formDual M), ← formDualOff_def,
      hR, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ D.k, Units.inv_mul, Matrix.one_mul,
      D.kCoord_mul_k]
  · calc _ = (V.formDualOff M t * R)ᴴ * V.gram * (V.formDualOff M t * R) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = D.kᴴ * (((γ : GL n E) : Matrix n n E)ᴴ * V.gram *
          ((γ : GL n E) : Matrix n n E)) * D.k := by
          rw [hR]
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hγ, D.gram_kk]

end IsNondegenerateIsotropicOn

/-- **Truncated frames are translates of `k`.** Let `Mᴴ J` be invertible, `W_t` the truncated
dual basis of `M`, and `R` a truncated frame for `t` and the Gram matrix of `W_t`. For every
splitting `D` of `V` along `p` with frame `k`, some rational isometry `γ` satisfies
`γ k = W_t R`. -/
theorem IsTruncatedFrame.exists_mul_k_eq_formDualOff_mul {R : Matrix n p E}
    (hR : IsTruncatedFrame t ((V.formDualOff M t)ᴴ * V.gram * V.formDualOff M t) R)
    (hM : IsUnit (star M * V.gram).det) (D : IsotropicSplitting V.gram A₀ p) :
    ∃ γ : unitaryGroupOf V.gram, ((γ : GL n E) : Matrix n n E) * D.k = V.formDualOff M t * R := by
  obtain ⟨L, hL⟩ := hR.exists_mul_eq_one
  have hleft : L * (star M * V.gram) * (V.formDualOff M t * R) = 1 := by
    rw [formDualOff_def, formDual_def, Matrix.mul_assoc L, Matrix.mul_assoc _⁻¹,
      mul_nonsing_inv_cancel_left _ _ hM, hL]
  have hiso : (V.formDualOff M t * R)ᴴ * V.gram * (V.formDualOff M t * R) = 0 := by
    rw [← hR.isotropic]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  exact D.exists_mul_k_submatrix_eq
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E) (Function.Embedding.refl p)
    (mulVec_injective_of_mul_eq_one hleft) hiso

end TauCeti.FramedHermitianSpace
