/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DualBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.TruncatedFrame
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.WittOrbit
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
(`Matrix.IsTruncatedFrame`), so finitely many `R` suffice for all adelic
points; this is how the exponents in a Siegel set are bounded on one side.

## Main results

* `TauCeti.FramedHermitianSpace.IsNondegenerateIsotropicOn.exists_formDualOff_mul_eq`: some
  translate `γ k` of the isotropic frame is `W_t R`.
* `TauCeti.FramedHermitianSpace.IsNondegenerateIsotropicOn.exists_isTruncatedFrame`: there is a
  truncated frame for `t` and the Gram matrix of `W_t`.
* `Matrix.IsTruncatedFrame.exists_mul_k_eq_formDualOff_mul`: if `Mᴴ J` is invertible, then for every
  truncated frame `R` for `t` and the Gram matrix of `W_t`, the matrix `W_t R` is `γ k` for some
  rational isometry `γ`.

## Attribution

Adapted from `New.SiegelWeil.exists_hasLeftInv_projectionOff_mul_isotropic` and a step of the
proof of `exists_siegel_set` in `src/Lib/SiegelWeil/Formula/WeilRange.lean` of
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
    simp only [X]
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, nonsing_inv_mul _ hM,
      submatrix_one _ Subtype.val_injective]
  have hXX : Xᴴ * V.gram * X = 0 := by
    have hcol (j : t) : X.col j = fun k ↦ M k j := by
      ext k
      simp [X]
    ext i j
    rw [conjTranspose_mul_mul_apply, hcol, hcol, ← V.gramForm_apply,
      h.isotropic i i.property j j.property, Matrix.zero_apply]
  obtain ⟨γ, hγ⟩ := D.exists_conjTranspose_mul_mul_mul_k_eq_zero
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E) (mulVec_injective_of_mul_eq_one hX) hXX
  -- The coordinates of `γ k` in the dual basis are `C = Mᴴ J γ k`; those in `t` vanish.
  set C : Matrix n p E := Mᴴ * V.gram * (((γ : GL n E) : Matrix n n E) * D.k) with hC
  have hCt : C.submatrix (Subtype.val : t → n) id = 0 := by
    simp only [X] at hγ
    rwa [conjTranspose_submatrix_id_mul_mul, ← hC] at hγ
  have hzero : diagonal ((↑t : Set n)ᶜ.indicator (1 : n → E)) * C = C := by
    ext i j
    rw [diagonal_mul]
    by_cases hi : i ∈ t
    · have hij : C i j = 0 := by simpa using congrFun₂ hCt ⟨i, hi⟩ j
      rw [hij, mul_zero]
    · simp [hi]
  have hdet : IsUnit (Mᴴ * V.gram).det := by
    simpa only [star_eq_conjTranspose] using h.unit_det
  refine ⟨γ, C, ?_⟩
  rw [formDualOff_def, Matrix.mul_assoc, hzero, formDual_def, star_eq_conjTranspose, hC,
    nonsing_inv_mul_cancel_left _ _ hdet]

/-- If the columns of `M` indexed by `t` are isotropic and `V` has an isotropic splitting along `p`,
there is an `n × p` truncated frame for `t` and the Gram matrix of the truncated dual basis. -/
theorem exists_isTruncatedFrame (h : V.IsNondegenerateIsotropicOn M t)
    (D : IsotropicSplitting V.gram A₀ p) :
    ∃ R : Matrix n p E,
      IsTruncatedFrame t ((V.formDualOff M t)ᴴ * V.gram * V.formDualOff M t) R := by
  obtain ⟨γ, R, hR⟩ := h.exists_formDualOff_mul_eq D
  have hγ : star ((γ : GL n E) : Matrix n n E) * V.gram * ((γ : GL n E) : Matrix n n E) = V.gram :=
    mem_unitaryGroupOf_iff.1 γ.property
  refine ⟨R, ⟨D.kCoord * ((γ⁻¹ : GL n E) : Matrix n n E) * V.formDual M, ?_⟩, ?_⟩
  · -- `k* γ⁻¹ (W_t R) = k* γ⁻¹ (γ k) = 1`, where `k*` is the left inverse `D.kCoord` of `k`.
    calc _ = D.kCoord * (((γ⁻¹ : GL n E) : Matrix n n E) * (V.formDualOff M t * R)) := by
          simp only [formDualOff_def, Matrix.mul_assoc]
      _ = 1 := by
          rw [hR, ← Matrix.mul_assoc _ _ D.k, Units.inv_mul, Matrix.one_mul, D.kCoord_mul_k]
  · calc _ = (V.formDualOff M t * R)ᴴ * V.gram * (V.formDualOff M t * R) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by
          rw [hR, conjTranspose_mul_mul_mul_of_star_mul_mul_eq hγ, D.gram_kk]

end IsNondegenerateIsotropicOn

/-- **Truncated frames are translates of `k`.** Let `Mᴴ J` be invertible, `W_t` the truncated
dual basis of `M`, and `R` a truncated frame for `t` and the Gram matrix of `W_t`. For every
splitting `D` of `V` along `p` with frame `k`, some rational isometry `γ` satisfies
`γ k = W_t R`. -/
theorem _root_.Matrix.IsTruncatedFrame.exists_mul_k_eq_formDualOff_mul {R : Matrix n p E}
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
  obtain ⟨γ, hγ⟩ := D.exists_mul_k_submatrix_eq
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E) (Function.Embedding.refl p)
    (mulVec_injective_of_mul_eq_one hleft) hiso
  rw [Function.Embedding.coe_refl, submatrix_id_id] at hγ
  exact ⟨γ, hγ⟩

end TauCeti.FramedHermitianSpace
