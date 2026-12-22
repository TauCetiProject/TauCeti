/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar.Prod
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# The determinant of an adelic frame

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame `x`, of signs `s`.
The determinant of the frame is the idele `d = (det x_∞, det x_f)`, and it has idele norm `1`. Its
`p`-th power is the Jacobian of the change of variables `X ↦ x X` on adelic `n × p` matrices.

## Main definitions

* `TauCeti.FramedHermitianSpace.adelicFrame`: the frame as one matrix in `GL_n(𝔸)`.

## Main results

* `TauCeti.FramedHermitianSpace.ideleNorm_det_frame`,
  `TauCeti.FramedHermitianSpace.ideleNorm_det_adelicFrame`: `|det x|_𝔸 = 1`.

## References

This is the step `|det x_T|_𝔸 = 1` of the change of variables `x ↦ x_T⁻¹ x` in
`New.Space.Splitting.symm_homSource_zeroTerm_eq_integral`, in
`src/Lib/Weil/DualPair/MixedModel.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing AdeleGaloisAction NNReal

namespace TauCeti.FramedHermitianSpace

section AdelicFrame

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The frame of a space with an adelic frame, as one matrix in `GL_n(𝔸)`. -/
def adelicFrame : GL ι 𝔸[E] :=
  (prodEquivGL ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm V.frame

/-- The adelic frame is the element of `GL_n(𝔸)` whose components are those of the frame. -/
theorem adelicFrame_def :
    V.adelicFrame = (prodEquivGL ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm V.frame :=
  (rfl)

/-- The archimedean component of the adelic frame is `x_∞`. -/
@[simp]
theorem map_fst_adelicFrame :
    GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) V.adelicFrame = V.frame.1 :=
  unitsMap_fst_prodEquivGL_symm V.frame

/-- The finite component of the adelic frame is `x_f`. -/
@[simp]
theorem map_snd_adelicFrame :
    GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) V.adelicFrame = V.frame.2 :=
  unitsMap_snd_prodEquivGL_symm V.frame

end AdelicFrame

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- **The determinant of an adelic frame has idele norm one**: for a hermitian space `(J, x)` with
an adelic frame, the idele `(det x_∞, det x_f)` has idele norm `1`. -/
theorem ideleNorm_det_frame :
    ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det V.frame.1) *
      IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det V.frame.2)) = 1 := by
  set d := IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det V.frame.1) *
    IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det V.frame.2)
  -- `det J` is a unit of `E`.
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).mp V.isUnit_gram
  -- The infinite component of `d conj(d) det J` is `det diag(s)`.
  set c : (InfiniteAdeleRing E)ˣ := GeneralLinearGroup.det V.frame.1 *
    star (GeneralLinearGroup.det V.frame.1) *
      Units.map (algebraMap E (InfiniteAdeleRing E) : E →* InfiniteAdeleRing E) u
  have h₁ := det_star_mul_map_mul (algebraMap E (InfiniteAdeleRing E)) (V.frame.1 : Matrix ι ι _)
    V.gram
  rw [V.star_mul_gram_mul_fst, det_diagonal, ← hu, ← GeneralLinearGroup.val_det_apply] at h₁
  have hc : (c : InfiniteAdeleRing E) = ∏ i, ((s i : ℤ) : InfiniteAdeleRing E) := by
    simpa only [c, Units.val_mul, Units.coe_star, Units.coe_map, MonoidHom.coe_ofClass] using
      h₁.symm
  -- The finite component of `d conj(d) det J` is `det 1 = 1`.
  have h₂ := det_star_mul_map_mul (algebraMap E 𝔸ᶠ[E]) (V.frame.2 : Matrix ι ι _) V.gram
  rw [V.star_mul_gram_mul_snd, det_one, ← hu, ← GeneralLinearGroup.val_det_apply] at h₂
  have hf : GeneralLinearGroup.det V.frame.2 * star (GeneralLinearGroup.det V.frame.2) *
      Units.map (algebraMap E 𝔸ᶠ[E] : E →* 𝔸ᶠ[E]) u = 1 :=
    Units.ext (by
      simpa only [Units.val_mul, Units.coe_star, Units.coe_map, MonoidHom.coe_ofClass,
        Units.val_one] using h₂.symm)
  -- `det diag(s) = ±1` is fixed by conjugation and squares to `1`.
  have hcc : c * star c = 1 := by
    ext
    rw [Units.val_mul, Units.coe_star, hc, Units.val_one, star_prod]
    simp only [star_intCast, ← Finset.prod_mul_distrib, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, Int.cast_one, Finset.prod_const_one]
  -- So `d conj(d) det J` is the infinite idele `det diag(s)`.
  have key : d * (complexConj E • d) * IdeleGroup.unitEmbedding (𝓞 E) E u =
      IdeleGroup.ofInfiniteIdele (𝓞 E) E c := by
    rw [← IdeleGroup.ofInfiniteIdele_map_mul_ofFiniteIdele_map, smul_mul', ← ofInfiniteIdele_star,
      ← ofFiniteIdele_star]
    calc _ = IdeleGroup.ofInfiniteIdele (𝓞 E) E c * IdeleGroup.ofFiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det V.frame.2 * star (GeneralLinearGroup.det V.frame.2) *
            Units.map (algebraMap E 𝔸ᶠ[E] : E →* 𝔸ᶠ[E]) u) := by
          simp only [c, d, map_mul]
          ac_rfl
      _ = _ := by rw [hf, map_one, mul_one]
  have h₁ : ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E c) = 1 :=
    ideleNorm_eq_one_of_mul_complexConj_smul_eq_one (x := IdeleGroup.ofInfiniteIdele (𝓞 E) E c)
      (by rw [← ofInfiniteIdele_star, ← map_mul, hcc, map_one])
  have h := congrArg ideleNorm key
  rw [map_mul, map_mul, ideleNorm_smul, ideleNorm_unitEmbedding, mul_one, h₁] at h
  -- `|d|² = 1` in `ℝ≥0ˣ`, so `|d| = 1`.
  refine Units.ext ?_
  have h' : (ideleNorm d : ℝ≥0) ^ 2 = 1 := by rw [sq, ← Units.val_mul, h, Units.val_one]
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp h'

/-- The determinant of the frame, as one matrix in `GL_n(𝔸)`, has idele norm `1`. -/
theorem ideleNorm_det_adelicFrame : ideleNorm (GeneralLinearGroup.det V.adelicFrame) = 1 := by
  rw [adelicFrame_def, GeneralLinearGroup.det_prodEquivGL_symm_adeleRing]
  exact V.ideleNorm_det_frame

end TauCeti.FramedHermitianSpace
