/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnimodularHermitian

/-!
# Orthonormal frames over the integral finite adeles, trivial at given places

Let `E` be a CM field and `Ô` its integral finite adeles. If a matrix `b` over `Ô` has an
orthonormal frame `l ∈ GL_n(Ô)`, so that `lᴴ * b * l = 1`, then so does `l * g` for every
integral unitary matrix `g`. For a family of pairwise non-conjugate finite places `wᵢ`, the
reduction of integral unitary matrices at the distinct `wᵢ` is surjective, so `g` can be chosen
to undo the reductions of `l`: the frame `l * g` reduces to `1` at every `wᵢ`. When `E`
contains a primitive fourth and a primitive seventh root of unity, every hermitian matrix over
`Ô` with unit determinant has an orthonormal frame, hence one trivial at the `wᵢ`.

## Main results

* `TauCeti.integralAdelicUnitaryGroup.residuePi_integralAdelicUnitaryGroupEquiv`: the reduction
  of an integral unitary matrix in `K₀` is its reduction as a matrix over `Ô`.
* `TauCeti.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one`: an orthonormal
  frame over `Ô` can be corrected to be trivial at the places `wᵢ`.
* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one`: the
  orthonormal frame over `Ô` of a unimodular hermitian matrix, trivial at the places `wᵢ`.

## References

The integral matrix `l * k'` in the proof of
`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` in `New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean][short-proof] (Apache 2.0, Copyright 2026 Anthropic, PBC), there for the
chosen places of the lower theta chain, here for any family of places.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace TauCeti

/-- The reduction at a family of places of an integral unitary matrix `a` over `Ô`, read in
`K₀`, is its reduction as a matrix over `Ô`. -/
@[simp]
theorem integralAdelicUnitaryGroup.residuePi_integralAdelicUnitaryGroupEquiv {σ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (a : unitarySubgroup (GL ι (integralAdeles (𝓞 E) E))) :
    integralAdelicUnitaryGroup.residuePi E ι w (integralAdelicUnitaryGroupEquiv E ι a) =
      integralGLResiduePi E ι w a := by
  funext i
  rw [integralGLResiduePi_apply, integralAdelicUnitaryGroup.residuePi_apply,
    integralAdelicUnitaryGroup.residueProj_apply,
    integralAdelicUnitaryGroup.integralProj_integralAdelicUnitaryGroupEquiv]

/-- The case of `exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one` with pairwise
distinct places. -/
private theorem exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one_of_injective
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} {l : GL ι (integralAdeles (𝓞 E) E)}
    (hl : l.valᴴ * b * l.val = 1) {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}
    (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    ∃ k : GL ι (integralAdeles (𝓞 E) E), k.valᴴ * b * k.val = 1 ∧
      integralGLResiduePi E ι w k = 1 := by
  -- An integral unitary matrix `a` whose reductions are the inverses of those of `l`.
  obtain ⟨g, hg⟩ := integralAdelicUnitaryGroup.residuePi_surjective hw hconj
    (integralGLResiduePi E ι w l)⁻¹
  obtain ⟨⟨a, ha⟩, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective g
  have hred : integralGLResiduePi E ι w a = (integralGLResiduePi E ι w l)⁻¹ := by
    rw [← hg, integralAdelicUnitaryGroup.residuePi_integralAdelicUnitaryGroupEquiv]
  refine ⟨l * a, ?_, by rw [map_mul, hred, mul_inv_cancel]⟩
  -- `a` is unitary, and `l` is an orthonormal frame of `b`.
  have ha' : a.valᴴ * a.val = 1 := by
    rw [← star_eq_conjTranspose, ← Units.coe_star, ← Units.val_mul, Unitary.star_mul_self_of_mem ha,
      Units.val_one]
  calc (l * a).valᴴ * b * (l * a).val = a.valᴴ * (l.valᴴ * b * l.val) * a.val := by
        rw [Units.val_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hl, Matrix.mul_one, ha']

/-- **Correcting an orthonormal frame at given places.** Let `w` be a family of finite places of
the CM field `E`, pairwise non-conjugate. If `lᴴ * b * l = 1` for some `l ∈ GL_n(Ô)`, then
`kᴴ * b * k = 1` for some `k ∈ GL_n(Ô)` whose reduction is `1` at every `wᵢ`. -/
theorem exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} {l : GL ι (integralAdeles (𝓞 E) E)}
    (hl : l.valᴴ * b * l.val = 1) {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}
    (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    ∃ k : GL ι (integralAdeles (𝓞 E) E), k.valᴴ * b * k.val = 1 ∧
      integralGLResiduePi E ι w k = 1 := by
  -- Correct the frame at the distinct places in the range of `w`.
  obtain ⟨k, hk, hred⟩ :=
    exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one_of_injective hl
      (w := ((↑) : Set.range w → HeightOneSpectrum (𝓞 E))) Subtype.val_injective
      (by rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩; exact hconj i j)
  refine ⟨k, hk, funext fun i ↦ ?_⟩
  have hi := congrFun hred ⟨w i, i, rfl⟩
  rw [integralGLResiduePi_apply, Pi.one_apply] at hi ⊢
  exact hi

end TauCeti

namespace Matrix.IsHermitian

/-- **Orthonormal frames over `Ô` trivial at given places.** If the CM field `E` contains a
primitive fourth and a primitive seventh root of unity, every hermitian matrix `b` over the
integral finite adeles `Ô` with unit determinant satisfies `kᴴ * b * k = 1` for some
`k ∈ GL_n(Ô)` whose reduction is `1` at every place of a family `w` of finite places, pairwise
non-conjugate. -/
theorem exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} (hb : b.IsHermitian)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hdet : IsUnit b.det)
    {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)} (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    ∃ k : GL ι (integralAdeles (𝓞 E) E), k.valᴴ * b * k.val = 1 ∧
      integralGLResiduePi E ι w k = 1 := by
  obtain ⟨l, hl, hlb⟩ := hb.exists_conjTranspose_mul_mul_eq_one_of_isPrimitiveRoot h₄ h₇ hdet
  exact TauCeti.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    (l := hl.unit) hlb hconj

end Matrix.IsHermitian
