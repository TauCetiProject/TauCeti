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
integral unitary matrix `g`. For a set `S` of finite places containing the conjugate of none of
its places, the reduction of integral unitary matrices at the places of `S` is surjective, so `g`
can be chosen to undo the reductions of `l`: the frame `l * g` reduces to `1` at every place of
`S`. When `E` contains a primitive fourth and a primitive seventh root of unity, every hermitian
matrix over `Ô` with unit determinant has an orthonormal frame, hence one trivial at `S`.

## Main results

* `TauCeti.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one`: an orthonormal
  frame over `Ô` can be corrected to be trivial at the places of `S`.
* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one`: the
  orthonormal frame over `Ô` of a unimodular hermitian matrix, trivial at the places of `S`.

## References

The integral matrix `l * k'` in the proof of
`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` in `New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean][short-proof] (Apache 2.0, Copyright 2026 Anthropic, PBC), there for the
chosen places of the lower theta chain, here for any set of places.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace TauCeti

/-- **Correcting an orthonormal frame at given places.** Let `S` be a set of finite places of the
CM field `E` containing the conjugate of none of its places. If `lᴴ * b * l = 1` for some
`l ∈ GL_n(Ô)`, then `kᴴ * b * k = 1` for some `k ∈ GL_n(Ô)` whose reduction is `1` at every place
of `S`. -/
theorem exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} {l : GL ι (integralAdeles (𝓞 E) E)}
    (hl : l.valᴴ * b * l.val = 1) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) :
    ∃ k : GL ι (integralAdeles (𝓞 E) E), k.valᴴ * b * k.val = 1 ∧
      integralGLResiduePi E ι ((↑) : S → HeightOneSpectrum (𝓞 E)) k = 1 := by
  -- An integral unitary matrix `a` whose reductions are the inverses of those of `l`.
  obtain ⟨g, hg⟩ := integralAdelicUnitaryGroup.residuePi_surjective
    (w := ((↑) : S → HeightOneSpectrum (𝓞 E))) Subtype.val_injective
    (fun v v' h ↦ hS v v.property (h ▸ v'.property))
    (integralGLResiduePi E ι ((↑) : S → HeightOneSpectrum (𝓞 E)) l)⁻¹
  obtain ⟨⟨a, ha⟩, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective g
  have hred : integralGLResiduePi E ι ((↑) : S → HeightOneSpectrum (𝓞 E)) a =
      (integralGLResiduePi E ι ((↑) : S → HeightOneSpectrum (𝓞 E)) l)⁻¹ := by
    rw [← hg]
    funext v
    rw [integralGLResiduePi_apply, integralAdelicUnitaryGroup.residuePi_apply,
      integralAdelicUnitaryGroup.residueProj_apply,
      integralAdelicUnitaryGroup.integralProj_integralAdelicUnitaryGroupEquiv]
  refine ⟨l * a, ?_, by rw [map_mul, hred, mul_inv_cancel]⟩
  -- `a` is unitary, and `l` is an orthonormal frame of `b`.
  have ha' : a.valᴴ * a.val = 1 := by
    rw [← star_eq_conjTranspose, ← Units.coe_star, ← Units.val_mul, Unitary.star_mul_self_of_mem ha,
      Units.val_one]
  calc (l * a).valᴴ * b * (l * a).val = a.valᴴ * (l.valᴴ * b * l.val) * a.val := by
        rw [Units.val_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hl, Matrix.mul_one, ha']

end TauCeti

namespace Matrix.IsHermitian

/-- **Orthonormal frames over `Ô` trivial at given places.** If the CM field `E` contains a
primitive fourth and a primitive seventh root of unity, every hermitian matrix `b` over the
integral finite adeles `Ô` with unit determinant satisfies `kᴴ * b * k = 1` for some
`k ∈ GL_n(Ô)` whose reduction is `1` at every place of a set `S` of finite places containing the
conjugate of none of its places. -/
theorem exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} (hb : b.IsHermitian)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hdet : IsUnit b.det)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : ∀ v ∈ S, v.conjPlace ∉ S) :
    ∃ k : GL ι (integralAdeles (𝓞 E) E), k.valᴴ * b * k.val = 1 ∧
      integralGLResiduePi E ι ((↑) : S → HeightOneSpectrum (𝓞 E)) k = 1 := by
  obtain ⟨l, hl, hlb⟩ := hb.exists_conjTranspose_mul_mul_eq_one_of_isPrimitiveRoot h₄ h₇ hdet
  exact TauCeti.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    (l := hl.unit) hlb hS

end Matrix.IsHermitian
