/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GluedBasis
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnimodularHermitian

/-!
# Orthonormal frames over the integral finite adeles, trivial at given places

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, and
`Ô` its integral finite adeles. A hermitian matrix `b` over `Ô` with unit determinant has an
orthonormal frame `k ∈ GL_n(Ô)`, so that `kᴴ * b * k = 1`; any other is `k * g` with `g` an
integral unitary matrix. For a set `S` of finite places containing the conjugate of none of its
places, the reduction of integral unitary matrices at the places of `S` is surjective, so `g` can
be chosen to undo the reductions of `k`: the frame `k * g` reduces to `1` at every place of `S`.

Applied to the Gram matrix of a glued basis `B` of the graded Gram matrix `J` over the finite
adeles, this gives a finite frame `x = B * k` with `xᴴ * J * x = 1` and `k` integral and trivial
at every place of `S`. This is the finite part of the point of a hermitian space with graded Gram
matrix, whose lattice is the glued lattice.

## Main results

* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one_and_residue_eq_one`: the orthonormal
  frame over `Ô`, trivial at the places of `S`.
* `TauCeti.exists_gradedGluedBasis_mul_integralGL_frame`: the finite frame of a graded Gram
  matrix, a glued basis times an integral matrix trivial at the places of `S`.

## References

The finite part of the point in the proof of
`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` in `New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean][short-proof] (Apache 2.0, Copyright 2026 Anthropic, PBC), there for the
ideles and places of the lower theta chain, here for any glued basis and any set of places.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public section

open IsDedekindDomain IsLocalRing Matrix NumberField NumberField.IsCMField TauCeti
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace Matrix.IsHermitian

/-- **Orthonormal frames over `Ô` trivial at given places.** If the CM field `E` contains a
primitive fourth and a primitive seventh root of unity, every hermitian matrix `b` over the
integral finite adeles `Ô` with unit determinant satisfies `kᴴ * b * k = 1` for some
`k ∈ GL_n(Ô)` whose reduction is `1` at every place of a set `S` of finite places containing the
conjugate of none of its places. -/
theorem exists_conjTranspose_mul_mul_eq_one_and_residue_eq_one
    {b : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)} (hb : b.IsHermitian)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hdet : IsUnit b.det)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : ∀ v ∈ S, v.conjPlace ∉ S) :
    ∃ k : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E),
      (k : Matrix ι ι _)ᴴ * b * (k : Matrix ι ι _) = 1 ∧ ∀ v ∈ S,
        GeneralLinearGroup.map (residue (v.adicCompletionIntegers E))
          (GeneralLinearGroup.map (FiniteAdeleRing.integralProj E v) k) = 1 := by
  obtain ⟨l, hl, hlb⟩ := hb.exists_conjTranspose_mul_mul_eq_one_of_isPrimitiveRoot h₄ h₇ hdet
  -- An integral unitary matrix `a` whose reductions are the inverses of those of `l`.
  obtain ⟨g, -, hg⟩ := integralAdelicUnitaryGroup.exists_mem_supportedOn_residuePi_eq
    (w := ((↑) : S → HeightOneSpectrum (𝓞 E))) Subtype.val_injective
    (fun v v' h ↦ hS v v.property (h ▸ v'.property))
    fun v ↦ (GeneralLinearGroup.map (residue (v.val.adicCompletionIntegers E))
      (GeneralLinearGroup.map (FiniteAdeleRing.integralProj E v.val) hl.unit))⁻¹
  obtain ⟨⟨a, ha⟩, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective g
  refine ⟨hl.unit * a, ?_, fun v hv ↦ ?_⟩
  · -- `a` is unitary, and `l` is an orthonormal frame of `b`.
    have ha' : a.valᴴ * a.val = 1 := by
      simpa only [Units.ext_iff, Units.val_mul, Units.coe_star, star_eq_conjTranspose,
        Units.val_one] using (Unitary.mem_iff.1 ha).1
    calc (hl.unit * a).valᴴ * b * (hl.unit * a).val
        = a.valᴴ * (lᴴ * b * l) * a.val := by
          rw [Units.val_mul, IsUnit.unit_spec, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hlb, Matrix.mul_one, ha']
  · have hgi := congrFun hg ⟨v, hv⟩
    rw [integralAdelicUnitaryGroup.residuePi_apply, integralAdelicUnitaryGroup.residueProj_apply,
      integralAdelicUnitaryGroup.integralProj_integralAdelicUnitaryGroupEquiv] at hgi
    rw [map_mul, map_mul, hgi, mul_inv_cancel]

end Matrix.IsHermitian

namespace TauCeti

variable (X : Type*) [Fintype X] [DecidableEq X] (s : ℕ)

/-- **Finite frames of the graded Gram matrix from a glued basis.** Let `E` be a CM field
containing a primitive fourth and a primitive seventh root of unity, `N` an integral finite
adele and `π` a finite idele with `π π̄ = N`. For a glued basis `B` of the graded
Gram matrix `J = gradedGram (X ⊕ Unit) s N` over the finite adeles, some `k ∈ GL_n(Ô)` whose
reduction is `1` at every place of a set `S` of finite places containing the conjugate of none of
its places satisfies `xᴴ * J * x = 1` for `x = B * k`. -/
theorem exists_gradedGluedBasis_mul_integralGL_frame
    {N : FiniteAdeleRing.integralAdeles (𝓞 E) E} {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {π : 𝔸ᶠ[E]ˣ}
    (hπ : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = N) (u : unitary 𝔸ᶠ[E]) (a : 𝔸ᶠ[E]ˣ)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : ∀ v ∈ S, v.conjPlace ∉ S) :
    ∃ k : GL ((X ⊕ Unit) ⊕ Fin s) (FiniteAdeleRing.integralAdeles (𝓞 E) E),
      (gradedGluedBasis X s u a π * (FiniteAdeleRing.integralGL E _ k : Matrix _ _ 𝔸ᶠ[E]))ᴴ *
          gradedGram (X ⊕ Unit) s (N : 𝔸ᶠ[E]) *
          (gradedGluedBasis X s u a π * (FiniteAdeleRing.integralGL E _ k : Matrix _ _ 𝔸ᶠ[E])) =
        1 ∧ ∀ v ∈ S,
        GeneralLinearGroup.map (residue (v.adicCompletionIntegers E))
          (GeneralLinearGroup.map (FiniteAdeleRing.integralProj E v) k) = 1 := by
  -- `N = π π̄` is self-conjugate.
  have hN : star N = N := Subtype.ext <| by
    rw [coe_star_integralAdeles, ← hπ, star_mul, star_star, mul_comm]
  obtain ⟨k, hk, hred⟩ :=
    (isHermitian_gradedGluedGram (X := X) (s := s) hN :
      (gradedGluedGram X s N).IsHermitian).exists_conjTranspose_mul_mul_eq_one_and_residue_eq_one
      h₄ h₇ (isUnit_det_gradedGluedGram (X := X) (s := s) N) hS
  refine ⟨k, ?_, hred⟩
  let φ : FiniteAdeleRing.integralAdeles (𝓞 E) E →+* 𝔸ᶠ[E] :=
    (FiniteAdeleRing.integralAdeles (𝓞 E) E).subtype
  -- The image of `k` in `GL_n(𝔸_f)` is `k` with its entries read in `𝔸_f`.
  have hK : (FiniteAdeleRing.integralGL E _ k : Matrix _ _ 𝔸ᶠ[E]) = (k : Matrix _ _ _).map φ :=
    Matrix.ext fun i j ↦ FiniteAdeleRing.integralGL_apply k i j
  have hφ : Function.Semiconj φ star star := coe_star_integralAdeles
  set B := gradedGluedBasis X s u a π
  rw [hK, conjTranspose_mul, ← conjTranspose_map _ hφ]
  calc (k : Matrix _ _ _)ᴴ.map φ * Bᴴ * gradedGram (X ⊕ Unit) s (N : 𝔸ᶠ[E]) *
        (B * (k : Matrix _ _ _).map φ)
      = (k : Matrix _ _ _)ᴴ.map φ * (Bᴴ * gradedGram (X ⊕ Unit) s (N : 𝔸ᶠ[E]) * B) *
          (k : Matrix _ _ _).map φ := by simp only [Matrix.mul_assoc]
    _ = ((k : Matrix _ _ _)ᴴ * gradedGluedGram X s N * (k : Matrix _ _ _)).map φ := by
      -- `N` read in `𝔸_f` is its image under the inclusion `φ`.
      rw [conjTranspose_gradedGluedBasis_mul_gradedGram_mul hπ,
        show (N : 𝔸ᶠ[E]) = φ N from rfl, ← gradedGluedGram_map, Matrix.map_mul, Matrix.map_mul]
    _ = 1 := by rw [hk, Matrix.map_one _ φ.map_zero φ.map_one]

end TauCeti
