/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GluedBasis
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Frame

/-!
# Finite frames of graded Gram matrices from glued bases

On `(X ⊕ Unit) ⊕ Fin s`, the glued basis `B = TauCeti.gradedGluedBasis X s u a π` carries the
graded Gram matrix `J = TauCeti.gradedGram (X ⊕ Unit) s N` to `TauCeti.gradedGluedGram X s N`
when `π * star π = N`. Over the finite adeles of a CM field, for `N` integral, that matrix is the
image of a hermitian matrix over the integral finite adeles `Ô` with unit determinant. So, when the
field contains a primitive fourth and a primitive seventh root of unity, `x = B * k` satisfies
`xᴴ * J * x = 1` for some `k ∈ GL_n(Ô)` trivial at the places of a family of finite places,
none conjugate to another or to itself (so all split). The columns of `x` span the same
`Ô`-lattice as those of `B`. This is the finite counterpart of the archimedean frames in
`TauCeti.exists_star_mul_gradedGram_mul_eq_diagonal_sign`.

## Main results

* `TauCeti.exists_conjTranspose_mul_gradedGram_mul_eq_one_and_integralGLResiduePi_eq_one`: the
  finite frame of a graded Gram matrix, a glued basis times an integral matrix trivial at the
  places `wᵢ`.

## References

The finite part of the point in the proof of
`New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` in `New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean][short-proof] (Apache 2.0, Copyright 2026 Anthropic, PBC), there for the
ideles and places of the lower theta chain, here for any glued basis and any family of places.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (X : Type*) [Fintype X]
  [DecidableEq X] (s : ℕ)

/-- **Finite frames of the graded Gram matrix from a glued basis.** Let `E` be a CM field
containing a primitive fourth and a primitive seventh root of unity, `N` an integral finite
adele and `π` a finite idele with `π * star π = N`. For the glued basis
`B = gradedGluedBasis X s u a π` of the graded Gram matrix `J = gradedGram (X ⊕ Unit) s N` over
the finite adeles, some `k ∈ GL_n(Ô)` whose reduction is `1` at every place of a family `w` of
finite places, with no `wᵢ` conjugate to any `wⱼ` (so every `wᵢ` is split), satisfies
`xᴴ * J * x = 1` for `x = B * k`. -/
theorem exists_conjTranspose_mul_gradedGram_mul_eq_one_and_integralGLResiduePi_eq_one
    {N : integralAdeles (𝓞 E) E} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {π : 𝔸ᶠ[E]ˣ} (hπ : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = N)
    (u : unitary 𝔸ᶠ[E]) (a : 𝔸ᶠ[E]ˣ) {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}
    (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    ∃ k : GL ((X ⊕ Unit) ⊕ Fin s) (integralAdeles (𝓞 E) E),
      (gradedGluedBasis X s u a π * (integralGL E _ k).val)ᴴ *
          gradedGram (X ⊕ Unit) s (N : 𝔸ᶠ[E]) *
          (gradedGluedBasis X s u a π * (integralGL E _ k).val) = 1 ∧
        integralGLResiduePi E _ w k = 1 := by
  -- `N = π * star π` is self-conjugate.
  have hN : star N = N := Subtype.ext <| by
    rw [coe_star_integralAdeles, ← hπ, star_mul, star_star, mul_comm]
  obtain ⟨k, hk, hred⟩ :=
    Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
      (isHermitian_gradedGluedGram (X := X) (s := s) hN) h₄ h₇
      (isUnit_det_gradedGluedGram (X := X) (s := s) N) hconj
  refine ⟨k, ?_, hred⟩
  let φ : integralAdeles (𝓞 E) E →+* 𝔸ᶠ[E] := (integralAdeles (𝓞 E) E).val.toRingHom
  have hφx (x : integralAdeles (𝓞 E) E) : φ x = (x : 𝔸ᶠ[E]) := by
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val]
  have hφ : Function.Semiconj φ star star := fun x ↦ by
    rw [hφx, hφx, coe_star_integralAdeles]
  set B := gradedGluedBasis X s u a π
  -- The image of `k` in `GL_n(𝔸_f)` is `k` with its entries read in `𝔸_f`.
  have hK : (integralGL E _ k).val = k.val.map φ :=
    Matrix.ext fun i j ↦ by rw [Matrix.map_apply, integralGL_apply, hφx]
  rw [hK, conjTranspose_mul, ← conjTranspose_map _ hφ]
  calc (k.valᴴ.map φ * Bᴴ * gradedGram (X ⊕ Unit) s (N : 𝔸ᶠ[E]) * (B * k.val.map φ))
      = k.valᴴ.map φ * (Bᴴ * gradedGram (X ⊕ Unit) s (N : 𝔸ᶠ[E]) * B) * k.val.map φ := by
        simp only [Matrix.mul_assoc]
    _ = (k.valᴴ * gradedGluedGram X s N * k.val).map φ := by
      rw [conjTranspose_gradedGluedBasis_mul_gradedGram_mul hπ,
        ← hφx N, ← gradedGluedGram_map, Matrix.map_mul, Matrix.map_mul]
    _ = 1 := by rw [hk, Matrix.map_one _ φ.map_zero φ.map_one]

end TauCeti
