/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandMazur

import TauCeti.Analysis.AbsoluteValue.Complex
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Isometric embeddings of real normed fields

By the real Gelfand–Mazur theorem (`NormedAlgebra.Real.nonempty_algEquiv_or`), every field `F` that
is a normed `ℝ`-algebra is isomorphic as an `ℝ`-algebra either to `ℝ` or to `ℂ`. Combining
`AlgEquiv.norm_map` with the rigidity of absolute values on `ℂ` restricting to `|·|` on `ℝ`
(`AbsoluteValue.eq_norm_of_apply_ofReal`) shows that every `ℝ`-algebra equivalence `F ≃ₐ[ℝ] ℝ`
(from a seminormed `ℝ`-algebra with `‖1‖ = 1`) or `F ≃ₐ[ℝ] ℂ` (from a normed `ℝ`-algebra with
multiplicative norm) preserves the norm (`AlgEquiv.abs_apply_of_real`,
`AlgEquiv.norm_apply_of_complex`), and hence is an isometry (`AlgEquiv.isometry`,
`AlgEquiv.isometry_of_complex`).

Consequently a normed field `E` equipped with a norm-preserving ring homomorphism `ℝ →+* E` is
isometrically isomorphic to `ℝ` or to `ℂ` (`RingHom.exists_ringEquiv_real_or_complex`).

In particular every normed field `F` over `ℝ` admits a norm-preserving `ℝ`-algebra homomorphism
`F →ₐ[ℝ] ℂ` (`NormedAlgebra.Real.exists_algHom_complex_norm_eq`). More generally, any normed field
equipped with a norm-preserving ring homomorphism `ℝ →+* E` admits a norm-preserving ring
homomorphism `E →+* ℂ` compatible with `ℝ →+* ℂ`
(`RingHom.exists_comp_eq_ofRealHom_and_norm_eq`). Applied to the completion of a field at an
absolute value lying over an infinite place, this produces a complex embedding realizing that
absolute value.

A normed field which is a real normed space is therefore complete
(`NormedField.completeSpace_of_normedSpace_real`).

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  §1.2 (Theorem 1.2.4, Ostrowski's theorem).
-/

public section

namespace AlgEquiv

/-- Every `ℝ`-algebra equivalence from a seminormed `ℝ`-algebra `F` with `‖1‖ = 1` to `ℝ` sends
`x` to a real number of absolute value `‖x‖`. -/
@[simp]
theorem abs_apply_of_real {F : Type*} [SeminormedRing F] [NormOneClass F] [NormedAlgebra ℝ F]
    (e : F ≃ₐ[ℝ] ℝ) (x : F) : |e x| = ‖x‖ :=
  (Real.norm_eq_abs _).symm.trans (e.norm_map x)

/-- Every `ℝ`-algebra equivalence from a normed `ℝ`-algebra `F` with multiplicative norm to `ℂ`
preserves the norm. -/
@[simp]
theorem norm_apply_of_complex {F : Type*} [NormedRing F] [NormMulClass F] [NormedAlgebra ℝ F]
    (e : F ≃ₐ[ℝ] ℂ) (x : F) : ‖e x‖ = ‖x‖ := by
  have : Nontrivial F := e.symm.injective.nontrivial
  have : NormOneClass F := NormMulClass.toNormOneClass
  have h := ((IsAbsoluteValue.toAbsoluteValue (norm : F → ℝ)).comp
    (f := e.symm.toRingHom) e.symm.injective).eq_norm_of_apply_ofReal
    (fun r ↦ by
      simp only [AbsoluteValue.comp_apply, IsAbsoluteValue.toAbsoluteValue_apply,
        RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, RingHom.coe_coe]
      have hr : (r : ℂ) = algebraMap ℝ ℂ r := rfl
      rw [hr, e.symm.commutes, norm_algebraMap', Real.norm_eq_abs]) (e x)
  simpa using h.symm

/-- Every `ℝ`-algebra equivalence from a normed `ℝ`-algebra `F` with multiplicative norm to `ℂ` is
an isometry. -/
theorem isometry_of_complex {F : Type*} [NormedRing F] [NormMulClass F] [NormedAlgebra ℝ F]
    (e : F ≃ₐ[ℝ] ℂ) : Isometry e :=
  AddMonoidHomClass.isometry_of_norm e e.norm_apply_of_complex

end AlgEquiv

namespace NormedAlgebra.Real

/-- Every normed field `ℝ`-algebra admits a norm-preserving `ℝ`-algebra homomorphism into `ℂ`. -/
theorem exists_algHom_complex_norm_eq (F : Type*) [NormedField F] [NormedAlgebra ℝ F] :
    ∃ φ : F →ₐ[ℝ] ℂ, ∀ x : F, ‖φ x‖ = ‖x‖ := by
  rcases nonempty_algEquiv_or F with h | h
  · obtain ⟨e⟩ := h
    refine ⟨(Algebra.ofId ℝ ℂ).comp e.toAlgHom, fun x ↦ ?_⟩
    rw [AlgHom.comp_apply, Algebra.ofId_apply, norm_algebraMap', AlgEquiv.coe_toAlgHom,
      e.norm_map]
  · obtain ⟨e⟩ := h
    refine ⟨e.toAlgHom, fun x ↦ ?_⟩
    simpa only [AlgEquiv.coe_toAlgHom] using e.norm_apply_of_complex x

end NormedAlgebra.Real

namespace NormedField

/-- A normed field that is a real normed space is complete, since by the real Gelfand–Mazur theorem
it is finite-dimensional over `ℝ`. This is not an instance, since every search for a complete space
would try it. -/
theorem completeSpace_of_normedSpace_real (F : Type*) [NormedField F] [NormedSpace ℝ F] :
    CompleteSpace F := by
  -- Multiplication by an element of `F` is continuous and additive, so it is `ℝ`-linear.
  have h (r : ℝ) (x y : F) : r • x * y = r • (x * y) :=
    map_real_smul (AddMonoidHom.mulRight y) (continuous_mul_const y) r x
  let : NormedAlgebra ℝ F :=
    { Algebra.ofModule h fun r x y ↦ by rw [mul_comm, h, mul_comm] with
      norm_smul_le := norm_smul_le }
  have : FiniteDimensional ℝ F := by
    rcases NormedAlgebra.Real.nonempty_algEquiv_or F with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact e.symm.toLinearEquiv.finiteDimensional
    · exact e.symm.toLinearEquiv.finiteDimensional
  exact FiniteDimensional.completeSpace ℝ F

end NormedField

namespace RingHom

/-- **Isometric real Gelfand–Mazur.** A normed field `E` equipped with a norm-preserving ring
homomorphism `ι : ℝ →+* E` is isometrically isomorphic to `ℝ` or to `ℂ`, by a ring isomorphism
carrying `ι` to the identity of `ℝ` or to `Complex.ofRealHom`. -/
theorem exists_ringEquiv_real_or_complex {E : Type*} [NormedField E] (ι : ℝ →+* E)
    (hι : ∀ r : ℝ, ‖ι r‖ = |r|) :
    (∃ e : E ≃+* ℝ, e.toRingHom.comp ι = RingHom.id ℝ ∧ ∀ x : E, ‖e x‖ = ‖x‖) ∨
      ∃ e : E ≃+* ℂ, e.toRingHom.comp ι = Complex.ofRealHom ∧ ∀ x : E, ‖e x‖ = ‖x‖ := by
  let hnorm : @NormedAlgebra ℝ E _ _ :=
    { toAlgebra := ι.toAlgebra
      norm_smul_le r x := by
        let := ι.toAlgebra
        rw [Algebra.smul_def, norm_mul, RingHom.algebraMap_toAlgebra, hι, Real.norm_eq_abs] }
  rcases @NormedAlgebra.Real.nonempty_algEquiv_or E _ hnorm with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · refine .inl ⟨e.toRingEquiv, RingHom.ext fun r ↦ ?_, e.norm_map⟩
    simpa [RingHom.algebraMap_toAlgebra] using e.commutes r
  · refine .inr ⟨e.toRingEquiv, RingHom.ext fun r ↦ ?_, e.norm_apply_of_complex⟩
    simpa [RingHom.algebraMap_toAlgebra] using e.commutes r

/-- Any normed field `E` equipped with a norm-preserving ring homomorphism `ι : ℝ →+* E` admits a
norm-preserving ring homomorphism `φ : E →+* ℂ` extending `Complex.ofRealHom` along `ι`. -/
theorem exists_comp_eq_ofRealHom_and_norm_eq {E : Type*} [NormedField E] (ι : ℝ →+* E)
    (hι : ∀ r : ℝ, ‖ι r‖ = |r|) :
    ∃ φ : E →+* ℂ, φ.comp ι = Complex.ofRealHom ∧ ∀ x : E, ‖φ x‖ = ‖x‖ := by
  rcases ι.exists_ringEquiv_real_or_complex hι with ⟨e, he, hn⟩ | ⟨e, he, hn⟩
  · refine ⟨Complex.ofRealHom.comp e.toRingHom, ?_, fun x ↦ ?_⟩
    · rw [RingHom.comp_assoc, he, RingHom.comp_id]
    · rw [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real]
      exact hn x
  · exact ⟨e.toRingHom, he, hn⟩

end RingHom
