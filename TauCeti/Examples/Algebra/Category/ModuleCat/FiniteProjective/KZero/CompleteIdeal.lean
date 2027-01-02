/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.LeftModules
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.CompleteIdeal
import TauCeti.Algebra.MonoidAlgebra.AdicComplete
import TauCeti.Algebra.MonoidAlgebra.Ker
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.Data.ZMod.Ideal
import TauCeti.RingTheory.FilteredAlgebra.Idempotent
import TauCeti.RingTheory.Idempotents.Lifting.Jacobson
import TauCeti.RingTheory.LocalRing.RingHom.Matrix
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Checks for the invariance of `K₀` under complete ideals

* **Nilpotent ideals.** `K₀(ℤ/pʳ) → K₀(𝔽_p)` is bijective and sends the class of the ring to the
  class of the ring, on left modules, on right modules and for Quillen's `K₀`. For a left Artinian
  ring, `K₀(R) → K₀(R ⧸ J)` is bijective, where `J` is the Jacobson radical.
* **Polynomial and Laurent extensions.** If `R →+* S` is surjective with nilpotent kernel, then
  `K₀(R[X]) → K₀(S[X])` and `K₀(R[T;T⁻¹]) → K₀(S[T;T⁻¹])` are bijective too.
* **Complete ideals which are not nilpotent.** The reduction `K₀(ℤ_p[G]) → K₀((ℤ_p ⧸ p)[G])` is
  bijective for a finite group `G`, and so is `K₀(A⟦X⟧) → K₀(A)`, `X ↦ 0`, for a commutative ring
  `A`.
* **Conjugacy.** Two idempotent matrices with the same reduction modulo an ideal in the radical are
  conjugate by an invertible matrix which reduces to `1`.
* **The zero ideal.** `K₀(R) → K₀(R ⧸ 0)` is bijective for every ring `R`.
-/

public section

open TauCeti

universe u

namespace TauCeti.KZeroCompleteIdealChecks

section Nilpotent

variable {p r : ℕ}

private theorem isNilpotent_ker_castHom (hr : r ≠ 0) :
    IsNilpotent (RingHom.ker (ZMod.castHom (dvd_pow_self p hr) (ZMod p))) := by
  refine ⟨r, ?_⟩
  rw [ZMod.ker_castHom_eq_span, Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self]
  simp

/-- `K₀(ℤ/pʳ) → K₀(ℤ/p)` is bijective. -/
theorem map_castHom_bijective (hr : r ≠ 0) :
    Function.Bijective (KZero.map (ZMod.castHom (dvd_pow_self p hr) (ZMod p))) :=
  KZero.map_bijective_of_isNilpotent_ker (ZMod.castHom_surjective _) (isNilpotent_ker_castHom hr)

/-- The same for classes of left modules. -/
example (hr : r ≠ 0) : Function.Bijective
    (ZMod.castHom (dvd_pow_self p hr) (ZMod p)).finiteProjectiveModulesK0Extend :=
  (RingHom.finiteProjectiveModulesK0Extend_bijective_iff _).2 (map_castHom_bijective hr)

/-- The same for Quillen's `K₀`. -/
example (hr : r ≠ 0) : Function.Bijective
    (AlgebraicKGroup.map (ZMod.castHom (dvd_pow_self p hr) (ZMod p)) 0) :=
  (AlgebraicKGroup.map_zero_bijective_iff _).2 (map_castHom_bijective hr)

/-- The class of `ℤ/pʳ` goes to the class of `ℤ/p`. -/
example (hr : r ≠ 0) : KZero.map (ZMod.castHom (dvd_pow_self p hr) (ZMod p))
      (SplitK0.of (finiteProjectiveModulesRegular (ZMod (p ^ r))ᵐᵒᵖ)) =
    SplitK0.of.{0} (finiteProjectiveModulesRegular (ZMod p)ᵐᵒᵖ) :=
  KZero.map_of_finiteProjectiveModulesRegular _

/-- Over a left Artinian ring, `K₀` is that of the semisimple quotient by the radical. -/
noncomputable example (R : Type u) [Ring R] [IsArtinianRing R] :
    KZero R ≃+ KZero (R ⧸ Ring.jacobson R) :=
  KZero.quotientEquiv (Ideal.isCompleteFiltration_algFiltration_of_isNilpotent
    (IsArtinianRing.isNilpotent_jacobson R))

variable {R S : Type u} [Ring R] [Ring S] {f : R →+* S}

/-- Nilpotent invariance of `K₀` passes to polynomial rings. -/
example (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f)) :
    Function.Bijective (KZero.map (Polynomial.mapRingHom f)) :=
  KZero.map_bijective_of_isNilpotent_ker (Polynomial.map_surjective f hf)
    (Polynomial.isNilpotent_ker_mapRingHom hker)

open LaurentPolynomial in
/-- Nilpotent invariance of `K₀` passes to Laurent polynomial rings. -/
example (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f)) :
    Function.Bijective (KZero.map (AddMonoidAlgebra.mapRingHom ℤ f : R[T;T⁻¹] →+* S[T;T⁻¹])) :=
  KZero.map_bijective_of_isNilpotent_ker (AddMonoidAlgebra.map_surjective f.toAddMonoidHom hf)
    (AddMonoidAlgebra.isNilpotent_ker_mapRingHom hker)

end Nilpotent

section Complete

/-- Reduction modulo `I` of the group ring of a finite group over an `I`-adically complete
commutative ring. -/
theorem map_mapRingHom_bijective {A : Type u} [CommRing A] (I : Ideal A) [IsAdicComplete I A]
    (G : Type u) [Group G] [Finite G] :
    Function.Bijective (KZero.map (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I))) :=
  KZero.map_bijective_of_isAdicComplete I
    (MonoidAlgebra.map_surjective (Ideal.Quotient.mk I).toAddMonoidHom Ideal.Quotient.mk_surjective)
    (by rw [MonoidAlgebra.ker_mapRingHom, Ideal.mk_ker])

/-- The group ring `ℤ_p[ℤ/ℓ]` and its reduction modulo `p`. -/
example (p ℓ : ℕ) [Fact p.Prime] [NeZero ℓ] :
    Function.Bijective (KZero.map (MonoidAlgebra.mapRingHom (Multiplicative (ZMod ℓ))
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p])))) :=
  map_mapRingHom_bijective _ _

/-- The ideal `(X)` of `A⟦X⟧` is complete but not nilpotent for `A ≠ 0`. -/
example (A : Type u) [CommRing A] :
    Function.Bijective (KZero.map (PowerSeries.constantCoeff (R := A))) :=
  KZero.map_bijective_of_isAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries A)})
    PowerSeries.constantCoeff_surj
    (by rw [PowerSeries.ker_constantCoeff, Algebra.algebraMap_self, Ideal.map_id])

end Complete

/-- Two lifts of the same idempotent matrix are conjugate by a matrix which reduces to `1`. -/
example {R S n : Type*} [Ring R] [Ring S] [Fintype n] [DecidableEq n] {f : R →+* S}
    (hJ : RingHom.ker f ≤ Ring.jacobson R) {e e' : Matrix n n R} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e') (h : e.map f = e'.map f) :
    ∃ u : (Matrix n n R)ˣ, u.val.map f = 1 ∧ u⁻¹.val * e * u.val = e' := by
  have hJ' := RingHom.ker_mapMatrix_le_jacobson (n := n) hJ
  obtain ⟨u, hu, -, hconj⟩ :=
    he.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson hJ' he' (by simpa using h)
  exact ⟨u, by simpa using hu, hconj⟩

/-- The zero ideal is nilpotent, and the quotient by it changes nothing. -/
noncomputable example (R : Type u) [Ring R] : KZero R ≃+ KZero (R ⧸ (⊥ : Ideal R)) :=
  KZero.quotientEquiv (Ideal.isCompleteFiltration_algFiltration_of_isNilpotent ⟨1, by simp⟩)

end TauCeti.KZeroCompleteIdealChecks
