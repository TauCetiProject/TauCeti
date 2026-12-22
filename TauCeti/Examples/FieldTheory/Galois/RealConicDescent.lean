/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.FieldTheory.Galois.AlgebraDescent
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Ring.Semireal
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# The descent of a real conic without a real point

Complex conjugation on the coefficients is a semilinear action of `Gal(ℂ/ℝ)` on
`A = ℂ[x, y] ⧸ (x² + y² + 1)`. Its invariants are a real form of `A`: an `ℝ`-algebra `A₀` with
`ℂ ⊗[ℝ] A₀ ≃ₐ[ℂ] A`. The algebra `A` has a `ℂ`-point, but `A₀` has no `ℝ`-point, so `A₀` is not
isomorphic to a real form with a real point.

The action is defined for every commutative ring `L` that is an algebra over a commutative
semiring `k`, since the equation has integer coefficients.
-/

public section

open MvPolynomial
open scoped TensorProduct

namespace TauCeti.Examples.RealConicDescent

/-- The ideal of the conic `x² + y² + 1 = 0` in the affine plane over `L`. -/
noncomputable def conicIdeal (L : Type*) [CommRing L] : Ideal (MvPolynomial (Fin 2) L) :=
  Ideal.span {X 0 ^ 2 + X 1 ^ 2 + 1}

/-- The ideal of the conic is the principal ideal of `x² + y² + 1`. -/
theorem conicIdeal_def (L : Type*) [CommRing L] :
    conicIdeal L = Ideal.span {(X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) L)} :=
  (rfl)

/-- The coordinate ring of the conic `x² + y² + 1 = 0` over `L`. -/
abbrev CoordinateRing (L : Type*) [CommRing L] : Type _ :=
  MvPolynomial (Fin 2) L ⧸ conicIdeal L

variable (k L : Type*) [CommSemiring k] [CommRing L] [Algebra k L]

private theorem map_conicIdeal (σ : L ≃ₐ[k] L) :
    conicIdeal L =
      (conicIdeal L).map (mapEquiv (Fin 2) σ.toRingEquiv : _ →+* MvPolynomial (Fin 2) L) := by
  simp [conicIdeal_def, Ideal.map_span]

/-- The action of the automorphisms of `L / k` on the coefficients of the coordinate ring. -/
noncomputable def coefficientAction : (L ≃ₐ[k] L) →* RingAut (CoordinateRing L) :=
  MonoidHom.quotientRingAut
    ({ toFun := fun σ ↦ mapEquiv (Fin 2) (σ : L ≃+* L)
       map_one' := by rw [AlgEquiv.toRingEquiv_one, mapEquiv_refl, RingAut.one_eq_refl]
       map_mul' := fun σ τ ↦ by
         rw [AlgEquiv.toRingEquiv_mul]
         exact (mapEquiv_trans _ _ _).symm } :
      (L ≃ₐ[k] L) →* RingAut (MvPolynomial (Fin 2) L))
    (conicIdeal L) fun σ ↦ (map_conicIdeal k L σ).symm

/-- The coefficient action maps the coefficients of a representative. -/
@[simp]
theorem coefficientAction_mk (σ : L ≃ₐ[k] L) (p : MvPolynomial (Fin 2) L) :
    coefficientAction k L σ (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (map (σ.toRingEquiv : L →+* L) p) := by
  simp [coefficientAction]

/-- The coefficient action is semilinear. -/
theorem coefficientAction_smul (σ : L ≃ₐ[k] L) (c : L) (a : CoordinateRing L) :
    coefficientAction k L σ (c • a) = σ c • coefficientAction k L σ a := by
  have hc : coefficientAction k L σ (algebraMap L (CoordinateRing L) c) =
      algebraMap L (CoordinateRing L) (σ c) := by
    simp [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  have hs (d : L) (b : CoordinateRing L) : d • b = algebraMap L (CoordinateRing L) d * b :=
    Algebra.smul_def d b
  rw [hs, hs, map_mul, hc]

/-- Complex conjugation on the coefficients, as a continuous semilinear action. -/
noncomputable def conjugation : ContinuousSemilinearAction ℝ ℂ (CoordinateRing ℂ) :=
  .ofFinite (coefficientAction ℝ ℂ) (coefficientAction_smul ℝ ℂ)

/-- The action of `conjugation` is the coefficient action. -/
@[simp]
theorem conjugation_ρ : conjugation.ρ = coefficientAction ℝ ℂ :=
  ContinuousSemilinearAction.ofFinite_ρ _ _

/-- The real form of the conic has no real point. -/
theorem isEmpty_invariants_algHom_real : IsEmpty (conjugation.invariants →ₐ[ℝ] ℝ) := by
  refine ⟨fun f ↦ ?_⟩
  have hX (i : Fin 2) : Ideal.Quotient.mk (conicIdeal ℂ) (X i) ∈ conjugation.invariants :=
    conjugation.mem_invariants.mpr fun σ ↦ by simp
  let x : conjugation.invariants := ⟨_, hX 0⟩
  let y : conjugation.invariants := ⟨_, hX 1⟩
  have h₀ : Ideal.Quotient.mk (conicIdeal ℂ) (X 0 ^ 2 + X 1 ^ 2 + 1) = 0 :=
    by rw [conicIdeal_def, Ideal.Quotient.mk_singleton_self]
  simp only [map_add, map_pow, map_one] at h₀
  have h : x ^ 2 + y ^ 2 + 1 = 0 := Subtype.ext <| by
    push_cast
    exact h₀
  have := IsSemireal.of_ringHom f
  exact ((IsSquare.sq x).isSumSq.add (IsSquare.sq y).isSumSq).one_add_ne_zero
    ((add_comm _ _).trans h)

/-- The conic has a complex point, `(i, 0)`. -/
theorem nonempty_coordinateRing_algHom_complex : Nonempty (CoordinateRing ℂ →ₐ[ℂ] ℂ) := by
  let g : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ := aeval ![Complex.I, 0]
  have hg : conicIdeal ℂ ≤ RingHom.ker g.toRingHom :=
    Ideal.span_le.mpr (by simp [Set.singleton_subset_iff, g, RingHom.mem_ker])
  exact ⟨Ideal.Quotient.liftₐ _ g fun p hp ↦ RingHom.mem_ker.mp (hg hp)⟩

/-- Galois descent for the real form: extending its scalars to `ℂ` recovers the conic. -/
noncomputable example : ℂ ⊗[ℝ] conjugation.invariants ≃ₐ[ℂ] CoordinateRing ℂ := by
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  have := IsAlgClosure.isGalois ℝ ℂ
  exact conjugation.baseChangeEquiv

end TauCeti.Examples.RealConicDescent
