/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.FieldTheory.Galois.AlgebraDescent

/-!
# The descent of a real conic without a real point

Complex conjugation on the coefficients is a semilinear action of `Gal(ℂ/ℝ)` on
`A = ℂ[x, y] ⧸ (x² + y² + 1)`. Its invariants are a real form of `A`: an `ℝ`-algebra `A₀` with
`ℂ ⊗[ℝ] A₀ ≃ₐ[ℂ] A`. The algebra `A` has a `ℂ`-point, but `A₀` has no `ℝ`-point, so `A₀` is not
isomorphic to a real form with a real point.

The action is defined for every field extension `L / k`, since the equation has integer
coefficients.
-/

public section

open MvPolynomial
open scoped TensorProduct

namespace TauCeti.Examples.RealConicDescent

/-- The ideal of the conic `x² + y² + 1 = 0` in the affine plane over `L`. -/
noncomputable def conicIdeal (L : Type*) [CommRing L] : Ideal (MvPolynomial (Fin 2) L) :=
  Ideal.span {X 0 ^ 2 + X 1 ^ 2 + 1}

/-- The coordinate ring of the conic `x² + y² + 1 = 0` over `L`. -/
abbrev CoordinateRing (L : Type*) [CommRing L] : Type _ :=
  MvPolynomial (Fin 2) L ⧸ conicIdeal L

variable (k L : Type*) [Field k] [Field L] [Algebra k L]

private theorem map_conicIdeal (σ : L ≃ₐ[k] L) :
    conicIdeal L =
      (conicIdeal L).map (mapEquiv (Fin 2) σ.toRingEquiv : _ →+* MvPolynomial (Fin 2) L) := by
  simp [conicIdeal, Ideal.map_span]

/-- The action of the automorphisms of `L / k` on the coefficients of the coordinate ring. -/
noncomputable def coefficientAction : (L ≃ₐ[k] L) →* RingAut (CoordinateRing L) where
  toFun σ := Ideal.quotientEquiv _ _ (mapEquiv (Fin 2) σ.toRingEquiv) (map_conicIdeal k L σ)
  map_one' := by
    refine RingEquiv.ext fun a ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (Ideal.Quotient.mk _) (by simp [show (1 : L ≃ₐ[k] L).toRingEquiv = .refl L
      from rfl])
  map_mul' σ τ := by
    refine RingEquiv.ext fun a ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (Ideal.Quotient.mk _)
      (MvPolynomial.map_map (τ.toRingEquiv : L →+* L) (σ.toRingEquiv : L →+* L) p).symm

/-- The coefficient action maps the coefficients of a representative. -/
@[simp]
theorem coefficientAction_mk (σ : L ≃ₐ[k] L) (p : MvPolynomial (Fin 2) L) :
    coefficientAction k L σ (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (map (σ.toRingEquiv : L →+* L) p) :=
  (rfl)

/-- The coefficient action is semilinear. -/
theorem coefficientAction_smul (σ : L ≃ₐ[k] L) (c : L) (a : CoordinateRing L) :
    coefficientAction k L σ (c • a) = σ c • coefficientAction k L σ a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← Ideal.Quotient.mkₐ_eq_mk L, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, coefficientAction_mk,
    coefficientAction_mk, ← Ideal.Quotient.mkₐ_eq_mk L, ← map_smul, smul_eq_C_mul, map_mul,
    map_C, ← smul_eq_C_mul]
  rfl

/-- Complex conjugation on the coefficients, as a continuous semilinear action. -/
noncomputable def conjugation : ContinuousSemilinearAction ℝ ℂ (CoordinateRing ℂ) :=
  .ofFinite (coefficientAction ℝ ℂ) (coefficientAction_smul ℝ ℂ)

private theorem false_of_algHom_real {B : Type*} [Semiring B] [Algebra ℝ B] (f : B →ₐ[ℝ] ℝ)
    {x y : B} (h : x ^ 2 + y ^ 2 + 1 = 0) : False := by
  have hf := congrArg f h
  simp only [map_add, map_pow, map_one, map_zero] at hf
  nlinarith [sq_nonneg (f x), sq_nonneg (f y)]

/-- The real form of the conic has no real point. -/
theorem isEmpty_invariants_algHom_real : IsEmpty (conjugation.invariants →ₐ[ℝ] ℝ) := by
  refine ⟨fun f ↦ ?_⟩
  have hX (i : Fin 2) : Ideal.Quotient.mk (conicIdeal ℂ) (X i) ∈ conjugation.invariants :=
    conjugation.mem_invariants.mpr fun σ ↦ by simp [conjugation]
  let x : conjugation.invariants := ⟨_, hX 0⟩
  let y : conjugation.invariants := ⟨_, hX 1⟩
  have h : x ^ 2 + y ^ 2 + 1 = 0 := Subtype.ext <|
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  exact false_of_algHom_real f h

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
