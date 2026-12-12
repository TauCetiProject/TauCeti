/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.Coefficient
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurOrthogonality
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Dimension

/-!
# The Weyl dimension formula as an `L²` norm on unitary groups

For a weight `w : Fin n → ℤ`, let `m_w(g) = Matrix.principalMinorProd g w` be the product of
principal minors of weight `w`. On the unitary group `U(n)` with its normalized Haar measure,

`∫_{U(n)} |m_w(u)|² du = 1 / dim(λ)`,

where `λ = dominantWeightOf w` is the dominant representative of `w` and
`dim(λ) = weylDimension λ` is given by Weyl's dimension formula. The same holds on a finite
product `∏_τ U(N_τ)` for the product `∏_τ m_{w τ}(u τ)`.

The proof is Schur orthogonality. Twisting by a power `e` of the determinant and sorting the
entries of `w` by a permutation `p`, `w a = e + μ.rowLen (p a)` for the Young diagram
`μ = λ.detShiftShape`. The pure tensor `v` of the permutation-matrix evaluation vectors is a
highest weight vector of the irreducible unitary representation `kroneckerPiSchurRep` on
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ`, and its diagonal coefficient for the invariant Gram form is
the product of principal minors (the multi-place highest coefficient of
`TauCeti.DualWeylModule.kroneckerPiSchurRep` in `DualWeylModule.Highest.Coefficient`).
Schur orthogonality for that form
(`TauCeti.DualWeylModule.integral_kroneckerPiSchurRep_mul_gram`) integrates
`m_w(u) · m_w(u⁻¹)` to the inverse of the dimension, which is the number of semistandard tableaux,
that is `weylDimension λ` by the Gelfand–Tsetlin count. Finally `m_w(u⁻¹)` is the complex
conjugate of `m_w(u)` because `u⁻¹ = uᴴ` (`Matrix.UnitaryGroup.principalMinorProd_inv`).

## Main results

* `TauCeti.integral_norm_prod_principalMinorProd_sq`: on `∏_τ U(N_τ)`,
  `∫ |∏_τ m_{w τ}(u τ)|² = (∏_τ weylDimension (dominantWeightOf (w τ)))⁻¹`.
* `TauCeti.integral_norm_principalMinorProd_sq`: on `U(n)`,
  `∫ |m_w(u)|² = (weylDimension (dominantWeightOf w))⁻¹`.

## References

* H. Weyl, *The classical groups*, Princeton University Press (1939), ch. VII.
* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5 and 7.

## Provenance

These statements follow `New.weyl_dimension_formula`
(`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean`) of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, proved here from the highest coefficient of the dual Weyl module and its
Schur orthogonality relation.
-/

public section

open Matrix MeasureTheory

namespace TauCeti

open DualWeylModule

variable {Φ : Type*} [Fintype Φ] {N : Φ → ℕ}

/-- **The Weyl dimension formula as an `L²` norm on a product of unitary groups.** For weights
`w τ : Fin (N τ) → ℤ`, the square norm of the product `∏_τ m_{w τ}(u τ)` of principal minor
products in `L²(∏_τ U(N τ))`, for the normalized Haar measure, is the inverse of the product of
the Weyl dimensions of the dominant representatives of the `w τ`. -/
theorem integral_norm_prod_principalMinorProd_sq
    [MeasurableSpace (∀ τ, unitaryGroup (Fin (N τ)) ℂ)]
    [BorelSpace (∀ τ, unitaryGroup (Fin (N τ)) ℂ)] (w : ∀ τ, Fin (N τ) → ℤ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ‖∏ τ, ((u τ : unitaryGroup (Fin (N τ)) ℂ) :
          Matrix (Fin (N τ)) (Fin (N τ)) ℂ).principalMinorProd (w τ)‖ ^ 2
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (∏ τ, (weylDimension (dominantWeightOf (w τ)) : ℝ))⁻¹ := by
  classical
  set μ : Φ → YoungDiagram := fun τ ↦ (dominantWeightOf (w τ)).detShiftShape
  have hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ :=
    fun τ ↦ (dominantWeightOf (w τ)).colLen_zero_detShiftShape_le
  set e : Φ → ℤ := fun τ ↦ (dominantWeightOf (w τ)).detShift
  set p : ∀ τ, Equiv.Perm (Fin (N τ)) := fun τ ↦ (dominantSort (w τ))⁻¹
  set v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ :=
    fun j ↦ ∏ τ, evalVector (μ τ) (hμ τ) ((p τ).permMatrix ℂ) (j τ)
  set ℓ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ :=
    Matrix.toLinearMap₂' ℂ (prodGramMatrix ℂ N μ) v
  set m : (∀ τ, unitaryGroup (Fin (N τ)) ℂ) → ℂ := fun u ↦
    ∏ τ, ((u τ : unitaryGroup (Fin (N τ)) ℂ) :
      Matrix (Fin (N τ)) (Fin (N τ)) ℂ).principalMinorProd (w τ)
  -- the coefficient of the highest weight vector `v` is the product of principal minors
  have hℓ (u) : ℓ (kroneckerPiSchurRep N μ e u v) = m u := by
    rw [Matrix.toLinearMap₂'_apply', kroneckerPiSchurRep_apply, prodGramMatrix_def,
      prod_evalVector_permMatrix_dotProduct_kroneckerPi_gramMatrix_mulVec_kroneckerPi_schurRep]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [Unitary.val_toUnits_apply]
    exact congrArg _ (funext (detShift_add_rowLen_detShiftShape (w τ)))
  have hℓv : ℓ v = 1 := by
    have h := hℓ 1
    rw [map_one, one_apply_eq_self] at h
    simp [h, m]
  have hm_inv (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) : m u⁻¹ = star (m u) := by
    simp only [m, Pi.inv_apply, UnitaryGroup.principalMinorProd_inv, star_prod]
  have h := integral_kroneckerPiSchurRep_mul_gram e ℓ (star v) v v
  have hG (x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
      v ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ x = ℓ x :=
    (Matrix.toLinearMap₂'_apply' ..).symm
  simp only [star_star, hG, hℓ, hm_inv, hℓv, mul_one] at h
  have hcard : Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) =
      ∏ τ, weylDimension (dominantWeightOf (w τ)) := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun τ _ ↦ DominantWeight.card_boundedSSYT_detShiftShape _
  have hnorm (u) : m u * star (m u) = ((‖m u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [hnorm, integral_complex_ofReal, hcard, m] at h
  refine Complex.ofReal_injective ?_
  rw [h, Complex.ofReal_inv, Complex.ofReal_prod, Nat.cast_prod]
  simp only [Complex.ofReal_natCast]

/-- **The Weyl dimension formula as an `L²` norm on `U(n)`.** For a weight `w : Fin n → ℤ`, the
square norm of the product of principal minors `m_w` in `L²(U(n))`, for the normalized Haar
measure, is the inverse of the Weyl dimension of the dominant representative of `w`. -/
theorem integral_norm_principalMinorProd_sq {n : ℕ}
    [MeasurableSpace (unitaryGroup (Fin n) ℂ)] [BorelSpace (unitaryGroup (Fin n) ℂ)]
    (w : Fin n → ℤ) :
    ∫ u : unitaryGroup (Fin n) ℂ, ‖(u : Matrix (Fin n) (Fin n) ℂ).principalMinorProd w‖ ^ 2
        ∂haarProb (unitaryGroup (Fin n) ℂ) =
      (weylDimension (dominantWeightOf w) : ℝ)⁻¹ := by
  let : MeasurableSpace (Unit → unitaryGroup (Fin n) ℂ) := borel _
  have : BorelSpace (Unit → unitaryGroup (Fin n) ℂ) := ⟨rfl⟩
  have h := integral_norm_prod_principalMinorProd_sq (N := fun _ : Unit ↦ n) fun _ ↦ w
  simp only [Finset.univ_unique, Finset.prod_singleton] at h
  rw [← h, ← integral_haarProb_comp_of_bijective
    (Pi.evalMonoidHom (fun _ : Unit ↦ unitaryGroup (Fin n) ℂ) ()) (continuous_apply ())
    ⟨fun _ _ h ↦ funext fun _ ↦ h, fun u ↦ ⟨fun _ ↦ u, rfl⟩⟩]
  simp only [Pi.evalMonoidHom_apply]

end TauCeti
