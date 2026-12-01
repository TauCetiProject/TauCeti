/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import Mathlib.Algebra.Polynomial.Roots

/-!
# Conjugate self-duality of inverse cyclotomic powers

For a number field `E` inside an algebraic closure of `ℚ`, the inverse `ℓ`-adic cyclotomic
character on `Gal(ℚᵃˡᵍ/E)` has infinite image and therefore pairwise distinct powers. Consequently,
the direct sum of its first `t` powers is conjugate self-dual for the conjugation action of any
element normalizing `Gal(ℚᵃˡᵍ/E)` (such as a lift of complex conjugation preserving `E`), over any
topological commutative semiring receiving a continuous ring homomorphism from `ℚ_[ℓ]`.

## Main definitions

* `TauCeti.inverseCyclotomicCharacter`: the inverse `ℓ`-adic cyclotomic character on
  `Gal(ℚᵃˡᵍ/E)` with coefficients mapped from `ℚ_[ℓ]` to `K`.

## Main results

* `TauCeti.continuous_inverseCyclotomicCharacter`: the inverse `ℓ`-adic cyclotomic character is
  continuous for any continuous ring homomorphism `ℚ_[ℓ] →+* K`.
* `TauCeti.inverseCyclotomicCharacter_normalizerMonoidHom`: the inverse `ℓ`-adic cyclotomic
  character is invariant under conjugation by elements normalizing `Gal(ℚᵃˡᵍ/E)`.
* `TauCeti.infinite_range_inverseCyclotomicCharacter`: the inverse `ℓ`-adic cyclotomic character
  on `Gal(ℚᵃˡᵍ/E)` has infinite image for finite-degree `E / ℚ`.
* `TauCeti.ConjSelfDual.isConjSelfDual_diagonalRep_inverseCyclotomicCharacter`: the direct sum of
  the first `t` powers of the inverse `ℓ`-adic cyclotomic character on `Gal(ℚᵃˡᵍ/E)` is conjugate
  self-dual with twist `t`.
-/

public section

noncomputable section

namespace TauCeti

open scoped Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*}

/-- The inverse `ℓ`-adic cyclotomic character on the subgroup of `G_ℚ` fixing `E`, with
coefficients mapped from `ℚ_[ℓ]` to `K`. -/
def inverseCyclotomicCharacter [Semiring K]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ι : ℚ_[ℓ] →+* K) :
    E.fixingSubgroup →* K :=
  ι.toMonoidHom.comp ((PadicInt.Coe.ringHom (p := ℓ)).toMonoidHom.comp
    ((Units.coeHom ℤ_[ℓ]).comp (((localCyclotomicCharacter ℓ ℚ)⁻¹).comp E.fixingSubgroup.subtype)))

@[simp]
theorem inverseCyclotomicCharacter_apply [Semiring K]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ι : ℚ_[ℓ] →+* K) (g : E.fixingSubgroup) :
    inverseCyclotomicCharacter E ι g =
      ι (PadicInt.Coe.ringHom (p := ℓ) ((localCyclotomicCharacter ℓ ℚ g.val)⁻¹ : ℤ_[ℓ]ˣ)) :=
  (rfl)

/-- The inverse `ℓ`-adic cyclotomic character on `Gal(ℚᵃˡᵍ/E)` is continuous whenever the
coefficient map `ι : ℚ_[ℓ] →+* K` is continuous. -/
theorem continuous_inverseCyclotomicCharacter [Semiring K] [TopologicalSpace K]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ι : ℚ_[ℓ] →+* K) (hι : Continuous ι) :
    Continuous (inverseCyclotomicCharacter E ι) := by
  have hcoe : Continuous (PadicInt.Coe.ringHom (p := ℓ)) := by
    have hfun : (PadicInt.Coe.ringHom (p := ℓ) : ℤ_[ℓ] → ℚ_[ℓ]) = ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) :=
      funext PadicInt.Coe.ringHom_apply
    exact hfun ▸ PadicInt.isOpenEmbedding_coe.continuous
  have hfun : (inverseCyclotomicCharacter E ι : E.fixingSubgroup → K) =
      fun g => ι (PadicInt.Coe.ringHom (p := ℓ)
        ((localCyclotomicCharacter ℓ ℚ g.val)⁻¹ : ℤ_[ℓ]ˣ)) :=
    funext (inverseCyclotomicCharacter_apply E ι)
  rw [hfun]
  exact hι.comp (hcoe.comp (Units.continuous_coe_inv.comp
    ((localCyclotomicCharacter_continuous ℓ ℚ).comp continuous_subtypeVal)))

/-- The inverse `ℓ`-adic cyclotomic character on `Gal(ℚᵃˡᵍ/E)` is invariant under conjugation by
any element of the normalizer of `Gal(ℚᵃˡᵍ/E)` in `G_ℚ`. -/
theorem inverseCyclotomicCharacter_normalizerMonoidHom [Semiring K]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ι : ℚ_[ℓ] →+* K)
    (c : Subgroup.normalizer (↑E.fixingSubgroup : Set Gal(AlgebraicClosure ℚ/ℚ)))
    (g : E.fixingSubgroup) :
    inverseCyclotomicCharacter E ι (E.fixingSubgroup.normalizerMonoidHom c g) =
      inverseCyclotomicCharacter E ι g := by
  let σ : Field.absoluteGaloisGroup ℚ := c.val
  let τ : Field.absoluteGaloisGroup ℚ := g.val
  have hval : ((E.fixingSubgroup.normalizerMonoidHom c g).val : Field.absoluteGaloisGroup ℚ) =
      σ * τ * σ⁻¹ := by
    -- `Subgroup.normalizerMonoidHom` uses the conjugation `MulDistribMulAction` on
    -- `Subgroup.normalizer`, whose action on a subgroup element has underlying value `c * g * c⁻¹`.
    change (E.fixingSubgroup.normalizerMonoidHom c g).val = c.val * g.val * c.val⁻¹
    simp only [Subgroup.normalizerMonoidHom, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply]
    rfl
  have hconj : localCyclotomicCharacter ℓ ℚ ((E.fixingSubgroup.normalizerMonoidHom c g).val) =
      localCyclotomicCharacter ℓ ℚ g.val := by
    rw [hval, map_mul, map_mul, map_inv, mul_comm (localCyclotomicCharacter ℓ ℚ σ),
      mul_inv_cancel_right]
  rw [inverseCyclotomicCharacter_apply, inverseCyclotomicCharacter_apply, hconj]

/-- For a finite-degree intermediate field `E / ℚ`, the inverse `ℓ`-adic cyclotomic character on
`Gal(ℚᵃˡᵍ/E)` has infinite image in any nontrivial ring receiving `ℚ_[ℓ]`. -/
theorem infinite_range_inverseCyclotomicCharacter [Semiring K] [Nontrivial K]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E]
    (ι : ℚ_[ℓ] →+* K) : (Set.range (inverseCyclotomicCharacter E ι)).Infinite := by
  let U := E.fixingSubgroup.map (localCyclotomicCharacter ℓ ℚ)
  have : Infinite U := infinite_map_localCyclotomicCharacter_fixingSubgroup ℓ E
  have hcoe_inj : Function.Injective (PadicInt.Coe.ringHom (p := ℓ)) := by
    have hfun : (PadicInt.Coe.ringHom (p := ℓ) : ℤ_[ℓ] → ℚ_[ℓ]) = ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) :=
      funext PadicInt.Coe.ringHom_apply
    exact hfun ▸ PadicInt.isOpenEmbedding_coe.injective
  have hinj : Function.Injective (fun u : U ↦
      ι (PadicInt.Coe.ringHom (p := ℓ) ((u.val⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))) :=
    ι.injective.comp (hcoe_inj.comp
      (Units.val_injective.comp (inv_injective.comp Subtype.val_injective)))
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hu
  exact ⟨⟨g, hg⟩, (inverseCyclotomicCharacter_apply E ι ⟨g, hg⟩).symm⟩

namespace ConjSelfDual

/-- The first `t` inverse cyclotomic powers on `Gal(ℚᵃˡᵍ/E)` are conjugate self-dual over any
topological commutative semiring receiving a continuous ring homomorphism from `ℚ_[ℓ]`.
The element `c` acts by conjugation as an element of the normalizer of the fixing subgroup,
as does a lift of complex conjugation that preserves `E`. -/
theorem isConjSelfDual_diagonalRep_inverseCyclotomicCharacter [CommSemiring K]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E]
    [TopologicalSpace K] (ι : ℚ_[ℓ] →+* K) (hι : Continuous ι)
    (c : Subgroup.normalizer (↑E.fixingSubgroup : Set Gal(AlgebraicClosure ℚ/ℚ))) (t : ℕ) :
    IsConjSelfDual (E.fixingSubgroup.normalizerMonoidHom c) (inverseCyclotomicCharacter E ι) t
      (Matrix.diagonalRep (inverseCyclotomicCharacter E ι) t) := by
  let χ₀ := inverseCyclotomicCharacter E (RingHom.id ℚ_[ℓ])
  have hcomp : inverseCyclotomicCharacter E ι = ι.toMonoidHom.comp χ₀ := by
    ext g
    simp [χ₀, inverseCyclotomicCharacter_apply]
  have hcont₀ : Continuous χ₀ :=
    continuous_inverseCyclotomicCharacter E (RingHom.id ℚ_[ℓ]) continuous_id
  have hχ₀ : Function.Injective fun e : Fin t => χ₀ ^ (e : ℕ) := by
    intro i j hij
    have hpoly : (Polynomial.X : ℚ_[ℓ][X]) ^ (i : ℕ) = Polynomial.X ^ (j : ℕ) := by
      refine Polynomial.eq_of_infinite_eval_eq _ _
        ((infinite_range_inverseCyclotomicCharacter E (RingHom.id ℚ_[ℓ])).mono ?_)
      rintro _ ⟨g, rfl⟩
      simpa only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X, MonoidHom.pow_apply]
        using DFunLike.congr_fun hij g
    apply Fin.ext
    simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hpoly
  have hpadic := isConjSelfDual_diagonalRep (E.fixingSubgroup.normalizerMonoidHom c) χ₀
    hcont₀ (inverseCyclotomicCharacter_normalizerMonoidHom E (RingHom.id ℚ_[ℓ]) c) hχ₀
  refine
    { continuous := ?_
      nondegenerate := ?_
      trace_conj := ?_ }
  · have hfun : (Matrix.diagonalRep (inverseCyclotomicCharacter E ι) t :
        E.fixingSubgroup → Matrix (Fin t) (Fin t) K) =
        fun g => Matrix.diagonal fun e : Fin t => ι (χ₀ g ^ (e : ℕ)) := by
      funext g
      simp [Matrix.diagonalRep_apply, hcomp, map_pow]
    rw [hfun]
    exact Continuous.matrix_diagonal (continuous_pi fun e => hι.comp (hcont₀.pow _))
  · rw [hcomp, Matrix.span_range_diagonalRep_comp χ₀ ι
      (Matrix.span_range_diagonalRep χ₀ hχ₀)]
    exact TauCeti.traceBilinForm_restrict_range_diagonalLinearMap_nondegenerate K (Fin t)
  · intro g
    have h := congrArg ι (hpadic.trace_conj g)
    simp only [Matrix.trace_diagonalRep, hcomp, MonoidHom.comp_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_sum, map_mul, map_pow] at h ⊢
    exact h

end ConjSelfDual

end TauCeti
