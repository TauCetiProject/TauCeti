/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.ArtinRepresentation.TensorProduct

/-!
# Restriction of Artin representations to a finite extension

Let `L/F` be a finite extension and `σ : L →ₐ[F] Fˢ` an `F`-embedding of `L` into the separable
closure of `F`. Through `σ` the absolute Galois group `G_L` is identified with an open subgroup of
`G_F` of index `[L : F]`, by the continuous injective homomorphism
`TauCeti.absoluteGaloisGroupExtend F L σ : G_L →* G_F`. An Artin representation `ρ` of `F` on `V`
restricts along this embedding to an Artin representation `ρ.restrict σ` of `L` on the same space,
in which `g ∈ G_L` acts by `ρ` of its image in `G_F`.

Restriction keeps the space, so it keeps the dimension; its character is the character of `ρ`
read through the embedding, and its kernel is the preimage of the kernel of `ρ`. Restriction
commutes with the operations of `Basic`, `Operations` and `TensorProduct`: the trivial
representation, linear characters, direct sums, contragredients, twists, tensor products and
determinants.

Restriction is the right adjoint in Frobenius reciprocity for induction from `L` to `F`,
`TauCeti.ArtinRep.ind`.

## Main definitions

* `TauCeti.ArtinRep.restrict`: the restriction of an Artin representation of `F` to `L` along an
  embedding `σ : L →ₐ[F] Fˢ`.

## Main results

* `TauCeti.ArtinRep.restrict_apply`, `TauCeti.ArtinRep.character_restrict_apply`: the action and
  the character of a restriction.
* `TauCeti.ArtinRep.ker_restrict`: the kernel of a restriction is the preimage of the kernel.
* `TauCeti.ArtinRep.restrict_prod`, `TauCeti.ArtinRep.restrict_dual`,
  `TauCeti.ArtinRep.restrict_twist`, `TauCeti.ArtinRep.restrict_tprod`,
  `TauCeti.ArtinRep.det_restrict`: restriction commutes with the operations.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.1 (restriction).
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
-/

public section

noncomputable section

open scoped TensorProduct TensorProduct.Norms.Projective

namespace TauCeti

namespace ArtinRep

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L]
  (σ : L →ₐ[F] SeparableClosure F)
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- The **restriction** of an Artin representation `ρ` of `F` to a finite extension `L`, along an
`F`-embedding `σ : L →ₐ[F] Fˢ`: the Artin representation of `L` on the same space in which
`g ∈ G_L` acts by `ρ` of its image `absoluteGaloisGroupExtend F L σ g` in `G_F`. -/
def restrict (ρ : ArtinRep F V) : ArtinRep L V :=
  ofContinuousRep (ρ.toContinuousRep.res (continuousAbsoluteGaloisGroupExtend F L σ))

variable (ρ : ArtinRep F V) (τ : ArtinRep F W)

/-- In the restriction, `g ∈ G_L` acts by `ρ` of its image in `G_F`. -/
@[simp]
theorem restrict_apply (g : Field.absoluteGaloisGroup L) :
    ρ.restrict σ g = ρ (absoluteGaloisGroupExtend F L σ g) :=
  ContinuousLinearMap.ext fun v ↦ by simp [restrict]

/-- The restriction is the restriction of the underlying jointly continuous representation. -/
@[simp]
theorem toContinuousRep_restrict :
    (ρ.restrict σ).toContinuousRep =
      ρ.toContinuousRep.res (continuousAbsoluteGaloisGroupExtend F L σ) :=
  toContinuousRep_ofContinuousRep _

/-- The underlying linear representation of a restriction is the composite with the embedding
of absolute Galois groups. -/
@[simp]
theorem toRepresentation_restrict :
    (ρ.restrict σ).toRepresentation =
      ρ.toRepresentation.comp (absoluteGaloisGroupExtend F L σ) :=
  MonoidHom.ext fun g ↦ by simp [toRepresentation_apply_eq_coe]

/-- **The kernel of a restriction** is the preimage of the kernel under the embedding
`G_L → G_F`. -/
@[simp]
theorem ker_restrict :
    (ρ.restrict σ).ker = ρ.ker.comap (absoluteGaloisGroupExtend F L σ) := by
  ext g
  simp [mem_ker]

/-- **The character of a restriction** is the character read through the embedding
`G_L → G_F`. -/
theorem character_restrict_apply (g : Field.absoluteGaloisGroup L) :
    (ρ.restrict σ).character g = ρ.character (absoluteGaloisGroupExtend F L σ g) := by
  rw [character_apply, character_apply, restrict_apply]

/-- The restriction of the trivial representation is trivial. -/
@[simp]
theorem restrict_trivial : (trivial F V).restrict σ = trivial L V :=
  ext fun g ↦ by simp

/-- The restriction of the one-dimensional representation of a continuous character `χ` is the
one-dimensional representation of `χ` read through the embedding. -/
@[simp]
theorem restrict_ofLinearCharacter (χ : Field.absoluteGaloisGroup F →ₜ* ℂˣ) :
    (ofLinearCharacter χ).restrict σ =
      ofLinearCharacter (χ.comp (continuousAbsoluteGaloisGroupExtend F L σ)) :=
  ext fun g ↦ ContinuousLinearMap.ext fun z ↦ by simp

/-- **Restriction commutes with direct sums.** -/
@[simp]
theorem restrict_prod : (ρ.prod τ).restrict σ = (ρ.restrict σ).prod (τ.restrict σ) :=
  ext fun g ↦ ContinuousLinearMap.ext fun x ↦ by simp

/-- **Restriction commutes with contragredients.** -/
@[simp]
theorem restrict_dual : ρ.dual.restrict σ = (ρ.restrict σ).dual :=
  ext fun g ↦ ContinuousLinearMap.ext fun f ↦ by simp

/-- **Restriction commutes with twists**: the twist by `ψ` restricts to the twist by `ψ` read
through the embedding. -/
@[simp]
theorem restrict_twist (ψ : Field.absoluteGaloisGroup F →ₜ* ℂˣ) :
    (ρ.twist ψ).restrict σ =
      (ρ.restrict σ).twist (ψ.comp (continuousAbsoluteGaloisGroupExtend F L σ)) :=
  ext fun g ↦ by simp

/-- **Restriction commutes with tensor products.** -/
@[simp]
theorem restrict_tprod : (ρ.tprod τ).restrict σ = (ρ.restrict σ).tprod (τ.restrict σ) := by
  refine ext fun g ↦ ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun v w ↦ ?_)
  simp

/-- **The determinant of a restriction** is the determinant read through the embedding. -/
@[simp]
theorem det_restrict :
    (ρ.restrict σ).det = ρ.det.comp (continuousAbsoluteGaloisGroupExtend F L σ) := by
  ext g
  simp

end ArtinRep

end TauCeti
