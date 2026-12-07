/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Automorphism
public import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Intertwining.Cancellation
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The octonion representation is the trivial line plus the seven-dimensional one

Let `ρ : Γ → Aut(𝕆)` be a homomorphism from a monoid into the automorphism group of the split
octonions `𝕆 = TauCeti.Octonion R`, which over a field of characteristic zero is the split group
of type `G₂`. Besides the action `TauCeti.Octonion.octonionRep ρ` on all of `𝕆`, the
automorphisms preserve the imaginary octonions (`TauCeti.Octonion.restrictImaginary`), and acting
there gives the seven-dimensional representation `TauCeti.Octonion.imaginaryRep ρ`; for `R = ℂ`
this is the composite `v ∘ ρ` of `ρ` with the standard representation `v` of `G₂(ℂ)`. It is a
faithful image of `ρ` (`TauCeti.Octonion.imaginaryRep_apply_eq_one_iff`).

When `2` is invertible, `𝕆` is the direct sum of the line `R • 1` and the imaginary octonions:
`x = (⅟2 * trace x) • 1 + (x - (⅟2 * trace x) • 1)` (`TauCeti.Octonion.scalarImaginaryEquiv`).
Automorphisms fix `1` and preserve the trace, so this splitting is an equivalence of
representations from `octonionRep ρ` to the product of the trivial representation on `R` with
`imaginaryRep ρ` (`TauCeti.Octonion.octonionRepEquivTrivialProd`).

Over a field in which `2` is invertible, it follows that `octonionRep ρ` is semisimple exactly
when `imaginaryRep ρ` is, and that `octonionRep ρ` and `octonionRep ρ'` are equivalent exactly
when `imaginaryRep ρ` and `imaginaryRep ρ'` are, since the trivial line cancels from equivalences
of representations (`Representation.nonempty_equiv_trivial_prod_iff`). So conditions on the
eight-dimensional representations, such as the hypotheses of Griess's conjugacy theorem, are the
same conditions on the seven-dimensional ones.

## Main definitions

* `TauCeti.Octonion.imaginaryRep`: the representation of an automorphism-valued homomorphism on
  the imaginary octonions.
* `TauCeti.Octonion.octonionRepEquivTrivialProd`: the splitting of `octonionRep ρ` into the
  trivial line and `imaginaryRep ρ`.

## Main results

* `TauCeti.Octonion.isSemisimpleRepresentation_octonionRep_iff`: `octonionRep ρ` is semisimple
  exactly when `imaginaryRep ρ` is.
* `TauCeti.Octonion.nonempty_equiv_octonionRep_iff`: `octonionRep ρ ≅ octonionRep ρ'` exactly when
  `imaginaryRep ρ ≅ imaginaryRep ρ'`.

## References

* R. L. Griess, Jr., *Basic conjugacy theorems for `G₂`*, Invent. Math. 121 (1995), 257–277,
  Theorem 1, for the conjugacy theorem phrased with the seven-dimensional representation.
* W. T. Gan and G. Savin, *The local Langlands conjecture for `G₂`*, Forum Math. Pi 11 (2023),
  e28, §3.4, for its use in the parametrization of representations of `G₂`.
-/

public section

namespace TauCeti

namespace Octonion

variable {R : Type*} [CommRing R] {Γ : Type*} [Monoid Γ]

/-! ### The seven-dimensional representation -/

/-- **The seven-dimensional representation** of a homomorphism `ρ` into the automorphism group of
`𝕆`: `Γ` acts on the imaginary octonions through `ρ` followed by
`TauCeti.Octonion.restrictImaginary`. For `R = ℂ`, it is the composite `v ∘ ρ` of `ρ` with the
standard representation `v` of `G₂(ℂ)`. -/
def imaginaryRep (ρ : Γ →* automorphismGroup R (Octonion R)) :
    Representation R Γ (imaginary R) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (restrictImaginary.comp ρ)

/-- The action of `imaginaryRep ρ` at `γ` evaluates the automorphism `ρ γ`. -/
@[simp]
theorem coe_imaginaryRep_apply (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ)
    (x : imaginary R) : (imaginaryRep ρ γ x : Octonion R) = (ρ γ).val x := by
  simp [imaginaryRep]

/-- **`imaginaryRep ρ` is a faithful image of `ρ`**: `γ` acts trivially on the imaginary
octonions exactly when `ρ γ` is the identity, since an automorphism of `𝕆` is determined by its
restriction to the imaginary octonions. -/
theorem imaginaryRep_apply_eq_one_iff (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ) :
    imaginaryRep ρ γ = 1 ↔ ρ γ = 1 := by
  rw [← restrictImaginary_injective.eq_iff, map_one]
  refine ⟨fun h ↦ LinearEquiv.ext fun x ↦ Subtype.ext ?_,
    fun h ↦ LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  · simpa using congrArg Subtype.val (LinearMap.congr_fun h x)
  · simpa using congrArg Subtype.val (LinearEquiv.congr_fun h x)

/-! ### Splitting off the trivial line -/

section Splitting

variable [Invertible (2 : R)]

/-- **The octonion representation splits off the trivial line.** When `2` is invertible,
`x ↦ (⅟2 * trace x, x - (⅟2 * trace x) • 1)` is an equivalence from `octonionRep ρ` to the product
of the trivial representation on `R`, spanned by the unit, with the seven-dimensional
representation `imaginaryRep ρ`. -/
noncomputable def octonionRepEquivTrivialProd (ρ : Γ →* automorphismGroup R (Octonion R)) :
    (octonionRep ρ).Equiv ((Representation.trivial R Γ R).prod (imaginaryRep ρ)) :=
  .mk (scalarImaginaryEquiv R) fun γ ↦ LinearMap.ext fun x ↦ by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [trace_map_of_mem_automorphismGroup (ρ γ).property]
    · simp [trace_map_of_mem_automorphismGroup (ρ γ).property,
        map_one_of_mem_automorphismGroup (ρ γ).property]

/-- The linear equivalence underlying `octonionRepEquivTrivialProd ρ` is the scalar/imaginary
splitting `scalarImaginaryEquiv R`. -/
@[simp]
theorem toLinearEquiv_octonionRepEquivTrivialProd (ρ : Γ →* automorphismGroup R (Octonion R)) :
    (octonionRepEquivTrivialProd ρ).toLinearEquiv = scalarImaginaryEquiv R := by
  rw [octonionRepEquivTrivialProd, Representation.Equiv.toLinearEquiv_mk']

/-- The scalar component of `octonionRepEquivTrivialProd ρ x` is half the trace of `x`. -/
@[simp]
theorem octonionRepEquivTrivialProd_apply_fst (ρ : Γ →* automorphismGroup R (Octonion R))
    (x : Octonion R) : (octonionRepEquivTrivialProd ρ x).1 = ⅟2 * trace x := by
  rw [← Representation.Equiv.coe_toIntertwiningMap, ← Representation.Equiv.toLinearEquiv_apply,
    toLinearEquiv_octonionRepEquivTrivialProd, scalarImaginaryEquiv_apply_fst]

/-- The imaginary component of `octonionRepEquivTrivialProd ρ x` is `x` minus its scalar part. -/
@[simp]
theorem coe_octonionRepEquivTrivialProd_apply_snd (ρ : Γ →* automorphismGroup R (Octonion R))
    (x : Octonion R) :
    ((octonionRepEquivTrivialProd ρ x).2 : Octonion R) = x - (⅟2 * trace x) • 1 := by
  rw [← Representation.Equiv.coe_toIntertwiningMap, ← Representation.Equiv.toLinearEquiv_apply,
    toLinearEquiv_octonionRepEquivTrivialProd, coe_scalarImaginaryEquiv_apply_snd]

/-- The inverse of `octonionRepEquivTrivialProd ρ` reassembles a scalar and an imaginary
octonion. -/
@[simp]
theorem octonionRepEquivTrivialProd_symm_apply (ρ : Γ →* automorphismGroup R (Octonion R))
    (p : R × imaginary R) : (octonionRepEquivTrivialProd ρ).symm p = p.1 • 1 + p.2 := by
  rw [← Representation.Equiv.coe_symm, toLinearEquiv_octonionRepEquivTrivialProd,
    scalarImaginaryEquiv_symm_apply]

end Splitting

/-! ### Semisimplicity and equivalence -/

section Field

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- **The octonion representation is semisimple exactly when the seven-dimensional one is**,
over a field in which `2` is invertible: it is the sum of `imaginaryRep ρ` and a trivial line. -/
theorem isSemisimpleRepresentation_octonionRep_iff (ρ : Γ →* automorphismGroup K (Octonion K)) :
    (octonionRep ρ).IsSemisimpleRepresentation ↔ (imaginaryRep ρ).IsSemisimpleRepresentation := by
  rw [(octonionRepEquivTrivialProd ρ).isSemisimpleRepresentation_iff,
    Representation.isSemisimpleRepresentation_prod_iff]
  exact and_iff_right inferInstance

/-- **Two octonion representations are equivalent exactly when their seven-dimensional
representations are**, over a field in which `2` is invertible: both are sums of a trivial line
and the seven-dimensional representation, and the trivial line cancels. -/
theorem nonempty_equiv_octonionRep_iff (ρ ρ' : Γ →* automorphismGroup K (Octonion K)) :
    Nonempty ((octonionRep ρ).Equiv (octonionRep ρ')) ↔
      Nonempty ((imaginaryRep ρ).Equiv (imaginaryRep ρ')) := by
  rw [← Representation.nonempty_equiv_trivial_prod_iff (ρ := imaginaryRep ρ)]
  exact ⟨fun ⟨e⟩ ↦ ⟨((octonionRepEquivTrivialProd ρ).symm.trans e).trans
      (octonionRepEquivTrivialProd ρ')⟩,
    fun ⟨e⟩ ↦ ⟨((octonionRepEquivTrivialProd ρ).trans e).trans
      (octonionRepEquivTrivialProd ρ').symm⟩⟩

end Field

end Octonion

end TauCeti
