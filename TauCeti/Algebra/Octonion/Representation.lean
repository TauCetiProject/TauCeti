/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Automorphism
public import TauCeti.RepresentationTheory.Intertwining.Cancellation
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The octonion representation splits off a trivial line

Let `ρ : Γ → Aut(𝕆)` be a homomorphism from a monoid into the automorphism group of the split
octonions `𝕆 = TauCeti.Octonion R`. Over a field of characteristic zero `Aut(𝕆)` is the group
`G₂`, and its seven-dimensional representation `v` is the action on the imaginary octonions
`TauCeti.Octonion.imaginary R`. This file compares the representation `octonionRep ρ` of `Γ` on
`𝕆` with the representation `imaginaryRep ρ` on the imaginary octonions, that is `v ∘ ρ`.

When `2` is invertible, `𝕆 = R · 1 ⊕ imaginary R` through `x ↦ (½ trace x, x - ½ trace x • 1)`
(`TauCeti.Octonion.linearEquivProdImaginary`, in `TauCeti.Algebra.Octonion.Basic`). Automorphisms
fix `1` and preserve the trace, so this is an equivalence of `octonionRep ρ` with
`1 ⊕ imaginaryRep ρ`, where `1` is the trivial representation on `R`
(`TauCeti.Octonion.octonionRepEquivProd`). Consequently, over a field in
which `2 ≠ 0`:

* `octonionRep ρ` is semisimple exactly when `imaginaryRep ρ` is
  (`TauCeti.Octonion.isSemisimpleRepresentation_octonionRep_iff`);
* `octonionRep ρ` and `octonionRep ρ'` are equivalent exactly when `imaginaryRep ρ` and
  `imaginaryRep ρ'` are (`TauCeti.Octonion.nonempty_octonionRep_equiv_iff`), by cancelling the
  trivial line (`Representation.nonempty_prod_equiv_prod_iff`).

So a statement about homomorphisms into `G₂` phrased through their eight-dimensional octonion
representations, such as Griess's conjugacy theorem, is the same statement phrased through their
seven-dimensional representations `v ∘ ρ`.

## Main definitions

* `TauCeti.Octonion.imaginaryRep`: the representation `v ∘ ρ` on the imaginary octonions.
* `TauCeti.Octonion.imaginaryRepConjEquiv`: an automorphism `g` conjugating `ρ` to `ρ'`, as an
  equivalence of `v ∘ ρ` with `v ∘ ρ'`.
* `TauCeti.Octonion.octonionRepEquivProd`: the equivalence `octonionRep ρ ≃ 1 ⊕ imaginaryRep ρ`.

## Main results

* `TauCeti.Octonion.isSemisimpleRepresentation_octonionRep_iff`
* `TauCeti.Octonion.nonempty_octonionRep_equiv_iff`
* `TauCeti.Octonion.imaginaryRep_apply_eq_one_iff`: `imaginaryRep ρ` is a faithful image of `ρ`.
* `TauCeti.Octonion.isInvariantForm_imaginaryRep_polarBilin_restrict`: `imaginaryRep ρ` preserves
  the polar form of the norm on the imaginary octonions.

## References

* R. L. Griess, Jr., *Basic conjugacy theorems for G₂*, Invent. Math. 121 (1995), 257–277,
  Theorem 1, for the conjugacy theorem phrased through the seven-dimensional representation.
* W. T. Gan and G. Savin, *The local Langlands conjecture for G₂*, Forum Math. Pi 11 (2023), e28,
  §3.4, for its use through `v`.
-/

public section

namespace TauCeti

namespace Octonion

variable {R : Type*} [CommRing R]

section Representation

variable {Γ : Type*} [Monoid Γ]

/-- The representation `v ∘ ρ` of `Γ` on the imaginary octonions, for a homomorphism `ρ` into the
octonion automorphism group: `γ` acts by the restriction of `ρ γ`
(`TauCeti.Octonion.restrictImaginary`). Over `ℂ` it is the seven-dimensional representation of
`G₂` composed with `ρ`. -/
def imaginaryRep (ρ : Γ →* automorphismGroup R (Octonion R)) :
    Representation R Γ (imaginary R) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (restrictImaginary.comp ρ)

/-- The action of `imaginaryRep ρ` at `γ` is the restriction of `ρ γ` to the imaginary
octonions. -/
theorem imaginaryRep_apply (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ) :
    imaginaryRep ρ γ = (restrictImaginary (ρ γ) : imaginary R ≃ₗ[R] imaginary R).toLinearMap :=
  (rfl)

/-- The action of `imaginaryRep ρ` at `γ` evaluates the automorphism `ρ γ`. -/
@[simp]
theorem coe_imaginaryRep_apply (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ)
    (x : imaginary R) : (imaginaryRep ρ γ x : Octonion R) = (ρ γ).val x := by
  simp [imaginaryRep]

/-- **`imaginaryRep ρ` is a faithful image of `ρ`**: `γ` acts trivially on the imaginary
octonions exactly when `ρ γ` is the identity, since an automorphism of `𝕆` is determined by its
restriction to the imaginary octonions (`TauCeti.Octonion.restrictImaginary_injective`). -/
theorem imaginaryRep_apply_eq_one_iff (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ) :
    imaginaryRep ρ γ = 1 ↔ ρ γ = 1 := by
  rw [← restrictImaginary_injective.eq_iff, map_one]
  refine ⟨fun h ↦ LinearEquiv.ext fun x ↦ Subtype.ext ?_,
    fun h ↦ LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  · simpa using congrArg Subtype.val (LinearMap.congr_fun h x)
  · simpa using congrArg Subtype.val (LinearEquiv.congr_fun h x)

/-- **`v ∘ ρ` is orthogonal**: the representation `imaginaryRep ρ` preserves the polar form of the
norm restricted to the imaginary octonions. -/
theorem isInvariantForm_imaginaryRep_polarBilin_restrict
    (ρ : Γ →* automorphismGroup R (Octonion R)) :
    Representation.IsInvariantForm (imaginaryRep ρ)
      (LinearMap.BilinForm.restrict (QuadraticMap.polarBilin (normQuadraticForm R))
        (imaginary R)) :=
  Representation.isInvariantForm_iff.2 fun γ x y => by
    simp [polar_map_of_mem_automorphismGroup (ρ γ).property]

/-- **Conjugate homomorphisms give equivalent `v ∘ ρ`**: if the octonion automorphism `g`
conjugates `ρ γ` to `ρ' γ` for every `γ`, its restriction to the imaginary octonions intertwines
`imaginaryRep ρ` with `imaginaryRep ρ'`. -/
def imaginaryRepConjEquiv {ρ ρ' : Γ →* automorphismGroup R (Octonion R)}
    (g : automorphismGroup R (Octonion R)) (hg : ∀ γ, MulAut.conj g (ρ γ) = ρ' γ) :
    (imaginaryRep ρ).Equiv (imaginaryRep ρ') :=
  .mk (restrictImaginary g) fun γ => LinearMap.ext fun x => Subtype.ext <| by
    simp [← hg γ, MulAut.conj_apply, Subgroup.coe_mul]

/-- The forward map of `imaginaryRepConjEquiv g hg` acts by the automorphism `g`. -/
@[simp]
theorem coe_imaginaryRepConjEquiv_apply {ρ ρ' : Γ →* automorphismGroup R (Octonion R)}
    (g : automorphismGroup R (Octonion R)) (hg : ∀ γ, MulAut.conj g (ρ γ) = ρ' γ)
    (x : imaginary R) :
    (imaginaryRepConjEquiv g hg x : Octonion R) = (g : Octonion R ≃ₗ[R] Octonion R) x :=
  coe_restrictImaginary_apply g x

variable [Invertible (2 : R)]

/-- **The octonion representation is the trivial line plus the imaginary representation**: the
splitting `TauCeti.Octonion.linearEquivProdImaginary` is an equivalence of `octonionRep ρ` with
`1 ⊕ imaginaryRep ρ`, where `1` is the trivial representation of `Γ` on `R`. -/
noncomputable def octonionRepEquivProd (ρ : Γ →* automorphismGroup R (Octonion R)) :
    (octonionRep ρ).Equiv ((Representation.trivial R Γ R).prod (imaginaryRep ρ)) :=
  .mk linearEquivProdImaginary fun γ => LinearMap.ext fun x => by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [trace_map_of_mem_automorphismGroup (ρ γ).property]
    · simp [trace_map_of_mem_automorphismGroup (ρ γ).property,
        map_one_of_mem_automorphismGroup (ρ γ).property]

/-- The equivalence `TauCeti.Octonion.octonionRepEquivProd` evaluates the splitting. -/
@[simp]
theorem octonionRepEquivProd_apply (ρ : Γ →* automorphismGroup R (Octonion R))
    (x : Octonion R) : octonionRepEquivProd ρ x = linearEquivProdImaginary x :=
  (rfl)

/-- The linear equivalence underlying `TauCeti.Octonion.octonionRepEquivProd` is the splitting. -/
@[simp]
theorem toLinearEquiv_octonionRepEquivProd (ρ : Γ →* automorphismGroup R (Octonion R)) :
    (octonionRepEquivProd ρ).toLinearEquiv = linearEquivProdImaginary :=
  (rfl)

/-- The inverse of `TauCeti.Octonion.octonionRepEquivProd` reassembles `c • 1 + y`. -/
@[simp]
theorem octonionRepEquivProd_symm_apply (ρ : Γ →* automorphismGroup R (Octonion R))
    (p : R × imaginary R) : (octonionRepEquivProd ρ).symm p = p.1 • (1 : Octonion R) + p.2 := by
  rw [← Representation.Equiv.coe_symm, toLinearEquiv_octonionRepEquivProd,
    linearEquivProdImaginary_symm_apply]

end Representation

section Field

variable {K Γ : Type*} [Field K] [NeZero (2 : K)] [Monoid Γ]

/-- **The octonion representation is semisimple exactly when `v ∘ ρ` is.** Over a field in which
`2 ≠ 0`, the representation of `Γ` on `𝕆` through `ρ` is completely reducible exactly when its
representation on the imaginary octonions is. -/
theorem isSemisimpleRepresentation_octonionRep_iff (ρ : Γ →* automorphismGroup K (Octonion K)) :
    (octonionRep ρ).IsSemisimpleRepresentation ↔ (imaginaryRep ρ).IsSemisimpleRepresentation := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [(octonionRepEquivProd ρ).isSemisimpleRepresentation_iff,
    Representation.isSemisimpleRepresentation_prod_iff,
    and_iff_right Representation.isSemisimpleRepresentation_trivial]

/-- **The octonion representations of `ρ` and `ρ'` are equivalent exactly when `v ∘ ρ` and
`v ∘ ρ'` are.** Over a field in which `2 ≠ 0`, both octonion representations are the trivial line
plus the representation on the imaginary octonions, and the trivial line cancels. -/
theorem nonempty_octonionRep_equiv_iff (ρ ρ' : Γ →* automorphismGroup K (Octonion K)) :
    Nonempty ((octonionRep ρ).Equiv (octonionRep ρ')) ↔
      Nonempty ((imaginaryRep ρ).Equiv (imaginaryRep ρ')) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine Iff.trans ?_ (Representation.nonempty_prod_equiv_prod_iff (Representation.trivial K Γ K))
  exact ⟨fun ⟨e⟩ => ⟨(octonionRepEquivProd ρ).symm.trans (e.trans (octonionRepEquivProd ρ'))⟩,
    fun ⟨e⟩ => ⟨(octonionRepEquivProd ρ).trans (e.trans (octonionRepEquivProd ρ').symm)⟩⟩

end Field

end Octonion

end TauCeti
