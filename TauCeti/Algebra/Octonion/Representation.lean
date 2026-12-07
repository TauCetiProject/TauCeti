/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Automorphism
public import TauCeti.RepresentationTheory.Intertwining.Cancellation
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
(`TauCeti.Octonion.linearEquivProdImaginary`). Automorphisms fix `1` and preserve the trace, so
this is an equivalence of `octonionRep ρ` with `1 ⊕ imaginaryRep ρ`, where `1` is the trivial
representation on `R` (`TauCeti.Octonion.octonionRepEquivProd`). Consequently, over a field in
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

* `TauCeti.Octonion.linearEquivProdImaginary`: the splitting `𝕆 ≃ R × imaginary R`.
* `TauCeti.Octonion.imaginaryRep`: the representation `v ∘ ρ` on the imaginary octonions.
* `TauCeti.Octonion.octonionRepEquivProd`: the equivalence `octonionRep ρ ≃ 1 ⊕ imaginaryRep ρ`.

## Main results

* `TauCeti.Octonion.isSemisimpleRepresentation_octonionRep_iff`
* `TauCeti.Octonion.nonempty_octonionRep_equiv_iff`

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

section Splitting

variable [Invertible (2 : R)]

/-- The imaginary part `x - ½ trace x • 1` of an octonion has vanishing trace. -/
private theorem sub_smul_one_mem_imaginary (x : Octonion R) :
    x - (⅟2 * trace x) • (1 : Octonion R) ∈ imaginary R := by
  rw [mem_imaginary, _root_.map_sub, _root_.map_smul, trace_one, smul_eq_mul, mul_comm,
    ← mul_assoc, mul_invOf_self, one_mul, sub_self]

/-- The scalar part of `c • 1 + y`, for `y` imaginary, is `c`. -/
private theorem invOf_two_mul_trace_smul_one_add (c : R) {y : Octonion R}
    (hy : y ∈ imaginary R) : ⅟2 * trace (c • (1 : Octonion R) + y) = c := by
  rw [_root_.map_add, _root_.map_smul, trace_one, mem_imaginary.1 hy, add_zero, smul_eq_mul,
    mul_comm c, ← mul_assoc, invOf_mul_self, one_mul]

/-- **The splitting `𝕆 = R · 1 ⊕ imaginary R`** when `2` is invertible: an octonion `x` goes to
its scalar part `½ trace x` and its imaginary part `x - ½ trace x • 1`. The inverse sends `(c, y)`
to `c • 1 + y`. -/
def linearEquivProdImaginary : Octonion R ≃ₗ[R] R × imaginary R where
  toFun x := (⅟2 * trace x, ⟨x - (⅟2 * trace x) • 1, sub_smul_one_mem_imaginary x⟩)
  invFun p := p.1 • 1 + p.2
  map_add' x y := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [_root_.map_add, mul_add, Prod.fst_add]
    · simp only [_root_.map_add, mul_add, add_smul, Prod.snd_add, Submodule.coe_add]
      abel
  map_smul' c x := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [_root_.map_smul, smul_eq_mul, Prod.smul_fst, RingHom.id_apply]
      ring
    · simp only [_root_.map_smul, smul_eq_mul, Prod.smul_snd, Submodule.coe_smul,
        RingHom.id_apply, smul_sub, smul_smul]
      ring_nf
  left_inv x := add_sub_cancel _ x
  right_inv p := by
    obtain ⟨c, y, hy⟩ := p
    refine Prod.ext (invOf_two_mul_trace_smul_one_add c hy) (Subtype.ext ?_)
    simp only [invOf_two_mul_trace_smul_one_add c hy, add_sub_cancel_left]

/-- The first component of the splitting is the scalar part `½ trace x`. -/
@[simp]
theorem linearEquivProdImaginary_apply_fst (x : Octonion R) :
    (linearEquivProdImaginary x).1 = ⅟2 * trace x := by
  simp [linearEquivProdImaginary]

/-- The second component of the splitting is the imaginary part `x - ½ trace x • 1`. -/
@[simp]
theorem coe_linearEquivProdImaginary_apply_snd (x : Octonion R) :
    ((linearEquivProdImaginary x).2 : Octonion R) = x - (⅟2 * trace x) • 1 := by
  simp [linearEquivProdImaginary]

/-- The inverse of the splitting reassembles `c • 1 + y`. -/
@[simp]
theorem linearEquivProdImaginary_symm_apply (p : R × imaginary R) :
    linearEquivProdImaginary.symm p = p.1 • (1 : Octonion R) + p.2 := by
  simp [linearEquivProdImaginary]

end Splitting

section Representation

variable {Γ : Type*} [Monoid Γ]

/-- The representation `v ∘ ρ` of `Γ` on the imaginary octonions, for a homomorphism `ρ` into the
octonion automorphism group: `γ` acts by the restriction of `ρ γ`
(`TauCeti.Octonion.restrictImaginary`). Over `ℂ` it is the seven-dimensional representation of
`G₂` composed with `ρ`. -/
def imaginaryRep (ρ : Γ →* automorphismGroup R (Octonion R)) :
    Representation R Γ (imaginary R) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (restrictImaginary.comp ρ)

/-- The action of `imaginaryRep ρ` at `γ` evaluates the automorphism `ρ γ`. -/
@[simp]
theorem coe_imaginaryRep_apply (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ)
    (x : imaginary R) : (imaginaryRep ρ γ x : Octonion R) = (ρ γ).val x := by
  simp [imaginaryRep]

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

end Representation

section Field

variable {K Γ : Type*} [Field K] [NeZero (2 : K)] [Monoid Γ]

/-- **The octonion representation is semisimple exactly when `v ∘ ρ` is.** Over a field in which
`2 ≠ 0`, the representation of `Γ` on `𝕆` through `ρ` is completely reducible exactly when its
representation on the imaginary octonions is. -/
theorem isSemisimpleRepresentation_octonionRep_iff (ρ : Γ →* automorphismGroup K (Octonion K)) :
    (octonionRep ρ).IsSemisimpleRepresentation ↔ (imaginaryRep ρ).IsSemisimpleRepresentation := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [(octonionRepEquivProd ρ).isSemisimpleRepresentation_iff]
  exact ⟨fun _ => (Representation.IntertwiningMap.inr K (Representation.trivial K Γ K)
    (imaginaryRep ρ)).isSemisimpleRepresentation_of_injective
      (Function.LeftInverse.injective (g := Representation.IntertwiningMap.snd K _ _) fun x => by
        rw [← Representation.IntertwiningMap.comp_apply,
          Representation.IntertwiningMap.snd_comp_inr, Representation.IntertwiningMap.id_apply]),
    fun _ => inferInstance⟩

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
