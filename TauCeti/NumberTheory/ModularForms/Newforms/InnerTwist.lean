/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.GaloisAction
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.ModularForms.Newforms.QuadraticSelfTwist
import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Conjugate
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus

/-!
# Inner twists of newforms

Fix the algebraic numbers `ℚᵃˡᵍ = algebraicClosure ℚ ℂ` inside `ℂ`. They contain the coefficients
of every newform (`HeckeRing.GL2.Newform.qExpansion_coeff_mem_algebraicClosure`), so an
automorphism `σ` of `ℚᵃˡᵍ` conjugates a newform `f` to the newform `f^σ` with coefficients
`σ(aₙ(f))`. An *inner twist* of `f` is a pair `(ψ, σ)` of a primitive Dirichlet character `ψ` and
an automorphism `σ` of `ℚᵃˡᵍ` mapping the coefficient field `K_f` onto itself, such that `f^σ` is
the primitive twist of `f` by `ψ`: `aₙ(primitive(f ⊗ ψ)) = σ(aₙ(f))` for every `n ≥ 1`.

Characters are identified with the primitive characters inducing them, which form a group
(`TauCeti.PrimitiveDirichletCharacter.instCommGroup`) on which `σ` acts through the values. The
inner twists of `f` form a subgroup `HeckeRing.GL2.Newform.innerTwists f` of the semidirect
product of this group by `Gal(ℚᵃˡᵍ/ℚ)`, whose law `(ψ, σ) (φ, τ) = (ψ · σ(φ), σ ∘ τ)` applies
`(φ, τ)` first: if `f^τ = f ⊗ φ` and `f^σ = f ⊗ ψ`, then
`f^{στ} = (f ⊗ φ)^σ = f^σ ⊗ σ(φ) = f ⊗ ψ σ(φ)`, all twists being primitive. The identity is
`(1, id)`, and the inverse of `(ψ, σ)` is `(σ⁻¹(ψ⁻¹), σ⁻¹)`. The middle step is the
compatibility of Galois conjugation with primitive twisting
(`HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist_ringHomComp`): for an automorphism `σ` of
`ℂ`, the conjugate of the primitive twist of `f` by `ψ` and the primitive twist of the conjugate
of `f` by `σ ∘ ψ` have the same nebentypus and the same eigenvalues at the good primes, so they
are equal by the uniqueness of primitive twists. The group law needs the primitive twists: the
raw twist by `ψ` and then by `ψ⁻¹` deletes the coefficients at the primes dividing the modulus.

The inner twists `(ψ, id)` are the self-twists `primitive(f ⊗ ψ) = f`. They are quadratic, since
twisting by `ψ` multiplies the nebentypus by `ψ²`, and the nontrivial ones are the quadratic
self-twists, the CM case of Atkin–Li, §§3–4.

## Main definitions

* `HeckeRing.GL2.Newform.IsInnerTwist`: `(ψ, σ)` is an inner twist of a newform.
* `HeckeRing.GL2.Newform.innerTwists`: the group of inner twists of a newform.

## Main results

* `HeckeRing.GL2.Newform.isInnerTwist_one`, `HeckeRing.GL2.Newform.IsInnerTwist.mul`,
  `HeckeRing.GL2.Newform.IsInnerTwist.inv`: the identity, the composition law and the inverse.
* `HeckeRing.GL2.Newform.mk_one_mem_innerTwists_iff`: the inner twists with `σ = id` are the
  self-twists.
* `HeckeRing.GL2.Newform.sq_eq_one_of_mk_one_mem_innerTwists`: self-twists are quadratic.
* `HeckeRing.GL2.Newform.isQuadraticSelfTwist_iff_mk_one_mem_innerTwists`: the nontrivial
  self-twists are the quadratic self-twists.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978), §§3–4.
* K. A. Ribet, *Twists of modular forms and endomorphisms of abelian varieties*, Math. Ann. 253
  (1980).
-/

public section

namespace HeckeRing.GL2.Newform

open TauCeti UpperHalfPlane

variable {M N : ℕ} [NeZero N] {k : ℤ}

/-- **Inner twists.** `(ψ, σ)` is an inner twist of `f` when the automorphism `σ` of `ℚᵃˡᵍ` maps
the coefficient field `K_f` onto itself and the primitive twist of `f` by the primitive character
`ψ` is the Galois conjugate `f^σ`: `aₙ(primitive(f ⊗ ψ)) = σ(aₙ(f))` for every `n ≥ 1`. -/
structure IsInnerTwist (f : Newform N k) (ψ : PrimitiveDirichletCharacter)
    (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) : Prop where
  /-- `σ` maps the coefficient field onto itself. -/
  mem_coefficientField_iff (a : algebraicClosure ℚ ℂ) :
    (σ a : ℂ) ∈ CoefficientField f ↔ (a : ℂ) ∈ CoefficientField f
  /-- The coefficients of the primitive twist by `ψ` are the conjugates by `σ` of those of `f`. -/
  qExpansion_coeff_primitiveTwist (n : ℕ+) :
    (qExpansion 1 (f.primitiveTwist ψ.character).toCuspForm).coeff n =
      σ ⟨(qExpansion 1 f.toCuspForm).coeff n, f.qExpansion_coeff_mem_algebraicClosure n⟩

/-- **The identity inner twist** is `(1, id)`. -/
theorem isInnerTwist_one (f : Newform N k) : f.IsInnerTwist 1 1 where
  mem_coefficientField_iff a := by rw [AlgEquiv.one_apply]
  qExpansion_coeff_primitiveTwist n := by
    rw [PrimitiveDirichletCharacter.character_one, coe_primitiveTwist_one, AlgEquiv.one_apply]

/-- **The composition law.** Applying the inner twist `(φ, τ)` and then `(ψ, σ)` gives the inner
twist `(ψ · σ(φ), σ ∘ τ)`, where `σ(φ)` is the primitive character with values conjugated by
`σ`: `f^{στ} = (f ⊗ φ)^σ = f^σ ⊗ σ(φ) = f ⊗ ψ σ(φ)`, all twists being primitive. -/
theorem IsInnerTwist.mul {f : Newform N k} {ψ φ : PrimitiveDirichletCharacter}
    {σ τ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ} (h : f.IsInnerTwist ψ σ)
    (h' : f.IsInnerTwist φ τ) : f.IsInnerTwist (ψ * σ • φ) (σ * τ) where
  mem_coefficientField_iff a :=
    (h.mem_coefficientField_iff (τ a)).trans (h'.mem_coefficientField_iff a)
  qExpansion_coeff_primitiveTwist n := by
    obtain ⟨σ', hσ', hσχ⟩ := MulChar.exists_ringEquiv_smul_eq_ringHomComp σ
    rw [← coe_primitiveTwist_primitiveTwist_character, PrimitiveDirichletCharacter.character_smul,
      hσχ, qExpansion_coeff_primitiveTwist_ringHomComp f φ.character σ' _
        fun m ↦ (h.qExpansion_coeff_primitiveTwist m).trans (hσ' _).symm,
      h'.qExpansion_coeff_primitiveTwist n, AlgEquiv.mul_apply, hσ']

/-- **The inverse.** The inverse of the inner twist `(ψ, σ)` is `(σ⁻¹(ψ⁻¹), σ⁻¹)`. -/
theorem IsInnerTwist.inv {f : Newform N k} {ψ : PrimitiveDirichletCharacter}
    {σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ} (h : f.IsInnerTwist ψ σ) :
    f.IsInnerTwist (σ⁻¹ • ψ⁻¹) σ⁻¹ where
  mem_coefficientField_iff a := by
    simpa using (h.mem_coefficientField_iff (σ⁻¹ a)).symm
  qExpansion_coeff_primitiveTwist n := by
    obtain ⟨ρ, hρ, hρχ⟩ := MulChar.exists_ringEquiv_smul_eq_ringHomComp σ⁻¹
    rw [PrimitiveDirichletCharacter.character_smul, PrimitiveDirichletCharacter.character_inv,
      hρχ, qExpansion_coeff_primitiveTwist_ringHomComp (f.primitiveTwist ψ.character)
        ψ.character⁻¹ ρ f fun m ↦ ?_, coe_primitiveTwist_primitiveTwist_inv]
    · exact hρ ⟨_, _⟩
    rw [h.qExpansion_coeff_primitiveTwist m, hρ, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply]

/-- **The group of inner twists of a newform**: the inner twists `(ψ, σ)` of `f`, a subgroup of
the semidirect product of the group of primitive Dirichlet characters by `Gal(ℚᵃˡᵍ/ℚ)` acting on
values. The product `(ψ, σ) (φ, τ) = (ψ · σ(φ), σ ∘ τ)` applies `(φ, τ)` first. -/
noncomputable def innerTwists (f : Newform N k) :
    Subgroup (PrimitiveDirichletCharacter ⋊[MulDistribMulAction.toMulAut _ _]
      (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)) where
  carrier := {x | f.IsInnerTwist x.left x.right}
  one_mem' := by
    simpa only [Set.mem_ofPred_eq, SemidirectProduct.one_left, SemidirectProduct.one_right] using
      f.isInnerTwist_one
  mul_mem' h h' := by
    simpa only [Set.mem_ofPred_eq, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply] using h.mul h'
  inv_mem' h := by
    simpa only [Set.mem_ofPred_eq, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
      MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply] using h.inv

/-- Membership in the group of inner twists of `f`. -/
@[simp]
theorem mem_innerTwists_iff (f : Newform N k)
    (x : PrimitiveDirichletCharacter ⋊[MulDistribMulAction.toMulAut _ _]
      (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)) :
    x ∈ f.innerTwists ↔ f.IsInnerTwist x.left x.right :=
  Iff.rfl

/-- **Self-twists.** `(ψ, id)` is an inner twist of `f` exactly when the primitive twist of `f`
by `ψ` is `f`. -/
theorem mk_one_mem_innerTwists_iff (f : Newform N k) (ψ : PrimitiveDirichletCharacter) :
    SemidirectProduct.mk ψ 1 ∈ f.innerTwists ↔
      ⇑(f.primitiveTwist ψ.character).toCuspForm = ⇑f.toCuspForm := by
  rw [mem_innerTwists_iff]
  refine ⟨fun h' ↦ (level_eq_and_coe_eq_of_forall_notMem_qExpansion_coeff_eq _ f (S := ∅)
    fun n _ _ _ ↦ ?_).2, fun h ↦ ⟨fun a ↦ by rw [AlgEquiv.one_apply], fun n ↦ ?_⟩⟩
  · simpa only [AlgEquiv.one_apply] using h'.qExpansion_coeff_primitiveTwist n
  · rw [h, AlgEquiv.one_apply]

/-- Two primitive twists coincide exactly when the quotient character is a self-twist. -/
theorem coe_primitiveTwist_eq_iff_div_mem_innerTwists (f : Newform N k)
    (ψ φ : PrimitiveDirichletCharacter) :
    ⇑(f.primitiveTwist ψ.character).toCuspForm = ⇑(f.primitiveTwist φ.character).toCuspForm ↔
      SemidirectProduct.mk (ψ / φ) 1 ∈ f.innerTwists := by
  rw [mk_one_mem_innerTwists_iff, ← coe_primitiveTwist_eq_iff _ f φ.character,
    coe_primitiveTwist_primitiveTwist_character, div_mul_cancel]

/-- **Self-twists are quadratic**: an inner twist `(ψ, id)` of `f` has `ψ² = 1`. -/
theorem sq_eq_one_of_mk_one_mem_innerTwists {f : Newform N k} {ψ : PrimitiveDirichletCharacter}
    (h : SemidirectProduct.mk ψ 1 ∈ f.innerTwists) : ψ ^ 2 = 1 := by
  have := congrArg PrimitiveDirichletCharacter.of
    (sq_eq_one_of_coe_primitiveTwist_eq ((mk_one_mem_innerTwists_iff f ψ).mp h))
  rwa [pow_two, PrimitiveDirichletCharacter.of_mul, PrimitiveDirichletCharacter.of_character,
    PrimitiveDirichletCharacter.of_one, ← pow_two] at this

/-- **Quadratic self-twists are inner twists.** A nonprincipal `ψ` is a quadratic self-twist of
`f`, the CM case of Atkin–Li §§3–4, exactly when `(ψ₀, id)` is an inner twist of `f`, where `ψ₀`
is the primitive character inducing `ψ`. -/
theorem isQuadraticSelfTwist_iff_mk_one_mem_innerTwists [NeZero M] {f : Newform N k}
    {ψ : DirichletCharacter ℂ M} (hψ : ψ ≠ 1) :
    f.IsQuadraticSelfTwist ψ ↔
      SemidirectProduct.mk (PrimitiveDirichletCharacter.of ψ) 1 ∈ f.innerTwists := by
  rw [mk_one_mem_innerTwists_iff, coe_primitiveTwist_character_of]
  exact ⟨IsQuadraticSelfTwist.coe_primitiveTwist, fun h ↦
    (isQuadraticSelfTwist_iff_coe_primitiveTwist_eq hψ (sq_eq_one_of_coe_primitiveTwist_eq h)).mpr
      h⟩

end HeckeRing.GL2.Newform
