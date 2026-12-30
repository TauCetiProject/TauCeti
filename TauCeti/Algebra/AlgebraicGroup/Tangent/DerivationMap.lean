/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Evaluation
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# The differential on derivations

A morphism `φ : A' →ₐc[R] A` of bialgebras sends a counit-valued derivation of `A` to
one of `A'` by precomposition. This is `AlgHom.tangentAtCounit` with the canonical
identification of the coefficients with `B`. The required compatibility of the
two actions follows from preservation of the counit.

## Main declarations

* `TauCeti.derivationComp`: precomposition of counit-valued derivations along a
  bialgebra morphism, as an `R`-linear map — the derivation form of the differential.
* `TauCeti.derivationComp_apply`, `TauCeti.algEquivSelf_derivationComp_apply`,
  `TauCeti.derivationComp_id`, `TauCeti.derivationComp_comp`: it acts by precomposition,
  functorially and compatibly with the counit coefficient identifications.
* `TauCeti.derivationComp_unitBialgHom_comp_counitBialgHom`: the differential of the trivial
  homomorphism is zero.
* `TauCeti.derivationComp_injective_of_surjective`: precomposition along a surjective
  bialgebra morphism is injective.

The intertwining with the tangent dictionaries is
`TauCeti.tangentKerMap_derivationMulEquivTangentKer` in
`TauCeti.Algebra.AlgebraicGroup.Tangent.Map`.
-/

public section

namespace TauCeti

open _root_.Coalgebra

section DerivationMap

variable {R A A' B : Type*} [CommSemiring R]
  [CommSemiring A] [Bialgebra R A] [CommSemiring A'] [Bialgebra R A']
  [Semiring B] [Algebra R B]

/-- Precomposition of counit-valued derivations along a bialgebra morphism, as an
`R`-linear map. This form of the differential sends an `R`-derivation
`d : A → B` at the identity point of `A` to `a ↦ d (φ a)` at the identity point of
`A'`.

(The commutativity hypotheses on `A` and `A'` are those of `Derivation` itself.) -/
noncomputable def derivationComp (φ : A' →ₐc[R] A) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) →ₗ[R]
      Derivation R A' (Bialgebra.CounitAlgebra R A' B) :=
  (φ : A' →ₐ[R] A).tangentAtCounit (Bialgebra.CounitAlgebra.algEquivSelf R A B).toLinearMap
    (by
      intro a z
      rw [AlgEquiv.toLinearMap_apply, Bialgebra.CounitAlgebra.algEquivSelf_smul,
        Algebra.smul_def, AlgEquiv.toLinearMap_apply, BialgHom.coe_toAlgHom,
        CoalgHomClass.counit_comp_apply])

/-- The differential acts on derivations by precomposition. -/
@[simp]
lemma derivationComp_apply (φ : A' →ₐc[R] A)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A') :
    derivationComp (B := B) φ d a = d ((φ : A' →ₐ[R] A) a) := by
  rw [derivationComp, AlgHom.tangentAtCounit_apply, AlgEquiv.toLinearMap_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_symm_apply, Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The derivation differential is literal precomposition after identifying the two counit
coefficient algebras with the original coefficient algebra. -/
lemma algEquivSelf_derivationComp_apply (φ : A' →ₐc[R] A)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A') :
    Bialgebra.CounitAlgebra.algEquivSelf R A' B
        (derivationComp (B := B) φ d a) =
      Bialgebra.CounitAlgebra.algEquivSelf R A B
        (d ((φ : A' →ₐ[R] A) a)) := by
  rw [derivationComp, AlgHom.algEquivSelf_tangentAtCounit_apply, AlgEquiv.toLinearMap_apply]

/-- Precomposition of derivations along a surjective bialgebra morphism is injective. -/
theorem derivationComp_injective_of_surjective (φ : A' →ₐc[R] A)
    (hφ : Function.Surjective φ) :
    Function.Injective (derivationComp (B := B) φ) := by
  intro d e hde
  apply Derivation.ext
  intro a
  obtain ⟨a', rfl⟩ := hφ a
  have hvalue := DFunLike.congr_fun hde a'
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
  calc
    _ = Bialgebra.CounitAlgebra.algEquivSelf R A' B
          (derivationComp (B := B) φ d a') :=
      (algEquivSelf_derivationComp_apply φ d a').symm
    _ = Bialgebra.CounitAlgebra.algEquivSelf R A' B
          (derivationComp (B := B) φ e a') := congrArg _ hvalue
    _ = _ := algEquivSelf_derivationComp_apply φ e a'

/-- Precomposition along the identity is the identity map. -/
@[simp]
theorem derivationComp_id :
    derivationComp (B := B) (BialgHom.id R A) =
      LinearMap.id (R := R) (M := Derivation R A (Bialgebra.CounitAlgebra R A B)) := by
  ext d a
  simp

/-- Precomposition along a composite is the composition of the precompositions. -/
@[simp]
theorem derivationComp_comp {A'' : Type*} [CommSemiring A''] [Bialgebra R A'']
    (φ : A' →ₐc[R] A) (χ : A'' →ₐc[R] A') :
    derivationComp (B := B) (φ.comp χ) =
      (derivationComp (B := B) χ).comp (derivationComp (B := B) φ) := by
  ext d a
  simp
  -- The residual is the definitional identification of the coefficient indexings.
  rfl

/-- **Precomposition along a section undoes precomposition along its retraction.** If
`φ.comp χ` is the identity — so `χ` is a section of `φ` — then `derivationComp χ` undoes
`derivationComp φ`. -/
theorem derivationComp_derivationComp_eq_self_of_comp_eq_id (φ : A' →ₐc[R] A) (χ : A →ₐc[R] A')
    (h : φ.comp χ = BialgHom.id R A)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    derivationComp (B := B) χ (derivationComp (B := B) φ d) = d := by
  rw [← LinearMap.comp_apply, ← derivationComp_comp, h, derivationComp_id, LinearMap.id_apply]

/-- The differential of the trivial homomorphism is zero. -/
-- Match the trivial homomorphism before `derivationComp_comp` splits it into its two factors.
@[simp↓]
theorem derivationComp_unitBialgHom_comp_counitBialgHom :
    derivationComp (B := B)
      ((Bialgebra.unitBialgHom R A).comp (Bialgebra.counitBialgHom R A')) = 0 := by
  refine LinearMap.ext fun d ↦ Derivation.ext fun a ↦ ?_
  rw [derivationComp_apply, BialgHom.coe_toAlgHom, BialgHom.comp_apply,
    Bialgebra.unitBialgHom_apply, Derivation.map_algebraMap]
  -- Both sides are zero in exposed counit-coefficient synonyms.
  rfl

/-- **A composite landing in the base kills every derivation.** If `φ ∘ χ` sends each element to
the scalar multiple of `1` given by its counit, then precomposing along `χ` after `φ` annihilates
derivations. -/
theorem derivationComp_derivationComp_eq_zero_of_comp_eq_counit_smul_one {A'' : Type*}
    [CommSemiring A''] [Bialgebra R A''] (φ : A' →ₐc[R] A) (χ : A'' →ₐc[R] A')
    (hcomp : ∀ a : A'', (φ : A' →ₐ[R] A) ((χ : A'' →ₐ[R] A') a) = counit (R := R) a • 1)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    derivationComp (B := B) χ (derivationComp (B := B) φ d) = 0 := by
  have h : φ.comp χ = (Bialgebra.unitBialgHom R A).comp (Bialgebra.counitBialgHom R A'') :=
    BialgHom.ext fun a ↦ by
      simpa only [BialgHom.comp_apply, Bialgebra.counitBialgHom_apply, Bialgebra.unitBialgHom_apply,
        Algebra.algebraMap_eq_smul_one, BialgHom.coe_toAlgHom] using hcomp a
  rw [← LinearMap.comp_apply, ← derivationComp_comp, h,
    derivationComp_unitBialgHom_comp_counitBialgHom, LinearMap.zero_apply]

end DerivationMap

end TauCeti
