/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.TensorProduct
public import TauCeti.FieldTheory.Separable.PrimeSpectrum
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Extending automorphisms through algebraic constants

Let `k` be relatively algebraically closed in a field `F`, let `K / k` be algebraic,
and let `E = F · K`. Every `k`-endomorphism of `F` extends uniquely to a `K`-endomorphism
of `E`. Consequently automorphisms extend to an injective group homomorphism
`Aut(F/k) → Aut(E/K)`. No function-field or separable-generation hypothesis is needed.

Multiplication presents `E` as a quotient of `K ⊗[k] F`. This tensor product need not
be reduced, but has a unique prime ideal. Its maps to `E`, including the map twisted
by an endomorphism of `F`, therefore have the same kernel and descend to `E`.
The construction applies in particular to algebraic closures of imperfect constants,
where replacing this quotient with the tensor product itself would be incorrect.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §3, extension of automorphisms to the algebraic closure of the constants.
-/

public section

open scoped TensorProduct

namespace AlgHom

variable {k F K E : Type*} [Field k] [Field F] [Field K] [Field E]
  [Algebra k F] [Algebra k K] [Algebra k E] [Algebra F E] [Algebra K E]
  [IsScalarTower k F E] [IsScalarTower k K E] [Algebra.IsAlgebraic k K]

/-- An endomorphism extends uniquely across an algebraic extension of relatively
algebraically closed constants. -/
theorem existsUnique_constantExtension (σ : F →ₐ[k] F)
    (hex : IsIntegrallyClosedIn k F) (h : TauCeti.constantCompositum F K E = ⊤) :
    ∃! τ : E →ₐ[K] E, ∀ x : F, τ (algebraMap F E x) = algebraMap F E (σ x) := by
  let π : K ⊗[k] F →ₐ[K] E := Algebra.TensorProduct.productLeftAlgHom
    (Algebra.ofId K E) (IsScalarTower.toAlgHom k F E)
  let g : K ⊗[k] F →ₐ[K] E := Algebra.TensorProduct.productLeftAlgHom
    (Algebra.ofId K E) ((IsScalarTower.toAlgHom k F E).comp σ)
  have : Subsingleton (PrimeSpectrum (K ⊗[k] F)) :=
    TauCeti.subsingleton_primeSpectrum_tensorProduct_of_isIntegrallyClosedIn hex
  have hker : RingHom.ker π.toRingHom = RingHom.ker g.toRingHom :=
    congrArg PrimeSpectrum.asIdeal (Subsingleton.elim
      (⟨_, RingHom.ker_isPrime π.toRingHom⟩ : PrimeSpectrum (K ⊗[k] F))
      ⟨_, RingHom.ker_isPrime g.toRingHom⟩)
  have hπ : Function.Surjective π := by
    have hs := TauCeti.productMap_surjective_of_constantCompositum_eq_top (k := k) h
    intro y
    obtain ⟨t, rfl⟩ := hs y
    refine ⟨Algebra.TensorProduct.comm k F K t, ?_⟩
    have heq : (π.restrictScalars k).comp (Algebra.TensorProduct.comm k F K).toAlgHom =
        Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F E)
          (IsScalarTower.toAlgHom k K E) :=
      Algebra.TensorProduct.ext' fun _ _ ↦ by simp [π, mul_comm]
    exact DFunLike.congr_fun heq t
  have hlift (x : F) : π.liftOfSurjective hπ g hker.le (algebraMap F E x) =
      algebraMap F E (σ x) := by
    have hx := π.liftOfSurjective_apply hπ g hker.le (1 ⊗ₜ x)
    simpa [π, g] using hx
  refine ⟨π.liftOfSurjective hπ g hker.le, hlift, fun τ hτ ↦ ?_⟩
  apply AlgHom.ext_of_fieldAdjoin_eq_top
    ((TauCeti.constantCompositum_eq_top_iff_adjoin_range_eq_top F K E).mp h)
  rintro _ ⟨x, rfl⟩
  rw [hτ, hlift]

/-- Extend an endomorphism while fixing the algebraic constants. -/
noncomputable def constantExtension (σ : F →ₐ[k] F)
    (hex : IsIntegrallyClosedIn k F) (h : TauCeti.constantCompositum F K E = ⊤) : E →ₐ[K] E :=
  (σ.existsUnique_constantExtension hex h).choose

@[simp]
theorem constantExtension_algebraMap (σ : F →ₐ[k] F)
    (hex : IsIntegrallyClosedIn k F) (h : TauCeti.constantCompositum F K E = ⊤) (x : F) :
    σ.constantExtension hex h (algebraMap F E x) = algebraMap F E (σ x) :=
  (σ.existsUnique_constantExtension hex h).choose_spec.1 x

/-- The extension is characterized by its values on the original field. -/
theorem eq_constantExtension (σ : F →ₐ[k] F)
    (hex : IsIntegrallyClosedIn k F) (h : TauCeti.constantCompositum F K E = ⊤)
    (τ : E →ₐ[K] E) (hτ : ∀ x : F, τ (algebraMap F E x) = algebraMap F E (σ x)) :
    τ = σ.constantExtension hex h :=
  (σ.existsUnique_constantExtension hex h).choose_spec.2 τ hτ

@[simp]
theorem constantExtension_id (hex : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) :
    (AlgHom.id k F).constantExtension hex h = AlgHom.id K E :=
  (eq_constantExtension _ hex h _ fun _ ↦ rfl).symm

@[simp]
theorem constantExtension_comp (σ ρ : F →ₐ[k] F) (hex : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) :
    (σ.comp ρ).constantExtension hex h =
      (σ.constantExtension hex h).comp (ρ.constantExtension hex h) := by
  symm
  apply eq_constantExtension
  intro x
  simp

end AlgHom

namespace AlgEquiv

variable {k F K E : Type*} [Field k] [Field F] [Field K] [Field E]
  [Algebra k F] [Algebra k K] [Algebra k E] [Algebra F E] [Algebra K E]
  [IsScalarTower k F E] [IsScalarTower k K E] [Algebra.IsAlgebraic k K]

/-- Extend an automorphism while fixing the algebraic constants. -/
noncomputable def constantExtension (σ : F ≃ₐ[k] F)
    (hex : IsIntegrallyClosedIn k F) (h : TauCeti.constantCompositum F K E = ⊤) : E ≃ₐ[K] E :=
  AlgEquiv.ofAlgHom (σ.toAlgHom.constantExtension hex h)
    (σ.symm.toAlgHom.constantExtension hex h)
    (by simp only [← AlgHom.constantExtension_comp, comp_symm, AlgHom.constantExtension_id])
    (by simp only [← AlgHom.constantExtension_comp, symm_comp, AlgHom.constantExtension_id])

@[simp]
theorem toAlgHom_constantExtension (σ : F ≃ₐ[k] F)
    (hex : IsIntegrallyClosedIn k F) (h : TauCeti.constantCompositum F K E = ⊤) :
    (σ.constantExtension hex h).toAlgHom = σ.toAlgHom.constantExtension hex h := (rfl)

@[simp]
theorem constantExtension_algebraMap (σ : F ≃ₐ[k] F)
    (hex : IsIntegrallyClosedIn k F) (h : TauCeti.constantCompositum F K E = ⊤) (x : F) :
    σ.constantExtension hex h (algebraMap F E x) = algebraMap F E (σ x) :=
  σ.toAlgHom.constantExtension_algebraMap hex h x

/-- The extended automorphism is the unique one fixing the constants with the prescribed
restriction to the original field. -/
theorem eq_constantExtension (σ : F ≃ₐ[k] F)
    (hex : IsIntegrallyClosedIn k F) (h : TauCeti.constantCompositum F K E = ⊤)
    (τ : E ≃ₐ[K] E) (hτ : ∀ x : F, τ (algebraMap F E x) = algebraMap F E (σ x)) :
    τ = σ.constantExtension hex h := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact σ.toAlgHom.eq_constantExtension hex h τ.toAlgHom hτ

/-- Extension of automorphisms is a group homomorphism. -/
noncomputable def constantExtensionHom (hex : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) : (F ≃ₐ[k] F) →* (E ≃ₐ[K] E) where
  toFun σ := σ.constantExtension hex h
  map_one' := by
    symm
    apply eq_constantExtension
    intro x
    simp only [AlgEquiv.one_apply]
  map_mul' σ ρ := by
    symm
    apply eq_constantExtension
    intro x
    simp only [AlgEquiv.mul_apply, constantExtension_algebraMap]

@[simp]
theorem constantExtensionHom_apply (hex : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) (σ : F ≃ₐ[k] F) :
    constantExtensionHom hex h σ = σ.constantExtension hex h := (rfl)

@[simp]
theorem constantExtension_one (hex : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) :
    (1 : F ≃ₐ[k] F).constantExtension hex h = 1 :=
  (constantExtensionHom hex h).map_one

@[simp]
theorem constantExtension_mul (σ ρ : F ≃ₐ[k] F) (hex : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) :
    (σ * ρ).constantExtension hex h = σ.constantExtension hex h * ρ.constantExtension hex h :=
  (constantExtensionHom hex h).map_mul σ ρ

@[simp]
theorem constantExtension_symm (σ : F ≃ₐ[k] F) (hex : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) :
    σ.symm.constantExtension hex h = (σ.constantExtension hex h).symm := by
  simpa only [AlgEquiv.aut_inv, constantExtensionHom_apply] using
    (constantExtensionHom hex h).map_inv σ

/-- No two automorphisms become equal after extending the constants. -/
theorem constantExtensionHom_injective (hex : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) :
    Function.Injective (constantExtensionHom hex h) := by
  intro σ ρ heq
  ext x
  apply (algebraMap F E).injective
  simpa using DFunLike.congr_fun heq (algebraMap F E x)

end AlgEquiv

namespace TauCeti

/-- Finiteness of the automorphism group descends from an algebraic extension of exact
constants. In particular this applies to an algebraic closure of the constants. -/
theorem finite_algEquiv_of_constantCompositum_eq_top
    {k F K E : Type*} [Field k] [Field F] [Field K] [Field E]
    [Algebra k F] [Algebra k K] [Algebra k E] [Algebra F E] [Algebra K E]
    [IsScalarTower k F E] [IsScalarTower k K E] [Algebra.IsAlgebraic k K]
    [Finite (E ≃ₐ[K] E)] (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F K E = ⊤) : Finite (F ≃ₐ[k] F) :=
  Finite.of_injective _ (AlgEquiv.constantExtensionHom_injective hex h)

end TauCeti
