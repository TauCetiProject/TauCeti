/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Ideal
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction

/-!
# Graded induction on `K₀^gr(proj)`

Let `A` and `B` be graded `k`-algebras, `e` an idempotent of `B` of degree zero, and
`φ : A →ₐ[k] eBe` a degree-preserving homomorphism into the graded corner. Graded induction
`N ↦ Be ⊗_A N` (`IsIdempotentElem.gradedInductionFunctor`) sends finitely generated graded
projective `A`-modules to finitely generated graded projective `B`-modules. Every conflation of
finite graded projectives splits, and induction is additive and commutes with the grading shift,
so it induces a `ℤ[q,q⁻¹]`-linear map

```text
K₀^gr(proj A) → K₀^gr(proj B),   [P] ↦ [Be ⊗_A P].
```

On the graded projective `Af` of an idempotent `f` of degree zero it is `[Af] ↦ [B φ(f)]`
(`IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_gradedIdempotentProjective`), since
`Be ⊗_A Af ≅ B φ(f)` as graded modules (`IsIdempotentElem.gradedInductionSpanSingletonIso`).

For `e = 1` and a graded algebra map `f : A → B`, read in the corner of `B` at `1`
(`GradedAlgHom.toCornerOne`), this is graded extension of scalars on projective `K₀`,
`[P] ↦ [B ⊗_A P]` (`GradedAlgHom.gradedFiniteProjectiveModulesK0Extend`), the graded counterpart
of `RingHom.finiteProjectiveModulesK0Extend`; it sends `[Ae]` to `[B f(e)]`. No field, finiteness
or flatness hypothesis is used. The algebras `A` and `B` lie in one universe, that of the modules
whose classes are taken.

## Main definitions

* `IsIdempotentElem.gradedFiniteProjectiveModulesInduction`: graded induction on finite graded
  projectives.
* `IsIdempotentElem.gradedConflationExactGradedFiniteProjectiveModulesInduction`: it is graded
  conflation-exact.
* `IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction`: the induced map of graded
  Grothendieck groups.
* `IsIdempotentElem.gradedInductionSpanSingletonIso`: the graded isomorphism
  `Be ⊗_A Af ≅ B φ(f)`.
* `GradedAlgHom.gradedFiniteProjectiveModulesK0Extend`: graded extension of scalars on
  `K₀^gr(proj)` along a graded algebra map.

## Main results

* `IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_gradedIdempotentProjective`:
  `[Af] ↦ [B φ(f)]`.
* `GradedAlgHom.gradedFiniteProjectiveModulesK0Extend_gradedIdempotentProjective`:
  `[Ae] ↦ [B f(e)]`.

## References

* C. A. Weibel, *The K-book*, Chapter II, §2, for the functoriality of `K₀` by extension of
  scalars.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, for induction along non-unital embeddings and its effect on idempotent projectives.
-/

public section

noncomputable section

namespace IsIdempotentElem

open CategoryTheory TauCeti TauCeti.GradedModuleCat

universe uk uA

variable {k : Type uk} {A : Type uA} {B : Type uA} [CommRing k] [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {e : B} (he : IsIdempotentElem e) (he₀ : e ∈ ℬ 0)
  (φ : A →ₐ[k] he.Corner) (hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ a ∈ he.grading ℬ i)

attribute [local instance] Induction.baseModule Induction.baseModule_isScalarTower

/-! ### Induction of the graded projectives `Af` -/

section SpanSingleton

variable {f : A} (hf : IsIdempotentElem f) (hf₀ : f ∈ 𝒜 0)

/-- **Graded induction of a principal idempotent ideal.** For an idempotent `f` of degree zero,
the graded module `Be ⊗_A Af` induced from the left ideal `Af` is the graded left ideal `B φ(f)`,
by `be ⊗ x ↦ be φ(x)`. -/
def gradedInductionSpanSingletonIso :
    he.gradedInductionObj he₀ φ hφ
        (ofIdeal 𝒜 (Ideal.span {f}) (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, hf₀⟩)) ≅
      ofIdeal ℬ (Ideal.span {(φ f).val})
        (Ideal.isHomogeneous_span_singleton ℬ ⟨0, (he.mem_grading_iff ℬ 0 _).1 (hφ hf₀)⟩) :=
  isoMk (Induction.spanSingletonEquiv he (RingHomClass.toRingHom φ) hf) fun p z ↦ by
    have hfwd := he.gradedInductionObj_isHomogeneous_of_tmul he₀ φ hφ
      (ofIdeal 𝒜 (Ideal.span {f}) (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, hf₀⟩))
      (ofIdeal ℬ (Ideal.span {(φ f).val})
        (Ideal.isHomogeneous_span_singleton ℬ
          ⟨0, (he.mem_grading_iff ℬ 0 _).1 (hφ hf₀)⟩)).grading.piece
      (Induction.spanSingletonEquiv he (RingHomClass.toRingHom φ) hf).toLinearMap 0
      fun {p q b x} hb hx ↦ by
        rw [mem_ofIdeal_piece_iff] at hx
        rw [mem_ofIdeal_piece_iff, add_zero]
        exact (congrArg (· ∈ ℬ (p + q)) (Induction.coe_spanSingletonEquiv_tmul
          (φ := RingHomClass.toRingHom φ) hf b x)).mpr
          (SetLike.mul_mem_graded hb ((he.mem_grading_iff ℬ _ _).1 (hφ hx)))
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz' := hfwd.map_mem hz
      rwa [add_zero] at hz'
    rw [← (Induction.spanSingletonEquiv he (RingHomClass.toRingHom φ) hf).symm_apply_apply z,
      Induction.spanSingletonEquiv_symm_apply]
    rw [mem_ofIdeal_piece_iff] at hz
    have h := he.tmul_mem_gradedInductionObj_piece he₀ φ hφ
      (ofIdeal 𝒜 (Ideal.span {f}) (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, hf₀⟩)) hz
      ((mem_ofIdeal_piece_iff _).2 (by rwa [coe_spanSingletonGenerator]))
    rwa [add_zero] at h

/-- The isomorphism `IsIdempotentElem.gradedInductionSpanSingletonIso` sends `be ⊗ x` to
`be φ(x)`. -/
@[simp]
theorem coe_gradedInductionSpanSingletonIso_hom_tmul (b : B) (x : (Ideal.span {f} : Ideal A)) :
    ((he.gradedInductionSpanSingletonIso he₀ φ hφ hf hf₀).hom.hom
        (Induction.tmul he (RingHomClass.toRingHom φ) b x) : B) = b * (φ x.val).val :=
  Induction.coe_spanSingletonEquiv_tmul hf b x

end SpanSingleton

/-! ### Induction on finite graded projectives -/

/-- **Graded induction on finite graded projectives**: `Be ⊗_A P` is finitely generated and
projective over `B` when `P` is over `A`. -/
def gradedFiniteProjectiveModulesInduction :
    (gradedFiniteProjectiveModules 𝒜).FullSubcategory ⥤
      (gradedFiniteProjectiveModules ℬ).FullSubcategory :=
  (gradedFiniteProjectiveModules ℬ).lift
    ((gradedFiniteProjectiveModules 𝒜).ι ⋙
      he.gradedInductionFunctor.{uA} he₀ φ hφ)
    fun X ↦
      have : Module.Finite A X.obj := (gradedFiniteProjectiveModules_iff.1 X.property).1
      have : Module.Projective A X.obj := (gradedFiniteProjectiveModules_iff.1 X.property).2
      gradedFiniteProjectiveModules_iff.2
        ⟨inferInstanceAs (Module.Finite B (he.Induction (RingHomClass.toRingHom φ) X.obj)),
        inferInstanceAs (Module.Projective B (he.Induction (RingHomClass.toRingHom φ) X.obj))⟩

@[simp]
theorem gradedFiniteProjectiveModulesInduction_obj_obj
    (X : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    ((he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).obj X).obj =
      he.gradedInductionObj he₀ φ hφ X.obj :=
  (rfl)

instance : (he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).Additive := by
  dsimp only [gradedFiniteProjectiveModulesInduction]
  infer_instance

/-- **Graded induction is graded conflation-exact on finite graded projectives.** Conflations of
finite graded projectives split, so the additive induction functor preserves them, and it
commutes with the grading shift (`IsIdempotentElem.gradedInductionShiftIso`). -/
def gradedConflationExactGradedFiniteProjectiveModulesInduction :
    GradedConflationExact (gradedFiniteProjectiveModulesExactStructure 𝒜)
      (gradedFiniteProjectiveModulesExactStructure ℬ)
      (he.gradedFiniteProjectiveModulesInduction he₀ φ hφ) where
  isConflationExact := by
    rw [gradedFiniteProjectiveModulesExactStructure_eq_split,
      gradedFiniteProjectiveModulesExactStructure_eq_split]
    exact ExactStructure.isConflationExact_split _
  commShift :=
    (gradedFiniteProjectiveModules ℬ).fullyFaithfulι.whiskeringRight _ |>.preimageIso <|
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((gradedFiniteProjectiveModules ℬ).liftCompιIso _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso (𝒜 := 𝒜)) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (he.gradedInductionShiftIso he₀ φ hφ 1) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((gradedFiniteProjectiveModules ℬ).liftCompιIso _ _).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso (𝒜 := ℬ)).symm ≪≫
      (Functor.associator _ _ _).symm

/-- **Graded induction on `K₀^gr(proj)`**: the `ℤ[q,q⁻¹]`-linear map
`K₀^gr(proj A) → K₀^gr(proj B)`, `[P] ↦ [Be ⊗_A P]`. -/
def gradedFiniteProjectiveModulesK0Induction :
    LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) →ₗ[LaurentPolynomial ℤ]
      LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ) :=
  LaurentK0.map.{uA, uA} (he.gradedConflationExactGradedFiniteProjectiveModulesInduction he₀ φ hφ)

/-- Graded induction sends the class of `P` to the class of `Be ⊗_A P`. -/
@[simp]
theorem gradedFiniteProjectiveModulesK0Induction_of
    (X : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    he.gradedFiniteProjectiveModulesK0Induction he₀ φ hφ
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) X) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ)
        ((he.gradedFiniteProjectiveModulesInduction he₀ φ hφ).obj X) :=
  LaurentK0.map_of.{uA, uA} _ X

/-- **Graded induction of `[Af]` is `[B φ(f)]`**, for an idempotent `f` of degree zero. -/
theorem gradedFiniteProjectiveModulesK0Induction_gradedIdempotentProjective {f : A}
    (hf : IsIdempotentElem f) (hf₀ : f ∈ 𝒜 0) :
    he.gradedFiniteProjectiveModulesK0Induction he₀ φ hφ
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (gradedIdempotentProjective hf hf₀)) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ)
        (gradedIdempotentProjective (Corner.isIdempotentElem_val (hf.map φ))
          ((he.mem_grading_iff ℬ 0 _).1 (hφ hf₀))) := by
  rw [gradedFiniteProjectiveModulesK0Induction_of]
  exact LaurentK0.of_congr _ ((gradedFiniteProjectiveModules ℬ).isoMk
    (he.gradedInductionSpanSingletonIso he₀ φ hφ hf hf₀))

end IsIdempotentElem

/-! ### Extension of scalars along a graded algebra map -/

namespace GradedAlgHom

open CategoryTheory TauCeti

universe uk uA

variable {k : Type uk} {A : Type uA} {B : Type uA} [CommRing k] [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (f : 𝒜 →ₐᵍ[k] ℬ)

/-- **Graded extension of scalars on `K₀^gr(proj)`** along a graded algebra map `f : A → B`: the
`ℤ[q,q⁻¹]`-linear map `K₀^gr(proj A) → K₀^gr(proj B)`, `[P] ↦ [B ⊗_A P]`. It is the graded
counterpart of `RingHom.finiteProjectiveModulesK0Extend`. -/
def gradedFiniteProjectiveModulesK0Extend :
    LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) →ₗ[LaurentPolynomial ℤ]
      LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ) :=
  IsIdempotentElem.one.gradedFiniteProjectiveModulesK0Induction (SetLike.one_mem_graded ℬ)
    f.toCornerOne f.toCornerOne_mem_grading

/-- Graded extension of scalars sends the class of `P` to the class of `B ⊗_A P`, the graded
module induced along `GradedAlgHom.toCornerOne`. -/
@[simp]
theorem gradedFiniteProjectiveModulesK0Extend_of
    (X : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    f.gradedFiniteProjectiveModulesK0Extend
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) X) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ)
        ((IsIdempotentElem.one.gradedFiniteProjectiveModulesInduction (SetLike.one_mem_graded ℬ)
          f.toCornerOne f.toCornerOne_mem_grading).obj X) :=
  IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_of _ _ _ _ X

/-- **Graded extension of scalars sends `[Ae]` to `[B f(e)]`**, for an idempotent `e` of degree
zero. -/
theorem gradedFiniteProjectiveModulesK0Extend_gradedIdempotentProjective {e : A}
    (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0) :
    f.gradedFiniteProjectiveModulesK0Extend
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (gradedIdempotentProjective he he₀)) =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure ℬ)
        (gradedIdempotentProjective (he.map f) (f.map_mem he₀)) := by
  rw [gradedFiniteProjectiveModulesK0Extend,
    IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_gradedIdempotentProjective]
  congr 2
  exact f.val_toCornerOne_apply e

end GradedAlgHom
