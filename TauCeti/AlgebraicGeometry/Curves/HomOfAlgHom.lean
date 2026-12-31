/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.Category
import TauCeti.Algebra.Algebra.Hom.CodRestrictOfInjective

/-!
# Morphisms of regular proper curves from function-field embeddings

For regular proper curves `X` and `Y` over a field `k`, a `k`-embedding
`φ : k(Y) → k(X)` determines a unique dominant `k`-morphism `X ⟶ Y`. The local rings of `X`
are valuation rings and `Y` is proper, so the morphism through the generic point extends to `X`.

`RegularProperCurveCat.homOfAlgHom` constructs this morphism for arbitrary regular proper curves,
as `AlgebraicGeometry.Scheme.homOfFunctionFieldAlgHom`.
The lemmas `functionFieldAlgHom_homOfAlgHom` and `homOfAlgHom_functionFieldAlgHom` show that this
construction and pullback of rational functions are inverse. An isomorphism of function fields gives
an isomorphism of curves, `RegularProperCurveCat.isoOfAlgEquiv`. Pullback of rational functions is
injective, so every dominant `k`-morphism of regular proper curves is an epimorphism in
`RegularProperCurveCat k` (`RegularProperCurveCat.epi`). The two-chart model construction and
anti-equivalence are in `TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary I.6.12.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Section 7.3.
-/

public section

open CategoryTheory Opposite _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k]

namespace RegularProperCurveCat

variable {k}
variable {X Y Z : RegularProperCurveCat k}

/-! ### Morphisms from embeddings of function fields -/

/-- **The morphism of regular proper curves induced by a `k`-embedding** `φ : k(Y) → k(X)` of
function fields: the unique dominant `k`-morphism `X ⟶ Y` whose pullback of rational functions is
`φ` (`functionFieldAlgHom_homOfAlgHom`, `homOfAlgHom_functionFieldAlgHom`). -/
noncomputable def homOfAlgHom (φ : Y.toScheme.functionField →ₐ[k] X.toScheme.functionField) :
    X ⟶ Y :=
  ⟨Scheme.homOfFunctionFieldAlgHom (Scheme.IsCurveOver.valuationRing_stalk k X.toScheme) φ⟩

/-- **The pullback of rational functions along `homOfAlgHom φ` is `φ`.** -/
@[simp]
theorem functionFieldAlgHom_homOfAlgHom
    (φ : Y.toScheme.functionField →ₐ[k] X.toScheme.functionField) :
    (homOfAlgHom φ).hom.functionFieldAlgHom k = φ :=
  Scheme.functionFieldAlgHom_homOfFunctionFieldAlgHom ..

/-- **A dominant `k`-morphism is induced by its pullback of rational functions**: `f : X ⟶ Y` is
`homOfAlgHom` of `f^* : k(Y) → k(X)`. -/
@[simp]
theorem homOfAlgHom_functionFieldAlgHom (f : X ⟶ Y) :
    homOfAlgHom (f.hom.functionFieldAlgHom k) = f :=
  hom_ext (Scheme.homOfFunctionFieldAlgHom_functionFieldAlgHom ..)

/-- A dominant `k`-morphism of regular proper curves is determined by its pullback of rational
functions. -/
theorem functionFieldAlgHom_injective :
    Function.Injective fun f : X ⟶ Y ↦ f.hom.functionFieldAlgHom k := fun f g h ↦ by
  rw [← homOfAlgHom_functionFieldAlgHom f, ← homOfAlgHom_functionFieldAlgHom g]
  exact congrArg homOfAlgHom h

/-- **Every dominant `k`-morphism of regular proper curves is an epimorphism** in
`RegularProperCurveCat k`, since pullback of rational functions along it is injective. -/
instance epi (f : X ⟶ Y) : Epi f where
  left_cancellation a b h := by
    refine functionFieldAlgHom_injective <| AlgHom.ext fun x ↦
      (f.hom.functionFieldAlgHom k).injective ?_
    simpa [Scheme.Hom.functionFieldAlgHom_comp] using congr($(h).hom.functionFieldAlgHom k x)

/-- The identity of `k(X)` induces the identity of `X`. -/
@[simp]
theorem homOfAlgHom_id : homOfAlgHom (AlgHom.id k X.toScheme.functionField) = 𝟙 X :=
  hom_ext (Scheme.homOfFunctionFieldAlgHom_id _)

/-- `k`-embeddings `k(Z) → k(Y) → k(X)` induce the composite `X ⟶ Y ⟶ Z`. -/
@[reassoc]
theorem homOfAlgHom_comp (φ : Y.toScheme.functionField →ₐ[k] X.toScheme.functionField)
    (ψ : Z.toScheme.functionField →ₐ[k] Y.toScheme.functionField) :
    homOfAlgHom φ ≫ homOfAlgHom ψ = homOfAlgHom (φ.comp ψ) :=
  hom_ext (Scheme.homOfFunctionFieldAlgHom_comp ..)

/-- If pullback along `q` identifies the function field of `Y` with the rational functions on
`X` fixed by `r`, a dominant morphism from `X` factors uniquely through `q` exactly when it is
invariant under `r`. -/
theorem existsUnique_comp_eq_iff_comp_eq_of_mem_range_iff (q : X ⟶ Y) (r : X ⟶ X)
    (hr : ∀ a, a ∈ (q.hom.functionFieldAlgHom k).range ↔ r.hom.functionFieldMap a = a)
    (f : X ⟶ Z) : (∃! g : Y ⟶ Z, q ≫ g = f) ↔ r ≫ f = f := by
  let i := q.hom.functionFieldAlgHom k
  constructor
  · rintro ⟨g, rfl, _⟩
    apply functionFieldAlgHom_injective
    refine AlgHom.ext fun a ↦ ?_
    simp only [comp_hom, Scheme.Hom.functionFieldAlgHom_comp, AlgHom.comp_apply]
    rw [Scheme.Hom.functionFieldAlgHom_apply, ← hr]
    exact ⟨_, rfl⟩
  · intro hf
    have h (a) : f.hom.functionFieldAlgHom k a ∈ i.range := by
      rw [hr]
      simpa using DFunLike.congr_fun
        (congrArg (fun g ↦ (Hom.hom g).functionFieldAlgHom k) hf) a
    refine ⟨homOfAlgHom ((f.hom.functionFieldAlgHom k).codRestrictOfInjective i i.injective h),
      functionFieldAlgHom_injective ?_, fun g hg ↦ functionFieldAlgHom_injective ?_⟩
    · simp only [comp_hom, Scheme.Hom.functionFieldAlgHom_comp, functionFieldAlgHom_homOfAlgHom]
      exact AlgHom.codRestrictOfInjective_comp _ i i.injective h
    · dsimp only
      rw [functionFieldAlgHom_homOfAlgHom]
      apply AlgHom.eq_codRestrictOfInjective
      simp only [← hg, comp_hom, Scheme.Hom.functionFieldAlgHom_comp]
      rfl

/-- **The isomorphism of regular proper curves induced by a `k`-isomorphism** `k(Y) ≃ k(X)` of
function fields. -/
noncomputable def isoOfAlgEquiv (e : Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :
    X ≅ Y :=
  isoMk <| Scheme.isoOfFunctionFieldAlgEquiv (Scheme.IsCurveOver.valuationRing_stalk k X.toScheme)
    (Scheme.IsCurveOver.valuationRing_stalk k Y.toScheme) e

/-- The isomorphism induced by `e` is the morphism induced by `e`. -/
@[simp]
theorem isoOfAlgEquiv_hom (e : Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :
    (isoOfAlgEquiv e).hom = homOfAlgHom e :=
  hom_ext (Scheme.isoOfFunctionFieldAlgEquiv_hom ..)

/-- The inverse of the isomorphism induced by `e` is the morphism induced by `e.symm`. -/
@[simp]
theorem isoOfAlgEquiv_inv (e : Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :
    (isoOfAlgEquiv e).inv = homOfAlgHom e.symm :=
  hom_ext (Scheme.isoOfFunctionFieldAlgEquiv_inv ..)

end RegularProperCurveCat

end TauCeti.AlgebraicGeometry
