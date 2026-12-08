/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Conjugation
public import TauCeti.AlgebraicGeometry.Birational.Graph.Map
public import TauCeti.AlgebraicGeometry.Normalization.Modification

/-!
# The lift of a rational self-map to the normalization

Let `X` be an integral scheme whose normalization `ν : X^ν ⟶ X` in its function field, along
`Spec k(X) ⟶ X`, is finite, for instance an integral scheme locally of finite type over a field
(`isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType`, in
`TauCeti.AlgebraicGeometry.Normalization.Finite`). Then `ν` is a modification
(`TauCeti.AlgebraicGeometry.isModification_fromNormalization_fromSpecStalk_genericPoint`),
an isomorphism over a dense open of `X`, so it has a birational inverse `ν⁻¹ : X ⤏ X^ν`. A
dominant rational self-map `f : X ⤏ X` lifts to the dominant rational self-map
`f^ν = ν⁻¹ ∘ f ∘ ν` of `X^ν`, the conjugate of `f` by `ν⁻¹`. It is the unique dominant rational
map with `ν ∘ f^ν = f ∘ ν`.

Lifting commutes with composition, so `(f^n)^ν = (f^ν)^n`, and the lift of an `S`-rational map is
an `S`-rational map for the structure morphism `ν ≫ sX` of `X^ν`. On graphs, `ν × ν` maps
`Γ_{f^ν}` onto `Γ_f`: when `X` is proper over a separated base `S`, locally Noetherian, and `f` is
an `S`-rational map, the induced morphism `Γ_{f^ν} ⟶ Γ_f` is a modification, so proper, birational
and surjective. This is the input for comparing intersection numbers on the two graphs, such as
the degrees of `f` and of `f^ν`.

## Main definitions

* `AlgebraicGeometry.Scheme.RationalMap.normalizationLift`: the lift `f^ν = ν⁻¹ ∘ f ∘ ν`.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.normalizationLift_compHom` and
  `AlgebraicGeometry.Scheme.RationalMap.eq_normalizationLift_iff`: `f^ν` is the unique dominant
  rational map with `ν ∘ f^ν = f ∘ ν`.
* `AlgebraicGeometry.Scheme.RationalMap.normalizationLift_comp` and
  `AlgebraicGeometry.Scheme.RationalMap.normalizationLift_iterate`: `(g ∘ f)^ν = g^ν ∘ f^ν` and
  `(f^n)^ν = (f^ν)^n`.
* `AlgebraicGeometry.Scheme.RationalMap.isOver_normalizationLift`: the lift of an `S`-rational map
  is `S`-rational.
* `AlgebraicGeometry.Scheme.RationalMap.isModification_graphMap_normalizationLift` and
  `AlgebraicGeometry.Scheme.RationalMap.surjective_graphMap_normalizationLift`: `ν × ν` maps
  `Γ_{f^ν}` onto `Γ_f` by a modification.

## References

* N.-B. Dang, *Degrees of iterates of rational maps on normal projective varieties*, Proc. London
  Math. Soc. 121 (2020), [arXiv:1701.07760](https://arxiv.org/abs/1701.07760), which reduces the
  degrees of rational maps of projective varieties to normal ones by lifting to the
  normalization.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme.RationalMap

universe u

variable {X : Scheme.{u}} [IsIntegral X]
  [IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization]

/-- The lift `f^ν = ν⁻¹ ∘ f ∘ ν` of a dominant rational self-map `f` of an integral scheme `X` to
its normalization `ν : X^ν ⟶ X` in its function field, when `ν` is finite. It is the conjugate of
`f` by the inverse of the partial isomorphism of the modification `ν`. -/
def normalizationLift (f : X ⤏ X) [f.IsDominant] :
    (X.fromSpecStalk (genericPoint X)).normalization ⤏
      (X.fromSpecStalk (genericPoint X)).normalization :=
  (IsModification.partialIso (X.fromSpecStalk (genericPoint X)).fromNormalization).symm.conj f

theorem normalizationLift_def (f : X ⤏ X) [f.IsDominant] :
    f.normalizationLift = (IsModification.partialIso
      (X.fromSpecStalk (genericPoint X)).fromNormalization).symm.conj f := (rfl)

/-- The lift of a dominant rational self-map to the normalization is dominant. -/
instance isDominant_normalizationLift (f : X ⤏ X) [f.IsDominant] :
    f.normalizationLift.IsDominant := by
  rw [normalizationLift_def]
  infer_instance

/-- **The lift lies over the map**: `ν ∘ f^ν = f ∘ ν`. -/
theorem normalizationLift_compHom (f : X ⤏ X) [f.IsDominant] :
    f.normalizationLift.compHom (X.fromSpecStalk (genericPoint X)).fromNormalization =
      (X.fromSpecStalk (genericPoint X)).fromNormalization.toRationalMap.comp f := by
  have := PartialIso.conj_comp_symm
    (IsModification.partialIso (X.fromSpecStalk (genericPoint X)).fromNormalization).symm f
  simp only [PartialIso.symm_symm, IsModification.toRationalMap_partialIso] at this
  simpa only [← comp_toRationalMap, normalizationLift_def] using this

/-- **Characterization of the lift to the normalization**: `f^ν` is the unique dominant rational
self-map `g` of the normalization `ν : X^ν ⟶ X` with `ν ∘ g = f ∘ ν`. -/
theorem eq_normalizationLift_iff (f : X ⤏ X) [f.IsDominant]
    (g : (X.fromSpecStalk (genericPoint X)).normalization ⤏
      (X.fromSpecStalk (genericPoint X)).normalization) [g.IsDominant] :
    g = f.normalizationLift ↔ g.compHom (X.fromSpecStalk (genericPoint X)).fromNormalization =
      (X.fromSpecStalk (genericPoint X)).fromNormalization.toRationalMap.comp f := by
  rw [normalizationLift_def, PartialIso.eq_conj_iff_comp_symm]
  simp only [PartialIso.symm_symm, IsModification.toRationalMap_partialIso, comp_toRationalMap]

/-- The lift of the identity is the identity. -/
@[simp]
theorem normalizationLift_id :
    (RationalMap.id X).normalizationLift =
      RationalMap.id (X.fromSpecStalk (genericPoint X)).normalization := by
  rw [normalizationLift_def, PartialIso.conj_id]

/-- **Lifting commutes with composition**: `(g ∘ f)^ν = g^ν ∘ f^ν`. -/
@[simp]
theorem normalizationLift_comp (f : X ⤏ X) [f.IsDominant] (g : X ⤏ X) [g.IsDominant] :
    (f.comp g).normalizationLift = f.normalizationLift.comp g.normalizationLift := by
  simp only [normalizationLift_def, PartialIso.conj_comp]

/-- **Lifting commutes with iteration**: `(f^n)^ν = (f^ν)^n`. -/
@[simp]
theorem normalizationLift_iterate (f : X ⤏ X) [f.IsDominant] (n : ℕ) :
    (f.iterate n).normalizationLift = f.normalizationLift.iterate n := by
  simp only [normalizationLift_def, PartialIso.conj_iterate]

/-- **The lift of an `S`-rational map is `S`-rational**, the normalization `ν : X^ν ⟶ X` lying
over `S` through `ν ≫ sX`. -/
instance isOver_normalizationLift {S : Scheme.{u}} (sX : X ⟶ S) (f : X ⤏ X) [f.IsDominant]
    [f.IsOver sX sX] :
    f.normalizationLift.IsOver ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX)
      ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX) := by
  rw [normalizationLift_def]
  exact PartialIso.isOver_conj _ (IsModification.partialIso_isOver _ sX).symm f

variable {S : Scheme.{u}} (sX : X ⟶ S) [S.IsSeparated] [IsProper sX] [IsLocallyNoetherian X]
  (f : X ⤏ X) [f.IsDominant] [f.IsOver sX sX]

include sX in
/-- **The graph of the lift maps birationally onto the graph.** Let `X` be an integral locally
Noetherian scheme, proper over a separated base `S`, with finite normalization `ν : X^ν ⟶ X`, and
`f` a dominant `S`-rational self-map of `X`. Then `ν × ν` maps the graph `Γ_{f^ν}` of the lift to
the graph `Γ_f` by a modification: a proper morphism that is an isomorphism over a dense open of
`Γ_f` with dense preimage. -/
theorem isModification_graphMap_normalizationLift :
    IsModification (graphMap f.normalizationLift f
      (X.fromSpecStalk (genericPoint X)).fromNormalization
      (X.fromSpecStalk (genericPoint X)).fromNormalization (normalizationLift_compHom f)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian
    (X.fromSpecStalk (genericPoint X)).fromNormalization
  exact isModification_graphMap ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX)
    ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX) sX sX _

include sX in
/-- **The graph of the lift maps onto the graph**: under the hypotheses of
`AlgebraicGeometry.Scheme.RationalMap.isModification_graphMap_normalizationLift`, the morphism
`Γ_{f^ν} ⟶ Γ_f` induced by `ν × ν` is surjective. -/
theorem surjective_graphMap_normalizationLift :
    Surjective (graphMap f.normalizationLift f
      (X.fromSpecStalk (genericPoint X)).fromNormalization
      (X.fromSpecStalk (genericPoint X)).fromNormalization (normalizationLift_compHom f)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian
    (X.fromSpecStalk (genericPoint X)).fromNormalization
  exact surjective_graphMap ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX)
    ((X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX) sX sX _

end AlgebraicGeometry.Scheme.RationalMap
