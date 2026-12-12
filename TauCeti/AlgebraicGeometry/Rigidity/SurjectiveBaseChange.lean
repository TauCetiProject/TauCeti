/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.Descent.Contraction
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Rigidity under surjective base change

Let `π : X ⟶ S` have a section `x₀` and satisfy `𝒪_S ≅ π_*𝒪_X`. Two morphisms from `X` to a
group scheme over `S` that become equal after a surjective base change differ by left translation
by a section of the target. Evaluate the pointwise quotient at `x₀` to recover that section.
In particular, if the morphisms agree at `x₀`, they are equal over `S`.

Both statements rest on `Scheme.Hom.eq_toUnit_comp_of_factorsThrough`: a morphism out of `X`
whose map of points is constant on the fibres of `π` is pulled back from its value at `x₀`,
by `Scheme.Hom.existsUnique_comp_eq_of_isQuotientMap`.

## References

* J. S. Milne, *Abelian Varieties*, 2022 revision, Proposition 20.1 (relative rigidity).
* N. M. Katz, *Serre–Tate local moduli*, Lemma 1.1.3 (infinitesimal rigidity).
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Topology

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S T : Scheme.{u}} {X G : Over S} [GrpObj G]

/-- A morphism over `S` out of `X` whose map of points is constant on the fibres of `X ⟶ S` is
pulled back from its value at any section `x₀` of `X`, provided the structure map induces an
isomorphism on the sections of the structure sheaves over affine opens. -/
theorem eq_toUnit_comp_of_factorsThrough {Y : Over S}
    (hX : ∀ V : S.affineOpens, IsIso (X.hom.app V))
    (x₀ : 𝟙_ (Over S) ⟶ X) (φ : X ⟶ Y) (hφ : Function.FactorsThrough φ.left X.hom) :
    φ = toUnit X ≫ x₀ ≫ φ := by
  have hx₀ : x₀.left ≫ X.hom = 𝟙 S := by
    simpa only [Over.tensorUnit_hom] using x₀.w
  have hq : IsQuotientMap X.hom := by
    apply IsQuotientMap.of_inverse x₀.left.continuous X.hom.continuous
    intro s
    rw [← Scheme.Hom.comp_apply, hx₀]
    rfl
  have hBasis : TopologicalSpace.Opens.IsBasis (Set.range ((↑) : S.affineOpens → S.Opens)) := by
    rw [Subtype.range_coe_subtype]
    exact S.isBasis_affineOpens
  obtain ⟨k, hk, -⟩ := X.hom.existsUnique_comp_eq_of_isQuotientMap hq
    (X.hom.isIso_app_of_isBasis hBasis hX) φ.left hφ
  have hk₀ : x₀.left ≫ φ.left = k := by
    rw [← hk, ← Category.assoc, hx₀]
    exact Category.id_comp k
  apply Over.OverMorphism.ext
  simpa only [Over.comp_left, Over.toUnit_left, hk₀] using hk.symm

/-- If two morphisms into a group scheme agree after surjective base change, their pointwise
quotient is pulled back from its value at any section of the source, provided the structure
map induces an isomorphism on the sections of the structure sheaves over affine opens. -/
theorem div_eq_toUnit_comp_of_pullback_map_eq (i : T ⟶ S) [Surjective i]
    (hX : ∀ V : S.affineOpens, IsIso (X.hom.app V))
    (x₀ : 𝟙_ (Over S) ⟶ X) {f g : X ⟶ G}
    (h : (Over.pullback i).map f = (Over.pullback i).map g) :
    f / g = toUnit X ≫ x₀ ≫ (f / g) := by
  let p := (Over.mapPullbackAdj i).counit.app X
  have hp : p ≫ f = p ≫ g := by
    have hf := (Over.mapPullbackAdj i).counit.naturality f
    have hg := (Over.mapPullbackAdj i).counit.naturality g
    simp only [Functor.comp_map, Functor.id_map, h] at hf hg
    exact hf.symm.trans hg
  have hquotient : p ≫ (f / g) = p ≫ (1 : X ⟶ G) := by
    simp only [GrpObj.comp_div, hp, div_self', comp_one]
  have hpSurj : Surjective p.left := by
    simp only [p, Over.mapPullbackAdj_counit_app, Over.homMk_left]
    infer_instance
  have hpoints : ⇑(f / g).left = ⇑(1 : X ⟶ G).left := by
    apply p.left.surjective.injective_comp_right
    funext y
    simpa only [Over.comp_left, Scheme.Hom.comp_apply, Function.comp_apply] using
      congrArg (fun k ↦ k.left y) hquotient
  refine eq_toUnit_comp_of_factorsThrough hX x₀ (f / g) ?_
  rw [hpoints]
  intro a b hab
  simpa only [Hom.one_def, Over.comp_left, Over.toUnit_left, Scheme.Hom.comp_apply] using
    congrArg (fun s ↦ η[G].left s) hab

/-- Two morphisms to a group scheme agree if they agree on a section and after surjective
base change, provided the source has `𝒪_S ≅ π_*𝒪_X`. -/
theorem eq_of_pullback_map_eq_of_isIso_app (i : T ⟶ S) [Surjective i]
    (hX : ∀ V : S.affineOpens, IsIso (X.hom.app V))
    (x₀ : 𝟙_ (Over S) ⟶ X) {f g : X ⟶ G} (h₀ : x₀ ≫ f = x₀ ≫ g)
    (h : (Over.pullback i).map f = (Over.pullback i).map g) : f = g := by
  apply div_eq_one.mp
  rw [div_eq_toUnit_comp_of_pullback_map_eq i hX x₀ h, GrpObj.comp_div, h₀, div_self', comp_one]

end AlgebraicGeometry.Scheme.Hom
