/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Place.Injective
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Places have unique centers on proper curves

Let `X` be an integral scheme of dimension at most one over a field whose structure morphism
satisfies the existence part of the valuative criterion, a proper curve for instance. If the
local ring at every codimension-one point is a discrete valuation ring, then every normalized
place of the function field of `X` is attached to a codimension-one point; if `X` is moreover
separated, the codimension-one points are canonically equivalent to those places.

Existence is the valuative criterion, applied to the valuation ring of a place. The closed point
of the resulting lift cannot map to the generic point of `X`, since that would put the whole
function field in the valuation ring. The dimension bound therefore makes the image a
codimension-one point. Its local ring maps into the valuation ring, which identifies the
associated normalized place. Injectivity is `CodimensionOnePoint.toPlace_injective`, which rests
on the uniqueness part of the valuative criterion.

This equivalence permits divisor and principal-parts constructions indexed by codimension-one
points of a proper curve to be reindexed by function-field places.

## Main results

* `CodimensionOnePoint.exists_toPlace_eq_of_lift`: a morphism from the spectrum of the valuation
  ring of a place that restricts to the generic point sends the closed point to the centre of the
  place;
* `CodimensionOnePoint.exists_lift_fromSpecFunctionField`: such a morphism exists for every place;
* `CodimensionOnePoint.toPlace_surjective`: every place of the function field of such a curve is
  attached to a codimension-one point;
* `CodimensionOnePoint.equivPlace`: the resulting equivalence between codimension-one points and
  places.

## References

* The Stacks Project, Lemma 29.42.1 (Tag 0BX5), the valuative criterion for properness.
* R. Hartshorne, *Algebraic Geometry*, Chapter I, Section 6.
-/

public section

open CategoryTheory CategoryTheory.Limits Order _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace CodimensionOnePoint

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

omit [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))] in
/-- If the stalk at `x` maps into the valuation ring of a place, then `x` is not the generic point:
there the stalk is the whole function field. -/
private lemma ne_genericPoint_of_algebraMap_mem_integers (P : Place k X.functionField) {x : X}
    (hmem : ∀ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a ∈
      P.integers) : x ≠ genericPoint X := by
  intro hx
  -- At the generic point the stalk is the whole function field, so `hmem` would make the
  -- valuation ring of `P` everything.
  let e : X.presheaf.stalk x ≅ X.functionField := X.presheaf.stalkCongr (.of_eq hx)
  have halg (b : X.presheaf.stalk x) :
      algebraMap (X.presheaf.stalk x) X.functionField b = e.hom b := by
    rw [RingHom.algebraMap_toAlgebra]
    simp [e]
  refine P.integers_ne_top (le_antisymm le_top fun f _ ↦ ?_)
  have h := hmem (e.inv f)
  rwa [halg, Iso.inv_hom_id_apply (C := CommRingCat) e f] at h

/-- **The closed point of a lift is the centre of the place.** If a morphism `l : Spec 𝒪_P ⟶ X`
from the spectrum of the valuation ring of a place `P` of `k(X)` restricts to the generic point on
`Spec k(X)`, then on a scheme of dimension at most one the image of the closed point of `Spec 𝒪_P`
is a codimension-one point whose place is `P`. -/
theorem exists_toPlace_eq_of_lift (hdim : ∀ x : X, coheight x ≤ 1)
    (P : Place k X.functionField) (l : Spec (.of P.integers) ⟶ X)
    (hlK : Spec.map (CommRingCat.ofHom (algebraMap P.integers X.functionField)) ≫ l =
      AlgebraicGeometry.Scheme.fromSpecFunctionField X) :
    ∃ y : CodimensionOnePoint X, (y : X) = l (IsLocalRing.closedPoint P.integers) ∧
      X.toPlace (k := k) (y : X) = P := by
  let x : X := l (IsLocalRing.closedPoint P.integers)
  have hmem (a : X.presheaf.stalk x) :
      algebraMap (X.presheaf.stalk x) X.functionField a ∈ P.integers := by
    obtain ⟨v, hv⟩ :=
      Scheme.Hom.functionFieldEquiv_symm_algebraMap_stalk_mem_range_of_specMap_comp_eq (𝟙 X)
        (algebraMap P.integers X.functionField) l (by simpa using hlK) a
    rw [Scheme.Hom.functionFieldEquiv_id, RingEquiv.symm_refl, RingEquiv.refl_apply] at hv
    rw [ValuationSubring.algebraMap_apply] at hv
    exact hv ▸ v.property
  have hx_ne : x ≠ genericPoint X := ne_genericPoint_of_algebraMap_mem_integers P hmem
  have hx_pos : 0 < coheight x := by
    rw [coheight_pos]
    intro hxmax
    apply hx_ne
    exact Inseparable.eq <| inseparable_iff_specializes_and.mpr
      ⟨hxmax (genericPoint_specializes x), genericPoint_specializes x⟩
  have hx_one : coheight x = 1 :=
    le_antisymm (hdim x) (Order.one_le_iff_pos.mpr hx_pos)
  let y : CodimensionOnePoint X := ⟨x, hx_one⟩
  let _ : IsDiscreteValuationRing (X.presheaf.stalk x) := inferInstanceAs
    (IsDiscreteValuationRing (X.presheaf.stalk (y : X)))
  refine ⟨y, rfl, Place.eq_of_integers_le ?_⟩
  intro f hf
  obtain ⟨a, rfl⟩ := (X.mem_toPlace_integers_iff_exists_stalk (k := k) x _).mp hf
  exact hmem a

omit [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))] in
/-- **Places extend over the scheme.** If the structure morphism of an integral scheme `X` over `k`
satisfies the existence part of the valuative criterion, for instance if `X` is proper, then for
every place `P` of `k(X)` the generic point `Spec k(X) ⟶ X` extends to the spectrum of the valuation
ring of `P`. -/
theorem exists_lift_fromSpecFunctionField
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k))) (P : Place k X.functionField) :
    ∃ l : Spec (.of P.integers) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap P.integers X.functionField)) ≫ l =
        AlgebraicGeometry.Scheme.fromSpecFunctionField X := by
  let S : ValuativeCommSq (X ↘ Spec (.of k)) :=
    { R := P.integers
      K := X.functionField
      i₁ := AlgebraicGeometry.Scheme.fromSpecFunctionField X
      i₂ := Spec.map (CommRingCat.ofHom (algebraMap k P.integers))
      commSq := ⟨by
        rw [AlgebraicGeometry.Scheme.fromSpecFunctionField_def,
          X.fromSpecStalk_genericPoint_comp_over (k := k), ← Spec.map_comp]
        congr 1⟩ }
  obtain ⟨l, hl, -⟩ := (hex S).exists_lift.some
  exact ⟨l, hl⟩

/-- Every normalized place of the function field of an integral curve over `k` is attached to a
codimension-one point, as soon as the structure morphism satisfies the existence part of the
valuative criterion. A proper curve is the motivating instance. -/
theorem toPlace_surjective (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) :
    Function.Surjective (fun x : CodimensionOnePoint X ↦ X.toPlace (k := k) (x : X)) := by
  intro P
  obtain ⟨l, hlK⟩ := exists_lift_fromSpecFunctionField hex P
  obtain ⟨y, -, hy⟩ := exists_toPlace_eq_of_lift hdim P l hlK
  exact ⟨y, hy⟩

/-- The codimension-one points of a separated integral curve over `k` whose structure morphism
satisfies the existence part of the valuative criterion, a proper curve for instance, are
canonically equivalent to the normalized places of its function field. -/
def equivPlace [X.IsSeparated] (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) :
    CodimensionOnePoint X ≃ Place k X.functionField :=
  Equiv.ofBijective (fun x ↦ X.toPlace (k := k) (x : X))
    ⟨toPlace_injective, toPlace_surjective hex hdim⟩

/-- The point-to-place equivalence is induced by `Scheme.toPlace`. -/
@[simp]
theorem equivPlace_apply [X.IsSeparated]
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, coheight x ≤ 1) (x : CodimensionOnePoint X) :
    equivPlace (k := k) hex hdim x = X.toPlace (k := k) (x : X) :=
  Equiv.ofBijective_apply _ _ _

end CodimensionOnePoint

end

end TauCeti.AlgebraicGeometry
