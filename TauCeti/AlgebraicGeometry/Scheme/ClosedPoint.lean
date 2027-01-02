/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.GroupTheory.Torsion
public import TauCeti.AlgebraicGeometry.ResidueDegree
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Residue fields at closed points are finite over global functions

Let `f : X ⟶ Y` be a morphism locally of finite type to an affine Jacobson scheme, for instance a
scheme of finite type over a field. The residue field `κ(x)` at a closed point `x` of `X` is a
finite extension of the residue field of its image (Hilbert's Nullstellensatz), so evaluation
at `x` makes `κ(x)` a finite algebra over the global functions of `X`. For the extension
`κ(f x) ⟶ κ(x)` at a closed point no hypothesis on `Y` is needed: it is finite since `κ(x)` is of
finite type over `κ(f x)`, so the residue degree at a closed point is nonzero.

This is the finiteness that bounds the jump `dim H⁰(X, 𝒪_X(D + x)) - dim H⁰(X, 𝒪_X(D))` by the
degree of a closed point `x` of a curve.

In the specialization order, in which the generic points are maximal, the closed points are the
points of height zero.

## Main declarations

* `AlgebraicGeometry.Scheme.height_eq_zero_iff_isClosed_singleton`: a point has height zero exactly
  when it is closed;
* `TauCeti.AlgebraicGeometry.isClosed_singleton_of_mem_asIdeal`: on an integral affine scheme of
  dimension at most one, a nonzero function vanishes only at closed points;
* `AlgebraicGeometry.Scheme.finite_Γevaluation_of_isClosed`: the evaluation map
  `Γ(X, ⊤) ⟶ κ(x)` at a closed point is finite;
* `AlgebraicGeometry.Scheme.Hom.finite_residueFieldMap_of_isClosed`: for `f` locally of finite
  type, with no hypothesis on its target, the extension `κ(f x) ⟶ κ(x)` at a closed point is
  finite;
* `AlgebraicGeometry.Scheme.Hom.residueDegree_ne_zero_of_isClosed`: hence the residue degree
  `[κ(x) : κ(f x)]` at a closed point is finite and nonzero;
* `AlgebraicGeometry.Scheme.Hom.isClosed_singleton_of_isIntegral_residueFieldMap`: for any `f`, a
  point over a closed point is closed if its residue field extension is algebraic;
* `AlgebraicGeometry.Scheme.Hom.isClosed_singleton_of_residueDegree_ne_zero`: in particular, a point
  of finite residue degree over a closed point is closed;
* `AlgebraicGeometry.Scheme.Hom.isMulTorsion_units_residueField_of_isClosed`: at a closed point,
  if the unit group of `κ(f x)` is torsion, then so is that of `κ(x)`;
* `AlgebraicGeometry.Scheme.Hom.eval₂_residueField_map_eq_zero_imp_eq_zero_of_isClosed`: for a
  morphism `s : Spec V ⟶ Y` from a local ring whose centre is closed and `π : Y ⟶ X` locally of
  finite type, an element of `κ(V)` transcendental over the residue field of the centre of
  `s ≫ π` is transcendental over that of the centre of `s`.

The input is Mathlib's `isFinite_iff_locallyOfFiniteType_of_jacobsonSpace`, applied to
`Spec κ(x) ⟶ X ⟶ Y` for the global functions and to `Spec κ(x) ⟶ Spec κ(f x)` for the residue
field extension, as in Mathlib's `AlgebraicGeometry.residueFieldIsoBase`.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- A point of a scheme has height zero in the specialization order exactly when it is closed. -/
theorem _root_.AlgebraicGeometry.Scheme.height_eq_zero_iff_isClosed_singleton {X : Scheme.{u}}
    {x : X} : Order.height x = 0 ↔ IsClosed {x} := by
  refine ⟨fun h ↦ isClosed_of_closure_subset fun w hw ↦ ?_, Scheme.height_of_isClosed⟩
  have hwx : w ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hw)
  exact (Scheme.le_iff_specializes.mp (Order.height_eq_zero.mp h hwx)).antisymm
    (Scheme.le_iff_specializes.mp hwx) |>.eq

/-- A nonzero function on an integral affine scheme of dimension at most one vanishes only at closed
points. -/
theorem isClosed_singleton_of_mem_asIdeal {A : Type u} [CommRing A] [NoZeroDivisors A]
    [Ring.KrullDimLE 1 A] {x : A} (hx : x ≠ 0) {w : Spec (.of A)} (hw : x ∈ w.asIdeal) :
    IsClosed {w} := by
  refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal w).mpr ?_
  exact Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance _
    (fun h ↦ hx (by simpa [h] using hw)) w.isPrime

/-- At a closed point `x` of a scheme locally of finite type over an affine Jacobson scheme, the
residue field `κ(x)` is a finite algebra over the global functions via evaluation at `x`. -/
theorem _root_.AlgebraicGeometry.Scheme.finite_Γevaluation_of_isClosed {X Y : Scheme.{u}}
    [IsAffine Y] [JacobsonSpace Y] (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X}
    (hx : IsClosed {x}) : (X.Γevaluation x).hom.Finite := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  -- Since `Y` is affine, `Spec κ(x) ⟶ Y` factors through `Spec Γ(X, ⊤)`; the first factor is
  -- `Spec` of evaluation at `x`, and it is finite because the second factor is separated.
  have : IsFinite ((X.fromSpecResidueField x ≫ X.toSpecΓ) ≫ Spec.map f.appTop) := by
    rw [Category.assoc, ← Scheme.toSpecΓ_naturality, ← Category.assoc]
    infer_instance
  have : IsFinite (X.fromSpecResidueField x ≫ X.toSpecΓ) :=
    IsFinite.of_comp _ (Spec.map f.appTop)
  rw [Scheme.fromSpecResidueField, Category.assoc, Scheme.fromSpecStalk_toSpecΓ,
    ← Spec.map_comp] at this
  exact (IsFinite.SpecMap_iff _).mp this

/-- At a closed point `x` of `X`, the residue field extension `κ(f x) ⟶ κ(x)` of a morphism
`f : X ⟶ Y` locally of finite type is finite: `κ(x)` is of finite type over `κ(f x)`, hence
finite by Zariski's lemma. No hypothesis on `Y` is needed. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.finite_residueFieldMap_of_isClosed {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x}) :
    (f.residueFieldMap x).hom.Finite := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : LocallyOfFiniteType (Spec.map (f.residueFieldMap x) ≫ Y.fromSpecResidueField (f x)) := by
    rw [f.SpecMap_residueFieldMap_fromSpecResidueField x]
    infer_instance
  have := locallyOfFiniteType_of_comp (Spec.map (f.residueFieldMap x)) (Y.fromSpecResidueField _)
  exact (IsFinite.SpecMap_iff _).mp (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr this)

/-- At a closed point `x` of a scheme locally of finite type over a scheme `Y`, the residue field
extension `κ(f x) ⟶ κ(x)` is finite, so its residue degree is nonzero. For a scheme of finite type
over a field `k` this says that closed points have finite degree over `k`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.residueDegree_ne_zero_of_isClosed
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x}) :
    f.residueDegree x ≠ 0 :=
  (f.residueDegree_ne_zero_iff x).mpr (f.finite_residueFieldMap_of_isClosed hx)

/-- If `f x` is a closed point and the residue field extension `κ(f x) ⟶ κ(x)` is algebraic, then
`x` is a closed point. No finiteness of `f` is needed. For a scheme over a field `k` this says that
points whose residue field is algebraic over `k` are closed. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isClosed_singleton_of_isIntegral_residueFieldMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} (hfx : IsClosed {f x})
    (hx : (f.residueFieldMap x).hom.IsIntegral) : IsClosed {x} := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hfx
  have : IsIntegralHom (Spec.map (f.residueFieldMap x)) := IsIntegralHom.SpecMap_iff.mpr hx
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  -- In an affine open neighbourhood `U` of a specialization `z` of `x`, the point `x` is closed,
  -- because `Spec κ(x) ⟶ U` is integral: its composite with the separated `U ⟶ Y` is.
  obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hzU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hxU : x ∈ U := (specializes_iff_mem_closure.mpr hz).mem_open U.isOpen hzU
  have : IsAffine U := hU
  let j : Spec (X.residueField x) ⟶ U := IsOpenImmersion.lift U.ι (X.fromSpecResidueField x)
    (by simpa [X.range_fromSpecResidueField] using hxU)
  have hj : j ≫ U.ι = X.fromSpecResidueField x := IsOpenImmersion.lift_fac _ _ _
  have : IsIntegralHom (j ≫ U.ι ≫ f) := by
    rw [reassoc_of% hj, ← f.SpecMap_residueFieldMap_fromSpecResidueField x]
    infer_instance
  have : IsIntegralHom j := IsIntegralHom.of_comp j (U.ι ≫ f)
  have hr : Set.range j = {⟨x, hxU⟩} := by
    refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨Set.range_nonempty _, ?_⟩
    rintro _ ⟨s, rfl⟩
    refine Subtype.ext ((U.ι_apply (j s)).symm.trans ?_)
    rw [← Scheme.Hom.comp_apply, hj, X.fromSpecResidueField_apply]
  have hc : IsClosed {(⟨x, hxU⟩ : U)} := hr ▸ j.isClosedMap.isClosed_range
  have hs : (⟨x, hxU⟩ : U) ⤳ ⟨z, hzU⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp (specializes_iff_mem_closure.mpr hz)
  exact congrArg Subtype.val (hs.mem_closed hc rfl)

/-- If `f x` is a closed point and the residue field extension `κ(f x) ⟶ κ(x)` is finite, then `x`
is a closed point. No finiteness of `f` is needed. For a scheme over a field `k` this says that
points of finite degree over `k` are closed. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isClosed_singleton_of_residueDegree_ne_zero
    {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} (hfx : IsClosed {f x}) (hx : f.residueDegree x ≠ 0) :
    IsClosed {x} :=
  f.isClosed_singleton_of_isIntegral_residueFieldMap hfx
    ((f.residueDegree_ne_zero_iff x).mp hx).to_isIntegral

/-- At a closed point `x` of a scheme locally of finite type over `Y`, if every unit of `κ(f x)`
has finite order, then so has every unit of `κ(x)`, which is finite over `κ(f x)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isMulTorsion_units_residueField_of_isClosed
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x})
    (h : IsMulTorsion (Y.residueField (f x))ˣ) : IsMulTorsion (X.residueField x)ˣ := fun u ↦ by
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
    f.finite_residueFieldMap_of_isClosed hx
  exact Units.isOfFinOrder_val.1
    ((Algebra.IsAlgebraic.isAlgebraic (u : X.residueField x)).isOfFinOrder_of_isMulTorsion_units h
      u.ne_zero)

open IsLocalRing in
/-- Let `π : Y ⟶ X` be locally of finite type and let the centre `z` of `s' : Spec V ⟶ Y` be a
closed point. If the residue of `u` is transcendental over `κ(π z)` for the local homomorphism
defined by `s' ≫ π`, it is transcendental over `κ(z)`, which is finite over `κ(π z)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.eval₂_residueField_map_eq_zero_imp_eq_zero_of_isClosed
    {V : CommRingCat.{u}} [IsLocalRing V] {X Y : Scheme.{u}} (π : Y ⟶ X) [LocallyOfFiniteType π]
    (s' : Spec V ⟶ Y) (hz : IsClosed {s' (closedPoint V)}) {u : V}
    (hu : ∀ p : (ResidueField (X.presheaf.stalk (π (s' (closedPoint V)))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo (s' ≫ π)).hom)
        (IsLocalRing.residue V u) = 0 → p = 0) :
    ∀ q : (ResidueField (Y.presheaf.stalk (s' (closedPoint V))))[X],
      q.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s').hom)
        (IsLocalRing.residue V u) = 0 → q = 0 := by
  let F := ResidueField.map (π.stalkMap (s' (closedPoint V))).hom
  let G := ResidueField.map (Scheme.stalkClosedPointTo s').hom
  let := F.toAlgebra
  let := G.toAlgebra
  let := (G.comp F).toAlgebra
  have : IsScalarTower (ResidueField (X.presheaf.stalk (π (s' (closedPoint V)))))
      (ResidueField (Y.presheaf.stalk (s' (closedPoint V)))) (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (ResidueField (X.presheaf.stalk (π (s' (closedPoint V)))))
      (ResidueField (Y.presheaf.stalk (s' (closedPoint V)))) :=
    π.finite_residueFieldMap_of_isClosed hz
  -- `G ∘ F` is the residue map of `s' ≫ π`.
  have hGF : G.comp F = ResidueField.map (Scheme.stalkClosedPointTo (s' ≫ π)).hom := by
    refine RingHom.ext fun w ↦ ?_
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective w
    simp only [F, G, RingHom.comp_apply, ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue V) (Scheme.stalkClosedPointTo_comp_apply s' π w).symm
  have ht : Transcendental (ResidueField (X.presheaf.stalk (π (s' (closedPoint V)))))
      (IsLocalRing.residue V u) :=
    transcendental_iff.mpr fun p hp ↦ hu p (by
      rwa [aeval_def, RingHom.algebraMap_toAlgebra, hGF] at hp)
  have := (Algebra.IsAlgebraic.transcendental_iff _
    (ResidueField (Y.presheaf.stalk (s' (closedPoint V))))).mp ht
  exact fun q hq ↦ transcendental_iff.mp this q (by rwa [aeval_def])

end AlgebraicGeometry

end TauCeti
