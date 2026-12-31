/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
public import TauCeti.AlgebraicGeometry.LineBundle.AlgebraicEquivalence.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem

/-!
# The Mumford class of algebraically equivalent line bundles

On a proper geometrically integral monoid scheme over a field, algebraically equivalent
line-bundle classes have the same Mumford class. For a connected family, divide the family's
Mumford class by its value at one endpoint. The quotient is trivial on both unit axes and on
the slice at that endpoint, so the theorem of the cube makes it trivial everywhere. In
particular, algebraically trivial classes lie in the Mumford kernel.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonObj
open scoped CategoryTheory.MonObj
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

universe u

namespace TauCeti.GroupScheme

variable {k : Type u} [Field k] {G W : Over (Spec (.of k))} [MonObj G]

/-- The alternating class of a family at two `G`-points with a common parameter. -/
private def familyPairing (c : LineBundleClass (G ⊗ W).left) {T : Over (Spec (.of k))}
    (x y : T ⟶ G) (w : T ⟶ W) : LineBundleClass T.left :=
  (pullback (lift (x * y) w).left c * pullback (lift (1 : T ⟶ G) w).left c) /
    (pullback (lift x w).left c * pullback (lift y w).left c)

private theorem pullback_familyPairing (c : LineBundleClass (G ⊗ W).left)
    {T U : Over (Spec (.of k))} (g : U ⟶ T) (x y : T ⟶ G) (w : T ⟶ W) :
    pullback g.left (familyPairing c x y w) = familyPairing c (g ≫ x) (g ≫ y) (g ≫ w) := by
  simp only [familyPairing, pullback_mul, pullback_div, pullback_comp, ← Over.comp_left, comp_lift,
    MonObj.comp_mul, MonObj.comp_one]

private theorem familyPairing_one_left (c : LineBundleClass (G ⊗ W).left)
    {T : Over (Spec (.of k))} (y : T ⟶ G) (w : T ⟶ W) : familyPairing c 1 y w = 1 := by
  rw [familyPairing, _root_.one_mul, mul_comm, div_self']

private theorem familyPairing_one_right (c : LineBundleClass (G ⊗ W).left)
    {T : Over (Spec (.of k))} (x : T ⟶ G) (w : T ⟶ W) : familyPairing c x 1 w = 1 := by
  rw [familyPairing, _root_.mul_one, div_self']

private theorem familyPairing_at_point (c : LineBundleClass (G ⊗ W).left)
    (s : 𝟙_ (Over (Spec (.of k))) ⟶ W) :
    familyPairing c (fst G G) (snd G G) (toUnit (G ⊗ G) ≫ s) =
      mumfordClass G (pullback (lift (𝟙 G) (toUnit G ≫ s)).left c) := by
  rw [mumfordClass_apply]
  have h (x : G ⊗ G ⟶ G) : x ≫ lift (𝟙 G) (toUnit G ≫ s) =
      lift x (toUnit (G ⊗ G) ≫ s) := by
    simp only [comp_lift, Category.comp_id, comp_toUnit_assoc]
  simp only [familyPairing, pullback_comp, ← Over.comp_left, h, Hom.one_def]
  rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  simp only [div_eq_mul_inv]
  ac_rfl

omit [MonObj G] in
private theorem pullback_whiskerRight_pullback_fst {V : Over (Spec (.of k))}
    (i : V ⟶ G ⊗ G) (a : LineBundleClass (G ⊗ G).left) :
    pullback (i ▷ W).left (pullback (fst (G ⊗ G) W).left a) =
      pullback (fst V W).left (pullback i.left a) := by
  simp only [pullback_comp, ← Over.comp_left, whiskerRight_fst]

private theorem pullback_familyPairing_at_point (c : LineBundleClass (G ⊗ W).left)
    (s : 𝟙_ (Over (Spec (.of k))) ⟶ W) :
    pullback (lift (𝟙 (G ⊗ G)) (toUnit (G ⊗ G) ≫ s)).left
        (familyPairing c (fst (G ⊗ G) W ≫ fst G G) (fst (G ⊗ G) W ≫ snd G G)
          (snd (G ⊗ G) W)) =
      mumfordClass G (pullback (lift (𝟙 G) (toUnit G ≫ s)).left c) := by
  simp only [pullback_familyPairing, lift_fst_assoc, Category.id_comp, lift_snd,
    familyPairing_at_point]

private theorem familyPairing_eq_pullback_at_point [IsProper G.hom]
    [GeometricallyIntegral G.hom] [PreconnectedSpace W.left]
    (c : LineBundleClass (G ⊗ W).left) (s : 𝟙_ (Over (Spec (.of k))) ⟶ W) :
    familyPairing c (fst (G ⊗ G) W ≫ fst G G) (fst (G ⊗ G) W ≫ snd G G)
        (snd (G ⊗ G) W) =
      pullback (fst (G ⊗ G) W).left
        (mumfordClass G (pullback (lift (𝟙 G) (toUnit G ≫ s)).left c)) := by
  apply div_eq_one.mp
  refine eq_one_of_pullback_slices_eq_one η[G] η[G] s _ ?_ ?_ ?_
  · simp only [pullback_div, pullback_familyPairing, whiskerRight_fst_assoc, whiskerRight_snd,
      lift_fst, lift_snd, pullback_whiskerRight_pullback_fst,
      pullback_lift_unit_id_mumfordClass, pullback_one, div_one]
    rw [← Hom.one_def, MonObj.comp_one, familyPairing_one_left]
  · simp only [pullback_div, pullback_familyPairing, whiskerRight_fst_assoc, whiskerRight_snd,
      lift_fst, lift_snd, pullback_whiskerRight_pullback_fst,
      pullback_lift_id_unit_mumfordClass, pullback_one, div_one]
    rw [← Hom.one_def, MonObj.comp_one, familyPairing_one_right]
  · simp only [pullback_div, pullback_familyPairing_at_point, pullback_comp, ← Over.comp_left,
      lift_fst, Over.id_left, pullback_id, div_self']

/-- A line-bundle class on `G ⊗ W` has the same Mumford class at any two rational points of `W`.
The parameter scheme `W` need only be preconnected; it need not be of finite type. -/
theorem mumfordClass_eq_of_family [IsProper G.hom] [GeometricallyIntegral G.hom]
    [PreconnectedSpace W.left] (c : LineBundleClass (G ⊗ W).left)
    (s t : 𝟙_ (Over (Spec (.of k))) ⟶ W) :
    mumfordClass G (pullback (lift (𝟙 G) (toUnit G ≫ s)).left c) =
      mumfordClass G (pullback (lift (𝟙 G) (toUnit G ≫ t)).left c) := by
  simpa only [pullback_familyPairing_at_point, pullback_comp, ← Over.comp_left, lift_fst,
    Over.id_left, pullback_id] using
    (congrArg (pullback (lift (𝟙 (G ⊗ G)) (toUnit (G ⊗ G) ≫ t)).left)
      (familyPairing_eq_pullback_at_point c s)).symm

/-- A family parametrized by a connected finite-type scheme has the same Mumford class at its two
rational endpoints. -/
theorem mumfordClass_eq_of_algebraicFamilyStep [IsProper G.hom] [GeometricallyIntegral G.hom]
    {a b : LineBundleClass G.left} (h : G.hom.AlgebraicFamilyStep a b) :
    mumfordClass G a = mumfordClass G b := by
  obtain ⟨W, p, hc, _, _, s, t, hs, ht, c, rfl, rfl⟩ :=
    (G.hom.algebraicFamilyStep_iff).mp h
  have : PreconnectedSpace (Over.mk p).left := hc.toPreconnectedSpace
  let s' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk p := Over.homMk s hs
  let t' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk p := Over.homMk t ht
  have hsection (v : Spec (.of k) ⟶ W) (hv : v ≫ p = 𝟙 _) :
      (lift (𝟙 G) (toUnit G ≫ (Over.homMk v hv : 𝟙_ _ ⟶ Over.mk p))).left =
        baseChangeSection p v hv (Over.mk G.hom) :=
    (baseChangeSection_eq_lift_left (Over.homMk v hv : 𝟙_ _ ⟶ Over.mk p) G).symm
  have h := mumfordClass_eq_of_family (G := G) (W := Over.mk p) c s' t'
  exact (hsection s hs) ▸ (hsection t ht) ▸ h

/-- The Mumford class is invariant under algebraic equivalence. -/
theorem mumfordClass_eq_of_algebraicallyEquivalent [IsProper G.hom] [GeometricallyIntegral G.hom]
    {a b : LineBundleClass G.left} (h : G.hom.AlgebraicallyEquivalent a b) :
    mumfordClass G a = mumfordClass G b :=
  Relation.eqvGen_le (r' := InvImage Eq (mumfordClass G))
    (fun _ _ h ↦ mumfordClass_eq_of_algebraicFamilyStep h) _ _
    (G.hom.algebraicallyEquivalent_iff_eqvGen.mp h)

/-- An algebraically trivial line-bundle class has trivial Mumford class. -/
theorem mumfordClass_eq_one_of_mem_algebraicallyTrivial
    [IsProper G.hom] [GeometricallyIntegral G.hom] {a : LineBundleClass G.left}
    (h : a ∈ G.hom.algebraicallyTrivial) : mumfordClass G a = 1 :=
  (mumfordClass_eq_of_algebraicallyEquivalent ((G.hom.mem_algebraicallyTrivial a).mp h)).trans
    (map_one _)

end TauCeti.GroupScheme
