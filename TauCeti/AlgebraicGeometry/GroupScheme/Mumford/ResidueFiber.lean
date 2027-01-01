/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.FieldExtension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.Basic
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Residue fibres of the Mumford class

Triviality of the normalized Mumford class at a field-valued point depends only on its
image. For a proper flat monoid scheme with geometrically integral fibres, the locus
of residue points where the Mumford class is trivial is closed on a locally Noetherian
test scheme. If the base is locally Noetherian, the Mumford class is trivial on an arbitrary test
scheme as soon as it is trivial at one residue point of each connected component. Over a field,
triviality of the Mumford class is detected after any nonempty base change, such as passing to an
algebraic closure, and, for a proper geometrically integral monoid scheme `G`, by triviality on the
fibres of the first projection `G ×_K G ⟶ G` over a dense set of points (the seesaw principle).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- Triviality at a field-valued point is equivalent to triviality on the fibre over its image. -/
theorem mumfordClass_fiber_eq_one_iff [UniversallyClosed G.hom]
    [QuasiSeparated G.hom] [LocallyOfFiniteType G.hom] [GeometricallyIntegral G.hom]
    {T : Over S} {K : Type u} [Field K] (b : Spec (.of K) ⟶ T.left)
    (c : LineBundleClass (pullback T.hom G.hom)) :
    mumfordClass (Over.mk (pullback.fst (b ≫ T.hom) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange G.hom b) c) = 1 ↔
      LineBundleClass.pullback
        ((pullback.fst (pullback.fst T.hom G.hom) (pullback.fst T.hom G.hom) ≫
          pullback.fst T.hom G.hom).fiberι (b (IsLocalRing.closedPoint K)))
        (mumfordClass (Over.mk (pullback.fst T.hom G.hom)) c) = 1 := by
  let f := pullback.fst T.hom G.hom
  let p := pullback.fst f f ≫ f
  have : GeometricallyIntegral p := GeometricallyIntegral.pullback_fst_comp f f
  have h := (Over.isPullback_pullback_map_left G.hom
    (Over.homMk b : Over.mk (b ≫ T.hom) ⟶ T)).flip
  rw [← pullback_map_mumfordClass_baseChange (G := G) T.hom b c]
  exact LineBundleClass.pullback_eq_one_iff_pullback_fiberι_eq_one
    (mumfordClass (Over.mk f) c) p (IsPullback.pullback_map h h).flip

/-- The Mumford class over the residue field at a point is trivial exactly when the
Mumford class of the original line bundle is trivial on the corresponding fibre. -/
theorem mumfordClass_residueFiber_eq_one_iff [UniversallyClosed G.hom]
    [QuasiSeparated G.hom] [LocallyOfFiniteType G.hom] [GeometricallyIntegral G.hom]
    {T : Over S} (t : T.left) (c : LineBundleClass (pullback T.hom G.hom)) :
    mumfordClass (Over.mk (pullback.fst (T.left.fromSpecResidueField t ≫ T.hom) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange G.hom (T.left.fromSpecResidueField t)) c) = 1 ↔
      LineBundleClass.pullback ((pullback.fst (pullback.fst T.hom G.hom)
        (pullback.fst T.hom G.hom) ≫ pullback.fst T.hom G.hom).fiberι t)
        (mumfordClass (Over.mk (pullback.fst T.hom G.hom)) c) = 1 := by
  have ht := T.left.fromSpecResidueField_apply t (IsLocalRing.closedPoint _)
  have h := mumfordClass_fiber_eq_one_iff (G := G) (K := T.left.residueField t)
    (T.left.fromSpecResidueField t) c
  rwa [ht] at h

/-- For a proper flat monoid scheme with geometrically integral fibres, the locus where a
line-bundle class has trivial Mumford class on the residue fibre is closed on a locally
Noetherian test scheme. -/
theorem isClosed_setOf_mumfordClass_residueFiber_eq_one [IsProper G.hom] [Flat G.hom]
    [GeometricallyIntegral G.hom] {T : Over S} [IsLocallyNoetherian T.left]
    (c : LineBundleClass (pullback T.hom G.hom)) :
    IsClosed {t : T.left | mumfordClass (Over.mk (pullback.fst
        (T.left.fromSpecResidueField t ≫ T.hom) G.hom))
      (LineBundleClass.pullback (fiberToBaseChange G.hom (T.left.fromSpecResidueField t)) c) =
        1} := by
  let f := pullback.fst T.hom G.hom
  let p := pullback.fst f f ≫ f
  let m := mumfordClass (Over.mk f) c
  have : GeometricallyIntegral p := GeometricallyIntegral.pullback_fst_comp f f
  have h := LineBundleClass.isClosed_setOf_pullback_fiberι_eq_one m p
  convert h using 1
  exact Set.ext fun t ↦ mumfordClass_residueFiber_eq_one_iff (G := G) t c

/-- A nonempty base change over a field preserves and reflects triviality of the Mumford class
when the fibre of the monoid scheme over that field is universally closed, locally of finite type
and geometrically integral. -/
theorem mumfordClass_pullback_fiberToBaseChange_eq_one_iff {k : Type u} [Field k]
    (g : Spec (.of k) ⟶ S) [UniversallyClosed (pullback.fst g G.hom)]
    [LocallyOfFiniteType (pullback.fst g G.hom)] [GeometricallyIntegral (pullback.fst g G.hom)]
    {P : Scheme.{u}} [Nonempty P] (b : P ⟶ Spec (.of k))
    (c : LineBundleClass (pullback g G.hom)) :
    mumfordClass (Over.mk (pullback.fst (b ≫ g) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange (T := Over.mk g) G.hom b) c) = 1 ↔
      mumfordClass (Over.mk (pullback.fst g G.hom)) c = 1 := by
  let F := Over.mk (pullback.fst g G.hom)
  have : UniversallyClosed F.hom := inferInstanceAs (UniversallyClosed (pullback.fst g G.hom))
  have : LocallyOfFiniteType F.hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst g G.hom))
  have : GeometricallyIntegral F.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst g G.hom))
  -- Restriction to the fibre over `P` is the base change of the fibre `F` over `k` along `b`.
  have hf : fiberToBaseChange G.hom (T := Over.mk g) b =
      (pullbackRightPullbackFstIso g G.hom b).inv ≫ pullback.snd b F.hom := by
    apply pullback.hom_ext <;> simp [F, fiberToBaseChange]
  rw [hf, ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_pullbackRightPullbackFstIso_inv_eq_one_iff]
  exact mumfordClass_mk_pullback_snd_eq_one_iff (G := F) b

section Seesaw

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [MonObj G] [IsProper G.hom]
  [GeometricallyIntegral G.hom]

/-- **Seesaw for the Mumford class.** Let `G` be a proper geometrically integral monoid scheme over
a field `K`. If the Mumford class of a line-bundle class `c` on `G` is trivial on the fibres of the
first projection `G ×_K G ⟶ G` over a dense set of points of `G`, then it is trivial. -/
theorem mumfordClass_eq_one_of_dense_setOf_pullback_fiberι_eq_one {c : LineBundleClass G.left}
    (hD : Dense {s : G.left |
      LineBundleClass.pullback ((pullback.fst G.hom G.hom).fiberι s) (mumfordClass G c) = 1}) :
    mumfordClass G c = 1 := by
  -- The seesaw principle is stated for schemes over `Spec K`; give `G.left` the structure
  -- morphism of `G`.
  let : G.left.Over (Spec (.of K)) := ⟨G.hom⟩
  have : IsProper (G.left ↘ Spec (.of K)) := inferInstanceAs (IsProper G.hom)
  have : GeometricallyIntegral (G.left ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral G.hom)
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have he₀ : η[G].left ≫ (G.left ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) :=
    η[G].w.trans Over.tensorUnit_hom
  -- The section `x ↦ (x, e)` of the seesaw principle is the underlying morphism of
  -- `lift (𝟙 G) (toUnit G ≫ η[G])`, along which the Mumford class is trivial.
  have he : pullback.lift (f := G.left ↘ Spec (.of K)) (g := G.left ↘ Spec (.of K)) (𝟙 G.left)
      ((G.left ↘ Spec (.of K)) ≫ η[G].left)
      (by rw [Category.assoc, he₀, Category.comp_id, Category.id_comp]) =
        (lift (𝟙 G) (toUnit G ≫ η[G])).left :=
    (Over.lift_left (𝟙 G) (toUnit G ≫ η[G])).symm
  refine LineBundleClass.eq_one_of_dense_setOf_pullback_fiberι_eq_one he₀ _ hD ?_
  -- `(G ⊗ G).left` is the fibre product `G ×_K G`, so the restriction is the trivial one.
  rw [he]
  exact pullback_lift_id_unit_mumfordClass G c

end Seesaw

section Families

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

/-- Let `G` be a proper, flat and geometrically integral monoid scheme over a locally Noetherian
scheme `S`. The Mumford class of a line bundle on the base change of `G` to a scheme `T` over `S` is
trivial if, for every connected component of `T`, it is trivial on the residue fibre at one of its
points. The test scheme may be disconnected, nonreduced or not locally Noetherian. -/
theorem mumfordClass_eq_one_of_forall_exists_residueFiber [IsLocallyNoetherian S] [IsProper G.hom]
    [Flat G.hom] [GeometricallyIntegral G.hom] {T : Over S}
    (c : LineBundleClass (pullback T.hom G.hom))
    (hc : ∀ s : T.left, ∃ t ∈ connectedComponent s,
      mumfordClass (Over.mk (pullback.fst (T.left.fromSpecResidueField t ≫ T.hom) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange G.hom (T.left.fromSpecResidueField t)) c) =
        1) : mumfordClass (Over.mk (pullback.fst T.hom G.hom)) c = 1 := by
  let f := pullback.fst T.hom G.hom
  let P := Over.mk f
  let i := pullback.snd T.hom G.hom
  have h : IsPullback f i T.hom G.hom := .of_hasPullback _ _
  have HQ := (IsPullback.pullback_map h h).flip
  let q := pullback.map _ _ _ _ i i T.hom h.w h.w
  let sX := lift (𝟙 G) (toUnit G ≫ η[G])
  let sB := lift (toUnit G ≫ η[G]) (𝟙 G)
  let sX' := lift (𝟙 P) (toUnit P ≫ η[P])
  let sB' := lift (toUnit P ≫ η[P]) (𝟙 P)
  have hX : sX'.left ≫ q = i ≫ sX.left := by
    apply pullback.hom_ext
    · simp [q, sX, sX', P, f, Over.lift_left]
    · simp [q, sX, sX', P, f, i, Over.lift_left, ← pullback.condition_assoc]
  have hB : sB'.left ≫ q = i ≫ sB.left := by
    apply pullback.hom_ext
    · simp [q, sB, sB', P, f, i, Over.lift_left, ← pullback.condition_assoc]
    · simp [q, sB, sB', P, f, Over.lift_left]
  have hface {s : G ⟶ G ⊗ G} {s' : P ⟶ P ⊗ P}
      (hs : s'.left ≫ q = i ≫ s.left)
      (hs' : LineBundleClass.pullback s'.left (mumfordClass P c) = 1) :
      LineBundleClass.pullback (pullback.fst q s.left) (mumfordClass P c) = 1 := by
    have Hs := (h.flip.of_bot_of_comp_eq HQ (Over.w s) hs (Over.w s')).flip
    rw [← Hs.isoPullback_inv_fst, ← LineBundleClass.pullback_comp, hs',
      LineBundleClass.pullback_one]
  refine LineBundleClass.eq_one_of_isPullback_of_slices
    (IsPullback.of_hasPullback G.hom G.hom) (sX := sX.left) (sB := sB.left) (b₀ := η[G].left)
    (x₀ := η[G].left) (by simp [sX])
    (by simp [sX]) (by simp [sB]) (by simp [sB]) HQ (mumfordClass P c)
    (hface hX (pullback_lift_id_unit_mumfordClass P c))
    (hface hB (pullback_lift_unit_id_mumfordClass P c)) ?_
  exact fun s ↦ (hc s).imp fun t ht ↦
    ⟨ht.1, (mumfordClass_residueFiber_eq_one_iff (G := G) t c).mp ht.2⟩

end Families

end TauCeti.GroupScheme
