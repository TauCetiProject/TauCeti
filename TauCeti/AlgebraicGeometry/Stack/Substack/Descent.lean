/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Substack
public import TauCeti.AlgebraicGeometry.Stack.Immersion.Descent

/-!
# Descent of substacks

Given a presentation `p : U ⟶ X`, a substack of `U` comes from `X` precisely when its inverse
images along the two projections from `U ×_X U` agree. The descended substack consists of
objects all of whose local lifts belong to the given substack. This works whenever objects of
`X` lift fppf-locally to `U`, without any representability assumptions.

* `Substack.descentOrderIso` identifies substacks with invariant substacks of the presentation.
* `Substack.isOpen_comap_iff`, `Substack.isClosed_comap_iff` and
  `Substack.isLocallyClosed_comap_iff` restrict this correspondence to each kind of immersion.
* `Substack.exists_comp_ι_iso_iff_of_baseChange` tests factorization on the presentation.

## References

* Stacks Project, Properties of Algebraic Stacks, Lemmas 100.9.7, 100.9.8 and 100.9.11.
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry (Scheme)
open StackInGroupoids

universe u

variable {X U Y : StackInGroupoids.{u}} (p : U.Hom X)

/-- The largest substack of `X` whose inverse image lies in `W`. An object belongs if every
lift to `U` after any change of base belongs to `W`. -/
def pushforward (W : Substack U) : Substack X where
  prop S x := ∀ ⦃T⦄ (a : S ⟶ T) (y : U.toSchPseudofunctor.obj T),
    ((p.app T).toFunctor.obj y ≅ (X.toSchPseudofunctor.map a).toFunctor.obj x) → W.prop T y
  isClosedUnderMapObj := ⟨fun {_ _ x} hx a _ b y e ↦
    hx (a ≫ b) y (e ≪≫ ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp a b)).app x).symm)⟩
  isClosedUnderIsomorphisms := ⟨fun _ ↦ ⟨fun e hx _ a y i ↦
    hx a y (i ≪≫ (X.toSchPseudofunctor.map a).toFunctor.mapIso e.symm)⟩⟩
  isLocal := by
    constructor
    intro S x R hR h T a y e
    refine W.isLocal.prop_of_covering (Scheme.fppfTopology.pullback_stable a.as.unop hR)
      fun V b hb ↦ ?_
    -- Restrict the lift along the pulled-back sieve and use the composite arrow in R.
    exact h (b ≫ a.as.unop) hb (𝟙 _) _
      (p.naturalityObjIso b.op.toLoc y ≪≫
        (X.toSchPseudofunctor.map b.op.toLoc).toFunctor.mapIso e ≪≫
        ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp a b.op.toLoc)).app x).symm ≪≫
        ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).app _).symm)

/-- Membership in the pushforward tests lifts after arbitrary restriction. -/
theorem pushforward_prop_iff (W : Substack U) {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (x : X.toSchPseudofunctor.obj S) :
    (W.pushforward p).prop S x ↔ ∀ ⦃T⦄ (a : S ⟶ T) (y : U.toSchPseudofunctor.obj T),
      ((p.app T).toFunctor.obj y ≅ (X.toSchPseudofunctor.map a).toFunctor.obj x) → W.prop T y :=
  Iff.rfl

/-- Inverse image is left adjoint to universal quantification over lifts. -/
theorem gc_comap_pushforward : GaloisConnection (comap p) (pushforward p) := by
  intro Z W
  rw [le_iff, le_iff]
  constructor
  · intro h T x hx
    rw [pushforward_prop_iff]
    intro S a y e
    exact h (T := S.as.unop) y ((comap_prop_iff p Z y).2
      ((Z.prop _).prop_of_iso e.symm (Z.map_obj hx a)))
  · intro h T y hy
    rw [comap_prop_iff] at hy
    exact (pushforward_prop_iff p W _).1 (h _ hy) (𝟙 _) y
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).app _).symm

/-- Invariance under the relation of a presentation means equality of the inverse images
along its two projections. -/
def IsInvariant (W : Substack U) : Prop :=
  comap (Y := twoFiberProduct p p) (Stack.twoFiberProduct.fst.{u + 1, u} p p) W =
    comap (Y := twoFiberProduct p p) (Stack.twoFiberProduct.snd.{u + 1, u} p p) W

/-- The relation criterion for invariance. -/
theorem isInvariant_iff_comap_eq (W : Substack U) :
    W.IsInvariant p ↔
      comap (Y := twoFiberProduct p p) (Stack.twoFiberProduct.fst.{u + 1, u} p p) W =
        comap (Y := twoFiberProduct p p) (Stack.twoFiberProduct.snd.{u + 1, u} p p) W :=
  Iff.rfl

/-- Invariance is equivalent to membership being independent of the chosen lift. -/
theorem isInvariant_iff (W : Substack U) :
    W.IsInvariant p ↔ ∀ ⦃T : Scheme.{u}⦄ (y z : U.toSchPseudofunctor.obj (.mk (op T))),
      ((p.app _).toFunctor.obj y ≅ (p.app _).toFunctor.obj z) → (W.prop _ y ↔ W.prop _ z) := by
  rw [isInvariant_iff_comap_eq]
  -- The projections on each fibre evaluate to the two components of a pullback object.
  constructor
  · intro h T y z e
    have he := congrArg (fun V ↦ V.prop _ ⟨y, z, e⟩) h
    exact (comap_prop_iff (Y := twoFiberProduct p p) _ W _).symm.trans
      ((Iff.of_eq he).trans (comap_prop_iff (Y := twoFiberProduct p p) _ W _))
  · intro h
    refine Substack.ext fun T w ↦ ?_
    exact (comap_prop_iff (Y := twoFiberProduct p p) _ W w).trans
      ((h w.fst w.snd w.iso).trans (comap_prop_iff (Y := twoFiberProduct p p)
        (Stack.twoFiberProduct.snd.{u + 1, u} p p) W w).symm)

/-- Every inverse image is invariant. -/
@[simp]
theorem isInvariant_comap (Z : Substack X) : (Z.comap p).IsInvariant p :=
  (isInvariant_iff p _).2 fun _ _ _ e ↦ by
    rw [comap_prop_iff, comap_prop_iff]
    exact ⟨(Z.prop _).prop_of_iso e, (Z.prop _).prop_of_iso e.symm⟩

/-- The inverse image of the pushforward recovers exactly the invariant substacks. -/
theorem comap_pushforward_eq_iff (W : Substack U) :
    (W.pushforward p).comap p = W ↔ W.IsInvariant p := by
  refine ⟨fun h ↦ h ▸ isInvariant_comap p _, fun h ↦
    le_antisymm ((gc_comap_pushforward p).l_u_le W) (le_iff.2 ?_)⟩
  intro T y hy
  rw [comap_prop_iff, pushforward_prop_iff]
  intro S a z e
  exact ((isInvariant_iff p W).1 h (T := S.as.unop) _ z
    (p.naturalityObjIso a y ≪≫ e.symm)).1 (W.map_obj hy a)

variable [p.IsLocallyEssSurj Scheme.fppfTopology]

/-- A substack is recovered by testing its inverse image on all lifts. -/
@[simp]
theorem pushforward_comap (Z : Substack X) : (Z.comap p).pushforward p = Z := by
  refine le_antisymm (le_iff.2 ?_) ((gc_comap_pushforward p).le_u_l Z)
  intro T x hx
  rw [pushforward_prop_iff] at hx
  refine Z.isLocal.prop_of_covering (p.localImageSieve_mem Scheme.fppfTopology x)
    fun V a ha ↦ ?_
  obtain ⟨y, ⟨e⟩⟩ := (p.mem_localImageSieve_iff x a).1 ha
  exact (Z.prop _).prop_of_iso e ((comap_prop_iff p Z y).1 (hx a.op.toLoc y e))

/-- Inclusion of substacks can be tested on a presentation. -/
@[simp]
theorem comap_le_comap_iff {Z Z' : Substack X} : Z.comap p ≤ Z'.comap p ↔ Z ≤ Z' :=
  ((gc_comap_pushforward p) Z (Z'.comap p)).trans (by rw [pushforward_comap])

/-- Substacks of a stack correspond, in order, to invariant substacks of any presentation. -/
def descentOrderIso : Substack X ≃o {W : Substack U // W.IsInvariant p} where
  toFun Z := ⟨Z.comap p, isInvariant_comap p Z⟩
  invFun W := W.val.pushforward p
  left_inv := pushforward_comap p
  right_inv W := Subtype.ext ((comap_pushforward_eq_iff p W.val).2 W.property)
  map_rel_iff' := comap_le_comap_iff p

@[simp]
theorem coe_descentOrderIso_apply (Z : Substack X) :
    (descentOrderIso p Z).val = Z.comap p := (rfl)

@[simp]
theorem descentOrderIso_symm_apply (W : {W : Substack U // W.IsInvariant p}) :
    (descentOrderIso p).symm W = W.val.pushforward p := (rfl)

/-- Openness of a substack can be checked on a presentation. -/
@[simp]
theorem isOpen_comap_iff (Z : Substack X) : (Z.comap p).IsOpen ↔ Z.IsOpen := by
  rw [← range_twoFiberProduct_fst]
  exact (isOpen_range_iff (Y := twoFiberProduct p Z.ι) _ _).trans
    ((twoFiberProduct.isOpenImmersion_fst_iff p Z.ι).trans Z.isOpen_iff.symm)

/-- Closedness of a substack can be checked on a presentation. -/
@[simp]
theorem isClosed_comap_iff (Z : Substack X) : (Z.comap p).IsClosed ↔ Z.IsClosed := by
  rw [← range_twoFiberProduct_fst]
  exact (isClosed_range_iff (Y := twoFiberProduct p Z.ι) _ _).trans
    ((twoFiberProduct.isClosedImmersion_fst_iff p Z.ι).trans Z.isClosed_iff.symm)

/-- Local closedness of a substack can be checked on a presentation. -/
@[simp]
theorem isLocallyClosed_comap_iff (Z : Substack X) :
    (Z.comap p).IsLocallyClosed ↔ Z.IsLocallyClosed := by
  rw [← range_twoFiberProduct_fst]
  exact (isLocallyClosed_range_iff (Y := twoFiberProduct p Z.ι) _ _).trans
    ((twoFiberProduct.isImmersion_fst_iff p Z.ι).trans Z.isLocallyClosed_iff.symm)

/-- A morphism factors through a substack exactly when the base changed morphism factors
through the inverse image substack on a presentation. Both triangles commute up to isomorphism. -/
theorem exists_comp_ι_iso_iff_of_baseChange (Z : Substack X) (f : Y.Hom X) :
    (∃ g : Y.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor,
      Nonempty (g ≫ Z.ι ≅ (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor))) ↔
      ∃ g : (twoFiberProduct p f).toSchPseudofunctor ⟶ (Z.comap p).toStack.toSchPseudofunctor,
        Nonempty (g ≫ (Z.comap p).ι ≅ Stack.twoFiberProduct.fst.{u + 1, u} p f) := by
  refine (exists_comp_ι_iso_iff (Y := Y) (f := f) Z).trans (Iff.trans ?_
    (exists_comp_ι_iso_iff (Y := twoFiberProduct p f)
      (f := Stack.twoFiberProduct.fst.{u + 1, u} p f) (Z.comap p)).symm)
  constructor
  · intro h T w
    rw [comap_prop_iff]
    exact (Z.prop _).prop_of_iso w.iso.symm (h w.snd)
  · intro h T y
    rw [← pushforward_comap p Z, pushforward_prop_iff]
    intro S a z e
    -- The first projection of this pullback object is the chosen lift z.
    exact h (T := S.as.unop)
      ⟨z, (Y.toSchPseudofunctor.map a).toFunctor.obj y, e ≪≫ (f.naturalityObjIso a y).symm⟩

end TauCeti.AlgebraicGeometry.Substack
