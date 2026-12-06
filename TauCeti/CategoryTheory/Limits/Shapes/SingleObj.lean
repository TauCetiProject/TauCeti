/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Recognising colimits and limits of shape `SingleObj G`

A functor `J : SingleObj G ⥤ C` is an object of `C` with an action of the monoid `G`, and its
colimit, when it exists, is the object of coinvariants of that action, and its limit the object of
invariants. This file gives two criteria for a given cocone to be that colimit, and, in the
preadditive setting, the dual criterion for a given cone to be that limit.

In types, for a group `G`, Mathlib computes the colimit as the quotient by the action
(`CategoryTheory.Limits.SingleObj.Types.colimitEquivQuotient`). Correspondingly, a cocone over
`J : SingleObj G ⥤ Type u` is a colimit exactly when its leg is surjective and its fibres are the
orbits of the action (`CategoryTheory.Limits.SingleObj.Types.nonempty_isColimit_iff`).

In a preadditive category, for a finite monoid `G`, suppose a cocone `π : J.obj * ⟶ c.pt` has a
*transfer*: a morphism `t : c.pt ⟶ J.obj *` back, with `t ≫ π = |G| • 𝟙` and
`π ≫ t = ∑_{g ∈ G} J.map g`. If multiplication by `|G|` is invertible on both objects, then `c` is
a colimit (`CategoryTheory.Limits.SingleObj.isColimitOfTransfer`): the averaged transfer
`|G|⁻¹ • t` is a section of `π` whose composite with `π` is the averaging idempotent. The
hypotheses are equations between morphisms, so every additive functor preserves them and hence
preserves this colimit (`CategoryTheory.Limits.SingleObj.isColimitMapCoconeOfTransfer`). This is
the formal reason why, for a finite covering with deck group `G` and coefficients in which `|G|`
is invertible, the homology of the base is the coinvariants of the homology of the total space.

For the infinite cyclic group, the coinvariants are a cokernel: if `ℤ` acts on an object of a
preadditive category with generator acting by `t`, a colimit cocone over the action is a cokernel
of `𝟙 - t` (`CategoryTheory.Limits.SingleObj.isColimitCokernelCoforkOfIsColimit`).  For an
infinite cyclic covering, this presents the chains of the base as a cokernel.

Dually, a cone over the action whose leg `t : c.pt ⟶ J.obj *` has a morphism `p : J.obj * ⟶ c.pt`
back, with `t ≫ p = |G| • 𝟙` and `p ≫ t = ∑_{g ∈ G} J.map g`, is a limit cone when `|G|` is
invertible on both objects (`CategoryTheory.Limits.SingleObj.isLimitOfTransfer`), and every
additive functor preserves this limit (`CategoryTheory.Limits.SingleObj.isLimitMapConeOfTransfer`).
This is why the transfer identifies the homology of the base with the invariants of the homology of
the total space.

In a `k`-linear category, for a finite group `G` whose order is a unit of `k`, the averaging map
`|G|⁻¹ • ∑_{g ∈ G} J.map g` is a cone over the action
(`CategoryTheory.Limits.SingleObj.averageCone`), and it retracts the acted-on object onto the
invariants (`CategoryTheory.Limits.SingleObj.π_comp_lift_averageCone`), naturally in the
action: the limit functor is a retract of the evaluation at the object of `SingleObj G`
(`CategoryTheory.Limits.SingleObj.limRetract`). So every property of objects or morphisms that is
stable under retracts passes from an action to its invariants.
In particular, a `k`-linear functor that sends the action of every element of `G` to the identity
sends the inclusion of the invariants to an isomorphism
(`CategoryTheory.Limits.SingleObj.isIso_map_limit_π_of_map_eq_id`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.G, Proposition 3G.1, for the averaging argument with the transfer.
-/

public section

universe u v

namespace CategoryTheory.Limits.SingleObj

namespace Types

variable {G : Type v} [Group G] {J : SingleObj G ⥤ Type u} (c : Cocone J)

/-- A cocone over `J : SingleObj G ⥤ Type u` is a colimit if and only if its leg is surjective
and identifies two elements exactly when they lie in the same orbit of the action of `G`. -/
theorem nonempty_isColimit_iff :
    Nonempty (IsColimit c) ↔ Function.Surjective (c.ι.app (SingleObj.star G)) ∧
      ∀ x y, c.ι.app (SingleObj.star G) x = c.ι.app (SingleObj.star G) y ↔
        x ∈ MulAction.orbit G y := by
  have hle : MulAction.orbitRel G (J.obj (SingleObj.star G)) ≤
      Setoid.ker (c.ι.app (SingleObj.star G)) := by
    rintro x y ⟨g, rfl⟩
    exact c.w_apply (j := SingleObj.star G) (j' := SingleObj.star G) g y
  -- Through Mathlib's identification of the colimit type with the orbit quotient, the canonical
  -- map out of the colimit type becomes the map induced by the leg on the orbit quotient.
  have hdesc : J.descColimitType (J.coconeTypesEquiv.symm c) ∘
      (colimitTypeRelEquivOrbitRelQuotient J).symm =
        Quotient.lift (c.ι.app (SingleObj.star G)) hle := by
    ext q
    induction q using Quotient.inductionOn
    rfl
  have hbij : (J.coconeTypesEquiv.symm c).IsColimit ↔
      Function.Bijective (J.descColimitType (J.coconeTypesEquiv.symm c)) :=
    ⟨fun h ↦ h.bijective, fun h ↦ ⟨h⟩⟩
  rw [Types.isColimit_iff_coconeTypesIsColimit, hbij,
    ← Equiv.bijective_comp (colimitTypeRelEquivOrbitRelQuotient J).symm, hdesc]
  refine ((Setoid.lift_injective_iff_ker_eq_of_le hle).and (Quot.surjective_lift _)).trans ?_
  rw [and_comm, Setoid.ext_iff]
  simp only [Setoid.ker_def, MulAction.orbitRel_apply]

/-- A cocone over `J : SingleObj G ⥤ Type u` whose leg is surjective, and identifies two elements
only when they lie in the same orbit of the action of `G`, is a colimit. -/
noncomputable def isColimitOf (hsurj : Function.Surjective (c.ι.app (SingleObj.star G)))
    (hfib : ∀ x y, c.ι.app (SingleObj.star G) x = c.ι.app (SingleObj.star G) y →
      x ∈ MulAction.orbit G y) :
    IsColimit c :=
  ((nonempty_isColimit_iff c).2 ⟨hsurj, fun x y ↦ ⟨hfib x y, fun ⟨g, hg⟩ ↦
    hg ▸ c.w_apply (j := SingleObj.star G) (j' := SingleObj.star G) g y⟩⟩).some

end Types

section Preadditive

variable {C : Type*} [Category C] [Preadditive C] {G : Type*} [Monoid G] [Fintype G]
  {J : SingleObj G ⥤ C} (c : Cocone J) (t : c.pt ⟶ J.obj (SingleObj.star G))

/-- Let `G` be a finite monoid acting on an object of a preadditive category, and let `c` be a
cocone over the action whose leg `π` has a *transfer* `t`: `t ≫ π = |G| • 𝟙` and
`π ≫ t = ∑_{g ∈ G} J.map g`. If multiplication by `|G|` is invertible on the acted-on object and on
the cocone point, then `c` is a colimit cocone: the cocone point is the object of coinvariants. -/
noncomputable def isColimitOfTransfer
    (ht : t ≫ c.ι.app (SingleObj.star G) = Fintype.card G • 𝟙 c.pt)
    (ht' : c.ι.app (SingleObj.star G) ≫ t = ∑ g : G, J.map g)
    [IsIso (Fintype.card G • 𝟙 (J.obj (SingleObj.star G)))] [IsIso (Fintype.card G • 𝟙 c.pt)] :
    IsColimit c where
  desc s := t ≫ inv (Fintype.card G • 𝟙 _) ≫ s.ι.app (SingleObj.star G)
  fac s j := by
    obtain rfl : j = SingleObj.star G := rfl
    rw [← Category.assoc, ht', reassoc_of% Linear.comp_inv_smul_id, IsIso.inv_comp_eq]
    simp [Preadditive.sum_comp, s.w]
  uniq s m hm := by
    have key : inv (Fintype.card G • 𝟙 _) ≫ c.ι.app (SingleObj.star G) =
        c.ι.app (SingleObj.star G) ≫ inv (Fintype.card G • 𝟙 c.pt) :=
      (Linear.comp_inv_smul_id (Y := c.pt) _ _).symm
    conv_rhs => rw [← hm (SingleObj.star G), reassoc_of% key, reassoc_of% ht,
      IsIso.hom_inv_id_assoc]

/-- The colimit of `CategoryTheory.Limits.SingleObj.isColimitOfTransfer` is preserved by every
additive functor: under the same hypotheses, every additive functor sends `c` to a colimit
cocone. -/
noncomputable def isColimitMapCoconeOfTransfer {D : Type*} [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive]
    (ht : t ≫ c.ι.app (SingleObj.star G) = Fintype.card G • 𝟙 c.pt)
    (ht' : c.ι.app (SingleObj.star G) ≫ t = ∑ g : G, J.map g)
    [IsIso (Fintype.card G • 𝟙 (J.obj (SingleObj.star G)))] [IsIso (Fintype.card G • 𝟙 c.pt)] :
    IsColimit (F.mapCocone c) :=
  have : IsIso (Fintype.card G • 𝟙 ((J ⋙ F).obj (SingleObj.star G))) :=
    F.isIso_smul_id_obj _ (J.obj _)
  have : IsIso (Fintype.card G • 𝟙 (F.mapCocone c).pt) := F.isIso_smul_id_obj _ c.pt
  isColimitOfTransfer (F.mapCocone c) (F.map t)
    (by simp only [CategoryTheory.Functor.mapCocone_pt, CategoryTheory.Functor.mapCocone_ι_app,
      ← F.map_comp, ht,
      F.map_nsmul, F.map_id])
    (by simp only [CategoryTheory.Functor.mapCocone_ι_app, ← F.map_comp, ht', F.map_sum,
      CategoryTheory.Functor.comp_map])

end Preadditive

section Int

variable {C : Type*} [Category C] {J : SingleObj (Multiplicative ℤ) ⥤ C}

/-- A morphism out of an object with an action of `ℤ` that is invariant under the generator is
invariant under the whole action. -/
lemma map_comp_eq_of_map_ofAdd_one_comp_eq {W : C} {g : J.obj (SingleObj.star _) ⟶ W}
    (hg : J.map (Multiplicative.ofAdd 1) ≫ g = g) (n : Multiplicative ℤ) : J.map n ≫ g = g := by
  -- In `SingleObj`, composition is multiplication in the opposite order.
  have hmul (a b : Multiplicative ℤ) :
      J.map (X := SingleObj.star _) (Y := SingleObj.star _) (a * b) =
        J.map (X := SingleObj.star _) (Y := SingleObj.star _) b ≫ J.map a := by
    rw [← SingleObj.comp_as_mul, J.map_comp]
  induction n using Multiplicative.rec with | ofAdd n => ?_
  induction n using Int.induction_on with
  | zero => rw [ofAdd_zero, ← SingleObj.id_as_one, J.map_id, Category.id_comp]
  | succ k hk => rw [ofAdd_add, mul_comm, hmul, Category.assoc, hg, hk]
  | pred k hk =>
    conv_lhs => rw [← hg, ← Category.assoc, ← hmul, ← ofAdd_add]
    rw [add_sub_cancel, hk]

variable [Preadditive C] (c : Cocone J)

/-- **Coinvariants of an action of `ℤ` are a cokernel.**  For an action of `ℤ` on an object of a
preadditive category, whose generator acts by `t`, a colimit cocone is a cokernel of `𝟙 - t`. -/
noncomputable def isColimitCokernelCoforkOfIsColimit (hc : IsColimit c)
    {t : J.obj (SingleObj.star _) ⟶ J.obj (SingleObj.star _)}
    (ht : J.map (Multiplicative.ofAdd 1) = t) :
    IsColimit (CokernelCofork.ofπ (f := 𝟙 _ - t) (c.ι.app (SingleObj.star _))
      (by simp [← ht, Preadditive.sub_comp])) :=
  -- A morphism killing `𝟙 - t` is invariant under the generator, hence a cocone over the action.
  let cocone {W : C} (g : J.obj (SingleObj.star _) ⟶ W) (hg : (𝟙 _ - t) ≫ g = 0) : Cocone J :=
    { pt := W
      ι :=
        { app _ := g
          naturality _ _ n := by
            refine (map_comp_eq_of_map_ofAdd_one_comp_eq ?_ n).trans (Category.comp_id g).symm
            rwa [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, eq_comm, ← ht] at hg } }
  CokernelCofork.IsColimit.ofπ _ _ (fun g hg ↦ hc.desc (cocone g hg))
    (fun g hg ↦ hc.fac (cocone g hg) (SingleObj.star _))
    (fun g hg m hm ↦ hc.hom_ext fun j ↦ by
      obtain rfl : j = SingleObj.star _ := rfl
      exact hm.trans (hc.fac (cocone g hg) _).symm)

end Int

section PreadditiveLimit

variable {C : Type*} [Category C] [Preadditive C] {G : Type*} [Monoid G] [Fintype G]
  {J : SingleObj G ⥤ C} (c : Cone J) (p : J.obj (SingleObj.star G) ⟶ c.pt)

/-- Let `G` be a finite monoid acting on an object of a preadditive category, and let `c` be a
cone over the action whose leg `t` has a *projection* `p` back with `t ≫ p = |G| • 𝟙` and
`p ≫ t = ∑_{g ∈ G} J.map g`. If multiplication by `|G|` is invertible on the acted-on object and on
the cone point, then `c` is a limit cone: the cone point is the object of invariants. -/
noncomputable def isLimitOfTransfer
    (hp : c.π.app (SingleObj.star G) ≫ p = Fintype.card G • 𝟙 c.pt)
    (hp' : p ≫ c.π.app (SingleObj.star G) = ∑ g : G, J.map g)
    [IsIso (Fintype.card G • 𝟙 (J.obj (SingleObj.star G)))] [IsIso (Fintype.card G • 𝟙 c.pt)] :
    IsLimit c where
  lift s := s.π.app (SingleObj.star G) ≫ p ≫ inv (Fintype.card G • 𝟙 c.pt)
  fac s j := by
    obtain rfl : j = SingleObj.star G := rfl
    rw [Category.assoc, Category.assoc, ← Linear.comp_inv_smul_id, reassoc_of% hp',
      ← Category.assoc, IsIso.comp_inv_eq]
    simp [Preadditive.comp_sum, s.w]
  uniq s m hm := by
    rw [← hm (SingleObj.star G), Category.assoc, reassoc_of% hp, IsIso.hom_inv_id]
    exact (Category.comp_id m).symm

/-- The limit of `CategoryTheory.Limits.SingleObj.isLimitOfTransfer` is preserved by every
additive functor: if `c` and `p` satisfy its transfer identities, then every additive functor `F`
for which multiplication by `|G|` is invertible on the images of the acted-on object and of the
cone point sends `c` to a limit cone. -/
noncomputable def isLimitMapConeOfTransfer {D : Type*} [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive]
    (hp : c.π.app (SingleObj.star G) ≫ p = Fintype.card G • 𝟙 c.pt)
    (hp' : p ≫ c.π.app (SingleObj.star G) = ∑ g : G, J.map g)
    [IsIso (Fintype.card G • 𝟙 ((J ⋙ F).obj (SingleObj.star G)))]
    [IsIso (Fintype.card G • 𝟙 (F.mapCone c).pt)] :
    IsLimit (F.mapCone c) :=
  isLimitOfTransfer (F.mapCone c) (F.map p)
    (by simp only [CategoryTheory.Functor.mapCone_pt, CategoryTheory.Functor.mapCone_π_app,
      ← F.map_comp, hp,
      F.map_nsmul, F.map_id])
    (by simp only [CategoryTheory.Functor.mapCone_π_app, ← F.map_comp, hp', F.map_sum,
      CategoryTheory.Functor.comp_map])

end PreadditiveLimit

section Average

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C]
  {G : Type*} [Group G] [Fintype G] (hG : IsUnit (Fintype.card G : k))

/-- **The averaging cone** over an action `J : SingleObj G ⥤ C` of a finite group whose order is a
unit of `k`: its point is the acted-on object and its leg is the averaging map
`|G|⁻¹ • ∑_{g ∈ G} J.map g`, which is invariant under the action. -/
-- Reducible so that its point is reducibly the acted-on object, the source of its lift.
@[expose, reducible]
noncomputable def averageCone (J : SingleObj G ⥤ C) : Cone J where
  pt := J.obj (SingleObj.star G)
  π :=
    { app _ := (↑hG.unit⁻¹ : k) • ∑ g : G, J.map g
      naturality _ _ f := by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.id_comp, Linear.smul_comp, Preadditive.sum_comp]
        congr 1
        simp_rw [← J.map_comp, SingleObj.comp_as_mul]
        exact (Fintype.sum_equiv (Equiv.mulLeft f) _ _ fun _ ↦ rfl).symm }

/-- The leg of the averaging cone is the averaging map `|G|⁻¹ • ∑_{g ∈ G} J.map g`. -/
lemma averageCone_π_app (J : SingleObj G ⥤ C) (Y : SingleObj G) :
    (averageCone hG J).π.app Y = (↑hG.unit⁻¹ : k) • ∑ g : G, J.map g :=
  (rfl)

/-- The lift of the averaging cone to a limit cone is a retraction of the inclusion of the
invariants. -/
@[reassoc]
lemma π_comp_lift_averageCone {J : SingleObj G ⥤ C} {c : Cone J} (hc : IsLimit c) :
    c.π.app (SingleObj.star G) ≫ hc.lift (averageCone hG J) = 𝟙 c.pt := by
  refine hc.hom_ext fun Y ↦ ?_
  obtain rfl : Y = SingleObj.star G := rfl
  rw [Category.assoc, hc.fac, averageCone_π_app, Linear.comp_smul, Preadditive.comp_sum]
  simp_rw [c.w]
  simp [← Nat.cast_smul_eq_nsmul k, smul_smul]

variable [HasLimitsOfShape (SingleObj G) C]

/-- The lift of the averaging cone is a retraction of the inclusion of the invariants. -/
@[reassoc (attr := simp)]
lemma limit_π_comp_lift_averageCone (J : SingleObj G ⥤ C) :
    limit.π J (SingleObj.star G) ≫ limit.lift J (averageCone hG J) = 𝟙 _ :=
  π_comp_lift_averageCone hG (limit.isLimit J)

/-- The lift of the averaging cone is natural in the action. -/
@[reassoc]
lemma app_comp_lift_averageCone {J J' : SingleObj G ⥤ C} (τ : J ⟶ J') :
    τ.app (SingleObj.star G) ≫ limit.lift J' (averageCone hG J') =
      limit.lift J (averageCone hG J) ≫ limMap τ := by
  refine limit.hom_ext fun Y ↦ ?_
  obtain rfl : Y = SingleObj.star G := rfl
  rw [Category.assoc, Category.assoc, limit.lift_π, limMap_π, limit.lift_π_assoc,
    averageCone_π_app, averageCone_π_app, Linear.comp_smul, Linear.smul_comp,
    Preadditive.comp_sum, Preadditive.sum_comp]
  simp_rw [τ.naturality]

/-- **Averaging retracts an action onto its invariants.** For a finite group `G` whose order is a
unit of `k`, the limit functor on actions of `G` on objects of a `k`-linear category is a retract
of the evaluation at the object of `SingleObj G`: the leg of the limit cone is the inclusion of the
invariants, and the lift of the averaging cone (`CategoryTheory.Limits.SingleObj.averageCone`) is
the retraction, both natural in the action. -/
noncomputable def limRetract :
    Retract (lim : (SingleObj G ⥤ C) ⥤ C) ((evaluation (SingleObj G) C).obj (SingleObj.star G))
    where
  i := { app J := limit.π J (SingleObj.star G) }
  r :=
    { app J := limit.lift J (averageCone hG J)
      naturality _ _ τ := app_comp_lift_averageCone hG τ }
  retract := by
    ext J : 2
    exact limit_π_comp_lift_averageCone hG J

/-- The inclusion of the averaging retraction is the leg of the limit cone. -/
@[simp]
lemma limRetract_i_app (J : SingleObj G ⥤ C) :
    (limRetract hG).i.app J = limit.π J (SingleObj.star G) :=
  (rfl)

/-- The retraction of the averaging retraction is the lift of the averaging cone. -/
@[simp]
lemma limRetract_r_app (J : SingleObj G ⥤ C) :
    (limRetract hG).r.app J = limit.lift J (averageCone hG J) :=
  (rfl)

variable {D : Type*} [Category* D] [Preadditive D] [Linear k D] in
include hG in
/-- **Invariants under an action that a linear functor trivializes.** Let a finite group `G`, whose
order is a unit of `k`, act on an object of a `k`-linear category. If a `k`-linear functor `F` sends
the action of every element of `G` to the identity, then `F` sends the inclusion of the invariants
to an isomorphism: its inverse is the image of the averaging retraction, since `F` sends the
averaging map `|G|⁻¹ • ∑_{g ∈ G} J.map g` to the identity. -/
theorem isIso_map_limit_π_of_map_eq_id (F : C ⥤ D) [F.Additive] [F.Linear k]
    {J : SingleObj G ⥤ C}
    (hJ : ∀ g : G, F.map (J.map (X := SingleObj.star G) (Y := SingleObj.star G) g) = 𝟙 _) :
    IsIso (F.map (limit.π J (SingleObj.star G))) := by
  refine ⟨F.map (limit.lift J (averageCone hG J)), ?_, ?_⟩
  · rw [← F.map_comp, limit_π_comp_lift_averageCone, F.map_id]
  · rw [← F.map_comp, limit.lift_π, averageCone_π_app, F.map_smul, F.map_sum]
    simp_rw [hJ]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      IsUnit.val_inv_mul, one_smul]

end Average

end CategoryTheory.Limits.SingleObj
