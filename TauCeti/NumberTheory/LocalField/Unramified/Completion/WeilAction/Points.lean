/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Completion.WeilAction.Basic

import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# The action of the Weil group on points over the separable closure of `Breve E`

Let `E` be a nonarchimedean local field, `L = Breve E` the completion of its maximal unramified
extension with Frobenius `σ`, and `G = Spec H` an affine group over `E`. The Weil group `W_E` acts
on the separable closure `Lˢ` of `L`, see `TauCeti.MaxUnramifiedCompletion.weilAction`, and hence on
the discrete group `G(Lˢ)`. For `G` of finite type this action is continuous. The points of `G(Lˢ)`
fixed by inertia are those of `G(L)`, on which an element of `W_E` acts as the power of `σ` given by
its degree.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.breveInclusion`: the inclusion of `G(L)` into `G(Lˢ)`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.smul_breveInclusion`: an element of `W_E` acts on `G(L)` as a
  power of Frobenius.
* `TauCeti.MaxUnramifiedCompletion.mem_range_breveInclusion_iff`: the points of `G(Lˢ)` fixed by
  inertia are those of `G(L)`.
* `BialgHom.map_weilGroup_smul`: the action is natural in `G`.
* `BialgHom.map_breveInclusion`: naturality of the inclusion in `G`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 1.
-/

public section

open AlgHom

namespace TauCeti.MaxUnramifiedCompletion

open ClassFieldTheory

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [Semiring H] [HopfAlgebra E H]

/-! ### The Weil group action on points -/

/-- **The action of the Weil group on `G(Lˢ)`**, through its action `weilAction` on the separable
closure `Lˢ` of `L = Breve E`. -/
noncomputable instance :
    MulDistribMulAction (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E))) :=
  .compHom _ (weilAction E)

/-- The Weil group acts on points through `weilAction`. -/
theorem weilGroup_smul_galoisPoints_def (w : WeilGroup E)
    (x : GaloisPoints E H (SeparableClosure (Breve E))) : w • x = weilAction E w • x :=
  (rfl)

/-- The Weil group acts on points by applying `weilAction` to the values. -/
@[simp]
theorem galoisPointsEquiv_symm_weilGroup_smul_apply (w : WeilGroup E)
    (x : GaloisPoints E H (SeparableClosure (Breve E))) (a : H) :
    ((GaloisPoints.equiv E H _).symm (w • x)).ofConv a =
      weilAction E w (((GaloisPoints.equiv E H _).symm x).ofConv a) := by
  rw [weilGroup_smul_galoisPoints_def, GaloisPoints.equiv_symm_smul_apply]

/-- Homomorphisms of affine groups over `E` commute with the action of the Weil group on points. -/
@[simp]
theorem _root_.BialgHom.map_weilGroup_smul {H' : Type*} [Semiring H'] [HopfAlgebra E H']
    (φ : H →ₐc[E] H') (w : WeilGroup E) (x : GaloisPoints E H' (SeparableClosure (Breve E))) :
    GaloisPoints.map _ φ (w • x) = w • GaloisPoints.map _ φ x := by
  rw [weilGroup_smul_galoisPoints_def, weilGroup_smul_galoisPoints_def, GaloisPoints.map_smul]

/-- For an affine group `G` of finite type, the action on the discrete group `G(Lˢ)` is continuous,
because a point is determined by its values at finitely many functions. -/
instance [Algebra.FiniteType E H] :
    ContinuousSMul (WeilGroup E) (GaloisPoints E H (SeparableClosure (Breve E))) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ ?_
  let φ := ((GaloisPoints.equiv E H (SeparableClosure (Breve E))).symm x).ofConv
  convert φ.isOpen_setOf_eq_of_finiteType (f := fun w ↦ weilAction E w • φ) fun a ↦ by
    simpa only [AlgEquiv.smul_algHom_apply] using (φ a).isOpen_setOf_weilAction_eq_self using 1
  ext w
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, weilGroup_smul_galoisPoints_def,
    GaloisPoints.smul_eq_self_iff, Set.mem_ofPred_eq]

/-! ### The points over the completion -/

variable (E H) in
/-- The inclusion of `G(Breve E)` into `G(Lˢ)`. -/
noncomputable def breveInclusion :
    WithConv (H →ₐ[E] Breve E) →* GaloisPoints E H (SeparableClosure (Breve E)) :=
  (GaloisPoints.equiv E H _).toMonoidHom.comp
    (mapValue (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E))))

/-- The point of `G(Lˢ)` underlying `breveInclusion E H b` is `b` followed by `Breve E → Lˢ`. -/
@[simp]
theorem _root_.WithConv.galoisPointsEquiv_symm_breveInclusion (b : WithConv (H →ₐ[E] Breve E)) :
    (GaloisPoints.equiv E H _).symm (breveInclusion E H b) =
      mapValue (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E))) b :=
  (GaloisPoints.equiv E H _).symm_apply_apply _

variable (E H) in
/-- The inclusion of `G(Breve E)` into `G(Lˢ)` is injective. -/
theorem breveInclusion_injective : Function.Injective (breveInclusion E H) :=
  (GaloisPoints.equiv E H _).injective.comp
    (mapValue_injective (algebraMap (Breve E) (SeparableClosure (Breve E))).injective)

/-- An element of the Weil group acts on `G(Breve E)` as the power of Frobenius given by its
degree. -/
@[simp]
theorem smul_breveInclusion (w : WeilGroup E) (b : WithConv (H →ₐ[E] Breve E)) :
    w • breveInclusion E H b =
      breveInclusion E H (mapValue (frobenius E ^ (weilDegree E w).toAdd).toAlgHom b) := by
  refine GaloisPoints.ext fun a ↦ ?_
  simp [mapValue_apply]

/-- **The points of `G(Lˢ)` fixed by inertia** are the points of `G(Breve E)`. -/
theorem mem_range_breveInclusion_iff {x : GaloisPoints E H (SeparableClosure (Breve E))} :
    x ∈ Set.range (breveInclusion E H) ↔ ∀ w, weilDegree E w = 1 → w • x = x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨b, rfl⟩ w hw
    simp [hw, AlgEquiv.aut_one]
  · obtain ⟨b, hb⟩ : (GaloisPoints.equiv E H _).symm x ∈ MonoidHom.mrange (mapValue (H := H)
        (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E)))) :=
      (mem_mrange_mapValue_iff (algebraMap (Breve E) (SeparableClosure (Breve E))).injective).2
        fun a ↦ forall_weilDegree_eq_one_weilAction_eq_self_iff.1 fun w hw ↦ by
          rw [← galoisPointsEquiv_symm_weilGroup_smul_apply, h w hw]
    exact ⟨b, (congrArg (GaloisPoints.equiv E H _) hb).trans (MulEquiv.apply_symm_apply _ x)⟩

/-- The inclusion of `G(Breve E)` into `G(Lˢ)` is natural in `G`. -/
@[simp]
theorem _root_.BialgHom.map_breveInclusion {H' : Type*} [Semiring H'] [HopfAlgebra E H']
    (φ : H →ₐc[E] H') (b : WithConv (H' →ₐ[E] Breve E)) :
    GaloisPoints.map _ φ (breveInclusion E H' b) =
      breveInclusion E H (BialgHom.mapDomain φ b) :=
  (GaloisPoints.map_equiv φ _).trans
    (congrArg (GaloisPoints.equiv E H _) (BialgHom.mapDomain_mapValue_apply φ _ b))

end TauCeti.MaxUnramifiedCompletion
