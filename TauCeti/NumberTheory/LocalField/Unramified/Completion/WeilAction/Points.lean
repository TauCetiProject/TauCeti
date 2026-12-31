/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Completion.WeilAction.Basic

import TauCeti.FieldTheory.Galois.Basic
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# The action of the Weil group on points over the separable closure of `Breve E`

Let `E` be a nonarchimedean local field, `L = Breve E` the completion of its maximal unramified
extension with Frobenius `σ`, and `G = Spec H` an affine group over `E`. The Weil group `W_E` acts
on the separable closure `Lˢ` of `L`, see `TauCeti.MaxUnramifiedCompletion.weilAction`, and hence on
the discrete group `G(Lˢ)`. For `G` of finite type this action is continuous. The points of `G(Lˢ)`
fixed by inertia are those of `G(L)`, on which an element of `W_E` acts as the power of `σ` given by
its degree.

## Main results

* `TauCeti.MaxUnramifiedCompletion.smul_mapValue`: an element of `W_E` acts on `G(L)` as a power of
  Frobenius.
* `TauCeti.MaxUnramifiedCompletion.mem_range_mapValue_iff`: the points of `G(Lˢ)` fixed by inertia
  are those of `G(L)`.
* `BialgHom.map_weilGroup_smul`: the action is natural in `G`.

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

/-- An element of the Weil group acts on `G(Breve E)` as the power of Frobenius given by its
degree. -/
@[simp]
theorem smul_mapValue (w : WeilGroup E) (x : GaloisPoints E H (Breve E)) :
    w • GaloisPoints.mapValue H
        (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E))) x =
      GaloisPoints.mapValue H (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E)))
        ((frobenius E ^ (weilDegree E w).toAdd) • x) := by
  rw [weilGroup_smul_galoisPoints_def]
  exact (GaloisPoints.mapValue_smul (fun y ↦ (weilAction_algebraMap w y).symm) x).symm

/-- **The points of `G(Lˢ)` fixed by inertia** are the points of `G(Breve E)`. -/
theorem mem_range_mapValue_iff {x : GaloisPoints E H (SeparableClosure (Breve E))} :
    x ∈ Set.range (GaloisPoints.mapValue H
        (IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E)))) ↔
      ∀ w, weilDegree E w = 1 → w • x = x := by
  let τ := IsScalarTower.toAlgHom E (Breve E) (SeparableClosure (Breve E))
  have : IsGalois τ.fieldRange (SeparableClosure (Breve E)) :=
    IsGalois.fieldRange_toAlgHom_iff.2 inferInstance
  rw [GaloisPoints.mem_range_mapValue_iff τ, ← embeddingSubgroup_def,
    ← range_restrictScalarsHom_eq_embeddingSubgroup]
  -- Both sides say that the automorphisms of `Lˢ` over `L` fix `x`.
  have h : (∀ w, weilDegree E w = 1 → w • x = x) ↔
      ∀ g, (absoluteGaloisGroupBreveEquivKerWeilDegree E g : WeilGroup E) • x = x := by
    rw [← (absoluteGaloisGroupBreveEquivKerWeilDegree E).surjective.forall
      (p := fun w ↦ (w : WeilGroup E) • x = x)]
    simp
  rw [h]
  simp [weilGroup_smul_galoisPoints_def]

end TauCeti.MaxUnramifiedCompletion
