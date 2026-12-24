/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Unitary groups over a ring isomorphic to a product of rings

Let `e : R ≃+* ∀ i, S i` be a ring isomorphism of commutative rings with involution whose
components commute with `star`, `J` a square matrix over `R` and `J' i` its image over `S i`. Then
an invertible matrix over `R` preserves the form of `J` exactly when its image over each `S i`
preserves the form of `J' i`, and the unitary group `Matrix.unitaryGroupOf J` is the product of the
unitary groups `Matrix.unitaryGroupOf (J' i)`. The index type may be infinite and `J` need not be
invertible.

This is the version for families of the statement for two factors in
`TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Prod`. For topological rings the isomorphism is one of
topological groups (`Matrix.unitaryGroupOf.piContinuousMulEquiv`).

## Main definitions and results

* `Matrix.mem_unitaryGroupOf_iff_forall_piEquiv`: membership in `unitaryGroupOf J` is membership of
  every component in `unitaryGroupOf (J' i)`.
* `Matrix.unitaryGroupOf.piEquiv`: the group isomorphism
  `unitaryGroupOf J ≃* ∀ i, unitaryGroupOf (J' i)`.
-/

public section

namespace Matrix

variable {n ι R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] {S : ι → Type*}
  [∀ i, CommRing (S i)] [∀ i, StarRing (S i)] {J : Matrix n n R} {J' : ∀ i, Matrix n n (S i)}

/-- An invertible matrix over `R ≃+* ∀ i, S i` preserves the form of `J` exactly when each of its
components preserves the form of the component `J' i` of `J`. -/
theorem mem_unitaryGroupOf_iff_forall_piEquiv {e : R ≃+* ∀ i, S i}
    (he : ∀ r i, e (star r) i = star (e r i)) (hJ : ∀ i, J.map (fun r ↦ e r i) = J' i)
    {g : GL n R} :
    g ∈ unitaryGroupOf J ↔
      ∀ i, GeneralLinearGroup.piEquiv S (GeneralLinearGroup.mapEquiv n e g) i ∈
        unitaryGroupOf (J' i) := by
  let f (i : ι) : R →+* S i := (Pi.evalRingHom S i).comp e.toRingHom
  -- The equation for the component at `i` is the image under `f i` of the equation for `g`.
  have h_map (i : ι) : (star (g : Matrix n n R) * J * g).map (f i) =
      star ((GeneralLinearGroup.map (f i) g : GL n (S i)) : Matrix n n (S i)) * J' i *
        (GeneralLinearGroup.map (f i) g : GL n (S i)) := by
    rw [Matrix.map_mul, Matrix.map_mul, star_eq_conjTranspose, conjTranspose_map _ (he · i),
      ← star_eq_conjTranspose, ← hJ, GeneralLinearGroup.val_map_apply]
    rfl
  simp only [GeneralLinearGroup.piEquiv_mapEquiv_apply_eq_map]
  refine ⟨fun hg i ↦ ?_, fun hg ↦ mem_unitaryGroupOf_iff.2 ?_⟩
  · rw [mem_unitaryGroupOf_iff, ← h_map, mem_unitaryGroupOf_iff.1 hg]
    exact hJ i
  · refine Matrix.ext fun a b ↦ e.injective (funext fun i ↦ ?_)
    exact congrFun (congrFun ((h_map i).trans ((mem_unitaryGroupOf_iff.1 (hg i)).trans
      (hJ i).symm)) a) b

namespace unitaryGroupOf

/-- **The unitary group over a product of rings is the product of the unitary groups.** For a ring
isomorphism `e : R ≃+* ∀ i, S i` whose components commute with `star`, and the images `J' i` of `J`,
the group `unitaryGroupOf J` is the product of the groups `unitaryGroupOf (J' i)`. -/
def piEquiv (e : R ≃+* ∀ i, S i) (he : ∀ r i, e (star r) i = star (e r i))
    (hJ : ∀ i, J.map (fun r ↦ e r i) = J' i) :
    unitaryGroupOf J ≃* ∀ i, unitaryGroupOf (J' i) :=
  let E := (GeneralLinearGroup.mapEquiv n e).trans (GeneralLinearGroup.piEquiv S)
  { toFun g i := ⟨E g i, (mem_unitaryGroupOf_iff_forall_piEquiv he hJ).1 g.property i⟩
    invFun u := ⟨E.symm fun i ↦ u i, (mem_unitaryGroupOf_iff_forall_piEquiv he hJ).2 fun i ↦ by
      rw [← MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
      exact (u i).property⟩
    left_inv g := Subtype.ext (E.symm_apply_apply g)
    right_inv u := funext fun i ↦ Subtype.ext (congrFun (E.apply_symm_apply _) i)
    map_mul' g h := funext fun i ↦ Subtype.ext (congrFun (map_mul E g.val h.val) i) }

/-- The entries of a component of `piEquiv` are the components of the entries. -/
@[simp]
theorem coe_piEquiv_apply {e : R ≃+* ∀ i, S i} (he : ∀ r i, e (star r) i = star (e r i))
    (hJ : ∀ i, J.map (fun r ↦ e r i) = J' i) (g : unitaryGroupOf J) (i : ι) (a b : n) :
    ((piEquiv e he hJ g i : GL n (S i)) : Matrix n n (S i)) a b =
      e (((g : GL n R) : Matrix n n R) a b) i := by
  simp [piEquiv]

/-- The entries of the inverse of `piEquiv` are the preimages under `e` of the families of
entries. -/
@[simp]
theorem coe_piEquiv_symm_apply {e : R ≃+* ∀ i, S i} (he : ∀ r i, e (star r) i = star (e r i))
    (hJ : ∀ i, J.map (fun r ↦ e r i) = J' i) (u : ∀ i, unitaryGroupOf (J' i)) (a b : n) :
    (((piEquiv e he hJ).symm u : GL n R) : Matrix n n R) a b =
      e.symm fun i ↦ ((u i : GL n (S i)) : Matrix n n (S i)) a b := by
  refine e.injective (funext fun i ↦ ?_)
  rw [← coe_piEquiv_apply he hJ, MulEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end unitaryGroupOf

end Matrix
