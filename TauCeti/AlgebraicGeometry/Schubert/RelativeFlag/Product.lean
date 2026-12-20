/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Product
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Basic

/-!
# The flag bundle in the product of relative Grassmannians

For a quasi-coherent module sheaf `E` on `X`, the step projections of the flag bundle give a map
`AlgebraicGeometry.Scheme.Modules.flagBundleToGrassmannianProduct` to the product over `X` of
the relative Grassmannians of the specified quotient ranks. The list may be empty.

Two Cartesian squares relate this map to the incidence conditions over affine bases.
Over each affine open `U`, the ambient product restricts to the product of the Grassmannians
of `Γ(E, U)` over `Spec Γ(X, U)` via the open immersion
`AlgebraicGeometry.Scheme.Modules.grassmannianProductι`
(`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianProductι_fromSpec`). The map from
the flag bundle restricts on that part to the incidence inclusion
`TauCeti.AlgebraicGeometry.flagSchemeι`
(`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleToGrassmannianProduct`).

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971),
  (9.9.3.2), for incidence in the product of relative Grassmannians. Here the kernels
  increase along the list, so the quotient ranks run in the opposite order.
-/

public section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {n : ℕ} (q : Fin n → ℕ)
  (U : X.affineOpens)

/-- The inclusion of the product of the Grassmannians of `Γ(E, U)` into the relative product. -/
noncomputable def grassmannianProductι :
    (flagGrassmannianProduct Γ(X, U.val) Γ(E, U.val) q).left ⟶ (E.grassmannianProduct q).left :=
  E.grassmannianProductLift q
    ((flagGrassmannianProduct Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.fromSpec)
    (fun i ↦ flagGrassmannianProductπ Γ(X, U.val) Γ(E, U.val) q i ≫ E.grassmannianι (q i) U)
    (fun i ↦ by simp)

/-- The inclusion lies over the map from the spectrum of the affine open. -/
@[reassoc (attr := simp)]
theorem grassmannianProductι_hom :
    E.grassmannianProductι q U ≫ (E.grassmannianProduct q).hom =
      (flagGrassmannianProduct Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.fromSpec :=
  E.grassmannianProductLift_hom q _ _ _

/-- The projection on the chart is the corresponding affine projection followed by
the inclusion into the relative Grassmannian. -/
@[reassoc (attr := simp)]
theorem grassmannianProductι_grassmannianProductπ (i : Fin n) :
    E.grassmannianProductι q U ≫ E.grassmannianProductπ q i =
      flagGrassmannianProductπ Γ(X, U.val) Γ(E, U.val) q i ≫ E.grassmannianι (q i) U :=
  E.grassmannianProductLift_π q _ _ _ i

/-- Over `Spec Γ(X, U)` the relative product is the ambient product of the flag scheme
of `Γ(E, U)`, with no incidence conditions imposed. -/
theorem isPullback_grassmannianProductι_fromSpec :
    IsPullback (flagGrassmannianProduct Γ(X, U.val) Γ(E, U.val) q).hom
      (E.grassmannianProductι q U) U.property.fromSpec (E.grassmannianProduct q).hom := by
  refine IsPullback.mk' (E.grassmannianProductι_hom q U).symm ?_ ?_
  · intro T a b h hι
    let P := flagGrassmannianProduct Γ(X, U.val) Γ(E, U.val) q
    let T' := Over.mk (b ≫ P.hom)
    let a' : T' ⟶ P := Over.homMk a h
    let b' : T' ⟶ P := Over.homMk b rfl
    have he : a' = b' := by
      apply flagGrassmannianProduct_hom_ext
      intro i
      apply (cancel_mono (E.grassmannianι (q i) U)).mp
      simpa only [a', b', Over.homMk_left, Category.assoc,
        grassmannianProductι_grassmannianProductπ] using
          congrArg (· ≫ E.grassmannianProductπ q i) hι
    simpa only [a', b', Over.homMk_left] using congrArg Over.Hom.left he
  · intro T p g h
    have H (i : Fin n) := E.isPullback_grassmannianι_fromSpec (q i) U
    let f := fun i ↦ (H i).lift p (g ≫ E.grassmannianProductπ q i) (by simpa using h)
    let l := flagGrassmannianProductLift Γ(X, U.val) Γ(E, U.val) q (X := Over.mk p)
      f (fun i ↦ (H i).lift_fst _ _ _)
    refine ⟨l.left, Over.w l, grassmannianProduct_hom_ext ?_ ?_⟩
    · rw [Category.assoc, grassmannianProductι_hom, Over.w_assoc]
      exact h
    · intro i
      simp only [l, f, Category.assoc, grassmannianProductι_grassmannianProductπ,
        flagGrassmannianProductLift_π_assoc, IsPullback.lift_snd]

/-- The inclusion of the part over an affine open is an open immersion. -/
instance isOpenImmersion_grassmannianProductι :
    IsOpenImmersion (E.grassmannianProductι q U) :=
  have := U.property.isOpenImmersion_fromSpec
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (E.isPullback_grassmannianProductι_fromSpec q U) inferInstance

/-- Over an affine scheme the chart for the whole base is the entire product. -/
instance isIso_grassmannianProductι_top [IsAffine X] :
    IsIso (E.grassmannianProductι q ⟨⊤, isAffineOpen_top X⟩) :=
  (E.isPullback_grassmannianProductι_fromSpec q ⟨⊤, isAffineOpen_top X⟩).isIso_snd_of_isIso
    (by rw [IsAffineOpen.fromSpec_top]; infer_instance)

/-- The morphism to the product of relative Grassmannians recording all the steps
of the flag bundle. -/
noncomputable def flagBundleToGrassmannianProduct :
    E.flagBundle q ⟶ (E.grassmannianProduct q).left :=
  E.grassmannianProductLift q (E.flagBundleToBase q) (E.flagBundleπ q) (E.flagBundleπ_toBase q)

/-- Recording the steps preserves the structure morphism to `X`. -/
@[reassoc (attr := simp)]
theorem flagBundleToGrassmannianProduct_hom :
    E.flagBundleToGrassmannianProduct q ≫ (E.grassmannianProduct q).hom = E.flagBundleToBase q :=
  E.grassmannianProductLift_hom q _ _ _

/-- Projecting to the `i`th factor records the `i`th step. -/
@[reassoc (attr := simp)]
theorem flagBundleToGrassmannianProduct_grassmannianProductπ (i : Fin n) :
    E.flagBundleToGrassmannianProduct q ≫ E.grassmannianProductπ q i = E.flagBundleπ q i :=
  E.grassmannianProductLift_π q _ _ _ i

/-- On the part over `U`, recording all steps is the inclusion of the flag scheme
into the product of the Grassmannians of `Γ(E, U)`, followed by the chart inclusion. -/
@[reassoc (attr := simp)]
theorem flagBundleι_flagBundleToGrassmannianProduct :
    E.flagBundleι q U ≫ E.flagBundleToGrassmannianProduct q =
      (flagSchemeι Γ(X, U.val) Γ(E, U.val) q).left ≫ E.grassmannianProductι q U := by
  apply grassmannianProduct_hom_ext <;> simp

/-- The pullback of the map recording all steps along the ambient chart inclusion
is the incidence inclusion for the flag scheme of `Γ(E, U)`. -/
theorem isPullback_flagBundleToGrassmannianProduct :
    IsPullback (flagSchemeι Γ(X, U.val) Γ(E, U.val) q).left (E.flagBundleι q U)
      (E.grassmannianProductι q U) (E.flagBundleToGrassmannianProduct q) := by
  have h := E.isPullback_flagBundleι_fromSpec q U
  rw [← Over.w (flagSchemeι Γ(X, U.val) Γ(E, U.val) q),
    ← E.flagBundleToGrassmannianProduct_hom q] at h
  exact IsPullback.of_right h (E.flagBundleι_flagBundleToGrassmannianProduct q U).symm
    (E.isPullback_grassmannianProductι_fromSpec q U)

end AlgebraicGeometry.Scheme.Modules
