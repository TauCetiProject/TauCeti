/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Product
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Restrict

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

The preimages of the affine opens under the structure morphism of the product
(`AlgebraicGeometry.Scheme.Modules.grassmannianProduct_hom_preimage`) form a cover
(`AlgebraicGeometry.Scheme.Modules.iSup_opensRange_grassmannianProductι_eq_top`).
The map recording the steps is a closed immersion
(`AlgebraicGeometry.Scheme.Modules.isClosedImmersion_flagBundleToGrassmannianProduct`).
Hence a morphism into the flag bundle is determined by its composites with the structure morphism
and the step projections
(`AlgebraicGeometry.Scheme.Modules.flagBundle_hom_ext_of_flagBundleπ`).
The ideal sheaf of this closed immersion restricts on each chart to the incidence ideal of the
sections
(`AlgebraicGeometry.Scheme.Modules.comap_ker_flagBundleToGrassmannianProduct_grassmannianProductι`).
On a nonempty list, `TauCeti.AlgebraicGeometry.flagIncidence_eq_transitionIncidence_succ`
identifies this ideal with the equations for consecutive steps alone.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971),
  (9.9.3.2), for incidence in the product of relative Grassmannians. Here the kernels
  increase along the list, so the quotient ranks run in the opposite order.
* The closed immersion and ideal calculation are adapted from Richard Eager's
  `Preview.closed` and `Preview.ideal` in his unpublished Grassmannians formalization.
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

/-- The part of the product over an affine open is the image of the corresponding chart. -/
theorem grassmannianProduct_hom_preimage :
    (E.grassmannianProduct q).hom ⁻¹ᵁ U.val = (E.grassmannianProductι q U).opensRange := by
  have := U.property.isOpenImmersion_fromSpec
  rw [← Scheme.preimage_opensRange_of_isPullback (E.isPullback_grassmannianProductι_fromSpec q U),
    U.property.opensRange_fromSpec]

/-- The charts over the affine opens of the base cover the product of Grassmannians. -/
theorem iSup_opensRange_grassmannianProductι_eq_top :
    ⨆ U : X.affineOpens, (E.grassmannianProductι q U).opensRange = ⊤ := by
  simp_rw [← grassmannianProduct_hom_preimage]
  exact (E.grassmannianProduct q).hom.iSup_preimage_eq_top (iSup_affineOpens_eq_top X)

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

/-- Recording the steps realizes the flag bundle as a closed subscheme of the product
of the relative Grassmannians. -/
instance isClosedImmersion_flagBundleToGrassmannianProduct :
    IsClosedImmersion (E.flagBundleToGrassmannianProduct q) :=
  IsZariskiLocalAtTarget.of_iSup_eq_top _ (E.iSup_opensRange_grassmannianProductι_eq_top q)
    fun U ↦ IsZariskiLocalAtTarget.morphismRestrict_of_isPullback
      (E.isPullback_flagBundleToGrassmannianProduct q U).flip inferInstance

variable {E q} in
/-- Two morphisms into the flag bundle are equal if they lie over the same morphism to `X` and
have the same projection to the relative Grassmannian of each step. The condition over `X` is
needed only for the empty list of ranks. -/
theorem flagBundle_hom_ext_of_flagBundleπ {T : Scheme.{u}} {a b : T ⟶ E.flagBundle q}
    (h : a ≫ E.flagBundleToBase q = b ≫ E.flagBundleToBase q)
    (hπ : ∀ i, a ≫ E.flagBundleπ q i = b ≫ E.flagBundleπ q i) : a = b := by
  rw [← cancel_mono (E.flagBundleToGrassmannianProduct q)]
  apply grassmannianProduct_hom_ext <;> simpa

/-- Over an affine open of the base, the defining ideal of the flag bundle in the product
is the incidence ideal of the sections of the sheaf on that open. -/
@[simp]
theorem comap_ker_flagBundleToGrassmannianProduct_grassmannianProductι :
    (E.flagBundleToGrassmannianProduct q).ker.comap (E.grassmannianProductι q U) =
      flagIncidence Γ(X, U.val) Γ(E, U.val) q := by
  rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
    (E.isPullback_flagBundleToGrassmannianProduct q U), ker_flagSchemeι]

end AlgebraicGeometry.Scheme.Modules
