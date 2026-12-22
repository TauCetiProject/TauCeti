/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
public import TauCeti.AlgebraicGeometry.Grassmannian.Dual

import TauCeti.AlgebraicGeometry.IdealSheaf.Extension

/-!
# Duality of affine-base flag schemes

For a finite projective module `M` of constant rank `d` over a commutative ring `R`, the
annihilators of a nested family of subbundles, taken in reverse order, form a flag in the
dual module. A list of quotient ranks `q` becomes the list `r i = d - q i.rev`, provided
the ranks are admissible. We express complementarity by the identities
`rankAtStalk M p = q i.rev + r i` at every prime `p`.

The product of the dual Grassmannian isomorphisms identifies the two flag incidence ideal
sheaves. The resulting isomorphism of flag schemes is compatible with the projections and
with forgetting steps in the reversed order and with arbitrary change of base ring. All
comparisons retain the scheme structure,
including at flags defined over nonreduced algebras.

The construction uses `Module.Grassmannian.schemeDualIso` and the incidence ideal of the
flag scheme.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module Module.Grassmannian
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {n : ℕ} {q r : Fin n → ℕ}
  (h : ∀ i p, rankAtStalk (R := R) M p = q i.rev + r i)

/-- The comparison to the categorical product, retaining the chosen flag projections. -/
private noncomputable def productIso (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M]
    [Module R M] {n : ℕ} (q : Fin n → ℕ) :
    flagGrassmannianProduct R M q ≅ ∏ᶜ fun i ↦ Over.mk (toSpec R M (q i)) :=
  (flagGrassmannianProductIsLimit R M q).conePointUniqueUpToIso (productIsProduct _)

@[reassoc]
private theorem productIso_hom_π {N : Type u} [AddCommGroup N] [Module R N]
    (s : Fin n → ℕ) (i : Fin n) :
    (productIso R N s).hom ≫ Pi.π (fun j ↦ Over.mk (toSpec R N (s j))) i =
      Over.homMk (flagGrassmannianProductπ R N s i) (flagGrassmannianProductπ_toSpec R N s i) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (flagGrassmannianProductIsLimit R N s)
    (productIsProduct _) (Discrete.mk i)

@[reassoc]
private theorem productIso_inv_π {N : Type u} [AddCommGroup N] [Module R N]
    (s : Fin n → ℕ) (i : Fin n) :
    (productIso R N s).inv ≫
      Over.homMk (flagGrassmannianProductπ R N s i) (flagGrassmannianProductπ_toSpec R N s i) =
        Pi.π (fun j ↦ Over.mk (toSpec R N (s j))) i :=
  IsLimit.conePointUniqueUpToIso_inv_comp (flagGrassmannianProductIsLimit R N s)
    (productIsProduct _) (Discrete.mk i)

/-- Annihilators identify the ambient product with the product of Grassmannians in the dual
module having complementary quotient ranks in reverse order. -/
noncomputable def flagGrassmannianProductDualIso :
    flagGrassmannianProduct R M q ≅ flagGrassmannianProduct R (Module.Dual R M) r :=
  productIso R M q ≪≫
    (Pi.whiskerEquiv (f := fun i ↦ Over.mk (toSpec R (Module.Dual R M) (r i)))
      (g := fun i ↦ Over.mk (toSpec R M (q i))) Fin.revPerm
      (fun i ↦ Over.isoMk (schemeDualIso (h i)) (schemeDualIso_hom_toSpec (h i)))).symm ≪≫
    (productIso R (Module.Dual R M) r).symm

/-- Each component of product duality is the dual Grassmannian isomorphism of the reversed step. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductDualIso_hom_π (i : Fin n) :
    (flagGrassmannianProductDualIso h).hom.left ≫
      flagGrassmannianProductπ R (Module.Dual R M) r i =
        flagGrassmannianProductπ R M q i.rev ≫ (schemeDualIso (h i)).hom := by
  have he : (flagGrassmannianProductDualIso h).hom ≫
        Over.homMk (flagGrassmannianProductπ R (Module.Dual R M) r i)
          (flagGrassmannianProductπ_toSpec R (Module.Dual R M) r i) =
      Over.homMk (flagGrassmannianProductπ R M q i.rev)
        (flagGrassmannianProductπ_toSpec R M q i.rev) ≫
        (Over.isoMk (f := Over.mk (toSpec R M (q i.rev)))
          (g := Over.mk (toSpec R (Module.Dual R M) (r i)))
          (schemeDualIso (h i)) (schemeDualIso_hom_toSpec (h i))).hom := by
    simp only [flagGrassmannianProductDualIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      productIso_inv_π, Pi.whiskerEquiv_inv, Pi.map'_comp_π, productIso_hom_π_assoc]
    rfl
  exact congrArg Over.Hom.left he

/-- The point of the dual product is the family of annihilators in reverse order. -/
@[simp↓]
theorem flagGrassmannianProductHomEquiv_comp_dualIso {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.algebraMap R A) ⟶ flagGrassmannianProduct R M q) (i : Fin n) :
    flagGrassmannianProductHomEquiv (g ≫ (flagGrassmannianProductDualIso h).hom) i =
      baseChangeDualEquiv A (h i) (flagGrassmannianProductHomEquiv g i.rev) := by
  apply toSchemeHom_injective
  rw [← toSchemeHom_comp_schemeDualIso_hom]
  simp

/-- The closed incidence ideal of the dual flag pulls back to the original incidence ideal
under product duality. Thus this comparison also preserves all nilpotent incidence conditions. -/
theorem comap_flagIncidence_dualIso :
    (flagIncidence R (Module.Dual R M) r).comap (flagGrassmannianProductDualIso h).hom.left =
      flagIncidence R M q := by
  let π := (flagGrassmannianProduct R M q).hom
  refine Scheme.IdealSheafData.ext_of_comap_fromSpec_over π fun _ V _ ↦ ?_
  let _ := π.sectionsAlgebra V.val
  let g : Over.mk (Spec.algebraMap R Γ(_, V.val)) ⟶ flagGrassmannianProduct R M q :=
    Over.homMk V.property.fromSpec (π.fromSpec_toSpec V.property)
  have hg : g.left = V.property.fromSpec := Over.homMk_left _ _
  rw [← hg, ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left,
    comap_flagIncidence, comap_flagIncidence]
  congr 2
  simp only [flagGrassmannianProductHomEquiv_comp_dualIso, incidenceLocus_baseChangeDualEquiv]
  apply le_antisymm
  · exact iSup₂_le fun i j ↦ iSup_le fun hij ↦
      le_iSup₂_of_le j.rev i.rev (le_iSup_of_le (Fin.rev_lt_rev.mpr hij) le_rfl)
  · refine iSup₂_le fun i j ↦ iSup_le fun hij ↦ ?_
    obtain ⟨i', rfl⟩ := Fin.rev_surjective i
    obtain ⟨j', rfl⟩ := Fin.rev_surjective j
    exact le_iSup₂_of_le j' i' (le_iSup_of_le (Fin.rev_lt_rev.mp hij) le_rfl)

private theorem ker_flagSchemeι_comp_dualIso :
    ((flagSchemeι R M q).left ≫ (flagGrassmannianProductDualIso h).hom.left).ker =
      (flagSchemeι R (Module.Dual R M) r).left.ker := by
  let e := (flagGrassmannianProductDualIso h).hom.left
  have : IsIso e := (Over.forget _).map_isIso (flagGrassmannianProductDualIso h).hom
  rw [Scheme.Hom.ker_comp, ker_flagSchemeι, ker_flagSchemeι, ← comap_flagIncidence_dualIso h]
  exact Scheme.IdealSheafData.map_comap_of_support_subset_range _ e
    (by rw [Set.range_eq_univ.mpr e.surjective]; exact Set.subset_univ _)

/-- The annihilator isomorphism of flag schemes over `Spec R`. -/
noncomputable def flagSchemeDualIso :
    flagScheme R M q ≅ flagScheme R (Module.Dual R M) r := by
  let i := (flagSchemeι R (Module.Dual R M) r).left
  let j := (flagSchemeι R M q).left ≫ (flagGrassmannianProductDualIso h).hom.left
  haveI : IsIso (flagGrassmannianProductDualIso h).hom.left :=
    (Over.forget _).map_isIso (flagGrassmannianProductDualIso h).hom
  haveI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion
    ((flagSchemeι R M q).left ≫ (flagGrassmannianProductDualIso h).hom.left))
  have hj : i.ker = j.ker := (ker_flagSchemeι_comp_dualIso h).symm
  haveI := IsClosedImmersion.isIso_lift i j hj
  refine Over.isoMk (asIso (IsClosedImmersion.lift i j hj.le)) ?_
  rw [asIso_hom, ← Over.w (flagSchemeι R (Module.Dual R M) r), ← Category.assoc,
    IsClosedImmersion.lift_fac]
  simp [j]

/-- Annihilator duality restricts the product duality to the flag incidence subschemes. -/
@[reassoc (attr := simp)]
theorem flagSchemeDualIso_hom_flagSchemeι :
    (flagSchemeDualIso h).hom ≫ flagSchemeι R (Module.Dual R M) r =
      flagSchemeι R M q ≫ (flagGrassmannianProductDualIso h).hom := by
  apply Over.OverMorphism.ext
  exact IsClosedImmersion.lift_fac _ _ _

/-- The projections from the dual flag classify the annihilators of the reversed flag steps. -/
@[reassoc (attr := simp)]
theorem flagSchemeDualIso_hom_π (i : Fin n) :
    (flagSchemeDualIso h).hom.left ≫ flagSchemeπ R (Module.Dual R M) r i =
      flagSchemeπ R M q i.rev ≫ (schemeDualIso (h i)).hom := by
  rw [← flagSchemeι_comp_flagGrassmannianProductπ, ← Category.assoc, ← Over.comp_left,
    flagSchemeDualIso_hom_flagSchemeι, Over.comp_left, Category.assoc,
    flagGrassmannianProductDualIso_hom_π, ← Category.assoc,
    flagSchemeι_comp_flagGrassmannianProductπ]

/-- The inverse isomorphism recovers the original steps by taking coannihilators. -/
@[reassoc (attr := simp)]
theorem flagSchemeDualIso_inv_π (i : Fin n) :
    (flagSchemeDualIso h).inv.left ≫ flagSchemeπ R M q i.rev =
      flagSchemeπ R (Module.Dual R M) r i ≫ (schemeDualIso (h i)).inv := by
  rw [← cancel_mono (schemeDualIso (h i)).hom, Category.assoc, ← flagSchemeDualIso_hom_π,
    ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]
  simp

/-- On points over any test algebra, flag duality takes the annihilators in reverse order. -/
@[simp↓]
theorem flagSchemeHomEquiv_comp_dualIso {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R M q) (i : Fin n) :
    (flagSchemeHomEquiv (g ≫ (flagSchemeDualIso h).hom)).val i =
      baseChangeDualEquiv A (h i) ((flagSchemeHomEquiv g).val i.rev) := by
  apply toSchemeHom_injective
  rw [← toSchemeHom_comp_schemeDualIso_hom]
  simp

/-- The inverse on points recovers each original subbundle by taking the coannihilator. -/
@[simp↓]
theorem flagSchemeHomEquiv_comp_dualIso_inv {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R (Module.Dual R M) r) (i : Fin n) :
    (flagSchemeHomEquiv (g ≫ (flagSchemeDualIso h).inv)).val i.rev =
      (baseChangeDualEquiv A (h i)).symm ((flagSchemeHomEquiv g).val i) := by
  apply toSchemeHom_injective
  rw [← toSchemeHom_comp_schemeDualIso_inv]
  simp

/-- Forgetting steps commutes with annihilator duality when the retained indices are reversed
in both rank lists. -/
@[reassoc]
theorem flagSchemeForget_comp_dualIso {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    flagSchemeForget R M q he ≫
      (flagSchemeDualIso (q := q ∘ e) (r := r ∘ Fin.rev ∘ e ∘ Fin.rev)
        (fun i p ↦ by simpa [Function.comp_def] using h (e i.rev).rev p)).hom =
      (flagSchemeDualIso h).hom ≫ flagSchemeForget R (Module.Dual R M) r
        (Fin.rev_anti.comp (he.comp_antitone Fin.rev_anti)) := by
  apply Over.OverMorphism.ext
  apply flagScheme_hom_ext
  · simp only [Over.w]
  · intro i
    simp only [Over.comp_left, Category.assoc, flagSchemeDualIso_hom_π,
      flagSchemeForget_π_assoc, flagSchemeForget_π]
    -- Both composites retain step `e i.rev`; the two reversals on the right cancel.
    congr 2 <;> simp
    congr 1 <;> simp

variable {S : Type u} [CommRing S] [Algebra R S] {V : Type u} [AddCommGroup V]
  [Module S V] [Module R V] [IsScalarTower R S V] [Module.Finite S V] [Module.Projective S V]
  {f : M →ₗ[R] V} (hf : IsBaseChange S f)

/-- Annihilator duality commutes with the base-change morphisms of flag schemes, including
changes to nonreduced base rings. -/
@[reassoc]
theorem _root_.IsBaseChange.flagSchemeHom_comp_flagSchemeDualIso_hom :
    hf.flagSchemeHom q ≫ (flagSchemeDualIso h).hom.left =
      (flagSchemeDualIso
        (fun i p ↦ (Module.rankAtStalk_isBaseChange hf p).trans (h i _))).hom.left ≫
        hf.dual_of_finite_projective.flagSchemeHom r := by
  apply flagScheme_hom_ext
  · simp
  · intro i
    simp only [Category.assoc, flagSchemeDualIso_hom_π, flagSchemeDualIso_hom_π_assoc,
      IsBaseChange.flagSchemeHom_π_assoc,
      IsBaseChange.flagSchemeHom_π]
    rw [hf.grassmannianSchemeHom_comp_schemeDualIso_hom (h i)]

end TauCeti.AlgebraicGeometry
