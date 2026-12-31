/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
public import TauCeti.AlgebraicGeometry.Grassmannian.Dual

import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.PointIdeals
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.Order.CompleteLattice.Basic
import TauCeti.RingTheory.Grassmannian.Annihilator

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

The construction uses `Module.Grassmannian.schemeDualIso`, the reindexing lemma
`Fan.isLimitOfEquiv` and the incidence ideal of the flag scheme.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module Module.Grassmannian
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {n : ℕ} {q r : Fin n → ℕ}
  (h : ∀ i p, rankAtStalk (R := R) M p = q i.rev + r i)

/-- Annihilators identify the ambient product with the product of Grassmannians in the dual
module having complementary quotient ranks in reverse order. -/
noncomputable def flagGrassmannianProductDualIso :
    flagGrassmannianProduct R M q ≅ flagGrassmannianProduct R (Module.Dual R M) r :=
  (Fan.isLimitOfEquiv _ (flagGrassmannianProductIsLimit R M q) Fin.revPerm
    (fun i ↦ (Over.isoMk (schemeDualIso (h i)) (schemeDualIso_hom_toSpec (h i))).symm))
    |>.conePointUniqueUpToIso (flagGrassmannianProductIsLimit R (Module.Dual R M) r)

/-- Each component of product duality is the dual Grassmannian isomorphism of the reversed step. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductDualIso_hom_π (i : Fin n) :
    (flagGrassmannianProductDualIso h).hom.left ≫
      flagGrassmannianProductπ R (Module.Dual R M) r i =
        flagGrassmannianProductπ R M q i.rev ≫ (schemeDualIso (h i)).hom := by
  unfold flagGrassmannianProductDualIso
  refine (congrArg Over.Hom.left (IsLimit.conePointUniqueUpToIso_hom_comp _ _
    (Discrete.mk i))).trans ?_
  simp only [Fan.mk_π_app, fan_mk_proj, Over.comp_left, Iso.symm_inv, Over.homMk_left]
  -- The factor of `Over.isoMk` depends on `Fin.revPerm i`, so simplification cannot
  -- rewrite that index independently. Here `Fin.revPerm i` reduces to `i.rev`.
  exact congrArg (flagGrassmannianProductπ R M q i.rev ≫ ·)
    (Over.isoMk_hom_left (f := Over.mk (toSpec R M (q i.rev)))
      (g := Over.mk (toSpec R (Module.Dual R M) (r i)))
      (schemeDualIso (h i)) (schemeDualIso_hom_toSpec (h i)))

/-- The inverse product isomorphism recovers each factor by the coannihilator isomorphism. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductDualIso_inv_π (i : Fin n) :
    (flagGrassmannianProductDualIso h).inv.left ≫ flagGrassmannianProductπ R M q i.rev =
      flagGrassmannianProductπ R (Module.Dual R M) r i ≫ (schemeDualIso (h i)).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← flagGrassmannianProductDualIso_hom_π]
  exact Over.inv_left_hom_left_assoc (flagGrassmannianProductDualIso h) _

/-- The point of the dual product is the family of annihilators in reverse order. -/
@[simp↓]
theorem flagGrassmannianProductHomEquiv_comp_flagGrassmannianProductDualIso_hom
    {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.algebraMap R A) ⟶ flagGrassmannianProduct R M q) (i : Fin n) :
    flagGrassmannianProductHomEquiv (g ≫ (flagGrassmannianProductDualIso h).hom) i =
      baseChangeDualEquiv A (h i) (flagGrassmannianProductHomEquiv g i.rev) := by
  apply toSchemeHom_injective
  rw [← toSchemeHom_comp_schemeDualIso_hom]
  simp

/-- The inverse on ambient points takes the coannihilators in reverse order. -/
@[simp↓]
theorem flagGrassmannianProductHomEquiv_comp_flagGrassmannianProductDualIso_inv
    {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.algebraMap R A) ⟶ flagGrassmannianProduct R (Module.Dual R M) r)
    (i : Fin n) :
    flagGrassmannianProductHomEquiv (g ≫ (flagGrassmannianProductDualIso h).inv) i.rev =
      (baseChangeDualEquiv A (h i)).symm (flagGrassmannianProductHomEquiv g i) := by
  apply toSchemeHom_injective
  rw [← toSchemeHom_comp_schemeDualIso_inv]
  simp

/-- The closed incidence ideal of the dual flag pulls back to the original incidence ideal
under product duality. Thus this comparison also preserves all nilpotent incidence conditions. -/
@[simp]
theorem comap_flagIncidence_flagGrassmannianProductDualIso_hom :
    (flagIncidence R (Module.Dual R M) r).comap (flagGrassmannianProductDualIso h).hom.left =
      flagIncidence R M q := by
  refine (flagGrassmannianProduct R M q).idealSheaf_ext_of_comap_affinePoints fun A _ _ g ↦ ?_
  rw [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left,
    comap_flagIncidence, comap_flagIncidence]
  refine congrArg (fun I : Ideal A ↦ Scheme.IdealSheafData.ofIdealTop
    (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)) ?_
  simpa only [flagGrassmannianProductHomEquiv_comp_flagGrassmannianProductDualIso_hom,
    incidenceLocus_baseChangeDualEquiv] using
    (Fin.rev_involutive.surjective.iSup_swap_congr (fun _ _ ↦ Fin.rev_lt_rev) fun i j ↦
      (flagGrassmannianProductHomEquiv g i).incidenceLocus (flagGrassmannianProductHomEquiv g j))

/-- The annihilator isomorphism of flag schemes over `Spec R`. -/
noncomputable def flagSchemeDualIso :
    flagScheme R M q ≅ flagScheme R (Module.Dual R M) r := by
  let e := (flagGrassmannianProductDualIso h).hom.left
  let I := flagIncidence R M q
  let J := flagIncidence R (Module.Dual R M) r
  have : IsIso e := (Over.forget _).map_isIso (flagGrassmannianProductDualIso h).hom
  have hcomap : J.comap e = I := comap_flagIncidence_flagGrassmannianProductDualIso_hom h
  have hle : J ≤ I.map e := Scheme.IdealSheafData.le_map_iff_comap_le.mpr hcomap.le
  have : IsIso (I.subschemeMap J e hle) :=
    J.isIso_subschemeMap_of_comap_eq e hcomap
      (by rw [Set.range_eq_univ.mpr e.surjective]; exact Set.subset_univ _)
  let iso := flagSchemeIsoSubscheme R M q ≪≫ asIso (I.subschemeMap J e hle) ≪≫
    (flagSchemeIsoSubscheme R (Module.Dual R M) r).symm
  refine Over.isoMk iso ?_
  rw [← Over.w (flagSchemeι R (Module.Dual R M) r)]
  simp only [iso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    flagSchemeIsoSubscheme_inv_flagSchemeι_assoc]
  rw [I.subschemeMap_subschemeι_assoc J e hle]
  rw [Over.w (flagGrassmannianProductDualIso h).hom, flagSchemeIsoSubscheme_hom_subschemeι_assoc,
    Over.w]

/-- Annihilator duality restricts the product duality to the flag incidence subschemes. -/
@[reassoc (attr := simp)]
theorem flagSchemeDualIso_hom_flagSchemeι :
    (flagSchemeDualIso h).hom ≫ flagSchemeι R (Module.Dual R M) r =
      flagSchemeι R M q ≫ (flagGrassmannianProductDualIso h).hom := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left]
  simp only [flagSchemeDualIso, Over.isoMk_hom_left, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    Category.assoc, flagSchemeIsoSubscheme_inv_flagSchemeι,
    Scheme.IdealSheafData.subschemeMap_subschemeι, flagSchemeIsoSubscheme_hom_subschemeι_assoc]

/-- The inverse flag duality restricts the inverse product duality to the incidence subschemes. -/
@[reassoc (attr := simp)]
theorem flagSchemeDualIso_inv_flagSchemeι :
    (flagSchemeDualIso h).inv ≫ flagSchemeι R M q =
      flagSchemeι R (Module.Dual R M) r ≫ (flagGrassmannianProductDualIso h).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← flagSchemeDualIso_hom_flagSchemeι]
  exact (flagSchemeDualIso h).inv_hom_id_assoc _

/-- The projections from the dual flag classify the annihilators of the reversed flag steps. -/
@[reassoc (attr := simp)]
theorem flagSchemeDualIso_hom_π (i : Fin n) :
    (flagSchemeDualIso h).hom.left ≫ flagSchemeπ R (Module.Dual R M) r i =
      flagSchemeπ R M q i.rev ≫ (schemeDualIso (h i)).hom := by
  simpa only [Over.comp_left, Category.assoc, flagSchemeι_comp_flagGrassmannianProductπ,
    flagSchemeι_comp_flagGrassmannianProductπ_assoc, flagGrassmannianProductDualIso_hom_π] using
    congrArg (fun f ↦ f.left ≫ flagGrassmannianProductπ R (Module.Dual R M) r i)
      (flagSchemeDualIso_hom_flagSchemeι h)

/-- The inverse isomorphism recovers the original steps by taking coannihilators. -/
@[reassoc (attr := simp)]
theorem flagSchemeDualIso_inv_π (i : Fin n) :
    (flagSchemeDualIso h).inv.left ≫ flagSchemeπ R M q i.rev =
      flagSchemeπ R (Module.Dual R M) r i ≫ (schemeDualIso (h i)).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← flagSchemeDualIso_hom_π]
  exact Over.inv_left_hom_left_assoc (flagSchemeDualIso h) _

/-- On points over any test algebra, flag duality takes the annihilators in reverse order. -/
@[simp↓]
theorem flagSchemeHomEquiv_comp_flagSchemeDualIso_hom {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R M q) (i : Fin n) :
    (flagSchemeHomEquiv (g ≫ (flagSchemeDualIso h).hom)).val i =
      baseChangeDualEquiv A (h i) ((flagSchemeHomEquiv g).val i.rev) := by
  apply toSchemeHom_injective
  rw [← toSchemeHom_comp_schemeDualIso_hom]
  simp

/-- The inverse on points recovers each original subbundle by taking the coannihilator. -/
@[simp↓]
theorem flagSchemeHomEquiv_comp_flagSchemeDualIso_inv {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R (Module.Dual R M) r) (i : Fin n) :
    (flagSchemeHomEquiv (g ≫ (flagSchemeDualIso h).inv)).val i.rev =
      (baseChangeDualEquiv A (h i)).symm ((flagSchemeHomEquiv g).val i) := by
  apply toSchemeHom_injective
  rw [← toSchemeHom_comp_schemeDualIso_inv]
  simp

/-- Under annihilator duality, retaining the steps `e` of a flag in `M` corresponds to retaining
the steps `Fin.rev ∘ e ∘ Fin.rev` of its dual flag. -/
@[reassoc]
theorem flagSchemeForget_comp_flagSchemeDualIso_hom {m : ℕ} {e : Fin m → Fin n}
    (he : Monotone e) :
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
      flagSchemeForget_π_assoc, flagSchemeForget_π, Function.comp_apply]
    have hπ (j k : Fin n) (hjk : j = k.rev) :
        flagSchemeπ R M q j ≫
          (schemeDualIso (fun p ↦ by simpa only [hjk] using h k p)).hom =
        flagSchemeπ R M q k.rev ≫ (schemeDualIso (h k)).hom := by
      subst j
      rfl
    exact hπ (e i.rev) (e i.rev).rev (Fin.rev_rev _).symm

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
