/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Basic

import TauCeti.AlgebraicGeometry.IdealSheaf.PointIdeals
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-!
# Incidence schemes of families of transition maps

Let `M` be a module over a commutative ring `R` and `q : Fin n → ℕ` a list of quotient ranks.
A *family of transitions* is a family of endomorphisms `α a` of `M`, indexed by `a : ι`, each
with a source index `s a` and a target index `t a` in `Fin n`. On an affine test scheme
`Spec A`, a point of the product over `Spec R` of the Grassmannians of quotients of `M` of
ranks `q i` is a family of submodules `N i` of `A ⊗[R] M` with finite projective quotients of
the prescribed ranks (`TauCeti.AlgebraicGeometry.flagGrassmannianProductHomEquiv`). This file
constructs the closed subscheme of that product over which every transition is compatible with
the family, `α a (N (s a)) ⊆ N (t a)` for the base change of `α a` to `A`, and identifies its
points over arbitrary, possibly nonreduced, test algebras.

The equations are the incidence ideals `Module.Grassmannian.mapIncidenceLocus`: the content of
the image of `N (s a)` under `α a` in the finite projective quotient by `N (t a)`. Their formation
commutes with base change, so they glue to an ideal sheaf on the product.

When `M` is free of rank `h`, this is the shape of the lattice-chain models of Rapoport and Zink:
after choosing bases of the lattices `Λ₀ ⊋ Λ₁ ⊋ ⋯` of a periodic lattice chain, every lattice is
identified with `M`, and the inclusions `Λ_{i+1} ⊆ Λ_i`, together with the periodicity map
`π Λ₀ ⊆ Λ_{r-1}`, become endomorphisms of `M`. The nested flags of
`TauCeti.AlgebraicGeometry.flagScheme` are the case of the transitions `id : N i → N j` for
`i < j`.

## Main definitions

* `TauCeti.AlgebraicGeometry.transitionIncidence`: the ideal sheaf on the product of
  Grassmannians cut out by the transition conditions.
* `TauCeti.AlgebraicGeometry.transitionScheme`: its closed subscheme, over `Spec R`.
* `TauCeti.AlgebraicGeometry.transitionSchemeπ`: the projection to the `i`th Grassmannian.

## Main results

* `TauCeti.AlgebraicGeometry.transitionSchemeHomEquiv`: affine points of the transition scheme
  are families of Grassmannian points compatible with every transition.
* `TauCeti.AlgebraicGeometry.transitionSchemeHomEquiv_apply_of_comp`: the points are natural in
  the test algebra.
* `TauCeti.AlgebraicGeometry.transitionScheme_hom_ext`: a morphism to the transition scheme is
  determined by its Grassmannian projections.
* `TauCeti.AlgebraicGeometry.isIso_transitionSchemeι_left_of_eq_smul_one`: transitions that are
  scalar self-maps impose no condition.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the coordinate description of the lattice-chain models.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

open Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {n : ℕ} {q : Fin n → ℕ} {ι : Type*} {s t : ι → Fin n} {α : ι → Module.End R M}
  {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

private noncomputable abbrev affineOver (A : Type u) [CommRing A] [Algebra R A] :
    Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

variable (s t α) in
/-- The ideal of an affine point of the ambient product: the sum over the transitions of the
incidence ideals imposing `α a (N (s a)) ⊆ N (t a)`. -/
private noncomputable def transitionPointIdeal
    (g : affineOver (R := R) A ⟶ flagGrassmannianProduct R M q) : Ideal A :=
  ⨆ a, (flagGrassmannianProductHomEquiv g (s a)).mapIncidenceLocus ((α a).baseChange A)
    (flagGrassmannianProductHomEquiv g (t a))

private theorem transitionPointIdeal_eq_bot_iff
    (g : affineOver (R := R) A ⟶ flagGrassmannianProduct R M q) :
    transitionPointIdeal s t α g = ⊥ ↔ ∀ a,
      (flagGrassmannianProductHomEquiv g (s a)).toSubmodule.map ((α a).baseChange A) ≤
        (flagGrassmannianProductHomEquiv g (t a)).toSubmodule := by
  simp [transitionPointIdeal, iSup_eq_bot]

private theorem transitionPointIdeal_map (f : A →ₐ[R] B)
    {g : affineOver (R := R) A ⟶ flagGrassmannianProduct R M q}
    {g' : affineOver (R := R) B ⟶ flagGrassmannianProduct R M q}
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g.left = g'.left) :
    transitionPointIdeal s t α g' = Ideal.map f (transitionPointIdeal s t α g) := by
  simp only [transitionPointIdeal, flagGrassmannianProductHomEquiv_apply_of_comp f h,
    mapIncidenceLocus_map, Ideal.map_iSup]

variable (R M q s t α)

/-- The ideal sheaf of the transition incidence in the product of the Grassmannians: over an
affine point it is generated by the coefficients of the maps from the `s a`th submodule, through
`α a`, to the `t a`th quotient, for every transition `a`. -/
noncomputable def transitionIncidence : (flagGrassmannianProduct R M q).left.IdealSheafData :=
  (flagGrassmannianProduct R M q).hom.idealSheafOfAffinePoints
    (fun g ↦ transitionPointIdeal s t α (Over.homMk g.val g.property))
    (fun f _ _ h ↦ transitionPointIdeal_map f h)

/-- The scheme of families of Grassmannian points of the specified quotient ranks that are
compatible with the transitions `α`. -/
noncomputable def transitionScheme : Over (Spec (.of R)) :=
  Over.mk ((transitionIncidence R M q s t α).subschemeι ≫ (flagGrassmannianProduct R M q).hom)

/-- The closed immersion of the transition scheme into the product of its Grassmannians. -/
noncomputable def transitionSchemeι :
    transitionScheme R M q s t α ⟶ flagGrassmannianProduct R M q :=
  Over.homMk (transitionIncidence R M q s t α).subschemeι rfl

/-- The ideal of the closed immersion of the transition scheme is the transition incidence. -/
theorem ker_transitionSchemeι :
    (transitionSchemeι R M q s t α).left.ker = transitionIncidence R M q s t α :=
  Scheme.IdealSheafData.ker_subschemeι _

instance : IsClosedImmersion (transitionSchemeι R M q s t α).left :=
  inferInstanceAs (IsClosedImmersion (transitionIncidence R M q s t α).subschemeι)

/-- The morphism remembering the `i`th Grassmannian point of a compatible family. -/
noncomputable def transitionSchemeπ (i : Fin n) :
    (transitionScheme R M q s t α).left ⟶ Module.Grassmannian.scheme R M (q i) :=
  (transitionSchemeι R M q s t α).left ≫ flagGrassmannianProductπ R M q i

/-- The projection is the corresponding ambient projection after the closed immersion. -/
@[reassoc (attr := simp)]
theorem transitionSchemeι_comp_flagGrassmannianProductπ (i : Fin n) :
    (transitionSchemeι R M q s t α).left ≫ flagGrassmannianProductπ R M q i =
      transitionSchemeπ R M q s t α i :=
  (rfl)

@[reassoc (attr := simp)]
theorem transitionSchemeπ_toSpec (i : Fin n) :
    transitionSchemeπ R M q s t α i ≫ Module.Grassmannian.toSpec R M (q i) =
      (transitionScheme R M q s t α).hom := by
  rw [transitionSchemeπ, Category.assoc, flagGrassmannianProductπ_toSpec, Over.w]

variable {R M q s t α}

/-- The pullback of the transition incidence to an affine point of the ambient product is the sum
of the incidence ideals of its transitions. -/
theorem comap_transitionIncidence
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagGrassmannianProduct R M q) :
    (transitionIncidence R M q s t α).comap g.left = Scheme.IdealSheafData.ofIdealTop
      ((⨆ a, (flagGrassmannianProductHomEquiv g (s a)).mapIncidenceLocus ((α a).baseChange A)
        (flagGrassmannianProductHomEquiv g (t a))).map (Scheme.ΓSpecIso (.of A)).inv.hom) :=
  Scheme.Hom.comap_idealSheafOfAffinePoints (flagGrassmannianProduct R M q).hom
    (fun p ↦ transitionPointIdeal s t α (Over.homMk p.val p.property))
    (fun f _ _ h ↦ transitionPointIdeal_map f h) ⟨g.left, Over.w g⟩

private theorem transitionIncidence_le_ker_iff
    (g : affineOver (R := R) A ⟶ flagGrassmannianProduct R M q) :
    transitionIncidence R M q s t α ≤ g.left.ker ↔ ∀ a,
      (flagGrassmannianProductHomEquiv g (s a)).toSubmodule.map ((α a).baseChange A) ≤
        (flagGrassmannianProductHomEquiv g (t a)).toSubmodule := by
  rw [transitionIncidence, Scheme.Hom.idealSheafOfAffinePoints_le_ker_iff
    _ _ (fun f _ _ h ↦ transitionPointIdeal_map f h) ⟨g.left, Over.w g⟩]
  simpa only [Over.homMk_eta] using transitionPointIdeal_eq_bot_iff g

/-- A morphism into the transition scheme is determined by its structure map to the base and its
projections to the Grassmannians. -/
theorem transitionScheme_hom_ext {T : Scheme} {f g : T ⟶ (transitionScheme R M q s t α).left}
    (hbase : f ≫ (transitionScheme R M q s t α).hom = g ≫ (transitionScheme R M q s t α).hom)
    (hπ : ∀ i, f ≫ transitionSchemeπ R M q s t α i = g ≫ transitionSchemeπ R M q s t α i) :
    f = g := by
  let f' : Over.mk (f ≫ (transitionScheme R M q s t α).hom) ⟶ transitionScheme R M q s t α :=
    Over.homMk f rfl
  let g' : Over.mk (f ≫ (transitionScheme R M q s t α).hom) ⟶ transitionScheme R M q s t α :=
    Over.homMk g hbase.symm
  apply (cancel_mono (transitionSchemeι R M q s t α).left).1
  have h : f' ≫ transitionSchemeι R M q s t α = g' ≫ transitionSchemeι R M q s t α := by
    apply flagGrassmannianProduct_hom_ext R M q
    intro i
    exact (Category.assoc _ _ _).trans ((hπ i).trans (Category.assoc _ _ _).symm)
  exact congrArg Over.Hom.left h

variable (q s t α) in
/-- The families of Grassmannian points of `A ⊗[R] M` of the ranks `q` that are compatible with
the transitions `α`. -/
private abbrev CompatibleFamily (A : Type u) [CommRing A] [Algebra R A] :=
  {N : ∀ i, G(q i, A ⊗[R] M; A) //
    ∀ a, (N (s a)).toSubmodule.map ((α a).baseChange A) ≤ (N (t a)).toSubmodule}

private theorem transitionIncidence_le_ker_of_point (N : CompatibleFamily q s t α A) :
    transitionIncidence R M q s t α ≤ (flagGrassmannianProductHomEquiv.symm N.val).left.ker := by
  rw [transitionIncidence_le_ker_iff]
  simpa only [Equiv.apply_symm_apply] using N.property

private theorem transitionPoint_compatible
    (g : affineOver (R := R) A ⟶ transitionScheme R M q s t α) (a : ι) :
    (flagGrassmannianProductHomEquiv (g ≫ transitionSchemeι R M q s t α) (s a)).toSubmodule.map
        ((α a).baseChange A) ≤
      (flagGrassmannianProductHomEquiv (g ≫ transitionSchemeι R M q s t α) (t a)).toSubmodule := by
  revert a
  rw [← transitionIncidence_le_ker_iff, Over.comp_left, ← ker_transitionSchemeι]
  exact Scheme.Hom.le_ker_comp _ _

private noncomputable def transitionPointLift (N : CompatibleFamily q s t α A) :
    affineOver (R := R) A ⟶ transitionScheme R M q s t α :=
  Over.homMk (IsClosedImmersion.lift (transitionSchemeι R M q s t α).left
    (flagGrassmannianProductHomEquiv.symm N.val).left
    ((ker_transitionSchemeι R M q s t α).trans_le (transitionIncidence_le_ker_of_point N))) (by
      rw [← Over.w (transitionSchemeι R M q s t α), IsClosedImmersion.lift_fac_assoc,
        Over.w (flagGrassmannianProductHomEquiv.symm N.val)])

private theorem transitionPointLift_comp (N : CompatibleFamily q s t α A) :
    transitionPointLift N ≫ transitionSchemeι R M q s t α =
      flagGrassmannianProductHomEquiv.symm N.val := by
  apply Over.OverMorphism.ext
  exact IsClosedImmersion.lift_fac (transitionSchemeι R M q s t α).left
    (flagGrassmannianProductHomEquiv.symm N.val).left _

/-- **The universal property.** Affine points of the transition scheme are the families of
submodules of `A ⊗[R] M` with finite projective quotients of the specified ranks, compatible with
the base change of every transition. -/
noncomputable def transitionSchemeHomEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ transitionScheme R M q s t α) ≃
      {N : ∀ i, G(q i, A ⊗[R] M; A) //
        ∀ a, (N (s a)).toSubmodule.map ((α a).baseChange A) ≤ (N (t a)).toSubmodule} where
  toFun g := ⟨flagGrassmannianProductHomEquiv (g ≫ transitionSchemeι R M q s t α),
    transitionPoint_compatible g⟩
  invFun := transitionPointLift
  left_inv g := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (transitionSchemeι R M q s t α).left).1
    rw [← Over.comp_left, ← Over.comp_left, transitionPointLift_comp, Equiv.symm_apply_apply]
  right_inv N := by
    apply Subtype.ext
    simp only [transitionPointLift_comp, Equiv.apply_symm_apply]

/-- The `i`th Grassmannian point of a compatible family is classified by its `i`th projection. -/
@[simp]
theorem toSchemeHom_transitionSchemeHomEquiv_apply
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ transitionScheme R M q s t α)
    (i : Fin n) :
    toSchemeHom ((transitionSchemeHomEquiv g).val i) = g.left ≫ transitionSchemeπ R M q s t α i :=
  (toSchemeHom_flagGrassmannianProductHomEquiv_apply (g ≫ transitionSchemeι R M q s t α) i).trans
    (Category.assoc _ _ _)

/-- The morphism to the transition scheme associated to a compatible family classifies each of
its Grassmannian points under the corresponding projection. -/
@[reassoc (attr := simp)]
theorem transitionSchemeHomEquiv_symm_apply_π
    (N : {N : ∀ i, G(q i, A ⊗[R] M; A) //
      ∀ a, (N (s a)).toSubmodule.map ((α a).baseChange A) ≤ (N (t a)).toSubmodule})
    (i : Fin n) :
    (transitionSchemeHomEquiv.symm N).left ≫ transitionSchemeπ R M q s t α i =
      toSchemeHom (N.val i) := by
  rw [← toSchemeHom_transitionSchemeHomEquiv_apply, Equiv.apply_symm_apply]

/-- **Naturality.** Precomposition by an affine algebra map base changes each Grassmannian point
of a compatible family. -/
theorem transitionSchemeHomEquiv_apply_of_comp (f : A →ₐ[R] B)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ transitionScheme R M q s t α)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ transitionScheme R M q s t α)
    (h : Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ g.left = g'.left) (i : Fin n) :
    (transitionSchemeHomEquiv g').val i = map f ((transitionSchemeHomEquiv g).val i) := by
  apply toSchemeHom_injective
  rw [toSchemeHom_transitionSchemeHomEquiv_apply, toSchemeHom_map,
    toSchemeHom_transitionSchemeHomEquiv_apply, ← Category.assoc, h]

variable (R M q s t α) in
/-- **Scalar self-transitions impose no condition.** If every transition goes from an index to
itself and is multiplication by a scalar, the transition scheme is the whole product of
Grassmannians. -/
theorem isIso_transitionSchemeι_left_of_eq_smul_one (hst : ∀ a, s a = t a) (c : ι → R)
    (hα : ∀ a, α a = c a • 1) : IsIso (transitionSchemeι R M q s t α).left := by
  refine IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    ((ker_transitionSchemeι R M q s t α).trans ?_)
  refine Scheme.IdealSheafData.eq_bot_of_le_ker_Spec_isLocalRing fun S _ _ g ↦ ?_
  let φ := Spec.preimage (g ≫ (flagGrassmannianProduct R M q).hom)
  let _ : Algebra R S := φ.hom.toAlgebra
  have hg : g ≫ (flagGrassmannianProduct R M q).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) := (Spec.map_preimage _).symm
  let g' : affineOver (R := R) S ⟶ flagGrassmannianProduct R M q := Over.homMk g hg
  refine (transitionIncidence_le_ker_iff g').2 fun a ↦ ?_
  -- every submodule is stable under multiplication by a scalar
  rw [← hst a, hα a, LinearMap.baseChange_smul, LinearMap.baseChange_one, ← algebraMap_smul S]
  exact (Submodule.map_smul_le_map _ _ _).trans (Submodule.map_id _).le

end TauCeti.AlgebraicGeometry
