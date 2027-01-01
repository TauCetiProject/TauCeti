/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Dual
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Comap
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.ShortExact

import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Product

/-!
# Duality of flag bundles by annihilators

Let `E` be a finite locally free sheaf on a scheme `X`, with dual `E^∨`, and let `q q' : Fin n → ℕ`
be lists of quotient ranks that are complementary in reverse order: `E` has rank `q i.rev + q' i`
everywhere, for every `i`. This file constructs the isomorphism of flag bundles
`E.flagBundle q ≅ E^∨.flagBundle q'` over `X` that sends a flag to the flag of its annihilators,
taken in reverse order.

On points, a flag in `E` over `g : T ⟶ X` is a nested family of quotients `g^* E ⟶ Q i` with
kernels `K 0 ≤ K 1 ≤ ⋯`. Restriction of functionals gives quotients `g^* E^∨ ⟶ (K i)^∨`, whose
kernels are the annihilators of the `K i`. These decrease with `i`, so they form a flag in `E^∨`
once the order is reversed: its `i`th member is `g^* E^∨ ⟶ (K i.rev)^∨`. On each step the
isomorphism is the duality of relative Grassmannians
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.grassmannianDualIso`, and its inverse is the
same construction for `E^∨` followed by `E ≅ E^∨∨`.

Over an affine base, the flag scheme of a finite projective module carries the analogous
isomorphism `TauCeti.AlgebraicGeometry.flagSchemeDualIso`, which uses the same indexing.

## Main definitions

In the namespace `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`:

* `flagBundleDualIso E h`: the isomorphism `E.flagBundle q ≅ E^∨.flagBundle q'`.
* `flagBundleDualIsoHomFlagQuotientIso E h i`, `flagBundleDualIsoInvFlagQuotientIso E h i`: the
  tautological quotients under the isomorphism and its inverse.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_pullbackDualMap_grassmannianClassifiedKernelι_comp_eq`: the
  duals of the kernels of a flag are nested in the opposite order.

In the namespace `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`:

* `flagBundleDualIso_hom_flagBundleπ`, `flagBundleDualIso_inv_flagBundleπ`: on the `i`th step of
  the dual flag, the isomorphism is the duality of Grassmannians applied to step `i.rev`, and on
  the `i`th step of the flag, its inverse is the inverse duality applied to step `i.rev`.
* `flagBundleDualIso_inv_eq_hom_comp_flagBundleComap`: the inverse is the isomorphism for `E^∨`
  followed by the morphism induced by `E ≅ E^∨∨`.
* `comp_flagBundleDualIso_hom_eq_flagBundleClassifyingHom`,
  `comp_flagBundleDualIso_inv_eq_flagBundleClassifyingHom`: a morphism to the flag bundle followed
  by the isomorphism (or its inverse) classifies the duals of the kernels of its quotients, in
  reverse order.
* `flagBundleDualIsoHomFlagQuotientIso`: the pullback along the isomorphism of the `i`th
  tautological quotient of `E^∨` is the dual of the tautological kernel of step `i.rev` of `E`;
  `flagBundleDualIsoInvFlagQuotientIso` is the same statement for the inverse, with `E` and `E^∨`
  exchanged.
* `flagBundleClassifyingHom_comp_flagBundleDualIso_hom`,
  `flagBundleClassifyingHom_comp_flagBundleDualIso_inv`: duality on points, for nested families of
  short exact sequences.
* `flagBundleForget_comp_flagBundleDualIso_hom`: keeping the steps `e` of a flag corresponds to
  keeping the steps `Fin.rev ∘ e ∘ Fin.rev` of its dual flag.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.9.1 to
  9.9.3 for the flag functor, and 9.7.1 for the duality of Grassmannians of vector spaces.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace AlgebraicGeometry.Scheme

variable {X T : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent] {g : T ⟶ X} {n : ℕ}
  {q : Fin n → ℕ}

/-- **The duals of the kernels of a flag are nested in the opposite order.** Let
`F : T ⟶ M.flagBundle q` lie over `g`, and let `K i` be the kernel of the quotient of `g^* M`
classified by the `i`th step of `F`. For `j ≤ i`, restriction of functionals to `K j` factors
through restriction to `K i`. -/
theorem Hom.exists_pullbackDualMap_grassmannianClassifiedKernelι_comp_eq
    (F : T ⟶ M.flagBundle q) (hF : F ≫ M.flagBundleToBase q = g) {i j : Fin n} (h : j ≤ i) :
    ∃ r, (g.grassmannianClassifiedKernelι (F ≫ M.flagBundleπ q i)
        (Modules.comp_flagBundleπ_toBase hF i)).pullbackDualMap ≫ r =
      (g.grassmannianClassifiedKernelι (F ≫ M.flagBundleπ q j)
        (Modules.comp_flagBundleπ_toBase hF j)).pullbackDualMap :=
  Modules.Hom.exists_pullbackDualMap_comp_eq_of_exists_comp_eq
    (g.grassmannianClassifiedKernelι_grassmannianClassifiedQuotientπ _ _)
    (g.shortExact_grassmannianClassifiedKernel _ _).exact
    (g.exists_grassmannianClassifiedQuotientπ_comp_eq F hF h)

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {X T : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) {n : ℕ} {q q' : Fin n → ℕ}

variable {E} in
/-- If `E` has rank `q i.rev + q' i` for every `i`, then `E^∨` has rank `q' i.rev + q i`: the
rank condition of the duality for `E^∨`, with the roles of `q` and `q'` exchanged. -/
theorem rank_dual_eq_rev_add (h : ∀ i x, E.rank x = q i.rev + q' i) (i : Fin n) (x : X) :
    E.dual.rank x = q' i.rev + q i :=
  rank_dual_apply_eq_add (by simpa only [Fin.rev_rev] using h i.rev x)

variable (h : ∀ i x, E.rank x = q i.rev + q' i)

/-- The morphism `E.flagBundle q ⟶ E^∨.flagBundle q'` classifying the duals of the universal
kernels, in reverse order. -/
private def flagBundleDualHom : E.obj.flagBundle q ⟶ E.dual.obj.flagBundle q' :=
  flagBundleClassifyingHom (g := E.obj.flagBundleToBase q)
    (Q := fun i ↦ (E.grassmannianClassifiedSubbundle _ _
      (comp_flagBundleπ_toBase (Category.id_comp _) i.rev)).dual)
    (fun i ↦ ((E.obj.flagBundleToBase q).grassmannianClassifiedKernelι _
      (comp_flagBundleπ_toBase (Category.id_comp _) i.rev)).pullbackDualMap)
    (fun i _ ↦ E.rank_dual_grassmannianClassifiedSubbundle _ _ _ (h i _))
    fun _ _ hij ↦ Scheme.Hom.exists_pullbackDualMap_grassmannianClassifiedKernelι_comp_eq
      (g := E.obj.flagBundleToBase q) (𝟙 _) (Category.id_comp _) (Fin.rev_le_rev.mpr hij)

@[reassoc]
private theorem flagBundleDualHom_toBase :
    E.flagBundleDualHom h ≫ E.dual.obj.flagBundleToBase q' = E.obj.flagBundleToBase q :=
  flagBundleClassifyingHom_toBase _ _ _

@[reassoc]
private theorem flagBundleDualHom_flagBundleπ (i : Fin n) :
    E.flagBundleDualHom h ≫ E.dual.obj.flagBundleπ q' i =
      E.obj.flagBundleπ q i.rev ≫ (E.grassmannianDualIso (h i)).hom := by
  rw [flagBundleDualHom, flagBundleClassifyingHom_flagBundleπ,
    ← E.comp_grassmannianDualIso_hom_eq_grassmannianClassifyingHom (h i), Category.id_comp]

/-- The morphism `E^∨.flagBundle q' ⟶ E.flagBundle q`: the duality for `E^∨`, followed by the
morphism induced by `E ≅ E^∨∨`. -/
private def flagBundleDualInv : E.dual.obj.flagBundle q' ⟶ E.obj.flagBundle q :=
  E.dual.flagBundleDualHom (rank_dual_eq_rev_add h) ≫
    Scheme.Modules.Hom.flagBundleComap (E := E.dual.dual.obj) (doubleDualMap E.obj) q

@[reassoc]
private theorem flagBundleDualInv_toBase :
    E.flagBundleDualInv h ≫ E.obj.flagBundleToBase q = E.dual.obj.flagBundleToBase q' := by
  rw [flagBundleDualInv, Category.assoc, Scheme.Modules.Hom.flagBundleComap_toBase,
    flagBundleDualHom_toBase]

@[reassoc]
private theorem flagBundleDualInv_flagBundleπ (i : Fin n) :
    E.flagBundleDualInv h ≫ E.obj.flagBundleπ q i.rev =
      E.dual.obj.flagBundleπ q' i ≫ (E.grassmannianDualIso (h i)).inv := by
  rw [flagBundleDualInv, Category.assoc, Scheme.Modules.Hom.flagBundleComap_flagBundleπ,
    flagBundleDualHom_flagBundleπ_assoc, grassmannianDualIso_inv_eq_hom_comp_grassmannianComap]
  -- the two sides differ only by `i.rev.rev = i`
  have key (j : Fin n) (hj : j = i) (h₁ : ∀ x, E.dual.rank x = q' j + q i.rev)
      (h₂ : ∀ x, E.dual.rank x = q' i + q i.rev) :
      E.dual.obj.flagBundleπ q' j ≫ (E.dual.grassmannianDualIso h₁).hom =
        E.dual.obj.flagBundleπ q' i ≫ (E.dual.grassmannianDualIso h₂).hom := by
    subst hj
    rfl
  rw [reassoc_of% key i.rev.rev (Fin.rev_rev i)]

private theorem flagBundleDualHom_comp_flagBundleDualInv :
    E.flagBundleDualHom h ≫ E.flagBundleDualInv h = 𝟙 _ := by
  refine flagBundle_hom_ext_of_flagBundleπ (by
    rw [Category.assoc, flagBundleDualInv_toBase, flagBundleDualHom_toBase, Category.id_comp])
    fun i ↦ ?_
  -- every step is of the form `j.rev`
  obtain ⟨j, rfl⟩ := Fin.revPerm.surjective i
  rw [Fin.revPerm_apply, Category.assoc, flagBundleDualInv_flagBundleπ,
    flagBundleDualHom_flagBundleπ_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]

private theorem flagBundleDualInv_comp_flagBundleDualHom :
    E.flagBundleDualInv h ≫ E.flagBundleDualHom h = 𝟙 _ := by
  refine flagBundle_hom_ext_of_flagBundleπ (by
    rw [Category.assoc, flagBundleDualHom_toBase, flagBundleDualInv_toBase, Category.id_comp])
    fun i ↦ ?_
  rw [Category.assoc, flagBundleDualHom_flagBundleπ, flagBundleDualInv_flagBundleπ_assoc,
    Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- **Duality of flag bundles.** For a finite locally free sheaf `E` of rank `q i.rev + q' i` for
every `i`, the isomorphism `E.flagBundle q ≅ E^∨.flagBundle q'` over `X` that sends a flag of
quotients of `E` with kernels `K i` to the flag whose `i`th quotient is the dual `(K i.rev)^∨`,
that is, to the annihilators of the `K i` in reverse order. -/
def flagBundleDualIso : E.obj.flagBundle q ≅ E.dual.obj.flagBundle q' where
  hom := E.flagBundleDualHom h
  inv := E.flagBundleDualInv h
  hom_inv_id := E.flagBundleDualHom_comp_flagBundleDualInv h
  inv_hom_id := E.flagBundleDualInv_comp_flagBundleDualHom h

-- `simp↓`, because `dual_obj` rewrites the subterm `E.dual.obj` of the left side.
/-- The duality of flag bundles is a morphism over `X`. -/
@[reassoc (attr := simp↓)]
theorem flagBundleDualIso_hom_toBase :
    (E.flagBundleDualIso h).hom ≫ E.dual.obj.flagBundleToBase q' = E.obj.flagBundleToBase q :=
  E.flagBundleDualHom_toBase h

/-- The inverse of the duality of flag bundles is a morphism over `X`. -/
@[reassoc (attr := simp)]
theorem flagBundleDualIso_inv_toBase :
    (E.flagBundleDualIso h).inv ≫ E.obj.flagBundleToBase q = E.dual.obj.flagBundleToBase q' :=
  E.flagBundleDualInv_toBase h

-- `simp↓`, because `dual_obj` rewrites the subterm `E.dual.obj` of the left side.
/-- **The duality of flag bundles on steps.** The `i`th step of the dual flag is the image of step
`i.rev` of the flag under the duality of Grassmannians `G(q i.rev, E) ≅ G(q' i, E^∨)`. -/
@[reassoc (attr := simp↓)]
theorem flagBundleDualIso_hom_flagBundleπ (i : Fin n) :
    (E.flagBundleDualIso h).hom ≫ E.dual.obj.flagBundleπ q' i =
      E.obj.flagBundleπ q i.rev ≫ (E.grassmannianDualIso (h i)).hom :=
  E.flagBundleDualHom_flagBundleπ h i

/-- The inverse of the duality of flag bundles recovers step `i` of the flag from step `i.rev` of
the dual flag, by the inverse duality of Grassmannians `G(q i, E) ≅ G(q' i.rev, E^∨)`. -/
@[reassoc (attr := simp)]
theorem flagBundleDualIso_inv_flagBundleπ (i : Fin n) :
    (E.flagBundleDualIso h).inv ≫ E.obj.flagBundleπ q i =
      E.dual.obj.flagBundleπ q' i.rev ≫
        (E.grassmannianDualIso fun x ↦ by simpa only [Fin.rev_rev] using h i.rev x).inv := by
  -- the two sides differ only by `i.rev.rev = i`
  have key (j : Fin n) (hj : j.rev = i) (h₁ : ∀ x, E.rank x = q i + q' j) :
      (E.flagBundleDualIso h).inv ≫ E.obj.flagBundleπ q i =
        E.dual.obj.flagBundleπ q' j ≫ (E.grassmannianDualIso h₁).inv := by
    subst hj
    exact E.flagBundleDualInv_flagBundleπ h j
  exact key _ (Fin.rev_rev i) _

/-- The inverse of the duality for `E` is the duality for `E^∨`, with the roles of `q` and `q'`
exchanged, followed by the morphism `E^∨∨.flagBundle q ⟶ E.flagBundle q` induced by `E ≅ E^∨∨`. -/
theorem flagBundleDualIso_inv_eq_hom_comp_flagBundleComap :
    (E.flagBundleDualIso h).inv =
      (E.dual.flagBundleDualIso (rank_dual_eq_rev_add h)).hom ≫
        Scheme.Modules.Hom.flagBundleComap (E := E.dual.dual.obj) (doubleDualMap E.obj) q :=
  (rfl)

/-- **Duality on classified flags.** Let `F : T ⟶ E.flagBundle q` be a morphism over
`g : T ⟶ X`. Then `F` followed by the duality classifies the family whose `i`th member is the
restriction of functionals `g^* E^∨ ⟶ K^∨` to the kernel `K` of the quotient of `g^* E` classified
by step `i.rev` of `F`. For `F = 𝟙`, this describes the duality itself. -/
theorem comp_flagBundleDualIso_hom_eq_flagBundleClassifyingHom {g : T ⟶ X}
    (F : T ⟶ E.obj.flagBundle q) (hF : F ≫ E.obj.flagBundleToBase q = g) :
    F ≫ (E.flagBundleDualIso h).hom =
      flagBundleClassifyingHom (g := g)
        (Q := fun i ↦ (E.grassmannianClassifiedSubbundle g _
          (comp_flagBundleπ_toBase hF i.rev)).dual)
        (fun i ↦ (g.grassmannianClassifiedKernelι _
          (comp_flagBundleπ_toBase hF i.rev)).pullbackDualMap)
        (fun i x ↦ E.rank_dual_grassmannianClassifiedSubbundle _ _ _ (h i (g x)))
        fun _ _ hij ↦ g.exists_pullbackDualMap_grassmannianClassifiedKernelι_comp_eq F hF
          (Fin.rev_le_rev.mpr hij) := by
  refine (eq_flagBundleClassifyingHom_iff _ _ _ _ (by
    rw [Category.assoc, flagBundleDualIso_hom_toBase, hF])).mpr fun i ↦ ?_
  rw [Category.assoc, flagBundleDualIso_hom_flagBundleπ, ← Category.assoc,
    E.comp_grassmannianDualIso_hom_eq_grassmannianClassifyingHom (h i) _
      (comp_flagBundleπ_toBase hF i.rev)]

/-- Let `F : T ⟶ E^∨.flagBundle q'` be a morphism over `g : T ⟶ X`. Then `F` followed by the
inverse of the duality classifies the family whose `i`th member is `g^* E ≅ g^* E^∨∨ ⟶ L^∨`, for
the kernel `L` of the quotient of `g^* E^∨` classified by step `i.rev` of `F`; this map evaluates
the functionals in `L`. -/
theorem comp_flagBundleDualIso_inv_eq_flagBundleClassifyingHom {g : T ⟶ X}
    (F : T ⟶ E.dual.obj.flagBundle q') (hF : F ≫ E.dual.obj.flagBundleToBase q' = g) :
    F ≫ (E.flagBundleDualIso h).inv =
      flagBundleClassifyingHom (g := g)
        (Q := fun i ↦ (E.dual.grassmannianClassifiedSubbundle g _
          (comp_flagBundleπ_toBase hF i.rev)).dual)
        (fun i ↦ (Scheme.Modules.pullback g).map (doubleDualMap E.obj) ≫
          (g.grassmannianClassifiedKernelι _ (comp_flagBundleπ_toBase hF i.rev)).pullbackDualMap)
        (fun i x ↦ E.dual.rank_dual_grassmannianClassifiedSubbundle _ _ _
          (rank_dual_eq_rev_add h i (g x)))
        fun _ _ hij ↦ (g.exists_pullbackDualMap_grassmannianClassifiedKernelι_comp_eq F hF
          (Fin.rev_le_rev.mpr hij)).imp fun r hr ↦ by rw [Category.assoc, hr] := by
  refine (eq_flagBundleClassifyingHom_iff _ _ _ _ (by
    rw [Category.assoc, flagBundleDualIso_inv_toBase, hF])).mpr fun i ↦ ?_
  rw [Category.assoc, flagBundleDualIso_inv_flagBundleπ, ← Category.assoc,
    E.comp_grassmannianDualIso_inv_eq_grassmannianClassifyingHom _ _
      (comp_flagBundleπ_toBase hF i.rev)]

/-- The `i`th step of the dual flag classifies the restriction of functionals from the pullback of
`E^∨` to the dual of the universal kernel of step `i.rev`. -/
private theorem flagBundleDualIso_hom_flagBundleπ_eq_grassmannianClassifyingHom (i : Fin n) :
    (E.flagBundleDualIso h).hom ≫ E.dual.obj.flagBundleπ q' i =
      ((E.obj.flagBundleToBase q).grassmannianClassifiedKernelι (E.obj.flagBundleπ q i.rev)
        (E.obj.flagBundleπ_toBase q i.rev)).pullbackDualMap.grassmannianClassifyingHom
        (Q := (E.grassmannianClassifiedSubbundle _ _ (E.obj.flagBundleπ_toBase q i.rev)).dual)
        fun _ ↦ E.rank_dual_grassmannianClassifiedSubbundle _ _ _ (h i _) := by
  rw [flagBundleDualIso_hom_flagBundleπ,
    E.comp_grassmannianDualIso_hom_eq_grassmannianClassifyingHom (h i)]

/-- **Tautological quotients under duality.** The pullback along the duality of the `i`th
tautological quotient of `E^∨` is the dual of the kernel of the tautological quotient of `E` of
step `i.rev`, compatibly with the maps from the pullback of `E^∨`
(`pullback_map_flagQuotientπ_flagBundleDualIsoHomFlagQuotientIso_hom`). -/
def flagBundleDualIsoHomFlagQuotientIso (i : Fin n) :
    (Scheme.Modules.pullback (E.flagBundleDualIso h).hom).obj
        (E.dual.obj.flagQuotient q' i).obj ≅
      (E.grassmannianClassifiedSubbundle (E.obj.flagBundleToBase q) (E.obj.flagBundleπ q i.rev)
        (E.obj.flagBundleπ_toBase q i.rev)).dual.obj :=
  (Scheme.Hom.grassmannianClassifiedQuotientPullbackIso (h := (E.flagBundleDualIso h).hom)
    (hg := E.flagBundleDualIso_hom_toBase h) (f := E.dual.obj.flagBundleπ q' i)
    (hf := E.dual.obj.flagBundleπ_toBase q' i)
    (hf' := comp_flagBundleπ_toBase (E.flagBundleDualIso_hom_toBase h) i) (hff := rfl)).symm ≪≫
    Scheme.Modules.Hom.grassmannianClassifiedQuotientIsoOfEq _ _ _ _
      (E.flagBundleDualIso_hom_flagBundleπ_eq_grassmannianClassifyingHom h i)

-- `simp↓`, because `dual_obj` would first rewrite `E.dual.obj` inside the left side.
/-- Under the isomorphism of the pulled-back `i`th tautological quotient of `E^∨` with the dual of
the `i.rev`th tautological kernel of `E`, the pullback of the tautological projection is
restriction of functionals. -/
@[reassoc (attr := simp↓)]
theorem pullback_map_flagQuotientπ_flagBundleDualIsoHomFlagQuotientIso_hom (i : Fin n) :
    (Scheme.Modules.pullbackCongr (E.flagBundleDualIso_hom_toBase h).symm).hom.app E.dual.obj ≫
      (Scheme.Modules.pullbackComp (E.flagBundleDualIso h).hom
        (E.dual.obj.flagBundleToBase q')).inv.app E.dual.obj ≫
        (Scheme.Modules.pullback (E.flagBundleDualIso h).hom).map
          (E.dual.obj.flagQuotientπ q' i) ≫
          (E.flagBundleDualIsoHomFlagQuotientIso h i).hom =
      ((E.obj.flagBundleToBase q).grassmannianClassifiedKernelι (E.obj.flagBundleπ q i.rev)
        (E.obj.flagBundleπ_toBase q i.rev)).pullbackDualMap := by
  rw [flagBundleDualIsoHomFlagQuotientIso, Iso.trans_hom, Iso.symm_hom,
    ← Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom_assoc
      (hg := E.flagBundleDualIso_hom_toBase h)
      (hf' := comp_flagBundleπ_toBase (E.flagBundleDualIso_hom_toBase h) i) (hff := rfl),
    Iso.hom_inv_id_assoc,
    Scheme.Modules.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom]

/-- Step `i` of the flag recovered by the inverse of the duality classifies `E ≅ E^∨∨` followed by
restriction of functionals to the dual of the universal kernel of step `i.rev` of `E^∨`. -/
private theorem flagBundleDualIso_inv_flagBundleπ_eq_grassmannianClassifyingHom (i : Fin n) :
    (E.flagBundleDualIso h).inv ≫ E.obj.flagBundleπ q i =
      ((Scheme.Modules.pullback (E.dual.obj.flagBundleToBase q')).map (doubleDualMap E.obj) ≫
        ((E.dual.obj.flagBundleToBase q').grassmannianClassifiedKernelι
          (E.dual.obj.flagBundleπ q' i.rev)
          (E.dual.obj.flagBundleπ_toBase q' i.rev)).pullbackDualMap).grassmannianClassifyingHom
        (Q := (E.dual.grassmannianClassifiedSubbundle _ _
          (E.dual.obj.flagBundleπ_toBase q' i.rev)).dual)
        fun _ ↦ E.dual.rank_dual_grassmannianClassifiedSubbundle _ _ _
          (rank_dual_eq_rev_add h i _) := by
  rw [flagBundleDualIso_inv_flagBundleπ,
    E.comp_grassmannianDualIso_inv_eq_grassmannianClassifyingHom]

/-- The pullback along the inverse of the duality of the `i`th tautological quotient of `E` is the
dual of the kernel of the tautological quotient of `E^∨` of step `i.rev`, compatibly with the maps
from the pullback of `E`
(`pullback_map_flagQuotientπ_flagBundleDualIsoInvFlagQuotientIso_hom`). -/
def flagBundleDualIsoInvFlagQuotientIso (i : Fin n) :
    (Scheme.Modules.pullback (E.flagBundleDualIso h).inv).obj (E.obj.flagQuotient q i).obj ≅
      (E.dual.grassmannianClassifiedSubbundle (E.dual.obj.flagBundleToBase q')
        (E.dual.obj.flagBundleπ q' i.rev) (E.dual.obj.flagBundleπ_toBase q' i.rev)).dual.obj :=
  (Scheme.Hom.grassmannianClassifiedQuotientPullbackIso (h := (E.flagBundleDualIso h).inv)
    (hg := E.flagBundleDualIso_inv_toBase h) (f := E.obj.flagBundleπ q i)
    (hf := E.obj.flagBundleπ_toBase q i)
    (hf' := comp_flagBundleπ_toBase (E.flagBundleDualIso_inv_toBase h) i) (hff := rfl)).symm ≪≫
    Scheme.Modules.Hom.grassmannianClassifiedQuotientIsoOfEq _ _ _ _
      (E.flagBundleDualIso_inv_flagBundleπ_eq_grassmannianClassifyingHom h i)

-- `simp↓`, because `dual_obj` would first rewrite `E.dual.obj` inside the left side.
/-- Under the isomorphism of the pulled-back `i`th tautological quotient of `E` with the dual of
the `i.rev`th tautological kernel of `E^∨`, the pullback of the tautological projection is
`E ≅ E^∨∨` followed by restriction of functionals on `E^∨`. -/
@[reassoc (attr := simp↓)]
theorem pullback_map_flagQuotientπ_flagBundleDualIsoInvFlagQuotientIso_hom (i : Fin n) :
    (Scheme.Modules.pullbackCongr (E.flagBundleDualIso_inv_toBase h).symm).hom.app E.obj ≫
      (Scheme.Modules.pullbackComp (E.flagBundleDualIso h).inv
        (E.obj.flagBundleToBase q)).inv.app E.obj ≫
        (Scheme.Modules.pullback (E.flagBundleDualIso h).inv).map
          (E.obj.flagQuotientπ q i) ≫
          (E.flagBundleDualIsoInvFlagQuotientIso h i).hom =
      (Scheme.Modules.pullback (E.dual.obj.flagBundleToBase q')).map (doubleDualMap E.obj) ≫
        ((E.dual.obj.flagBundleToBase q').grassmannianClassifiedKernelι
          (E.dual.obj.flagBundleπ q' i.rev)
          (E.dual.obj.flagBundleπ_toBase q' i.rev)).pullbackDualMap := by
  rw [flagBundleDualIsoInvFlagQuotientIso, Iso.trans_hom, Iso.symm_hom,
    ← Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom_assoc
      (hg := E.flagBundleDualIso_inv_toBase h)
      (hf' := comp_flagBundleπ_toBase (E.flagBundleDualIso_inv_toBase h) i) (hff := rfl),
    Iso.hom_inv_id_assoc,
    Scheme.Modules.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom]

variable {g : T ⟶ X}

/-- **Duality on points.** Let `0 → K i → g^* E → Q i → 0` be short exact sequences of finite
locally free sheaves on `T`, with `Q i` of rank `q i` and `g^* E ⟶ Q j` factoring through
`g^* E ⟶ Q i` for `i ≤ j`. The duality sends the flag classifying the quotients `Q i` to the flag
classifying the restrictions of functionals `g^* E^∨ ⟶ (K i.rev)^∨`. -/
theorem flagBundleClassifyingHom_comp_flagBundleDualIso_hom
    {K Q : Fin n → FiniteLocallyFreeSheaf T}
    {ι : ∀ i, (K i).obj ⟶ (Scheme.Modules.pullback g).obj E.obj}
    {p : ∀ i, (Scheme.Modules.pullback g).obj E.obj ⟶ (Q i).obj} {w : ∀ i, ι i ≫ p i = 0}
    (hS : ∀ i, (ShortComplex.mk (ι i) (p i) (w i)).ShortExact) (hq : ∀ i x, (Q i).rank x = q i)
    (hp : ∀ i j, i ≤ j → ∃ r, p i ≫ r = p j) :
    haveI (i : Fin n) : Epi (p i) := (hS i).epi_g
    haveI (i : Fin n) : Epi (ι i).pullbackDualMap :=
      (hS i).epi_pullbackDualMap E.property (Q i).property
    flagBundleClassifyingHom p hq hp ≫ (E.flagBundleDualIso h).hom =
      flagBundleClassifyingHom (Q := fun i ↦ (K i.rev).dual) (fun i ↦ (ι i.rev).pullbackDualMap)
        (fun i x ↦ rank_dual_apply_of_shortExact_pullback (hS i.rev) (h i (g x)) (hq i.rev x))
        fun a _ hab ↦ haveI := (hS a.rev).mono_f
          Scheme.Modules.Hom.exists_pullbackDualMap_comp_eq_of_exists_comp_eq
            (w _) (hS a.rev).exact (hp _ _ (Fin.rev_le_rev.mpr hab)) := by
  have (i : Fin n) : Epi (p i) := (hS i).epi_g
  have (i : Fin n) : Epi (ι i).pullbackDualMap :=
    (hS i).epi_pullbackDualMap E.property (Q i).property
  refine (eq_flagBundleClassifyingHom_iff _ _ _ _ (by
    rw [Category.assoc, flagBundleDualIso_hom_toBase, flagBundleClassifyingHom_toBase])).mpr
    fun i ↦ ?_
  rw [Category.assoc, flagBundleDualIso_hom_flagBundleπ, flagBundleClassifyingHom_flagBundleπ_assoc,
    E.grassmannianClassifyingHom_comp_grassmannianDualIso_hom (h i) (hS i.rev) (hq i.rev)]

/-- Let `0 → L i → g^* E^∨ → P i → 0` be short exact sequences of finite locally free sheaves on
`T`, with `P i` of rank `q' i` and `g^* E^∨ ⟶ P j` factoring through `g^* E^∨ ⟶ P i` for `i ≤ j`.
The inverse of the duality sends the flag classifying the quotients `P i` to the flag classifying
the maps `g^* E ≅ g^* E^∨∨ ⟶ (L i.rev)^∨`, which evaluate the functionals in `L i.rev`. -/
theorem flagBundleClassifyingHom_comp_flagBundleDualIso_inv
    {L P : Fin n → FiniteLocallyFreeSheaf T}
    {ι : ∀ i, (L i).obj ⟶ (Scheme.Modules.pullback g).obj E.dual.obj}
    {p : ∀ i, (Scheme.Modules.pullback g).obj E.dual.obj ⟶ (P i).obj} {w : ∀ i, ι i ≫ p i = 0}
    (hS : ∀ i, (ShortComplex.mk (ι i) (p i) (w i)).ShortExact) (hq' : ∀ i x, (P i).rank x = q' i)
    (hp : ∀ i j, i ≤ j → ∃ r, p i ≫ r = p j) :
    haveI (i : Fin n) : Epi (p i) := (hS i).epi_g
    haveI (i : Fin n) : Epi ((Scheme.Modules.pullback g).map (doubleDualMap E.obj) ≫
        (ι i).pullbackDualMap) :=
      haveI := (hS i).epi_pullbackDualMap E.dual.property (P i).property
      epi_comp _ _
    flagBundleClassifyingHom p hq' hp ≫ (E.flagBundleDualIso h).inv =
      flagBundleClassifyingHom (Q := fun i ↦ (L i.rev).dual)
        (fun i ↦ (Scheme.Modules.pullback g).map (doubleDualMap E.obj) ≫
          (ι i.rev).pullbackDualMap)
        (fun i x ↦ rank_dual_apply_of_shortExact_pullback (hS i.rev)
          (rank_dual_eq_rev_add h i (g x)) (hq' i.rev x))
        fun a _ hab ↦ haveI := (hS a.rev).mono_f
          (Scheme.Modules.Hom.exists_pullbackDualMap_comp_eq_of_exists_comp_eq
            (w _) (hS a.rev).exact (hp _ _ (Fin.rev_le_rev.mpr hab))).imp fun r hr ↦ by
              rw [Category.assoc, hr] := by
  have (i : Fin n) : Epi (p i) := (hS i).epi_g
  have (i : Fin n) : Epi ((Scheme.Modules.pullback g).map (doubleDualMap E.obj) ≫
      (ι i).pullbackDualMap) :=
    haveI := (hS i).epi_pullbackDualMap E.dual.property (P i).property
    epi_comp _ _
  refine (eq_flagBundleClassifyingHom_iff _ _ _ _ (by
    rw [Category.assoc, flagBundleDualIso_inv_toBase, flagBundleClassifyingHom_toBase])).mpr
    fun i ↦ ?_
  rw [Category.assoc, flagBundleDualIso_inv_flagBundleπ, flagBundleClassifyingHom_flagBundleπ_assoc,
    E.grassmannianClassifyingHom_comp_grassmannianDualIso_inv _ (hS i.rev) (hq' i.rev)]

/-- **Duality and forgetting steps.** Under the duality of flag bundles, keeping the steps `e` of a
flag in `E` corresponds to keeping the steps `Fin.rev ∘ e ∘ Fin.rev` of its dual flag in `E^∨`. -/
@[reassoc]
theorem flagBundleForget_comp_flagBundleDualIso_hom {m : ℕ} {e : Fin m → Fin n}
    (he : Monotone e) :
    E.obj.flagBundleForget q he ≫
      (E.flagBundleDualIso (q := q ∘ e) (q' := q' ∘ Fin.rev ∘ e ∘ Fin.rev)
        fun i x ↦ by simpa only [Function.comp_apply, Fin.rev_rev] using h (e i.rev).rev x).hom =
      (E.flagBundleDualIso h).hom ≫
        E.dual.obj.flagBundleForget q' (Fin.rev_anti.comp (he.comp_antitone Fin.rev_anti)) := by
  refine flagBundle_hom_ext_of_flagBundleπ (by
    rw [Category.assoc, Category.assoc, flagBundleDualIso_hom_toBase, flagBundleForget_toBase,
      flagBundleForget_toBase, flagBundleDualIso_hom_toBase]) fun i ↦ ?_
  rw [Category.assoc, Category.assoc, flagBundleDualIso_hom_flagBundleπ,
    flagBundleForget_flagBundleπ_assoc, flagBundleForget_flagBundleπ,
    flagBundleDualIso_hom_flagBundleπ]
  -- the two sides differ only by `(e i.rev).rev.rev = e i.rev`
  have key (j k : Fin n) (hjk : j = k.rev) (h₁ : ∀ x, E.rank x = q j + q' k) :
      E.obj.flagBundleπ q j ≫ (E.grassmannianDualIso h₁).hom =
        E.obj.flagBundleπ q k.rev ≫ (E.grassmannianDualIso (h k)).hom := by
    subst hjk
    rfl
  exact key (e i.rev) (e i.rev).rev (Fin.rev_rev _).symm _

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
