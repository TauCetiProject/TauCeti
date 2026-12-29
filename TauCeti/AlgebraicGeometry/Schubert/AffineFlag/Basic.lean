/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.RingTheory.Grassmannian.Incidence

import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.PointIdeals
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-!
# Flag and transition incidence over an affine base

For an `R`-module `M` and a list of quotient ranks `q`, take the product over
`Spec R` of the Grassmannians of quotients of `M` of ranks `q i`. On an affine
test scheme `Spec A`, its points are families of submodules `N i` of `A ⊗[R] M`
with finite projective quotients of the prescribed ranks
(`TauCeti.AlgebraicGeometry.flagGrassmannianProductHomEquiv`). The ambient product has a lift
and projectionwise extensionality for arbitrary test schemes over `Spec R`, in addition to its
affine-point classification.

A *family of transitions* is a family of endomorphisms `α a` of `M`, indexed by `a : ι`, each
with a source index `s a` and a target index `t a` in `Fin n`. The transition scheme is the
closed subscheme of the ambient product over which every transition is compatible with the
family, `α a (N (s a)) ⊆ N (t a)` for the base change of `α a` to `A`; its points are classified
over arbitrary, possibly nonreduced, test algebras. The equations are the incidence ideals
`Module.Grassmannian.mapIncidenceLocus`: the content of the image of `N (s a)` under `α a` in the
finite projective quotient by `N (t a)`. Their formation commutes with base change, so they glue
to an ideal sheaf on the product.

When `M` is free of rank `h`, this is the shape of the lattice-chain models of Rapoport and Zink:
after choosing bases of the lattices `Λ₀ ⊋ Λ₁ ⊋ ⋯` of a periodic lattice chain, every lattice is
identified with `M`, and the inclusions `Λ_{i+1} ⊆ Λ_i`, together with the periodicity map
`π Λ₀ ⊆ Λ_{r-1}`, become endomorphisms of `M`.

The flag scheme is the transition scheme of the identity transitions from the `i`th to the `j`th
step for `i < j`. Its incidence ideal is the sum of the content ideals of
`N i → (A ⊗[R] M) ⧸ N j` for `i < j`, so it classifies nested families over arbitrary test
algebras. For finite projective `M` of constant rank `d`, the submodule ranks of such
flags are `d - q i`. Using quotient ranks lets the construction work for any
ambient module and includes the empty list.

The ideal sheaf identity `flagIncidence_eq_transitionIncidence_succ` is adapted from
Richard Eager's `ArithmeticFlags.flagIncidence_eq_adjacent` in his unpublished
Grassmannians formalization.

## Main definitions

* `TauCeti.AlgebraicGeometry.flagGrassmannianProduct`: the product of the Grassmannians.
  `TauCeti.AlgebraicGeometry.flagGrassmannianProductIsLimit` is its universal property.
* `TauCeti.AlgebraicGeometry.transitionIncidence`, `TauCeti.AlgebraicGeometry.transitionScheme`:
  the ideal sheaf cut out by the transition conditions and its closed subscheme.
* `TauCeti.AlgebraicGeometry.flagIncidence`, `TauCeti.AlgebraicGeometry.flagScheme`: the flag
  incidence ideal sheaf and the flag scheme.
  `TauCeti.AlgebraicGeometry.flagSchemeIsoTransitionScheme` identifies it with the transition
  scheme of the identity transitions.
* `TauCeti.AlgebraicGeometry.GrassmannianFlag`: flags of Grassmannian points of an arbitrary
  module, that is, nested kernels whose finite projective quotients have prescribed ranks.
* `TauCeti.AlgebraicGeometry.GrassmannianFlag.restrict`: select the steps indexed by a monotone
  map, allowing repetitions.

## Main results

* `TauCeti.AlgebraicGeometry.flagIncidence_eq_transitionIncidence_succ`: on a nonempty
  list, consecutive identity transitions define the same ideal sheaf as all pairs `i < j`.
* `TauCeti.AlgebraicGeometry.transitionSchemeHomEquiv`: affine points of the transition scheme
  are families of Grassmannian points compatible with every transition.
* `TauCeti.AlgebraicGeometry.ker_genericFiberι_comp_transitionSchemeι`: a flat transition scheme is
  the schematic closure of its generic fibre in the product of the Grassmannians.
* `TauCeti.AlgebraicGeometry.isIso_transitionSchemeι_left_of_eq_smul_one`: transitions that are
  scalar self-maps impose no condition.
* `TauCeti.AlgebraicGeometry.flagSchemeHomEquiv`: affine points of the flag scheme are nested
  families of Grassmannian points.
* `TauCeti.AlgebraicGeometry.flagSchemeπ_comp_eqToHom`: two steps of a flag with the same quotient
  rank coincide.

The flag type, monotonicity, restriction and transport of kernels are adapted from Richard Eager's
`Grassmannians.Refinement.Steps`, `Grassmannians.Refinement.StepsProduct` and
`Grassmannians.Refinement.OrderedGap`.

## References

* M. Brion, *Lectures on the geometry of flag varieties*, §1.2, for the incidence model over the
  complex numbers.
* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique* I (1971), (9.9.3.2),
  for the consecutive incidence equations, with quotient ranks in the opposite order.
* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the coordinate description of the lattice-chain models.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
  {n : ℕ} (q : Fin n → ℕ)

private noncomputable def flagFactors (i : Fin n) : Over (Spec (.of R)) :=
  Over.mk (Module.Grassmannian.toSpec R M (q i))

/-- The product of the Grassmannians of the specified quotient ranks over `Spec R`. -/
noncomputable def flagGrassmannianProduct : Over (Spec (.of R)) :=
  ∏ᶜ flagFactors R M q

/-- The ambient product is the product in `Over (Spec R)` of the Grassmannians
`Module.Grassmannian.toSpec R M (q i)`. -/
theorem flagGrassmannianProduct_def :
    flagGrassmannianProduct R M q =
      ∏ᶜ fun i ↦ Over.mk (Module.Grassmannian.toSpec R M (q i)) := by
  rfl

/-- The projection of the ambient product onto the Grassmannian of the `i`th quotient. -/
noncomputable def flagGrassmannianProductπ (i : Fin n) :
    (flagGrassmannianProduct R M q).left ⟶ Module.Grassmannian.scheme R M (q i) :=
  (Pi.π (flagFactors R M q) i).left

@[reassoc (attr := simp)]
theorem flagGrassmannianProductπ_toSpec (i : Fin n) :
    flagGrassmannianProductπ R M q i ≫ Module.Grassmannian.toSpec R M (q i) =
      (flagGrassmannianProduct R M q).hom :=
  Over.w (Pi.π (flagFactors R M q) i)

/-- A family of morphisms to the Grassmannians over `Spec R` induces a morphism to
their product, for any test scheme over `Spec R`. -/
noncomputable def flagGrassmannianProductLift {X : Over (Spec (.of R))}
    (f : ∀ i, X.left ⟶ Module.Grassmannian.scheme R M (q i))
    (hf : ∀ i, f i ≫ Module.Grassmannian.toSpec R M (q i) = X.hom) :
    X ⟶ flagGrassmannianProduct R M q :=
  Pi.lift fun i ↦ Over.homMk (f i) (hf i)

/-- The lift to the ambient product has the prescribed Grassmannian projections. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductLift_π {X : Over (Spec (.of R))}
    (f : ∀ i, X.left ⟶ Module.Grassmannian.scheme R M (q i))
    (hf : ∀ i, f i ≫ Module.Grassmannian.toSpec R M (q i) = X.hom) (i : Fin n) :
    (flagGrassmannianProductLift R M q f hf).left ≫ flagGrassmannianProductπ R M q i =
      f i :=
  congrArg Over.Hom.left (Pi.lift_comp_π (f := flagFactors R M q)
    (fun j ↦ Over.homMk (f j) (hf j)) i)

/-- Morphisms over `Spec R` to the ambient product are determined by their
Grassmannian projections. This also applies to the empty family. -/
theorem flagGrassmannianProduct_hom_ext {X : Over (Spec (.of R))}
    {f g : X ⟶ flagGrassmannianProduct R M q}
    (h : ∀ i, f.left ≫ flagGrassmannianProductπ R M q i =
      g.left ≫ flagGrassmannianProductπ R M q i) : f = g := by
  apply Pi.hom_ext (f := flagFactors R M q)
  intro i
  exact Over.OverMorphism.ext (h i)

/-- The projections exhibit the ambient product as the product of the Grassmannians in
`Over (Spec R)`. -/
noncomputable def flagGrassmannianProductIsLimit :
    IsLimit (Fan.mk (flagGrassmannianProduct R M q) fun i ↦
      (Over.homMk (flagGrassmannianProductπ R M q i) (flagGrassmannianProductπ_toSpec R M q i) :
        flagGrassmannianProduct R M q ⟶ Over.mk (Module.Grassmannian.toSpec R M (q i)))) :=
  productIsProduct (flagFactors R M q)

variable {R M q}
variable {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

open Module.Grassmannian

private noncomputable abbrev affineOver (A : Type u) [CommRing A] [Algebra R A] :
    Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

private noncomputable def productPointFamily
    (g : affineOver (R := R) A ⟶ flagGrassmannianProduct R M q) (i : Fin n) : G(q i, A ⊗[R] M; A) :=
  (schemeHomEquiv R M (q i) A).symm
    ⟨g.left ≫ flagGrassmannianProductπ R M q i, by simp [Over.w g, affineOver]⟩

private theorem toSchemeHom_productPointFamily
    (g : affineOver (R := R) A ⟶ flagGrassmannianProduct R M q) (i : Fin n) :
    toSchemeHom (productPointFamily g i) = g.left ≫ flagGrassmannianProductπ R M q i :=
  toSchemeHom_schemeHomEquiv_symm_apply _

private noncomputable def productPoint (N : ∀ i, G(q i, A ⊗[R] M; A)) :
    affineOver (R := R) A ⟶ flagGrassmannianProduct R M q :=
  flagGrassmannianProductLift R M q (fun i ↦ toSchemeHom (N i))
    (fun i ↦ toSchemeHom_toSpec (N i))

@[reassoc]
private theorem productPoint_left_π (N : ∀ i, G(q i, A ⊗[R] M; A)) (i : Fin n) :
    (productPoint N).left ≫ flagGrassmannianProductπ R M q i = toSchemeHom (N i) :=
  flagGrassmannianProductLift_π R M q _ _ i

private theorem productPointFamily_productPoint (N : ∀ i, G(q i, A ⊗[R] M; A)) (i : Fin n) :
    productPointFamily (productPoint N) i = N i :=
  toSchemeHom_injective ((toSchemeHom_productPointFamily _ _).trans (productPoint_left_π _ _))

private theorem productPoint_productPointFamily
    (g : affineOver (R := R) A ⟶ flagGrassmannianProduct R M q) :
    productPoint (productPointFamily g) = g := by
  apply flagGrassmannianProduct_hom_ext R M q
  intro i
  exact (productPoint_left_π _ _).trans (toSchemeHom_productPointFamily _ _)

/-- An affine point of the ambient product is a family of Grassmannian points. -/
noncomputable def flagGrassmannianProductHomEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagGrassmannianProduct R M q) ≃
      (∀ i, G(q i, A ⊗[R] M; A)) where
  toFun := productPointFamily
  invFun := productPoint
  left_inv := productPoint_productPointFamily
  right_inv N := funext (productPointFamily_productPoint N)

/-- Each step of the family corresponding to an ambient point is classified by a projection. -/
@[simp]
theorem toSchemeHom_flagGrassmannianProductHomEquiv_apply
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagGrassmannianProduct R M q)
    (i : Fin n) :
    toSchemeHom (flagGrassmannianProductHomEquiv g i) =
      g.left ≫ flagGrassmannianProductπ R M q i :=
  toSchemeHom_productPointFamily g i

/-- The ambient point of a family projects to the morphisms classifying the individual steps. -/
@[reassoc (attr := simp)]
theorem flagGrassmannianProductHomEquiv_symm_apply_π
    (N : ∀ i, G(q i, A ⊗[R] M; A)) (i : Fin n) :
    (flagGrassmannianProductHomEquiv.symm N).left ≫ flagGrassmannianProductπ R M q i =
      toSchemeHom (N i) :=
  productPoint_left_π N i

/-- **Naturality.** Precomposition by an affine algebra map base changes each Grassmannian point
of an affine point of the ambient product. -/
theorem flagGrassmannianProductHomEquiv_apply_of_comp (f : A →ₐ[R] B)
    {g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagGrassmannianProduct R M q}
    {g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ flagGrassmannianProduct R M q}
    (h : Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ g.left = g'.left) (i : Fin n) :
    flagGrassmannianProductHomEquiv g' i = map f (flagGrassmannianProductHomEquiv g i) := by
  apply toSchemeHom_injective
  rw [toSchemeHom_flagGrassmannianProductHomEquiv_apply, toSchemeHom_map,
    toSchemeHom_flagGrassmannianProductHomEquiv_apply, ← Category.assoc, h]

/-! ### Transition schemes -/

variable {ι : Type*} {s t : ι → Fin n} {α : ι → Module.End R M}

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
  rw [AlgHom.toRingHom_eq_coe] at h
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

/-- **A flat transition scheme is the schematic closure of its generic fibre.** Let `K` be an
algebra that contains `R`, for instance the fraction field of a domain `R`. If the transition scheme
is flat over `R`, then the ideal sheaf of the schematic image of its base change to `K` in the
product of the Grassmannians over `R` is the transition incidence. -/
theorem ker_genericFiberι_comp_transitionSchemeι (K : Type u) [CommRing K] [Algebra R K]
    (hRK : Function.Injective (algebraMap R K)) [Flat (transitionScheme R M q s t α).hom] :
    (genericFiberι R K (transitionScheme R M q s t α).hom ≫
      (transitionSchemeι R M q s t α).left).ker = transitionIncidence R M q s t α := by
  have := isSchemeTheoreticallyDominant_genericFiberι R K hRK (transitionScheme R M q s t α).hom
  rw [Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant, ker_transitionSchemeι]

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

/-- **The universal property.** Affine points of the transition scheme are the families of
submodules of `A ⊗[R] M` with finite projective quotients of the specified ranks, compatible with
the base change of every transition. -/
noncomputable def transitionSchemeHomEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ transitionScheme R M q s t α) ≃
      {N : ∀ i, G(q i, A ⊗[R] M; A) //
        ∀ a, (N (s a)).toSubmodule.map ((α a).baseChange A) ≤ (N (t a)).toSubmodule} :=
  (Over.idealSheafOfAffinePointsSubschemeHomEquiv (flagGrassmannianProduct R M q)
      (fun g ↦ transitionPointIdeal s t α g) (fun f _ _ h ↦ transitionPointIdeal_map f h)).trans <|
    flagGrassmannianProductHomEquiv.subtypeEquiv transitionPointIdeal_eq_bot_iff

/-- **Forgetting the transitions keeps the family of points.** The family classified by an affine
point of the transition scheme, followed by `transitionSchemeι`, is the family classified by the
point itself. -/
@[simp]
theorem flagGrassmannianProductHomEquiv_comp_transitionSchemeι
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ transitionScheme R M q s t α) :
    flagGrassmannianProductHomEquiv (g ≫ transitionSchemeι R M q s t α) =
      (transitionSchemeHomEquiv g).val :=
  congrArg flagGrassmannianProductHomEquiv
    (Over.coe_idealSheafOfAffinePointsSubschemeHomEquiv_apply
      (flagGrassmannianProduct R M q) (fun g ↦ transitionPointIdeal s t α g)
      (fun f _ _ h ↦ transitionPointIdeal_map f h) g).symm

/-- The `i`th Grassmannian point of a compatible family is classified by its `i`th projection. -/
@[simp]
theorem toSchemeHom_transitionSchemeHomEquiv_apply
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ transitionScheme R M q s t α)
    (i : Fin n) :
    toSchemeHom ((transitionSchemeHomEquiv g).val i) =
      g.left ≫ transitionSchemeπ R M q s t α i := by
  rw [← flagGrassmannianProductHomEquiv_comp_transitionSchemeι,
    toSchemeHom_flagGrassmannianProductHomEquiv_apply, Over.comp_left, Category.assoc,
    transitionSchemeι_comp_flagGrassmannianProductπ]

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

/-! ### Flag schemes -/

variable (R M q)

/-- The ideal sheaf of the flag incidence in the product of the Grassmannians: the transition
incidence of the identity transitions from the `i`th to the `j`th step for every `i < j`. Over an
affine point it is generated by the coefficients of the maps from the `i`th submodule to the
`j`th quotient. -/
noncomputable def flagIncidence : (flagGrassmannianProduct R M q).left.IdealSheafData :=
  transitionIncidence R M q (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ p.val.1) (fun p ↦ p.val.2)
    fun _ ↦ 1

/-- The scheme of flags of the specified quotient ranks in the base changes of `M`: the
transition scheme of the identity transitions from the `i`th to the `j`th step for `i < j`. -/
noncomputable def flagScheme : Over (Spec (.of R)) :=
  transitionScheme R M q (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ p.val.1) (fun p ↦ p.val.2)
    fun _ ↦ 1

/-- The flag scheme is the transition scheme for the identity maps from step `i` to step `j`
for all `i < j`. -/
theorem flagScheme_def :
    flagScheme R M q = transitionScheme R M q (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ p.val.1)
      (fun p ↦ p.val.2) (fun _ ↦ 1) := by
  rfl

/-- The flag scheme over the base, identified with the transition scheme of the identity transitions
from step `i` to step `j` for all `i < j`. -/
noncomputable def flagSchemeIsoTransitionScheme :
    flagScheme R M q ≅ transitionScheme R M q
      (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ p.val.1) (fun p ↦ p.val.2) (fun _ ↦ 1) :=
  Iso.refl _

/-- The closed immersion of the flag scheme into the product of its Grassmannians. -/
noncomputable def flagSchemeι : flagScheme R M q ⟶ flagGrassmannianProduct R M q :=
  transitionSchemeι R M q (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ p.val.1) (fun p ↦ p.val.2)
    fun _ ↦ 1

/-- The underlying flag scheme is the closed subscheme cut out by the flag incidence ideal. -/
noncomputable def flagSchemeIsoSubscheme :
    (flagScheme R M q).left ≅ (flagIncidence R M q).subscheme :=
  Iso.refl _

/-- The comparison with the incidence subscheme identifies the two closed immersions. -/
@[reassoc (attr := simp)]
theorem flagSchemeIsoSubscheme_hom_subschemeι :
    (flagSchemeIsoSubscheme R M q).hom ≫ (flagIncidence R M q).subschemeι =
      (flagSchemeι R M q).left :=
  Category.id_comp _

/-- The inverse comparison sends the flag scheme inclusion to the incidence subscheme
inclusion. -/
@[reassoc (attr := simp)]
theorem flagSchemeIsoSubscheme_inv_flagSchemeι :
    (flagSchemeIsoSubscheme R M q).inv ≫ (flagSchemeι R M q).left =
      (flagIncidence R M q).subschemeι :=
  ((flagSchemeIsoSubscheme R M q).inv_comp_eq).2
    (flagSchemeIsoSubscheme_hom_subschemeι R M q).symm

/-- The ideal of the closed immersion of the flag scheme is the incidence ideal. -/
theorem ker_flagSchemeι : (flagSchemeι R M q).left.ker = flagIncidence R M q :=
  ker_transitionSchemeι R M q _ _ _

instance : IsClosedImmersion (flagSchemeι R M q).left :=
  inferInstanceAs (IsClosedImmersion (transitionSchemeι R M q
    (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ p.val.1) (fun p ↦ p.val.2) fun _ ↦ 1).left)

/-- The morphism remembering the `i`th step of a flag. -/
noncomputable def flagSchemeπ (i : Fin n) :
    (flagScheme R M q).left ⟶ Module.Grassmannian.scheme R M (q i) :=
  (flagSchemeι R M q).left ≫ flagGrassmannianProductπ R M q i

/-- The flag projection is the corresponding ambient projection after the closed immersion. -/
@[reassoc (attr := simp)]
theorem flagSchemeι_comp_flagGrassmannianProductπ (i : Fin n) :
    (flagSchemeι R M q).left ≫ flagGrassmannianProductπ R M q i = flagSchemeπ R M q i :=
  (rfl)

/-- The identification with a transition scheme respects the steps. -/
@[reassoc (attr := simp)]
theorem flagSchemeIsoTransitionScheme_hom_left_π (i : Fin n) :
    (flagSchemeIsoTransitionScheme R M q).hom.left ≫ transitionSchemeπ R M q _ _ _ i =
      flagSchemeπ R M q i :=
  -- By definition, `flagScheme` is this transition scheme (`flagScheme_def`), `flagSchemeι` is its
  -- closed immersion, and the identification is `Iso.refl`. So the two projections are the same
  -- composite, and the equation is `𝟙 _ ≫ _ = _`.
  Category.id_comp _

/-- The inverse of the identification with a transition scheme respects the steps. -/
@[reassoc (attr := simp)]
theorem flagSchemeIsoTransitionScheme_inv_left_π (i : Fin n) :
    (flagSchemeIsoTransitionScheme R M q).inv.left ≫ flagSchemeπ R M q i =
      transitionSchemeπ R M q _ _ _ i := by
  rw [← flagSchemeIsoTransitionScheme_hom_left_π, ← Over.comp_left_assoc, Iso.inv_hom_id,
    Over.id_left, Category.id_comp]

@[reassoc (attr := simp)]
theorem flagSchemeπ_toSpec (i : Fin n) :
    flagSchemeπ R M q i ≫ Module.Grassmannian.toSpec R M (q i) = (flagScheme R M q).hom :=
  transitionSchemeπ_toSpec R M q _ _ _ i

variable {R M q}

/-- The pullback of the flag incidence ideal to an affine point of the ambient product is the
sum of the incidence ideals of its ordered pairs of steps. -/
theorem comap_flagIncidence
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagGrassmannianProduct R M q) :
    (flagIncidence R M q).comap g.left = Scheme.IdealSheafData.ofIdealTop
      ((⨆ (i : Fin n) (j : Fin n) (_ : i < j),
        (flagGrassmannianProductHomEquiv g i).incidenceLocus
          (flagGrassmannianProductHomEquiv g j)).map (Scheme.ΓSpecIso (.of A)).inv.hom) := by
  rw [flagIncidence, comap_transitionIncidence, iSup_subtype, iSup_prod]
  simp only [Module.End.one_eq_id, LinearMap.baseChange_id, mapIncidenceLocus_id]

variable (R M) in
/-- For a nonempty list of quotient ranks, the flag incidence ideal sheaf equals that of
the identity transitions between consecutive steps, including over nonreduced bases. -/
theorem flagIncidence_eq_transitionIncidence_succ (q : Fin (n + 1) → ℕ) :
    flagIncidence R M q = transitionIncidence R M q Fin.castSucc Fin.succ (fun _ ↦ 1) := by
  refine (flagGrassmannianProduct R M q).idealSheaf_ext_of_comap_affinePoints fun _ _ _ g ↦ ?_
  rw [comap_flagIncidence, iSup_incidenceLocus_eq_iSup_incidenceLocus_succ,
    comap_transitionIncidence]
  simp [Module.End.one_eq_id]

/-- A morphism into the flag scheme is determined by its structure map to the base
and its projections to the Grassmannians. -/
theorem flagScheme_hom_ext {T : Scheme} {f g : T ⟶ (flagScheme R M q).left}
    (hbase : f ≫ (flagScheme R M q).hom = g ≫ (flagScheme R M q).hom)
    (hπ : ∀ i, f ≫ flagSchemeπ R M q i = g ≫ flagSchemeπ R M q i) : f = g :=
  transitionScheme_hom_ext hbase hπ

/-- A flag of Grassmannian points of `M`: kernels whose finite projective quotients have
ranks `q`, nested along the order of the indices. -/
abbrev GrassmannianFlag (A : Type*) (M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (q : Fin n → ℕ) :=
  {W : ∀ i, G(q i, M; A) // ∀ ⦃i j⦄, i < j → (W i).toSubmodule ≤ (W j).toSubmodule}

/-- The kernels of a flag are nested even for a weak inequality of indices. -/
theorem GrassmannianFlag.mono {A : Type*} {M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {n : ℕ} {q : Fin n → ℕ} (F : GrassmannianFlag A M q) {i j} (hij : i ≤ j) :
    (F.val i).toSubmodule ≤ (F.val j).toSubmodule := by
  have hm : Monotone fun k ↦ (F.val k).toSubmodule := monotone_iff_forall_lt.mpr F.property
  exact hm hij

namespace GrassmannianFlag

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {m n : ℕ} {q : Fin n → ℕ} {e : Fin m → Fin n}

/-- A flag is determined by its kernel at every index. -/
theorem ext {F G : GrassmannianFlag K V q}
    (h : ∀ i, (F.val i).toSubmodule = (G.val i).toSubmodule) : F = G :=
  Subtype.ext (funext fun i ↦ Module.Grassmannian.ext (h i))

/-- Select the steps of a flag indexed by a monotone map, possibly repeating steps. -/
def restrict (F : GrassmannianFlag K V q) (he : Monotone e) : GrassmannianFlag K V (q ∘ e) :=
  ⟨fun i ↦ F.val (e i), fun _ _ hij ↦ F.mono (he hij.le)⟩

@[simp]
theorem restrict_val (F : GrassmannianFlag K V q) (he : Monotone e) (i : Fin m) :
    (F.restrict he).val i = F.val (e i) :=
  (rfl)

@[simp]
theorem restrict_id (F : GrassmannianFlag K V q) :
    F.restrict monotone_id = F :=
  (rfl)

/-- Restricting twice selects the steps indexed by the composite. -/
@[simp]
theorem restrict_restrict (F : GrassmannianFlag K V q) (he : Monotone e)
    {l : ℕ} {f : Fin l → Fin m} (hf : Monotone f) :
    (F.restrict he).restrict hf = F.restrict (he.comp hf) :=
  (rfl)

/-- Transport along an equality of quotient ranks leaves the underlying kernels unchanged.
Using `h ▸ F` keeps the rank equality visible to `simp` even after a restriction. -/
@[simp]
theorem toSubmodule_eqRec {q' : Fin n → ℕ} (h : q = q') (F : GrassmannianFlag K V q) (i : Fin n) :
    (((h ▸ F) : GrassmannianFlag K V q').val i).toSubmodule = (F.val i).toSubmodule := by
  subst q'
  rfl

end GrassmannianFlag

/-- Affine points of the flag scheme are nested families of submodules of `A ⊗[R] M` with
finite projective quotients of the specified ranks. -/
noncomputable def flagSchemeHomEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagScheme R M q) ≃
      GrassmannianFlag A (A ⊗[R] M) q :=
  transitionSchemeHomEquiv.trans <| Equiv.subtypeEquivRight fun N ↦ by
    simp only [Module.End.one_eq_id, LinearMap.baseChange_id, Submodule.map_id, Subtype.forall,
      Prod.forall]

/-- The `i`th Grassmannian point of a flag is classified by its `i`th projection. -/
@[simp]
theorem toSchemeHom_flagSchemeHomEquiv_apply
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagScheme R M q)
    (i : Fin n) :
    toSchemeHom ((flagSchemeHomEquiv g).val i) = g.left ≫ flagSchemeπ R M q i :=
  toSchemeHom_transitionSchemeHomEquiv_apply g i

/-- The map to the flag scheme associated to a nested family classifies each of its steps
under the corresponding Grassmannian projection. -/
@[reassoc (attr := simp)]
theorem flagSchemeHomEquiv_symm_apply_π
    (N : GrassmannianFlag A (A ⊗[R] M) q) (i : Fin n) :
    (flagSchemeHomEquiv.symm N).left ≫ flagSchemeπ R M q i = toSchemeHom (N.val i) := by
  rw [← toSchemeHom_flagSchemeHomEquiv_apply, Equiv.apply_symm_apply]

/-- Precomposition by an affine algebra map base changes each submodule in the flag. -/
theorem flagSchemeHomEquiv_apply_of_comp (f : A →ₐ[R] B)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ flagScheme R M q)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ flagScheme R M q)
    (h : Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ g.left = g'.left) (i : Fin n) :
    (flagSchemeHomEquiv g').val i = map f ((flagSchemeHomEquiv g).val i) :=
  transitionSchemeHomEquiv_apply_of_comp f g g' h i

variable (R M q) in
/-- **Steps of equal rank coincide.** The projections to two steps of a flag with the same quotient
rank agree, because nested kernels with quotients of the same rank are equal. -/
@[reassoc]
theorem flagSchemeπ_comp_eqToHom {i j : Fin n} (h : q i = q j) :
    flagSchemeπ R M q i ≫ eqToHom (congrArg (Module.Grassmannian.scheme R M) h) =
      flagSchemeπ R M q j := by
  -- Points of ranks `k = l` with nested kernels give the same map to the Grassmannian.
  have hpt {A : Type u} [CommRing A] [Algebra R A] {k l : ℕ} (h : k = l)
      (N : G(k, A ⊗[R] M; A)) (N' : G(l, A ⊗[R] M; A))
      (hN : N.toSubmodule ≤ N'.toSubmodule ∨ N'.toSubmodule ≤ N.toSubmodule) :
      toSchemeHom N ≫ eqToHom (congrArg (Module.Grassmannian.scheme R M) h) = toSchemeHom N' := by
    subst h
    obtain rfl : N = N' := hN.elim eq_of_le fun h ↦ (eq_of_le h).symm
    rw [eqToHom_refl, Category.comp_id]
  refine Scheme.hom_ext_of_forall_spec_over (flagScheme R M q).hom fun A _ _ g hg ↦ ?_
  let F := flagSchemeHomEquiv (Over.homMk g hg)
  simpa [F] using hpt h (F.val i) (F.val j) ((le_total i j).imp (F.mono ·) (F.mono ·))

private theorem isIso_flagSchemeι_left [Subsingleton (Fin n)] :
    IsIso (flagSchemeι R M q).left :=
  -- with at most one step there are no pairs `i < j`, so no transitions
  isIso_transitionSchemeι_left_of_eq_smul_one R M q _ _ _
    (fun p ↦ (p.property.ne (Subsingleton.elim _ _)).elim) (fun _ ↦ 1) fun _ ↦ (one_smul _ _).symm

variable (R M)

private noncomputable def flagGrassmannianProductIsTerminal (q : Fin 0 → ℕ) :
    IsTerminal (flagGrassmannianProduct R M q) :=
  IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun i ↦ i.elim0)
    (fun _ g ↦ Pi.hom_ext (f := flagFactors R M q) g _ fun i ↦ i.elim0)

/-- For the empty list of ranks, the flag scheme is isomorphic to the base via its
structure morphism. -/
instance isIso_flagScheme_hom_empty (q : Fin 0 → ℕ) : IsIso (flagScheme R M q).hom := by
  let e := (flagGrassmannianProductIsTerminal R M q).uniqueUpToIso (Over.mkIdTerminal)
  have he : e.hom.left = (flagGrassmannianProduct R M q).hom := by
    rw [← Category.comp_id e.hom.left]
    exact Over.w e.hom
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have : IsIso (flagSchemeι R M q).left := isIso_flagSchemeι_left
  rw [← Over.w (flagSchemeι R M q), ← he]
  infer_instance

/-- For a single rank, the ambient product is isomorphic to its Grassmannian via the
projection. -/
instance isIso_flagGrassmannianProductπ_singleton (q : Fin 1 → ℕ) :
    IsIso (flagGrassmannianProductπ R M q 0) := by
  let e := productUniqueIso (flagFactors R M q)
  have he : e.hom.left = flagGrassmannianProductπ R M q 0 :=
    congrArg Over.Hom.left (productUniqueIso_hom (flagFactors R M q))
  have he' : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  exact he ▸ he'

/-- For a single rank, the flag scheme is isomorphic to its Grassmannian via the
projection. -/
instance isIso_flagSchemeπ_singleton (q : Fin 1 → ℕ) : IsIso (flagSchemeπ R M q 0) := by
  have hι : IsIso (flagSchemeι R M q).left := isIso_flagSchemeι_left
  exact IsIso.comp_isIso' hι inferInstance

end TauCeti.AlgebraicGeometry
