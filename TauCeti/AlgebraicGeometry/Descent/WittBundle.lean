/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.TruncatedWittBundle
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Prestack
public import TauCeti.AlgebraicGeometry.Sites.Perfect.V
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# v-descent of morphisms of Witt vector bundles

Let `p` be a prime. For a perfect ring `A` in which `p = 0`, a Witt vector bundle on the perfect
affine scheme `Spec A` is a finitely generated projective `W(A)`-module, and a truncated Witt vector
bundle of length `n` is a finitely generated projective `Wₙ(A)`-module. Pullback along `A ⟶ B` is
extension of scalars. This file defines the pseudofunctors of these bundles on perfect affine
schemes and shows that they are prestacks for the v-topology: morphisms of bundles satisfy descent
along v-covers. In particular a bundle is determined by its descent datum along a v-cover, up to
unique isomorphism, and pulling back bundles along a v-cover is faithful.

The proof uses only that `op A ↦ W(A)` and `op A ↦ Wₙ(A)` are sheaves for the v-topology. Neither
flatness of `W(A) → W(B)`, which fails for a v-cover `A ⟶ B` that is not flat, nor a comparison of
`W(B ⊗[A] C)` with a tensor product of `W(B)` and `W(C)` is needed. Effectivity of descent data is
not treated here; for the coarser fpqc topology and truncated Witt vectors it is in
`TauCeti.AlgebraicGeometry.Descent.TruncatedWittBundle`.

## Main declarations

* `TauCeti.perfectWittVector p`: the functor `W` from perfect rings in which `p = 0` to the affine
  test category.
* `TauCeti.truncatedWittBundle p n`, `TauCeti.wittBundle p`: the pseudofunctors of truncated Witt
  vector bundles of length `n` and of Witt vector bundles on perfect affine schemes.
* `TauCeti.isPrestack_truncatedWittBundle`, `TauCeti.isPrestack_wittBundle`: they are prestacks for
  the v-topology.
* `TauCeti.isPrestack_comp_perfectTruncatedWittVector`,
  `TauCeti.isPrestack_comp_perfectWittVector`: the same for the bundles with any property that is
  stable under extension of scalars, for example of constant rank.
* `TauCeti.fullyFaithfulToDescentDataTruncatedWittBundle`,
  `TauCeti.fullyFaithfulToDescentDataWittBundle`: the resulting full faithfulness along a finite
  family `A ⟶ B i` for which `A → ∏ B i` is a v-cover.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Theorem 4.1, where it is shown that vector bundles form a stack for the v-topology on
  perfect schemes.
-/

public section

universe u

open CategoryTheory Opposite Bicategory

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

-- The body is exposed so that the underlying ring of the value at `A` is seen to be `W(A)`.
/-- The functor `A ↦ W(A)` from perfect rings in which `p = 0` to the affine test category over
`ULift ℤ`, whose objects are just commutative rings. -/
@[expose]
noncomputable def perfectWittVector :
    (isPerfectFpAlgebra.{u} p).FullSubcategory ⥤ CommAlgCat.{u} (ULift.{u} ℤ) :=
  (isPerfectFpAlgebra p).ι ⋙ CommRingCat.wittVector p ⋙ CommAlgCat.intEquivalence.inverse

theorem coe_perfectWittVector_obj (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    ((perfectWittVector p).obj A : Type u) = WittVector p A.obj :=
  rfl

@[simp]
theorem perfectWittVector_map_hom_apply {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (f : A ⟶ B) (x : WittVector p A.obj) :
    ((perfectWittVector p).map f).hom x = WittVector.map f.hom.hom x :=
  rfl

/-- The presheaf of sets underlying `op A ↦ Wₙ(A)`, regarded as a presheaf of algebras, is the one
underlying `op A ↦ Wₙ(A)`, regarded as a presheaf of commutative rings. -/
theorem sectionsPresheaf_op_perfectTruncatedWittVector :
    CommAlgCat.sectionsPresheaf (perfectTruncatedWittVector.{u} p n).op =
      (unopUnop _ ⋙ (isPerfectFpAlgebra p).ι) ⋙
        CommRingCat.truncatedWittVector p n ⋙ forget CommRingCat :=
  rfl

/-- The presheaf of sets underlying `op A ↦ W(A)`, regarded as a presheaf of algebras, is the one
underlying `op A ↦ W(A)`, regarded as a presheaf of commutative rings. -/
theorem sectionsPresheaf_op_perfectWittVector :
    CommAlgCat.sectionsPresheaf (perfectWittVector.{u} p).op =
      (unopUnop _ ⋙ (isPerfectFpAlgebra p).ι) ⋙ CommRingCat.wittVector p ⋙ forget CommRingCat :=
  rfl

section ObjectProperty

variable (Q : (CommAlgCat.moduleFamily.{u} (ULift.{u} ℤ)).ObjectProperty) [Q.IsClosedUnderMapObj]
  (hQ : ∀ S, Q.prop S ≤ (CommAlgCat.finiteProjective _).prop S)

include hQ

/-- **v-descent of morphisms of truncated Witt vector bundles with a given property.** Let `Q` be a
property of modules which is stable under extension of scalars and implies that the module is
finitely generated and projective. The `Wₙ(A)`-modules with the property `Q`, for perfect rings `A`
in which `p = 0`, form a prestack for the v-topology. -/
theorem isPrestack_comp_perfectTruncatedWittVector :
    ((perfectTruncatedWittVector p n).op.op.toPseudofunctor.comp Q.fullsubcategory).IsPrestack
      (perfectVTopology p) :=
  CommAlgCat.isPrestack_comp_fullsubcategory (perfectTruncatedWittVector p n).op Q hQ <| by
    rw [sectionsPresheaf_op_perfectTruncatedWittVector, ← isSheaf_iff_isSheaf_of_type]
    exact isSheaf_perfectVTopology_truncatedWittVector p n

/-- **v-descent of morphisms of Witt vector bundles with a given property.** Let `Q` be a property
of modules which is stable under extension of scalars and implies that the module is finitely
generated and projective. The `W(A)`-modules with the property `Q`, for perfect rings `A` in which
`p = 0`, form a prestack for the v-topology. -/
theorem isPrestack_comp_perfectWittVector :
    ((perfectWittVector p).op.op.toPseudofunctor.comp Q.fullsubcategory).IsPrestack
      (perfectVTopology p) :=
  CommAlgCat.isPrestack_comp_fullsubcategory (perfectWittVector p).op Q hQ <| by
    rw [sectionsPresheaf_op_perfectWittVector, ← isSheaf_iff_isSheaf_of_type]
    exact isSheaf_perfectVTopology_wittVector p

end ObjectProperty

/-- The pseudofunctor of truncated Witt vector bundles of length `n` on perfect affine schemes of
characteristic `p`. Its fibre at `op A` is the category of finitely generated projective
`Wₙ(A)`-modules, and pullback is extension of scalars. -/
noncomputable abbrev truncatedWittBundle :
    LocallyDiscrete (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖᵒᵖ ⥤ᵖ Cat :=
  (perfectTruncatedWittVector p n).op.op.toPseudofunctor.comp
    (CommAlgCat.finiteProjective (ULift.{u} ℤ)).fullsubcategory

/-- The pseudofunctor of Witt vector bundles on perfect affine schemes of characteristic `p`. Its
fibre at `op A` is the category of finitely generated projective `W(A)`-modules, and pullback is
extension of scalars. -/
noncomputable abbrev wittBundle :
    LocallyDiscrete (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖᵒᵖ ⥤ᵖ Cat :=
  (perfectWittVector p).op.op.toPseudofunctor.comp
    (CommAlgCat.finiteProjective (ULift.{u} ℤ)).fullsubcategory

/-- **Truncated Witt vector bundles form a prestack for the v-topology.** -/
instance isPrestack_truncatedWittBundle :
    (truncatedWittBundle.{u} p n).IsPrestack (perfectVTopology p) :=
  isPrestack_comp_perfectTruncatedWittVector p n _ fun _ ↦ le_rfl

/-- **Witt vector bundles form a prestack for the v-topology.** -/
instance isPrestack_wittBundle : (wittBundle.{u} p).IsPrestack (perfectVTopology p) :=
  isPrestack_comp_perfectWittVector p _ fun _ ↦ le_rfl

section Descent

variable {ι : Type} [_root_.Finite ι] {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
  {B : ι → (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : ∀ i, A ⟶ B i)
  (hf : (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover)

include hf

/-- **Morphisms of truncated Witt vector bundles along a v-cover.** Let `fᵢ : A ⟶ Bᵢ` be finitely
many maps of perfect rings in which `p = 0`, with `A → ∏ Bᵢ` a v-cover. The functor from finitely
generated projective `Wₙ(A)`-modules to descent data of such modules over the `Wₙ(Bᵢ)` is fully
faithful. The descent data have gluing isomorphisms over `Wₙ(C)` for all perfect rings `C` with two
maps `Bᵢ ⟶ C`, `Bⱼ ⟶ C` which agree on `A`. -/
noncomputable def fullyFaithfulToDescentDataTruncatedWittBundle :
    ((truncatedWittBundle p n).toDescentData fun i ↦ (f i).op).FullyFaithful :=
  (truncatedWittBundle p n).fullyFaithfulToDescentData _ (ofArrows_mem_perfectVTopology hf)

/-- **Morphisms of Witt vector bundles along a v-cover.** Let `fᵢ : A ⟶ Bᵢ` be finitely many maps of
perfect rings in which `p = 0`, with `A → ∏ Bᵢ` a v-cover. The functor from finitely generated
projective `W(A)`-modules to descent data of such modules over the `W(Bᵢ)` is fully faithful. The
descent data have gluing isomorphisms over `W(C)` for all perfect rings `C` with two maps `Bᵢ ⟶ C`,
`Bⱼ ⟶ C` which agree on `A`. -/
noncomputable def fullyFaithfulToDescentDataWittBundle :
    ((wittBundle p).toDescentData fun i ↦ (f i).op).FullyFaithful :=
  (wittBundle p).fullyFaithfulToDescentData _ (ofArrows_mem_perfectVTopology hf)

end Descent

open scoped Pseudofunctor.StrongTrans

-- Expose the component formula for the definitional equality in wittBundleTruncate_app.
/-- Reduction of Witt vector bundles to length `n` on perfect affine schemes. Its naturality
isomorphisms compare reduction before and after extension of scalars. -/
@[expose]
noncomputable def wittBundleTruncate : wittBundle.{u} p ⟶ truncatedWittBundle p n :=
  let α : perfectWittVector.{u} p ⟶ perfectTruncatedWittVector p n :=
    Functor.whiskerLeft (isPerfectFpAlgebra p).ι
      (Functor.whiskerRight (CommRingCat.wittVectorTruncate p n)
        CommAlgCat.intEquivalence.inverse)
  (CommAlgCat.finiteProjective (ULift.{u} ℤ)).fullsubcategory.mapNatTrans
    (NatTrans.op (NatTrans.op α))

/-- On each fibre reduction is extension of scalars along Witt truncation. -/
@[simp]
theorem wittBundleTruncate_app
    (X : LocallyDiscrete (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖᵒᵖ) :
    (wittBundleTruncate p n).app X =
      (CommAlgCat.finiteProjective (ULift.{u} ℤ)).fullsubcategory.map
        (CommAlgCat.intEquivalence.inverse.map
          ((CommRingCat.wittVectorTruncate p n).app X.as.unop.unop.obj)).op.op.toLoc :=
  (rfl)

/-- Forming descent data for a family of perfect affine schemes and reducing Witt vector
bundles to length `n` commute up to natural isomorphism. The family need not be a cover. -/
noncomputable def wittBundleTruncateDescentIso {ι : Type*}
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    {B : ι → (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : ∀ i, A ⟶ B i) :
    (wittBundle p).toDescentData (fun i ↦ (f i).op) ⋙
      (wittBundleTruncate p n).mapDescentData (fun i ↦ (f i).op) ≅
    ((wittBundleTruncate p n).app (.mk (op (op A)))).toFunctor ⋙
      (truncatedWittBundle p n).toDescentData (fun i ↦ (f i).op) :=
  (wittBundleTruncate p n).toDescentDataCompMapDescentDataIso _

end TauCeti
