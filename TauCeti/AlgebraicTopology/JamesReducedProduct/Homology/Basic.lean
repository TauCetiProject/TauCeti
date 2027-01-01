/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Filtration
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Homotopy
public import TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Excisive
public import TauCeti.AlgebraicTopology.Singular.GeneratedBy
public import TauCeti.AlgebraicTopology.Singular.Graded
public import TauCeti.AlgebraicTopology.Singular.RelativeHomeomorphism
public import TauCeti.CategoryTheory.GradedObject.Module
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# The relative homology of the word-length filtration of the James reduced product

Let `X` be a space whose basepoint `x₀` is closed and has a neighbourhood that deforms into it
(`TauCeti.NeighborhoodDeformation`), and let `J_r X` be the reduced words of length at most `r` in
the James reduced product `J X`. The condition holds when `x₀` is closed and has the homotopy
extension property (`TauCeti.HasHomotopyExtensionProperty.nonempty_neighborhoodDeformation`), for
instance for a vertex of a CW complex. This file computes the relative homology of consecutive
stages: `H_*(J_(r+1) X, J_r X; k)` is the `(r + 1)`-fold tensor power of the reduced homology
`H_*(X, x₀; k)` when the latter is flat over the commutative ring `k`
(`TauCeti.JamesReducedProduct.reducedHomologyTensorPowIso`). Over a field every module is flat.

The induction on `r` multiplies words by letters. The map `(w, x) ↦ w * x` sends the pair
`(J_(r+1) X, J_r X) × (X, x₀)`, that is `J_(r+1) X × X` with the subspace
`J_r X × X ∪ J_(r+1) X × {x₀}`, to `(J_(r+2) X, J_(r+1) X)`. It is continuous for the compactly
generated topology of the product (`TauCeti.JamesReducedProduct.filtrationMulLetter`), and there it
is a quotient map, injective on the words that do not reduce to length `r + 1`, so it is a
homeomorphism off the subspaces. The deformation of `X` which contracts a neighbourhood of `x₀`,
applied to every letter, deforms a neighbourhood of `J_(r+1) X` in `J_(r+2) X` into `J_(r+1) X`
(`TauCeti.JamesReducedProduct.filtrationNeighborhoodDeformation`) and is covered by the same
deformation of the product. So the multiplication induces isomorphisms on relative homology
(`TopPair.isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation`), with any coefficients.
Passing to the compactly generated topology does not change singular homology, whence isomorphisms

`Hₙ(J_(r+1) X × X, J_r X × X ∪ J_(r+1) X × {x₀}) ≅ Hₙ(J_(r+2) X, J_(r+1) X)`

(`TauCeti.JamesReducedProduct.filtrationProdPairHomologyIso`) for the ordinary product. The
Künneth theorem for a product of pairs identifies the left-hand side.

On absolute homology, multiplication by a letter induces maps `Hₙ(J_r X × X) ⟶ Hₙ(J_(r+1) X)`
(`TauCeti.JamesReducedProduct.filtrationProdHomologyMap`) without any hypothesis on `X`. They are
compatible with the isomorphisms above
(`TauCeti.JamesReducedProduct.filtrationProdHomologyMap_comp_singularHomologyπ`).

## Main definitions

* `TauCeti.JamesReducedProduct.filtrationNeighborhoodDeformation`: the deformation of a
  neighbourhood of `J_r X` in `J_(r+1) X` into `J_r X`.
* `TauCeti.JamesReducedProduct.filtrationQuotientNeighborhoodDeformation`: the induced deformation
  of a neighbourhood of the basepoint of `J_(r+1) X / J_r X`.
* `TauCeti.JamesReducedProduct.filtrationMulLetter`: the map `k(J_r X × X) ⟶ J_(r+1) X`.
* `TauCeti.JamesReducedProduct.filtrationProdPairHomologyIso`: the isomorphism above.
* `TauCeti.JamesReducedProduct.letterHomologyIso`: the isomorphism `Hₙ(X, x₀) ≅ Hₙ(J_1 X, J_0 X)`.
* `TauCeti.JamesReducedProduct.filtrationProdHomologyMap`,
  `TauCeti.JamesReducedProduct.letterHomologyMap`: the maps `Hₙ(J_r X × X) ⟶ Hₙ(J_(r+1) X)` and
  `Hₙ(X) ⟶ Hₙ(J_1 X)` induced by multiplication by a letter and by the letters.
* `TauCeti.JamesReducedProduct.homologyLetter`: the map `H_*(X; R) ⟶ H_*(J X; R)` of graded objects
  given by the letters.
* `TauCeti.JamesReducedProduct.filtrationHomologyMul`: the product
  `⨁_{p + q = n} Hₚ(J_(r+1) X, J_r X; k) ⊗ H_q(X, x₀; k) ⟶ Hₙ(J_(r+2) X, J_(r+1) X; k)`.
* `TauCeti.JamesReducedProduct.gradedFiltrationHomology`: the graded module
  `H_*(J_(r+1) X, J_r X; k)`.
* `TauCeti.JamesReducedProduct.reducedHomologyTensorPowIso`: the isomorphism of the
  `(r + 1)`-fold tensor power (`TauCeti.tensorPow`) of `H_*(X, x₀; k)`
  (`TauCeti.gradedReducedSingularHomology`) with `H_*(J_(r+1) X, J_r X; k)`.

## Main results

* `TauCeti.JamesReducedProduct.isQuotientMap_filtrationMulLetter`,
  `TauCeti.JamesReducedProduct.injOn_filtrationMulLetter`: multiplication by a letter is a quotient
  map, injective off the previous stage.
* `TauCeti.JamesReducedProduct.singularHomologyMap_comp_filtrationProdPairHomologyIso_hom`: the
  isomorphism is given by multiplication on every map from a compactly generated space.
* `TauCeti.JamesReducedProduct.isIso_filtrationHomologyMul_of_flat`: the product is an isomorphism
  when the relative homology of consecutive stages is flat.
* `TauCeti.JamesReducedProduct.filtrationHomologyMul_naturality`,
  `TauCeti.JamesReducedProduct.reducedHomologyTensorPowIso_hom_naturality`: the product and the
  isomorphism of the tensor powers are natural in pointed maps.
* `TauCeti.JamesReducedProduct.flat_singularHomology_filtrationPair`,
  `TauCeti.JamesReducedProduct.projective_singularHomology_filtrationPair`: the relative homology of
  consecutive stages is flat, respectively projective, when the reduced homology of `X` is.

## References

* I. M. James, *Reduced product spaces*, Annals of Mathematics 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Section 3.C, Proposition 3C.8, for CW complexes.
* G. W. Whitehead, *Elements of Homotopy Theory*, Chapter VII, Section 2.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Set Topology unitInterval

universe w v u

namespace TauCeti

namespace JamesReducedProduct

variable {X : Type u} {x₀ : X} [TopologicalSpace X]

/-! ### Deforming a stage of the filtration into the previous one -/

/-- **A neighbourhood of `J_r X` in `J_(r+1) X` deforms into `J_r X`.** The deformation of a
neighbourhood of a closed basepoint, applied to every letter of a word, preserves the word-length
filtration. At time `1` it sends every word of `r + 1` letters, one of them near the basepoint, to a
word of at most `r` letters. -/
def filtrationNeighborhoodDeformation (h : IsClosed ({x₀} : Set X))
    (N : NeighborhoodDeformation ({x₀} : Set X)) (r : ℕ) :
    NeighborhoodDeformation
      {w : filtration X x₀ (r + 1) | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r} where
  deformation := (filtrationMapHomotopy (ContinuousMap.id_apply x₀) N.homotopyRel
    (r + 1)).toContinuousMap
  deformation_zero w := by
    refine ((filtrationMapHomotopy _ N.homotopyRel (r + 1)).apply_zero w).trans ?_
    rw [filtrationMap_id, ContinuousMap.id_apply]
  mapsTo_deformation t w hw :=
    (congrArg (· ∈ filtration X x₀ r) (coe_filtrationMapHomotopy _ _ _ _)).mpr
      (mapsTo_mapHomotopy_filtration (ContinuousMap.id_apply x₀) N.homotopyRel t r hw)
  preimage_deformation_one_mem_nhdsSet := by
    -- The words without a letter in the open set `U` of letters that end at the basepoint.
    let U : Set X := interior (N.endpoint ⁻¹' {x₀})
    have hx₀ : x₀ ∈ U := subset_interior_iff_mem_nhdsSet.2 N.preimage_endpoint_mem_nhdsSet rfl
    have hC := isClosed_image_mk_univ_pi h (r := r + 1) (s := Uᶜ) isOpen_interior.isClosed_compl
    refine Filter.mem_of_superset
      ((hC.preimage continuous_subtypeVal).isOpen_compl.mem_nhdsSet.2 ?_) fun w hw ↦ ?_
    · rintro w hw ⟨v, hv, hvw⟩
      obtain ⟨i, hi⟩ := mem_fatWedge_iff.1
        (mk_mem_filtration_iff_mem_fatWedge.1 (mem_of_eq_of_mem hvw hw))
      exact hv i (mem_univ i) (mem_of_eq_of_mem hi hx₀)
    · obtain ⟨v, rfl⟩ := filtrationMk_surjective w
      obtain ⟨i, hi⟩ : ∃ i, v i ∈ U := by
        by_contra! hv
        exact hw ⟨v, fun i _ ↦ hv i, (coe_filtrationMk v).symm⟩
      have hend : filtrationMapHomotopy (ContinuousMap.id_apply x₀) N.homotopyRel (r + 1)
          (1, filtrationMk x₀ v) = filtrationMk x₀ fun i ↦ N.deformation (1, v i) := by
        refine Subtype.ext ?_
        rw [coe_filtrationMapHomotopy, mapHomotopy_apply, coe_filtrationMk, coe_filtrationMk,
          map_mk]
        exact congrArg mk (funext fun i ↦ N.homotopyRel_apply (1, v i))
      refine (congrArg (· ∈ filtration X x₀ r)
        ((congrArg Subtype.val hend).trans (coe_filtrationMk _))).mpr ?_
      exact mk_mem_filtration_iff_mem_fatWedge.2 (mem_fatWedge_iff.2
        ⟨i, (N.endpoint_apply (v i)).symm.trans
          (interior_subset hi : v i ∈ N.endpoint ⁻¹' {x₀})⟩)

/-- The deformation of a stage applies the deformation of `X` to every letter. -/
@[simp]
theorem coe_filtrationNeighborhoodDeformation_deformation (h : IsClosed ({x₀} : Set X))
    (N : NeighborhoodDeformation ({x₀} : Set X)) (r : ℕ) (p : I × filtration X x₀ (r + 1)) :
    ((filtrationNeighborhoodDeformation h N r).deformation p : JamesReducedProduct X x₀) =
      map (N.homotopyRel.toHomotopy.curry p.1)
        (N.homotopyRel.curry_apply_eq (ContinuousMap.id_apply x₀) p.1) p.2 :=
  (coe_filtrationMapHomotopy _ _ _ _).trans (mapHomotopy_apply _ _ _)

/-- **A neighbourhood of the basepoint of `J_(r+1) X / J_r X` deforms into it**: the deformation of
a neighbourhood of `J_r X` in `J_(r+1) X` descends to the quotient. -/
def filtrationQuotientNeighborhoodDeformation (h : IsClosed ({x₀} : Set X))
    (N : NeighborhoodDeformation ({x₀} : Set X)) (r : ℕ) :
    NeighborhoodDeformation ({(filtrationPair X x₀ r).ordinaryPairQuotientBasepoint} :
      Set (filtrationPair X x₀ r).ordinaryPairQuotient) :=
  (filtrationNeighborhoodDeformation h N r).collapse
    (f := (filtrationPair X x₀ r).ordinaryPairQuotientπ.hom)
    (filtrationPair X x₀ r).isQuotientMap_ordinaryPairQuotientπ
    (fun _ ↦ filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff)
    (TopPair.bijOn_ordinaryPairQuotientπ_ofSubset _).injOn

/-- The deformation of the quotient is induced by that of the stage. -/
@[simp]
theorem filtrationQuotientNeighborhoodDeformation_deformation_π (h : IsClosed ({x₀} : Set X))
    (N : NeighborhoodDeformation ({x₀} : Set X)) (r : ℕ) (t : I)
    (w : filtration X x₀ (r + 1)) :
    (filtrationQuotientNeighborhoodDeformation h N r).deformation
        (t, (filtrationPair X x₀ r).ordinaryPairQuotientπ w) =
      (filtrationPair X x₀ r).ordinaryPairQuotientπ
        ((filtrationNeighborhoodDeformation h N r).deformation (t, w)) :=
  NeighborhoodDeformation.collapse_deformation_apply ..

/-! ### Multiplication by a letter as a relative homeomorphism -/

variable (X x₀) in
/-- The product `k(J_r X × X)` of a stage of the word-length filtration and the space of letters,
with its compactly generated topology. -/
abbrev filtrationProdLetter (r : ℕ) : Type u :=
  WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (filtration X x₀ r × X)

variable (X x₀) in
/-- The multiplication `(w, x) ↦ w * x` of a word of length at most `r` by a letter, as a continuous
map `k(J_r X × X) ⟶ J_(r+1) X`. -/
def filtrationMulLetter (r : ℕ) : C(filtrationProdLetter X x₀ r, filtration X x₀ (r + 1)) where
  toFun z := ⟨((WithGeneratedByTopology.equiv z).1 : JamesReducedProduct X x₀) *
      letter (WithGeneratedByTopology.equiv z).2,
    mul_mem_filtration (WithGeneratedByTopology.equiv z).1.property (letter_mem_filtration_one _)⟩
  continuous_toFun := by
    have h : Continuous (WithGeneratedByTopology.equiv : filtrationProdLetter X x₀ r → _) :=
      WithGeneratedByTopology.continuous_equiv
    exact ((continuous_subtypeVal.comp (continuous_fst.comp h)).mul_of_kContinuousMul
      (continuous_letter (continuous_snd.comp h))).subtype_mk _

@[simp]
theorem coe_filtrationMulLetter {r : ℕ} (z : filtrationProdLetter X x₀ r) :
    (filtrationMulLetter X x₀ r z : JamesReducedProduct X x₀) =
      ((WithGeneratedByTopology.equiv z).1 : JamesReducedProduct X x₀) *
        letter (WithGeneratedByTopology.equiv z).2 :=
  (rfl)

/-- Multiplication by a letter on the point of `k(J_r X × X)` given by a point of `J_r X × X`. -/
theorem coe_filtrationMulLetter_equiv_symm {r : ℕ} (p : filtration X x₀ r × X) :
    (filtrationMulLetter X x₀ r (WithGeneratedByTopology.equiv.symm p) :
      JamesReducedProduct X x₀) = (p.1 : JamesReducedProduct X x₀) * letter p.2 := by
  rw [coe_filtrationMulLetter, Equiv.apply_symm_apply]

/-- When the basepoint is closed, the multiplication by a letter `k(J_r X × X) ⟶ J_(r+1) X` is a
quotient map. -/
theorem isQuotientMap_filtrationMulLetter (h : IsClosed ({x₀} : Set X)) (r : ℕ) :
    IsQuotientMap (filtrationMulLetter X x₀ r) := by
  refine isQuotientMap_of_forall_exists_lift h (filtrationMulLetter X x₀ r).continuous fun S g ↦ ?_
  -- Split off the last letter.
  let g' : C(S, filtration X x₀ r × X) :=
    ⟨fun t ↦ (⟨mk (Fin.init (g t)), mk_mem_filtration _⟩, g t (Fin.last r)),
      ((continuous_mk (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp
        g.continuous)).subtype_mk _).prodMk ((continuous_apply _).comp g.continuous)⟩
  refine ⟨g'.toGeneratedBy fun K : CompHaus.{u} ↦ K, fun t ↦ ?_⟩
  rw [coe_filtrationMulLetter, ContinuousMap.equiv_toGeneratedBy_apply]
  exact (mk_snoc _ _).symm.trans (congrArg mk (Fin.snoc_init_self _))

/-! ### The product of a stage and the space of letters as a pair -/

variable (X x₀) in
/-- The subspace `J_r X × X ∪ J_(r+1) X × {x₀}` of `J_(r+1) X × X`. -/
abbrev filtrationProdSubspace (r : ℕ) :
    Set ↑(TopCat.of (filtration X x₀ (r + 1)) ⊗ TopCat.of X) :=
  fst (TopCat.of (filtration X x₀ (r + 1))) (TopCat.of X) ⁻¹'
      {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r} ∪
    snd (TopCat.of (filtration X x₀ (r + 1))) (TopCat.of X) ⁻¹' {x₀}

variable (X x₀) in
/-- The product `(J_(r+1) X × X, J_r X × X ∪ J_(r+1) X × {x₀})` of the pairs `(J_(r+1) X, J_r X)`
and `(X, x₀)`. -/
abbrev filtrationProdPair (r : ℕ) : TopPair.{u} :=
  TopPair.ofSubset (filtrationProdSubspace X x₀ r)

variable (X x₀) in
/-- The identity `k(J_(r+1) X × X) ⟶ J_(r+1) X × X` from the compactly generated topology to the
product topology. -/
def filtrationProdCounit (r : ℕ) :
    TopCat.of (filtrationProdLetter X x₀ (r + 1)) ⟶
      TopCat.of (filtration X x₀ (r + 1)) ⊗ TopCat.of X :=
  TopCat.ofHom (WithGeneratedByTopology.counit _ (filtration X x₀ (r + 1) × X))

@[simp]
theorem filtrationProdCounit_apply {r : ℕ} (z : filtrationProdLetter X x₀ (r + 1)) :
    filtrationProdCounit X x₀ r z = WithGeneratedByTopology.equiv z :=
  WithGeneratedByTopology.counit_apply _ z

variable (X x₀) in
/-- The product of the pairs `(J_(r+1) X, J_r X)` and `(X, x₀)`, with the compactly generated
topology on `J_(r+1) X × X`. -/
abbrev filtrationProdLetterPair (r : ℕ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (filtrationProdLetter X x₀ (r + 1)))
    (filtrationProdCounit X x₀ r ⁻¹' filtrationProdSubspace X x₀ r)

/-- The product of a word of `J_(r+1) X` and a letter lies in `J_(r+1) X` exactly over the subspace
`J_r X × X ∪ J_(r+1) X × {x₀}`. -/
theorem filtrationMulLetter_mem_iff {r : ℕ} (z : filtrationProdLetter X x₀ (r + 1)) :
    (filtrationMulLetter X x₀ (r + 1) z : JamesReducedProduct X x₀) ∈ filtration X x₀ (r + 1) ↔
      filtrationProdCounit X x₀ r z ∈ filtrationProdSubspace X x₀ r := by
  rw [coe_filtrationMulLetter, filtrationProdCounit_apply]
  -- `rw` cannot apply `TopCat.fst_apply` and `TopCat.snd_apply` to `equiv z`, whose type is the
  -- product type and not the carrier of `⊗`. By definition the projections of `⊗` are those of the
  -- product.
  exact mul_letter_mem_filtration_iff (WithGeneratedByTopology.equiv z).1.property

/-- Multiplication by a letter carries `J_r X × X ∪ J_(r+1) X × {x₀}` into `J_(r+1) X`. -/
theorem mapsTo_filtrationMulLetter (r : ℕ) :
    MapsTo (TopCat.ofHom (filtrationMulLetter X x₀ (r + 1)))
      (filtrationProdCounit X x₀ r ⁻¹' filtrationProdSubspace X x₀ r)
      {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ (r + 1)} :=
  fun z hz ↦ (filtrationMulLetter_mem_iff z).2 hz

variable (X x₀) in
/-- Multiplication by a letter as a map of pairs
`(J_(r+1) X, J_r X) × (X, x₀) ⟶ (J_(r+2) X, J_(r+1) X)`, for the compactly generated topology on the
product. -/
abbrev filtrationMulLetterPair (r : ℕ) :
    filtrationProdLetterPair X x₀ r ⟶ filtrationPair X x₀ (r + 1) :=
  TopPair.ofSubsetMap (TopCat.ofHom (filtrationMulLetter X x₀ (r + 1)))
    (mapsTo_filtrationMulLetter r)

/-- Multiplication by a letter `J_(r+1) X × X ⟶ J_(r+2) X` is injective over the words of length
exactly `r + 2`: such a product determines its last letter. -/
theorem injOn_filtrationMulLetter (r : ℕ) :
    InjOn (filtrationMulLetter X x₀ (r + 1))
      {z | (filtrationMulLetter X x₀ (r + 1) z : JamesReducedProduct X x₀) ∉
        filtration X x₀ (r + 1)} := by
  have hne {z : filtrationProdLetter X x₀ (r + 1)}
      (hz : (filtrationMulLetter X x₀ (r + 1) z : JamesReducedProduct X x₀) ∉
        filtration X x₀ (r + 1)) : (WithGeneratedByTopology.equiv z).2 ≠ x₀ := fun h ↦ hz <| by
    rw [coe_filtrationMulLetter, h, letter_basepoint, mul_one]
    exact (WithGeneratedByTopology.equiv z).1.property
  intro z hz z' hz' h
  replace h := congrArg Subtype.val h
  rw [coe_filtrationMulLetter, coe_filtrationMulLetter,
    mul_letter_eq_mul_letter_iff (hne hz) (hne hz')] at h
  exact WithGeneratedByTopology.equiv.injective (Prod.ext (Subtype.ext h.1) h.2)

/-! ### Multiplication by a letter on absolute homology -/

variable (X x₀) in
/-- The map `k(X) ⟶ J_1 X` sending a point to its letter, for the compactly generated topology on
`X`. -/
def filtrationLetter : C(WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X,
    filtration X x₀ (0 + 1)) where
  toFun z := ⟨letter (WithGeneratedByTopology.equiv z), letter_mem_filtration_one _⟩
  continuous_toFun :=
    (continuous_letter WithGeneratedByTopology.continuous_equiv).subtype_mk _

@[simp]
theorem coe_filtrationLetter (z : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) :
    (filtrationLetter X x₀ z : JamesReducedProduct X x₀) =
      letter (WithGeneratedByTopology.equiv z) :=
  (rfl)

/-- The letter of the point of `k(X)` given by a point of `X`. -/
theorem coe_filtrationLetter_equiv_symm (x : X) :
    (filtrationLetter X x₀ (WithGeneratedByTopology.equiv.symm x) : JamesReducedProduct X x₀) =
      letter x := by
  rw [coe_filtrationLetter, Equiv.apply_symm_apply]

/-- The letter of a point of `k(X)` is that of its image under the identity `k(X) ⟶ X`. -/
theorem coe_filtrationLetter_eq_letter_counit
    (z : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) :
    (filtrationLetter X x₀ z : JamesReducedProduct X x₀) =
      letter (WithGeneratedByTopology.counit (fun K : CompHaus.{u} ↦ K) X z) :=
  (coe_filtrationLetter z).trans
    (congrArg letter (WithGeneratedByTopology.counit_apply (X := X) _ z).symm)

section Absolute

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

variable (X x₀) in
/-- **Multiplication by a letter on homology**, `Hₙ(J_r X × X; R) ⟶ Hₙ(J_(r+1) X; R)`. The product
carries the product topology, for which multiplication need not be continuous; the map is determined
by its values on maps from compactly generated spaces
(`TauCeti.JamesReducedProduct.singularHomologyFunctor_map_comp_filtrationProdHomologyMap`). -/
def filtrationProdHomologyMap (r n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj
        (TopCat.of (filtration X x₀ r) ⊗ TopCat.of X) ⟶
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj
        (TopCat.of (filtration X x₀ (r + 1))) :=
  -- The points of `filtrationProdLetter X x₀ r` are those of the refinement of the product of
  -- `TopCat` by unfolding that product.
  singularHomologyMapOfGeneratedBy R (fun K : CompHaus.{u} ↦ K)
    (X := TopCat.of (filtration X x₀ r) ⊗ TopCat.of X)
    (TopCat.ofHom (filtrationMulLetter X x₀ r)) n

variable (X x₀) in
/-- `filtrationProdHomologyMap` is the map on homology induced by the continuous map
`filtrationMulLetter` out of the compactly generated refinement of `J_r X × X`. -/
theorem filtrationProdHomologyMap_def (r n : ℕ) : filtrationProdHomologyMap X x₀ R r n =
    singularHomologyMapOfGeneratedBy R (fun K : CompHaus.{u} ↦ K)
      (X := TopCat.of (filtration X x₀ r) ⊗ TopCat.of X)
      (TopCat.ofHom (filtrationMulLetter X x₀ r)) n :=
  (rfl)

/-- **Multiplication by a letter on homology, on continuous maps.** If `g : Z ⟶ J_r X × X` and
`φ : Z ⟶ J_(r+1) X` are continuous and `φ` multiplies the components of `g`, then `g` followed by
multiplication by a letter is `φ` on homology. -/
@[reassoc]
theorem singularHomologyFunctor_map_comp_filtrationProdHomologyMap {r : ℕ} {Z : TopCat.{u}}
    (g : Z ⟶ TopCat.of (filtration X x₀ r) ⊗ TopCat.of X)
    (φ : Z ⟶ TopCat.of (filtration X x₀ (r + 1)))
    (hφ : ∀ z, (φ z : JamesReducedProduct X x₀) =
      ((g z).1 : JamesReducedProduct X x₀) * letter (g z).2) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map g ≫
        filtrationProdHomologyMap X x₀ R r n =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map φ := by
  rw [filtrationProdHomologyMap_def]
  exact singularHomologyFunctor_map_comp_singularHomologyMapOfGeneratedBy R _
    (X := TopCat.of (filtration X x₀ r) ⊗ TopCat.of X) _ g φ (fun z ↦ Subtype.ext
      ((coe_filtrationMulLetter_equiv_symm (g z)).trans (hφ z).symm)) n

/-- Multiplication by a letter on homology is natural in pointed maps. -/
@[reassoc]
theorem filtrationProdHomologyMap_naturality {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (r n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (filtrationMap f hf r) ⊗ₘ TopCat.ofHom f) ≫
          filtrationProdHomologyMap Y y₀ R r n =
      filtrationProdHomologyMap X x₀ R r n ≫
        ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
          (TopCat.ofHom (filtrationMap f hf (r + 1))) := by
  rw [filtrationProdHomologyMap_def, filtrationProdHomologyMap_def]
  refine singularHomologyMapOfGeneratedBy_naturality R _
    (X := TopCat.of (filtration X x₀ r) ⊗ TopCat.of X)
    (X' := TopCat.of (filtration Y y₀ r) ⊗ TopCat.of Y) _ _ _ _ (fun z ↦ Subtype.ext ?_) n
  -- Both sides apply `f` to the letters of the word `w * x`.
  refine (coe_filtrationMulLetter_equiv_symm _).trans (Eq.trans ?_
    ((coe_filtrationMap f hf _ _).trans (congrArg (map f hf) (coe_filtrationMulLetter z))).symm)
  rw [map_mul, map_letter, TopCat.tensor_apply]
  exact congrArg (· * letter _) (coe_filtrationMap f hf r _)

variable (X x₀) in
/-- **The letters on homology**, `Hₙ(X; R) ⟶ Hₙ(J_1 X; R)`. The map sending a point to its letter
need not be continuous on `X`; the map on homology is determined by its values on maps from
compactly generated spaces
(`TauCeti.JamesReducedProduct.singularHomologyFunctor_map_comp_letterHomologyMap`). -/
def letterHomologyMap (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of X) ⟶
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj
        (TopCat.of (filtration X x₀ (0 + 1))) :=
  singularHomologyMapOfGeneratedBy R (fun K : CompHaus.{u} ↦ K) (X := TopCat.of X)
    (TopCat.ofHom (filtrationLetter X x₀)) n

variable (X x₀) in
/-- `letterHomologyMap` is the map on homology induced by the continuous map `filtrationLetter` out
of the compactly generated refinement of `X`. -/
theorem letterHomologyMap_def (n : ℕ) : letterHomologyMap X x₀ R n =
    singularHomologyMapOfGeneratedBy R (fun K : CompHaus.{u} ↦ K) (X := TopCat.of X)
      (TopCat.ofHom (filtrationLetter X x₀)) n :=
  (rfl)

/-- **Letters on homology, on continuous maps.** If `g : Z ⟶ X` and `φ : Z ⟶ J_1 X` are continuous
and `φ` sends a point to the letter of its image, then `g` followed by `letterHomologyMap` is `φ` on
homology. -/
@[reassoc]
theorem singularHomologyFunctor_map_comp_letterHomologyMap {Z : TopCat.{u}}
    (g : Z ⟶ TopCat.of X) (φ : Z ⟶ TopCat.of (filtration X x₀ (0 + 1)))
    (hφ : ∀ z, (φ z : JamesReducedProduct X x₀) = letter (g z)) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map g ≫ letterHomologyMap X x₀ R n =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map φ := by
  rw [letterHomologyMap_def]
  exact singularHomologyFunctor_map_comp_singularHomologyMapOfGeneratedBy R _ _ g φ
    (fun z ↦ Subtype.ext ((coe_filtrationLetter_equiv_symm (g z)).trans (hφ z).symm)) n

/-- The letters on homology are natural in pointed maps. -/
@[reassoc]
theorem letterHomologyMap_naturality {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (TopCat.ofHom f) ≫
        letterHomologyMap Y y₀ R n =
      letterHomologyMap X x₀ R n ≫ ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (filtrationMap f hf (0 + 1))) := by
  rw [letterHomologyMap_def, letterHomologyMap_def]
  refine singularHomologyMapOfGeneratedBy_naturality R _ _ _ _ _ (fun z ↦ Subtype.ext ?_) n
  exact (coe_filtrationLetter_equiv_symm _).trans ((coe_filtrationMap f hf _ _).trans
    ((congrArg (map f hf) (coe_filtrationLetter z)).trans (map_letter f hf _))).symm

/-- Multiplying the empty word by letters is the map given by the letters. -/
@[reassoc]
theorem map_lift_one_comp_filtrationProdHomologyMap (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (CartesianMonoidalCategory.lift
          (TopCat.ofHom (ContinuousMap.const X ⟨1, one_mem_filtration 0⟩)) (𝟙 (TopCat.of X)) :
          TopCat.of X ⟶ TopCat.of (filtration X x₀ 0) ⊗ TopCat.of X) ≫
        filtrationProdHomologyMap X x₀ R 0 n =
      letterHomologyMap X x₀ R n := by
  rw [filtrationProdHomologyMap_def, letterHomologyMap_def]
  refine (singularHomologyMapOfGeneratedBy_naturality R _ (X := TopCat.of X)
    (X' := TopCat.of (filtration X x₀ 0) ⊗ TopCat.of X) (TopCat.ofHom (filtrationLetter X x₀)) _ _
    (𝟙 _) (fun z ↦ Subtype.ext ?_) n).trans
      ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))
  refine (coe_filtrationMulLetter_equiv_symm _).trans (Eq.trans ?_ (coe_filtrationLetter z).symm)
  rw [TopCat.lift_apply]
  exact one_mul _

variable (X x₀) in
/-- **The letters on homology**, `H_*(X; R) ⟶ H_*(J X; R)`: the map
`TauCeti.JamesReducedProduct.letterHomologyMap` followed by the inclusion of `J_1 X`. The map
sending a point to its letter need not be continuous on `X`; when it is, this is the map it induces
(`TauCeti.JamesReducedProduct.homologyLetter_eq_map`). -/
def homologyLetter : (gradedSingularHomology R).obj (TopCat.of X) ⟶
    (gradedSingularHomology R).obj (TopCat.of (JamesReducedProduct X x₀)) :=
  (fun n ↦ letterHomologyMap X x₀ R n) ≫ (gradedSingularHomology R).map
    (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (0 + 1))))

variable (X x₀) in
/-- `homologyLetter` is `letterHomologyMap` followed by the inclusion of `J_1 X`. -/
theorem homologyLetter_def : homologyLetter X x₀ R =
    (fun n ↦ letterHomologyMap X x₀ R n) ≫ (gradedSingularHomology R).map
      (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (0 + 1)))) :=
  (rfl)

variable (X x₀) in
/-- In degree `n`, `homologyLetter` is the map on homology induced by the continuous map
`k(X) ⟶ J X` that sends a point to its letter. -/
theorem homologyLetter_eq_singularHomologyMapOfGeneratedBy (n : ℕ) : homologyLetter X x₀ R n =
    singularHomologyMapOfGeneratedBy (X := TopCat.of X) R
      (fun K : CompHaus.{u} ↦ K) (TopCat.ofHom (filtrationLetter X x₀) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (0 + 1)))) n := by
  rw [homologyLetter_def, GradedObject.categoryOfGradedObjects_comp, letterHomologyMap_def,
    Functor.pi'_map]
  exact singularHomologyMapOfGeneratedBy_comp_map (X := TopCat.of X) _ _ _ _ n

/-- If `g : J X → Z` and `ψ : X → Z` are continuous and `g` sends the letter of `x` to `ψ x`, then
the letters on homology followed by the map induced by `g` are the map induced by `ψ`. -/
theorem homologyLetter_comp_map {Z : Type u} [TopologicalSpace Z]
    (g : C(JamesReducedProduct X x₀, Z)) (ψ : C(X, Z)) (h : ∀ x, g (letter x) = ψ x) :
    homologyLetter X x₀ R ≫ (gradedSingularHomology R).map (TopCat.ofHom g) =
      (gradedSingularHomology R).map (TopCat.ofHom ψ) := by
  have hψ : (TopCat.ofHom (filtrationLetter X x₀) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (0 + 1)))) ≫ TopCat.ofHom g =
        TopCat.ofHom (WithGeneratedByTopology.counit (fun K : CompHaus.{u} ↦ K) X) ≫
          TopCat.ofHom ψ :=
    TopCat.ext fun z ↦ (congrArg g (coe_filtrationLetter_eq_letter_counit (X := X) z)).trans (h _)
  funext n
  rw [GradedObject.categoryOfGradedObjects_comp, homologyLetter_eq_singularHomologyMapOfGeneratedBy,
    Functor.pi'_map, Functor.pi'_map]
  refine (singularHomologyMapOfGeneratedBy_comp_map (X := TopCat.of X) _ _ _ _ n).trans ?_
  rw [hψ]
  exact singularHomologyMapOfGeneratedBy_counit_comp (X := TopCat.of X) _ _ _ n

/-- If the letters `X → J X` are continuous, for instance when `X` is compactly generated, then
`homologyLetter` is the map they induce. -/
theorem homologyLetter_eq_map (h : Continuous (letter : X → JamesReducedProduct X x₀)) :
    homologyLetter X x₀ R = (gradedSingularHomology R).map (TopCat.ofHom ⟨letter, h⟩) := by
  rw [← homologyLetter_comp_map R (ContinuousMap.id _) ⟨letter, h⟩ (by simp), TopCat.ofHom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The letters on homology are natural in pointed maps. -/
@[reassoc]
theorem homologyLetter_naturality {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y))
    (hf : f x₀ = y₀) :
    (gradedSingularHomology R).map (TopCat.ofHom f) ≫ homologyLetter Y y₀ R =
      homologyLetter X x₀ R ≫ (gradedSingularHomology R).map
        (TopCat.ofHom (map f hf).toContinuousMap) := by
  have h : (gradedSingularHomology R).map (TopCat.ofHom f) ≫
      (fun n ↦ letterHomologyMap Y y₀ R n) =
        (fun n ↦ letterHomologyMap X x₀ R n) ≫
          (gradedSingularHomology R).map
            (TopCat.ofHom (filtrationMap f hf (0 + 1))) :=
    funext fun n ↦ letterHomologyMap_naturality R f hf n
  rw [homologyLetter_def, homologyLetter_def, reassoc_of% h, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (fun g ↦ _ ≫ (gradedSingularHomology R).map g)
    (TopCat.ext fun w ↦ coe_filtrationMap f hf (0 + 1) w)

/-- The letters on homology followed by the map induced by the extension `J X → M` of a pointed map
`g : X → M` to a topological monoid are the map induced by `g`. -/
@[reassoc (attr := simp)]
theorem homologyLetter_comp_map_lift {M : Type u} [TopologicalSpace M] [Monoid M]
    [ContinuousMul M] (g : C(X, M)) (hg : g x₀ = 1) :
    homologyLetter X x₀ R ≫ (gradedSingularHomology R).map
        (TopCat.ofHom (lift g hg).toContinuousMap) =
      (gradedSingularHomology R).map (TopCat.ofHom g) :=
  homologyLetter_comp_map R _ g (lift_letter g hg)

end Absolute

/-! ### The homology of a stage relative to the previous one -/

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C)

/-- **Multiplication by a letter is a relative homology isomorphism**, from the product of the pairs
`(J_(r+1) X, J_r X)` and `(X, x₀)` with its compactly generated topology to
`(J_(r+2) X, J_(r+1) X)`. -/
theorem isIso_singularHomologyMap_filtrationMulLetterPair (h : IsClosed ({x₀} : Set X))
    (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X))) (r n : ℕ) :
    IsIso (TopPair.singularHomologyMap (filtrationMulLetterPair X x₀ r) R n) := by
  obtain ⟨N⟩ := hx₀
  let D : C(I × filtration X x₀ (r + 1), filtration X x₀ (r + 1)) :=
    (filtrationNeighborhoodDeformation h N r).deformation
  let e : filtrationProdLetter X x₀ (r + 1) ≃ filtration X x₀ (r + 1) × X :=
    WithGeneratedByTopology.equiv
  have he : Continuous e := WithGeneratedByTopology.continuous_equiv
  let f : C(I × filtrationProdLetter X x₀ (r + 1), filtration X x₀ (r + 1) × X) :=
    ⟨fun p ↦ (D (p.1, (e p.2).1), N.deformation (p.1, (e p.2).2)), by fun_prop⟩
  let H := f.toGeneratedBy fun K : CompHaus.{u} ↦ K
  have hH (p : I × filtrationProdLetter X x₀ (r + 1)) : e (H p) = f p :=
    f.equiv_toGeneratedBy_apply p
  let B : Set (filtration X x₀ (r + 1 + 1)) :=
    {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ (r + 1)}
  have hB : IsClosed B := (isClosed_filtration h (r + 1)).preimage continuous_subtypeVal
  have hf : IsHomeomorph (Bᶜ.restrictPreimage (filtrationMulLetter X x₀ (r + 1))) :=
    isHomeomorph_iff_isQuotientMap_injective.2
      ⟨(isQuotientMap_filtrationMulLetter h (r + 1)).restrictPreimage_isOpen hB.isOpen_compl,
        fun z z' hz ↦ Subtype.ext
          (injOn_filtrationMulLetter r z.property z'.property (congrArg Subtype.val hz))⟩
  refine TopPair.isIso_singularHomologyMap_ofSubsetMap_of_neighborhoodDeformation R
    (A := filtrationProdCounit X x₀ r ⁻¹' filtrationProdSubspace X x₀ r) (B := B)
    (TopCat.ofHom (filtrationMulLetter X x₀ (r + 1))) _
    (fun z ↦ (filtrationMulLetter_mem_iff z).1) hB hf
    (filtrationNeighborhoodDeformation h N (r + 1)) H (fun z ↦ ?_) (fun t z ↦ ?_) n
  · refine e.injective ((hH _).trans ?_)
    exact Prod.ext ((filtrationNeighborhoodDeformation h N r).deformation_zero _)
      (N.deformation_zero _)
  · refine Subtype.ext ((coe_filtrationMulLetter _).trans ?_)
    refine Eq.trans ?_ (coe_filtrationNeighborhoodDeformation_deformation h N (r + 1) _).symm
    refine Eq.trans ?_ (congrArg _ (coe_filtrationMulLetter z)).symm
    rw [map_mul, map_letter]
    exact congrArg₂ (· * letter ·)
      ((congrArg (fun q ↦ (q.1 : JamesReducedProduct X x₀)) (hH _)).trans
        (coe_filtrationNeighborhoodDeformation_deformation h N r _))
      ((congrArg Prod.snd (hH _)).trans (N.homotopyRel_apply (t, (e z).2)).symm)

variable (X x₀) in
/-- The identity from the compactly generated to the ordinary product topology, as a map of pairs.
-/
abbrev filtrationProdCounitPair (r : ℕ) :
    filtrationProdLetterPair X x₀ r ⟶ filtrationProdPair X x₀ r :=
  TopPair.ofSubsetMap (filtrationProdCounit X x₀ r) (mapsTo_preimage _ _)

/-- The compactly generated and the ordinary product of the pairs `(J_(r+1) X, J_r X)` and `(X, x₀)`
have the same relative homology. -/
theorem isIso_singularHomologyMap_filtrationProdCounitPair (r n : ℕ) :
    IsIso (TopPair.singularHomologyMap (filtrationProdCounitPair X x₀ r) R n) :=
  TopPair.isIso_singularHomologyMap_ofSubsetMap_generatedByCounit R
    (fun K : CompHaus.{u} ↦ K) (filtrationProdSubspace X x₀ r) n

/-- `TopPair.singularHomologyGeneratedByIso` for the product of the pairs `(J_(r+1) X, J_r X)` and
`(X, x₀)`, with its source and target written as the homology of `filtrationProdLetterPair` and
`filtrationProdPair`. These agree with its own by unfolding `filtrationProdCounit`. -/
private def filtrationProdCounitIso (r n : ℕ) :
    (filtrationProdLetterPair X x₀ r).singularHomology R n ≅
      (filtrationProdPair X x₀ r).singularHomology R n :=
  TopPair.singularHomologyGeneratedByIso R (fun K : CompHaus.{u} ↦ K)
    (filtrationProdSubspace X x₀ r) n

private theorem filtrationProdCounitIso_hom (r n : ℕ) :
    (filtrationProdCounitIso (x₀ := x₀) R r n).hom =
      TopPair.singularHomologyMap (filtrationProdCounitPair X x₀ r) R n :=
  TopPair.singularHomologyGeneratedByIso_hom R (fun K : CompHaus.{u} ↦ K)
    (filtrationProdSubspace X x₀ r) n

variable (h : IsClosed ({x₀} : Set X)) (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))

/-- **The relative homology of consecutive stages from the previous ones**: the isomorphism
`Hₙ(J_(r+1) X × X, J_r X × X ∪ J_(r+1) X × {x₀}; R) ≅ Hₙ(J_(r+2) X, J_(r+1) X; R)` induced by
multiplication by a letter, for a closed basepoint with a neighbourhood that deforms into it. The
product carries the product topology, for which multiplication need not be continuous; the
isomorphism is determined by its values on maps from compactly generated spaces
(`TauCeti.JamesReducedProduct.singularHomologyMap_comp_filtrationProdPairHomologyIso_hom`). -/
def filtrationProdPairHomologyIso (r n : ℕ) :
    (filtrationProdPair X x₀ r).singularHomology R n ≅
      (filtrationPair X x₀ (r + 1)).singularHomology R n :=
  have := isIso_singularHomologyMap_filtrationMulLetterPair R h hx₀ r n
  (filtrationProdCounitIso R r n).symm ≪≫
    asIso (TopPair.singularHomologyMap (filtrationMulLetterPair X x₀ r) R n)

/-- On the compactly generated product, the isomorphism is induced by multiplication by a letter. -/
@[reassoc (attr := simp)]
theorem singularHomologyMap_filtrationProdCounitPair_comp_filtrationProdPairHomologyIso_hom
    (r n : ℕ) :
    TopPair.singularHomologyMap (filtrationProdCounitPair X x₀ r) R n ≫
        (filtrationProdPairHomologyIso R h hx₀ r n).hom =
      TopPair.singularHomologyMap (filtrationMulLetterPair X x₀ r) R n := by
  rw [filtrationProdPairHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    ← filtrationProdCounitIso_hom, Iso.hom_inv_id_assoc]

/-- **The isomorphism is multiplication on maps from compactly generated spaces.** Let `g` be a map
of pairs from `(Z, S)`, with `Z` compactly generated, to the product of `(J_(r+1) X, J_r X)` and
`(X, x₀)`, and let `φ : Z ⟶ J_(r+2) X` be the product of its components. Then `g` followed by the
isomorphism is `φ` on relative homology. -/
theorem singularHomologyMap_comp_filtrationProdPairHomologyIso_hom {r : ℕ} {Z : TopCat.{u}}
    [UCompactlyGeneratedSpace.{u} Z] {S : Set Z}
    (g : Z ⟶ TopCat.of (filtration X x₀ (r + 1)) ⊗ TopCat.of X)
    (hg : MapsTo g S (filtrationProdSubspace X x₀ r))
    (φ : Z ⟶ TopCat.of (filtration X x₀ (r + 1 + 1)))
    (hφS : MapsTo φ S {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ (r + 1)})
    (hφ : ∀ z, (φ z : JamesReducedProduct X x₀) =
      ((g z).1 : JamesReducedProduct X x₀) * letter (g z).2) (n : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) R n ≫
        (filtrationProdPairHomologyIso R h hx₀ r n).hom =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap φ hφS) R n := by
  let g' : Z ⟶ TopCat.of (filtrationProdLetter X x₀ (r + 1)) :=
    TopCat.ofHom (g.hom.toGeneratedBy fun K : CompHaus.{u} ↦ K)
  have hg' : MapsTo g' S (filtrationProdCounit X x₀ r ⁻¹' filtrationProdSubspace X x₀ r) :=
    ContinuousMap.mapsTo_toGeneratedBy hg
  have h₁ : TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) R n ≫
      (filtrationProdCounitIso R r n).inv =
        TopPair.singularHomologyMap (TopPair.ofSubsetMap g' hg') R n :=
    TopPair.singularHomologyMap_comp_singularHomologyGeneratedByIso_inv R _ g hg n
  rw [filtrationProdPairHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, reassoc_of% h₁,
    ← TopPair.singularHomologyMap_comp]
  refine congrArg (TopPair.singularHomologyMap · R n) <|
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hφS <| TopCat.ext fun z ↦ Subtype.ext ?_
  exact (coe_filtrationMulLetter _).trans <| (congrArg (fun p : filtration X x₀ (r + 1) × X ↦
    (p.1 : JamesReducedProduct X x₀) * letter p.2)
      (g.hom.equiv_toGeneratedBy_apply z)).trans (hφ z).symm

/-- Multiplication by a letter on homology is compatible with the isomorphism it induces on relative
homology. -/
@[reassoc]
theorem filtrationProdHomologyMap_comp_singularHomologyπ (r n : ℕ) :
    filtrationProdHomologyMap X x₀ R (r + 1) n ≫
        (filtrationPair X x₀ (r + 1)).singularHomologyπ R n =
      (filtrationProdPair X x₀ r).singularHomologyπ R n ≫
        (filtrationProdPairHomologyIso R h hx₀ r n).hom := by
  rw [filtrationProdHomologyMap_def, filtrationProdPairHomologyIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, filtrationProdCounitIso]
  exact TopPair.singularHomologyMapOfGeneratedBy_comp_singularHomologyπ
    R (fun K : CompHaus.{u} ↦ K) (X := TopCat.of (filtration X x₀ (r + 1)) ⊗ TopCat.of X)
    (B := filtrationProdSubspace X x₀ r) (TopCat.ofHom (filtrationMulLetter X x₀ (r + 1)))
    (mapsTo_filtrationMulLetter r) n

section Naturality

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)

/-- The product of the maps induced by a pointed map `f` carries `J_r X × X ∪ J_(r+1) X × {x₀}` into
`J_r Y × Y ∪ J_(r+1) Y × {y₀}`. -/
theorem mapsTo_filtrationProdSubspace (r : ℕ) :
    MapsTo (TopCat.ofHom (filtrationMap f hf (r + 1)) ⊗ₘ TopCat.ofHom f)
      (filtrationProdSubspace X x₀ r) (filtrationProdSubspace Y y₀ r) :=
  TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_filtrationMap f hf r)
    fun _ hx ↦ (congrArg f hx).trans hf

/-- **Naturality** of the isomorphism induced by multiplication by a letter, in pointed maps. -/
@[reassoc]
theorem filtrationProdPairHomologyIso_hom_naturality (hy : IsClosed ({y₀} : Set Y))
    (hy₀ : Nonempty (NeighborhoodDeformation ({y₀} : Set Y))) (r n : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap
        (TopCat.ofHom (filtrationMap f hf (r + 1)) ⊗ₘ TopCat.ofHom f)
        (mapsTo_filtrationProdSubspace f hf r)) R n ≫
        (filtrationProdPairHomologyIso R hy hy₀ r n).hom =
      (filtrationProdPairHomologyIso R h hx₀ r n).hom ≫
        TopPair.singularHomologyMap (filtrationPairMap f hf (r + 1)) R n := by
  have := isIso_singularHomologyMap_filtrationProdCounitPair (x₀ := x₀) R r n
  have hc : MapsTo (filtrationProdCounit X x₀ r ≫
      (TopCat.ofHom (filtrationMap f hf (r + 1)) ⊗ₘ TopCat.ofHom f))
      (filtrationProdCounit X x₀ r ⁻¹' filtrationProdSubspace X x₀ r)
      (filtrationProdSubspace Y y₀ r) := fun _ hz ↦ mapsTo_filtrationProdSubspace f hf r hz
  have hm : MapsTo (TopCat.ofHom (filtrationMulLetter X x₀ (r + 1)) ≫
      TopCat.ofHom (filtrationMap f hf (r + 1 + 1)))
      (filtrationProdCounit X x₀ r ⁻¹' filtrationProdSubspace X x₀ r)
      {w | (w : JamesReducedProduct Y y₀) ∈ filtration Y y₀ (r + 1)} := fun _ hz ↦
    mapsTo_filtrationMap f hf (r + 1) (mapsTo_filtrationMulLetter r hz)
  rw [← cancel_epi (TopPair.singularHomologyMap (filtrationProdCounitPair X x₀ r) R n),
    singularHomologyMap_filtrationProdCounitPair_comp_filtrationProdPairHomologyIso_hom_assoc,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp_assoc,
    filtrationProdCounitPair, filtrationMulLetterPair, filtrationPairMap_eq_ofSubsetMap,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hc rfl,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hm rfl]
  refine singularHomologyMap_comp_filtrationProdPairHomologyIso_hom R hy hy₀ _ hc _ hm
    (fun z ↦ ?_) n
  -- Both sides apply `f` to every letter of the word and to the appended letter.
  refine (coe_filtrationMap f hf _ _).trans
    ((congrArg (map f hf) (coe_filtrationMulLetter z)).trans ?_)
  rw [map_mul, map_letter, ← filtrationProdCounit_apply, ConcreteCategory.comp_apply,
    TopCat.tensor_apply]
  exact congrArg (· * letter _) (coe_filtrationMap f hf (r + 1) _).symm

end Naturality

section Letter

include h in
/-- When the basepoint is closed, `k(X) ⟶ J_1 X` is a homeomorphism. -/
theorem isHomeomorph_filtrationLetter : IsHomeomorph (filtrationLetter X x₀) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨isQuotientMap_of_forall_exists_lift h
    (filtrationLetter X x₀).continuous fun S g ↦ ?_, fun z z' hz ↦
      WithGeneratedByTopology.equiv.injective (letter_injective (congrArg Subtype.val hz))⟩
  let g' : C(S, X) := ⟨fun t ↦ g t 0, (continuous_apply 0).comp g.continuous⟩
  refine ⟨g'.toGeneratedBy fun K : CompHaus.{u} ↦ K, fun t ↦ ?_⟩
  rw [coe_filtrationLetter, ContinuousMap.equiv_toGeneratedBy_apply]
  exact (mk_fin_one (g t)).symm

/-- A letter is the empty word exactly when it is the basepoint. -/
theorem filtrationLetter_mem_iff (z : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) :
    (filtrationLetter X x₀ z : JamesReducedProduct X x₀) ∈ filtration X x₀ 0 ↔
      WithGeneratedByTopology.equiv z = x₀ := by
  rw [coe_filtrationLetter, filtration_zero, mem_singleton_iff, letter_eq_one_iff]

/-- The isomorphism of pairs `(k(X), x₀) ≅ (J_1 X, J_0 X)` sending a point to its letter. -/
private def letterPairIso : TopPair.ofSubset
    (X := TopCat.of (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X))
      (WithGeneratedByTopology.counit (fun K : CompHaus.{u} ↦ K) X ⁻¹' {x₀}) ≅
        filtrationPair X x₀ 0 :=
  TopPair.ofSubsetIso (Y := TopCat.of (filtration X x₀ (0 + 1)))
    (isHomeomorph_filtrationLetter h).homeomorph fun z ↦
      (Iff.of_eq (congrArg (· = x₀) (WithGeneratedByTopology.counit_apply (X := X) _ z))).trans
        (filtrationLetter_mem_iff z).symm

private theorem mapsTo_filtrationLetter :
    MapsTo (TopCat.ofHom (filtrationLetter X x₀))
      (WithGeneratedByTopology.counit (fun K : CompHaus.{u} ↦ K) X ⁻¹' {x₀})
      {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ 0} := fun z hz ↦
  (filtrationLetter_mem_iff z).2 ((WithGeneratedByTopology.counit_apply (X := X) _ z).symm.trans hz)

private theorem letterPairIso_hom : (letterPairIso h).hom =
    TopPair.ofSubsetMap (TopCat.ofHom (filtrationLetter X x₀)) mapsTo_filtrationLetter :=
  TopPair.ofSubsetIso_hom _ _

/-- **The relative homology of the first stage**: the isomorphism
`Hₙ(X, x₀; R) ≅ Hₙ(J_1 X, J_0 X; R)` sending a point to its letter, for a closed basepoint. It is
determined by its values on maps from compactly generated spaces
(`TauCeti.JamesReducedProduct.singularHomologyMap_comp_letterHomologyIso_hom`). -/
def letterHomologyIso (n : ℕ) : (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology R n ≅
    (filtrationPair X x₀ 0).singularHomology R n :=
  (TopPair.singularHomologyGeneratedByIso (X := TopCat.of X) R (fun K : CompHaus.{u} ↦ K)
      {x₀} n).symm ≪≫
    TopPair.singularHomologyMapIso R (letterPairIso h) n

/-- **The isomorphism sends points to letters on maps from compactly generated spaces.** If `g` is a
map of pairs from `(Z, S)`, with `Z` compactly generated, to `(X, x₀)`, and `φ : Z ⟶ J_1 X` sends a
point to the letter of its image, then `g` followed by the isomorphism is `φ` on relative
homology. -/
theorem singularHomologyMap_comp_letterHomologyIso_hom {Z : TopCat.{u}}
    [UCompactlyGeneratedSpace.{u} Z] {S : Set Z} (g : Z ⟶ TopCat.of X) (hg : MapsTo g S {x₀})
    (φ : Z ⟶ TopCat.of (filtration X x₀ (0 + 1)))
    (hφS : MapsTo φ S {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ 0})
    (hφ : ∀ z, (φ z : JamesReducedProduct X x₀) = letter (g z)) (n : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) R n ≫ (letterHomologyIso R h n).hom =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap φ hφS) R n := by
  rw [letterHomologyIso, Iso.trans_hom, Iso.symm_hom, TopPair.singularHomologyMapIso_hom,
    TopPair.singularHomologyMap_comp_singularHomologyGeneratedByIso_inv_assoc,
    ← TopPair.singularHomologyMap_comp, letterPairIso_hom]
  refine congrArg (TopPair.singularHomologyMap · R n) <|
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hφS <| TopCat.ext fun z ↦ Subtype.ext ?_
  exact (coe_filtrationLetter _).trans
    ((congrArg letter (g.hom.equiv_toGeneratedBy_apply z)).trans (hφ z).symm)

/-- The letters on homology are compatible with the isomorphism on relative homology. -/
@[reassoc]
theorem letterHomologyMap_comp_singularHomologyπ (n : ℕ) :
    letterHomologyMap X x₀ R n ≫ (filtrationPair X x₀ 0).singularHomologyπ R n =
      (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomologyπ R n ≫
        (letterHomologyIso R h n).hom := by
  rw [letterHomologyMap_def, letterHomologyIso, Iso.trans_hom, Iso.symm_hom,
    TopPair.singularHomologyMapIso_hom, letterPairIso_hom]
  exact TopPair.singularHomologyMapOfGeneratedBy_comp_singularHomologyπ
    R (fun K : CompHaus.{u} ↦ K) _ mapsTo_filtrationLetter n

/-- **Naturality** of the isomorphism `Hₙ(X, x₀; R) ≅ Hₙ(J_1 X, J_0 X; R)`, in pointed maps. -/
@[reassoc]
theorem letterHomologyIso_hom_naturality {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y))
    (hf : f x₀ = y₀) (hy : IsClosed ({y₀} : Set Y)) (n : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f)
        (mapsTo_singleton.2 hf : MapsTo (TopCat.ofHom f) {x₀} {y₀})) R n ≫
        (letterHomologyIso R hy n).hom =
      (letterHomologyIso R h n).hom ≫
        TopPair.singularHomologyMap (filtrationPairMap f hf 0) R n := by
  -- Compare the two sides on `(k(X), x₀)`, where both send a point `x` to the letter `f x`.
  let c : TopCat.of (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) ⟶ TopCat.of X :=
    TopCat.ofHom (WithGeneratedByTopology.counit _ X)
  have hfc : MapsTo (c ≫ TopCat.ofHom f) (c ⁻¹' {x₀}) {y₀} := fun _ hz ↦ (congrArg f hz).trans hf
  have hφ : MapsTo
      (TopCat.ofHom (filtrationLetter X x₀) ≫ TopCat.ofHom (filtrationMap f hf (0 + 1)))
      (c ⁻¹' {x₀}) {w | (w : JamesReducedProduct Y y₀) ∈ filtration Y y₀ 0} := fun _ hz ↦
    mapsTo_filtrationMap f hf 0 (mapsTo_filtrationLetter hz)
  have hY : TopPair.singularHomologyMap (TopPair.ofSubsetMap (c ≫ TopCat.ofHom f) hfc) R n ≫
      (letterHomologyIso R hy n).hom = TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hφ) R n :=
    singularHomologyMap_comp_letterHomologyIso_hom R hy _ hfc _ hφ (fun z ↦
      (coe_filtrationMap f hf _ _).trans <|
        (congrArg (map f hf) (coe_filtrationLetter_eq_letter_counit (X := X) z)).trans
          (map_letter ..)) n
  have hX : TopPair.singularHomologyMap (TopPair.ofSubsetMap c (mapsTo_preimage c {x₀})) R n ≫
      (letterHomologyIso R h n).hom =
        TopPair.singularHomologyMap (TopPair.ofSubsetMap _ mapsTo_filtrationLetter) R n :=
    singularHomologyMap_comp_letterHomologyIso_hom R h c _ (TopCat.ofHom (filtrationLetter X x₀))
      mapsTo_filtrationLetter (coe_filtrationLetter_eq_letter_counit (X := X)) n
  rw [← cancel_epi (TopPair.singularHomologyGeneratedByIso (X := TopCat.of X) R
      (fun K : CompHaus.{u} ↦ K) {x₀} n).hom, TopPair.singularHomologyGeneratedByIso_hom,
    ← TopPair.singularHomologyMap_comp_assoc,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hfc rfl, hY, reassoc_of% hX,
    ← TopPair.singularHomologyMap_comp, filtrationPairMap_eq_ofSubsetMap,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hφ rfl]

end Letter

section Kunneth

variable (k : Type u) [CommRing k]

/-- **The product on the relative homology of the word-length filtration**,
`⨁_{p + q = n} Hₚ(J_(r+1) X, J_r X; k) ⊗ H_q(X, x₀; k) ⟶ Hₙ(J_(r+2) X, J_(r+1) X; k)`: the Künneth
map of the product of the pairs, followed by the isomorphism induced by multiplication by a
letter. -/
def filtrationHomologyMul (r n : ℕ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ (filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) p)
        (fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q)
        n ⟶
      (filtrationPair X x₀ (r + 1)).singularHomology (ModuleCat.of k k) n :=
  singularHomologyKunnethPair k
      (X := TopCat.of (filtration X x₀ (r + 1))) (Y := TopCat.of X) _ {x₀} n ≫
    (filtrationProdPairHomologyIso (ModuleCat.of k k) h hx₀ r n).hom

theorem filtrationHomologyMul_def (r n : ℕ) : filtrationHomologyMul h hx₀ k r n =
    singularHomologyKunnethPair k
        (X := TopCat.of (filtration X x₀ (r + 1))) (Y := TopCat.of X) _ {x₀} n ≫
      (filtrationProdPairHomologyIso (ModuleCat.of k k) h hx₀ r n).hom :=
  (rfl)

/-- **The product on the relative homology of the word-length filtration is an isomorphism** when
the modules `Hₚ(J_(r+1) X, J_r X; k)` are flat. They are as soon as the reduced homology of `X` is
flat (`TauCeti.JamesReducedProduct.flat_singularHomology_filtrationPair`), for instance over a
field. -/
theorem isIso_filtrationHomologyMul_of_flat (r : ℕ)
    [∀ p, Module.Flat k ((filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) p :
      ModuleCat.{u} k)] (n : ℕ) :
    IsIso (filtrationHomologyMul h hx₀ k r n) := by
  obtain ⟨N⟩ := hx₀
  have hr : range (TopPair.ofSubset (X := TopCat.of X) {x₀}).map = {x₀} :=
    TopPair.range_ofSubset_map
  have := isIso_singularHomologyKunnethPair_of_flat k
    (X := TopCat.of (filtration X x₀ (r + 1))) (Y := TopCat.of X)
    (A := {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r}) (B := {x₀})
    (TopPair.isIso_singularHomologyMap_prodExcisionMap_of_neighborhoodDeformation _ _ _
      (hr.symm ▸ h) (hr.symm ▸ N)) n
  rw [filtrationHomologyMul_def]
  infer_instance

/-- **Naturality** of the product on the relative homology of the word-length filtration, in pointed
maps. -/
@[reassoc]
theorem filtrationHomologyMul_naturality {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y))
    (hf : f x₀ = y₀) (hy : IsClosed ({y₀} : Set Y))
    (hy₀ : Nonempty (NeighborhoodDeformation ({y₀} : Set Y))) (r n : ℕ) :
    GradedObject.Monoidal.tensorHom
        (fun p ↦ TopPair.singularHomologyMap (filtrationPairMap f hf r) (ModuleCat.of k k) p)
        (fun q ↦ TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f)
          (mapsTo_singleton.2 hf : MapsTo (TopCat.ofHom f) {x₀} {y₀})) (ModuleCat.of k k) q) n ≫
        filtrationHomologyMul hy hy₀ k r n =
      filtrationHomologyMul h hx₀ k r n ≫
        TopPair.singularHomologyMap (filtrationPairMap f hf (r + 1)) (ModuleCat.of k k) n := by
  have hK := singularHomologyKunnethPair_naturality k _ _
    (TopCat.ofHom (filtrationMap f hf (r + 1))) (TopCat.ofHom f) (mapsTo_filtrationMap f hf r)
    (mapsTo_singleton.2 hf : MapsTo (TopCat.ofHom f) {x₀} {y₀}) n
  rw [filtrationHomologyMul_def, filtrationHomologyMul_def, Category.assoc,
    ← filtrationProdPairHomologyIso_hom_naturality (ModuleCat.of k k) h hx₀ f hf hy hy₀,
    filtrationPairMap_eq_ofSubsetMap]
  exact (reassoc_of% hK) _

/-- On the images of absolute classes `a ∈ Hₚ(J_(r+1) X; k)` and `b ∈ H_q(X; k)`, the product on the
relative homology of the word-length filtration is the image of the cross product `a × b` under the
isomorphism induced by multiplication by a letter. -/
theorem ι_filtrationHomologyMul_singularHomologyπ_tmul (r p q n : ℕ) (hpq : p + q = n)
    (a : ((singularChains k).obj (TopCat.of (filtration X x₀ (r + 1)))).homology p)
    (b : ((singularChains k).obj (TopCat.of X)).homology q) :
    (GradedObject.Monoidal.ιTensorObj
        (fun p ↦ (filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) p)
        (fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q)
        p q n hpq ≫ filtrationHomologyMul h hx₀ k r n).hom
      ((filtrationPair X x₀ r).singularHomologyπ (ModuleCat.of k k) p a ⊗ₜ
        (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomologyπ (ModuleCat.of k k) q b) =
      (filtrationProdPairHomologyIso (ModuleCat.of k k) h hx₀ r n).hom
        ((filtrationProdPair X x₀ r).singularHomologyπ (ModuleCat.of k k) n
          (TopCat.singularHomologyCrossBilinear k _ _ p q n hpq a b)) := by
  rw [filtrationHomologyMul_def, ← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact congrArg _ (ι_singularHomologyKunnethPair_singularHomologyπ_tmul k _ _ p q n hpq a b)

variable (X x₀) in
/-- The relative homology `H_*(J_(r+1) X, J_r X; k)` of consecutive stages of the word-length
filtration as a graded module. -/
abbrev gradedFiltrationHomology (r : ℕ) : GradedObject ℕ (ModuleCat.{u} k) :=
  fun n ↦ (filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) n

section Projective

variable [∀ q, Module.Projective k ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
  (ModuleCat.of k k) q : ModuleCat.{u} k)]

include h hx₀ in
/-- If the reduced homology of `X` is projective, so is the relative homology of consecutive stages
of the word-length filtration. -/
theorem projective_singularHomology_filtrationPair (r n : ℕ) :
    Module.Projective k
      ((filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) n : ModuleCat.{u} k) := by
  induction r generalizing n with
  | zero => exact .of_equiv (letterHomologyIso (ModuleCat.of k k) h n).toLinearEquiv
  | succ r ih =>
    have := isIso_filtrationHomologyMul_of_flat h hx₀ k r n
    have := GradedObject.projective_tensorObj (gradedFiltrationHomology X x₀ k r)
      (fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q) n
    exact .of_equiv (asIso (filtrationHomologyMul h hx₀ k r n)).toLinearEquiv

end Projective

section Flat

variable [∀ q, Module.Flat k ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
  (ModuleCat.of k k) q : ModuleCat.{u} k)]

include h hx₀ in
/-- If the reduced homology of `X` is flat, so is the relative homology of consecutive stages of the
word-length filtration. -/
theorem flat_singularHomology_filtrationPair (r n : ℕ) :
    Module.Flat k
      ((filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) n : ModuleCat.{u} k) := by
  induction r generalizing n with
  | zero => exact .of_linearEquiv (letterHomologyIso (ModuleCat.of k k) h n).symm.toLinearEquiv
  | succ r ih =>
    have := isIso_filtrationHomologyMul_of_flat h hx₀ k r n
    have := GradedObject.flat_tensorObj (gradedFiltrationHomology X x₀ k r)
      (fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q) n
    exact .of_linearEquiv (asIso (filtrationHomologyMul h hx₀ k r n)).symm.toLinearEquiv

/-- **The relative homology of the word-length filtration is the tensor powers of the reduced
homology**: `H_*(X, x₀; k)^{⊗(r + 1)} ≅ H_*(J_(r+1) X, J_r X; k)` as graded modules, for a space `X`
whose basepoint is closed and has a neighbourhood that deforms into it, and whose reduced homology
is flat over `k`. The isomorphism multiplies letters. -/
def reducedHomologyTensorPowIso : ∀ r : ℕ,
    tensorPow (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) (r + 1) ≅
      gradedFiltrationHomology X x₀ k r
  | 0 => ρ_ (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) ≪≫
      GradedObject.isoMk _ _ fun n ↦ letterHomologyIso (ModuleCat.of k k) h n
  | r + 1 =>
    have := flat_singularHomology_filtrationPair h hx₀ k r
    have := isIso_filtrationHomologyMul_of_flat h hx₀ k r
    (tensorPowSuccIso (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) (r + 1)).symm ≪≫
      whiskerRightIso (reducedHomologyTensorPowIso r)
        (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) ≪≫
        GradedObject.isoMk _ _ fun n ↦ asIso (filtrationHomologyMul h hx₀ k r n)

/-- On the first tensor power the isomorphism sends points to letters. -/
theorem reducedHomologyTensorPowIso_hom_zero :
    (reducedHomologyTensorPowIso h hx₀ k 0).hom =
      (ρ_ (gradedReducedSingularHomology (ModuleCat.of k k) X x₀)).hom ≫
        fun n ↦ (letterHomologyIso (ModuleCat.of k k) h n).hom :=
  (rfl)

/-- On the next tensor power the isomorphism is the product with the reduced homology of `X`. -/
theorem reducedHomologyTensorPowIso_hom_succ (r : ℕ) :
    (reducedHomologyTensorPowIso h hx₀ k (r + 1)).hom =
      (tensorPowSuccIso (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) (r + 1)).inv ≫
        (reducedHomologyTensorPowIso h hx₀ k r).hom ▷
          gradedReducedSingularHomology (ModuleCat.of k k) X x₀ ≫
            fun n ↦ filtrationHomologyMul h hx₀ k r n :=
  (rfl)

/-- **Naturality** of the isomorphism of the tensor powers of the reduced homology with the relative
homology of the word-length filtration, in pointed maps. -/
@[reassoc]
theorem reducedHomologyTensorPowIso_hom_naturality {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    [∀ q, Module.Flat k ((TopPair.ofSubset (X := TopCat.of Y) {y₀}).singularHomology
      (ModuleCat.of k k) q : ModuleCat.{u} k)]
    (f : C(X, Y)) (hf : f x₀ = y₀) (hy : IsClosed ({y₀} : Set Y))
    (hy₀ : Nonempty (NeighborhoodDeformation ({y₀} : Set Y))) (r : ℕ) :
    tensorPowMap (gradedReducedSingularHomologyMap (ModuleCat.of k k) f hf) (r + 1) ≫
        (reducedHomologyTensorPowIso hy hy₀ k r).hom =
      (reducedHomologyTensorPowIso h hx₀ k r).hom ≫
        fun n ↦ TopPair.singularHomologyMap (filtrationPairMap f hf r) (ModuleCat.of k k) n := by
  induction r with
  | zero =>
    rw [reducedHomologyTensorPowIso_hom_zero, reducedHomologyTensorPowIso_hom_zero,
      tensorPowMap_succ, tensorPowMap_zero, tensorHom_id, rightUnitor_naturality_assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·)
      (funext fun n ↦ letterHomologyIso_hom_naturality (ModuleCat.of k k) h f hf hy n)
  | succ r ih =>
    rw [reducedHomologyTensorPowIso_hom_succ, reducedHomologyTensorPowIso_hom_succ,
      ← cancel_epi
        (tensorPowSuccIso (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) (r + 1)).hom,
      ← tensorPowSuccIso_hom_naturality_assoc, Iso.hom_inv_id_assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, tensorHom_comp_whiskerRight_assoc, ih,
      ← whiskerRight_comp_tensorHom_assoc, GradedObject.tensorHom_eq]
    refine congrArg (_ ≫ ·) (funext fun n ↦ ?_)
    rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp]
    exact filtrationHomologyMul_naturality h hx₀ k f hf hy hy₀ r n

end Flat

end Kunneth

end JamesReducedProduct

end TauCeti
