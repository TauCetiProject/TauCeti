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
public import TauCeti.AlgebraicTopology.Singular.RelativeHomeomorphism
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.CategoryTheory.GradedObject.Module

/-!
# The relative homology of the word-length filtration of the James reduced product

Let `X` be a space whose basepoint `x₀` is closed and has the homotopy extension property, for
instance a vertex of a CW complex, and let `J_r X` be the reduced words of length at most `r` in the
James reduced product `J X`. This file computes the relative homology of consecutive stages:
`H_*(J_(r+1) X, J_r X; k)` is the `(r + 1)`-fold tensor power of the reduced homology
`H_*(X, x₀; k)` when the latter is projective over the commutative ring `k`, in particular when `k`
is a field (`TauCeti.JamesReducedProduct.reducedHomologyTensorPowerIso`).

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

## Main definitions

* `TauCeti.JamesReducedProduct.filtrationNeighborhoodDeformation`: the deformation of a
  neighbourhood of `J_r X` in `J_(r+1) X` into `J_r X`.
* `TauCeti.JamesReducedProduct.filtrationMulLetter`: the map `k(J_r X × X) ⟶ J_(r+1) X`.
* `TauCeti.JamesReducedProduct.filtrationProdPairHomologyIso`: the isomorphism above.
* `TauCeti.JamesReducedProduct.letterHomologyIso`: the isomorphism `Hₙ(X, x₀) ≅ Hₙ(J_1 X, J_0 X)`.
* `TauCeti.JamesReducedProduct.filtrationHomologyMul`: the product
  `⨁_{p + q = n} Hₚ(J_(r+1) X, J_r X; k) ⊗ H_q(X, x₀; k) ⟶ Hₙ(J_(r+2) X, J_(r+1) X; k)`.
* `TauCeti.JamesReducedProduct.reducedHomologyTensorPower`: the tensor powers of `H_*(X, x₀; k)`.
* `TauCeti.JamesReducedProduct.reducedHomologyTensorPowerIso`: the isomorphism of the
  `(r + 1)`-fold tensor power with `H_*(J_(r+1) X, J_r X; k)`.

## Main results

* `TauCeti.JamesReducedProduct.isQuotientMap_filtrationMulLetter`,
  `TauCeti.JamesReducedProduct.injOn_filtrationMulLetter`: multiplication by a letter is a quotient
  map, injective off the previous stage.
* `TauCeti.JamesReducedProduct.singularHomologyMap_comp_filtrationProdPairHomologyIso_hom`: the
  isomorphism is given by multiplication on every map from a compactly generated space.
* `TauCeti.JamesReducedProduct.isIso_filtrationHomologyMul_of_projective`,
  `TauCeti.JamesReducedProduct.isIso_filtrationHomologyMul_of_isSemisimpleRing`: the product is an
  isomorphism.
* `TauCeti.JamesReducedProduct.filtrationHomologyMul_naturality`: it is natural in pointed maps.
* `TauCeti.JamesReducedProduct.projective_singularHomology_filtrationPair`: the relative homology of
  consecutive stages is projective when the reduced homology of `X` is.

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

/-- **A neighbourhood of `J_r X` in `J_(r+1) X` deforms into `J_r X`.** The deformation of an NDR
pair `(X, x₀)`, applied to every letter of a word, preserves the word-length filtration. At time `1`
it sends every word of `r + 1` letters, one of them near the basepoint, to a word of at most `r`
letters. -/
def filtrationNeighborhoodDeformation (N : NDRPair ({x₀} : Set X)) (r : ℕ) :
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
    have hx₀ : x₀ ∉ N.control ⁻¹' {1} := fun hx ↦
      zero_ne_one (((N.control_eq_zero_iff x₀).2 rfl).symm.trans hx)
    have hC := isClosed_image_mk_univ_pi N.isClosed (r := r + 1) (s := N.control ⁻¹' {1})
      (isClosed_singleton.preimage N.control.continuous)
    refine Filter.mem_of_superset
      ((hC.preimage continuous_subtypeVal).isOpen_compl.mem_nhdsSet.2 ?_) fun w hw ↦ ?_
    · rintro w hw ⟨v, hv, hvw⟩
      obtain ⟨i, hi⟩ := mem_fatWedge_iff.1
        (mk_mem_filtration_iff_mem_fatWedge.1 (mem_of_eq_of_mem hvw hw))
      exact hx₀ (mem_of_eq_of_mem hi.symm (hv i (mem_univ i)))
    · obtain ⟨v, rfl⟩ := filtrationMk_surjective w
      -- Some letter is moved to the basepoint.
      obtain ⟨i, hi⟩ : ∃ i, N.control (v i) ≠ 1 := by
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
      exact mk_mem_filtration_iff_mem_fatWedge.2
        (mem_fatWedge_iff.2 ⟨i, N.deformation_one_mem (unitInterval.lt_one_iff_ne_one.2 hi)⟩)

/-- The deformation of a stage applies the deformation of `X` to every letter. -/
@[simp]
theorem coe_filtrationNeighborhoodDeformation_deformation (N : NDRPair ({x₀} : Set X)) (r : ℕ)
    (p : I × filtration X x₀ (r + 1)) :
    ((filtrationNeighborhoodDeformation N r).deformation p : JamesReducedProduct X x₀) =
      map (N.homotopyRel.toHomotopy.curry p.1)
        (N.homotopyRel.curry_apply_eq (ContinuousMap.id_apply x₀) p.1) p.2 :=
  (coe_filtrationMapHomotopy _ _ _ _).trans (mapHomotopy_apply _ _ _)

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
    refine (JamesReducedProduct.continuous_mul
      (continuous_subtypeVal.comp (continuous_fst.comp h)) ?_).subtype_mk _
    simpa only [mk_fin_one, Function.comp_apply] using continuous_mk (x₀ := x₀)
      (continuous_pi fun _ : Fin 1 ↦ continuous_snd.comp h)

@[simp]
theorem coe_filtrationMulLetter {r : ℕ} (z : filtrationProdLetter X x₀ r) :
    (filtrationMulLetter X x₀ r z : JamesReducedProduct X x₀) =
      ((WithGeneratedByTopology.equiv z).1 : JamesReducedProduct X x₀) *
        letter (WithGeneratedByTopology.equiv z).2 :=
  (rfl)

/-- When the basepoint is closed, the multiplication by a letter `k(J_r X × X) ⟶ J_(r+1) X` is a
quotient map: a compact family of words of length `r + 1` lifts by splitting off the last letter. -/
theorem isQuotientMap_filtrationMulLetter (h : IsClosed ({x₀} : Set X)) (r : ℕ) :
    IsQuotientMap (filtrationMulLetter X x₀ r) := by
  refine isQuotientMap_of_forall_exists_lift h (filtrationMulLetter X x₀ r).continuous fun S g ↦ ?_
  let g' : C(S, filtration X x₀ r × X) :=
    ⟨fun t ↦ (⟨mk (Fin.init (g t)), mk_mem_filtration _⟩, g t (Fin.last r)),
      ((continuous_mk (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp
        g.continuous)).subtype_mk _).prodMk ((continuous_apply _).comp g.continuous)⟩
  refine ⟨g'.toGeneratedBy fun K : CompHaus.{u} ↦ K, fun t ↦ ?_⟩
  rw [coe_filtrationMulLetter, ContinuousMap.toGeneratedBy_apply, Equiv.apply_symm_apply]
  exact (mk_snoc _ _).symm.trans (congrArg mk (Fin.snoc_init_self _))

/-! ### The homology of a stage relative to the previous one -/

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
def filtrationMulLetterPair (r : ℕ) :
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

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C)

/-- **Multiplication by a letter is a relative homology isomorphism**, from the product of the pairs
`(J_(r+1) X, J_r X)` and `(X, x₀)` with its compactly generated topology to
`(J_(r+2) X, J_(r+1) X)`. -/
theorem isIso_singularHomologyMap_filtrationMulLetterPair (h : IsClosed ({x₀} : Set X))
    (hx₀ : HasHomotopyExtensionProperty ({x₀} : Set X)) (r n : ℕ) :
    IsIso (TopPair.singularHomologyMap (filtrationMulLetterPair X x₀ r) R n) := by
  obtain ⟨N⟩ := nonempty_ndrPair_iff.2 ⟨h, hx₀⟩
  let D : C(I × filtration X x₀ (r + 1), filtration X x₀ (r + 1)) :=
    (filtrationNeighborhoodDeformation N r).deformation
  let e : filtrationProdLetter X x₀ (r + 1) ≃ filtration X x₀ (r + 1) × X :=
    WithGeneratedByTopology.equiv
  have he : Continuous e := WithGeneratedByTopology.continuous_equiv
  let f : C(I × filtrationProdLetter X x₀ (r + 1), filtration X x₀ (r + 1) × X) :=
    ⟨fun p ↦ (D (p.1, (e p.2).1), N.deformation (p.1, (e p.2).2)), by fun_prop⟩
  let H := f.toGeneratedBy fun K : CompHaus.{u} ↦ K
  have hH (p : I × filtrationProdLetter X x₀ (r + 1)) : e (H p) = f p :=
    (congrArg e (f.toGeneratedBy_apply p)).trans (e.apply_symm_apply _)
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
    (filtrationNeighborhoodDeformation N (r + 1)) H (fun z ↦ ?_) (fun t z ↦ ?_) n
  · refine e.injective ((hH _).trans ?_)
    exact Prod.ext ((filtrationNeighborhoodDeformation N r).deformation_zero _)
      (N.deformation_zero _)
  · refine Subtype.ext ((coe_filtrationMulLetter _).trans ?_)
    refine Eq.trans ?_ (coe_filtrationNeighborhoodDeformation_deformation N (r + 1) _).symm
    refine Eq.trans ?_ (congrArg _ (coe_filtrationMulLetter z)).symm
    rw [map_mul, map_letter]
    exact congrArg₂ (· * letter ·)
      ((congrArg (fun q ↦ (q.1 : JamesReducedProduct X x₀)) (hH _)).trans
        (coe_filtrationNeighborhoodDeformation_deformation N r _))
      ((congrArg Prod.snd (hH _)).trans (N.homotopyRel_apply (t, (e z).2)).symm)

variable (X x₀) in
/-- The identity from the compactly generated to the ordinary product topology, as a map of pairs.
-/
def filtrationProdCounitPair (r : ℕ) :
    filtrationProdLetterPair X x₀ r ⟶ filtrationProdPair X x₀ r :=
  TopPair.ofSubsetMap (filtrationProdCounit X x₀ r) (mapsTo_preimage _ _)

/-- The compactly generated and the ordinary product of the pairs `(J_(r+1) X, J_r X)` and `(X, x₀)`
have the same relative homology. -/
theorem isIso_singularHomologyMap_filtrationProdCounitPair (r n : ℕ) :
    IsIso (TopPair.singularHomologyMap (filtrationProdCounitPair X x₀ r) R n) :=
  TopPair.isIso_singularHomologyMap_ofSubsetMap_generatedByCounit R
    (fun K : CompHaus.{u} ↦ K) (filtrationProdSubspace X x₀ r) n

variable (h : IsClosed ({x₀} : Set X)) (hx₀ : HasHomotopyExtensionProperty ({x₀} : Set X))

/-- **The relative homology of consecutive stages from the previous ones**: the isomorphism
`Hₙ(J_(r+1) X × X, J_r X × X ∪ J_(r+1) X × {x₀}; R) ≅ Hₙ(J_(r+2) X, J_(r+1) X; R)` induced by
multiplication by a letter, for a closed basepoint with the homotopy extension property. The
product carries the product topology, for which multiplication need not be continuous; the
isomorphism is determined by its values on maps from compactly generated spaces
(`TauCeti.JamesReducedProduct.singularHomologyMap_comp_filtrationProdPairHomologyIso_hom`). -/
def filtrationProdPairHomologyIso (r n : ℕ) :
    (filtrationProdPair X x₀ r).singularHomology R n ≅
      (filtrationPair X x₀ (r + 1)).singularHomology R n :=
  have := isIso_singularHomologyMap_filtrationProdCounitPair (x₀ := x₀) R r n
  have := isIso_singularHomologyMap_filtrationMulLetterPair R h hx₀ r n
  (asIso (TopPair.singularHomologyMap (filtrationProdCounitPair X x₀ r) R n)).symm ≪≫
    asIso (TopPair.singularHomologyMap (filtrationMulLetterPair X x₀ r) R n)

/-- On the compactly generated product, the isomorphism is induced by multiplication by a letter. -/
@[reassoc (attr := simp)]
theorem singularHomologyMap_counitPair_comp_filtrationProdPairHomologyIso_hom (r n : ℕ) :
    TopPair.singularHomologyMap (filtrationProdCounitPair X x₀ r) R n ≫
        (filtrationProdPairHomologyIso R h hx₀ r n).hom =
      TopPair.singularHomologyMap (filtrationMulLetterPair X x₀ r) R n := by
  simp [filtrationProdPairHomologyIso]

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
  have hg' : g' ≫ filtrationProdCounit X x₀ r = g :=
    TopCat.hom_ext g.hom.counit_comp_toGeneratedBy
  have hg'S : MapsTo g' S (filtrationProdCounit X x₀ r ⁻¹' filtrationProdSubspace X x₀ r) :=
    fun z hz ↦ mem_preimage.2 <| by
      rw [← ConcreteCategory.comp_apply, hg']
      exact hg hz
  have hz (z : Z) : WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) (g' z) = g z :=
    (filtrationProdCounit_apply _).symm.trans (ConcreteCategory.congr_hom hg' z)
  have hφ' : g' ≫ TopCat.ofHom (filtrationMulLetter X x₀ (r + 1)) = φ :=
    TopCat.ext fun z ↦ Subtype.ext <| (coe_filtrationMulLetter _).trans <|
      (congrArg (fun p : filtration X x₀ (r + 1) × X ↦
        (p.1 : JamesReducedProduct X x₀) * letter p.2) (hz z)).trans (hφ z).symm
  rw [← TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hg'S (mapsTo_preimage _ _) hg hg',
    ← TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hg'S
      (mapsTo_filtrationMulLetter r) hφS hφ',
    TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (singularHomologyMap_counitPair_comp_filtrationProdPairHomologyIso_hom ..)

section Naturality

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)

/-- The map of stages induced by a pointed map carries `J_r X` into `J_r Y`. -/
theorem mapsTo_filtrationMap (r : ℕ) :
    MapsTo (TopCat.ofHom (filtrationMap f hf (r + 1)))
      {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r}
      {w | (w : JamesReducedProduct Y y₀) ∈ filtration Y y₀ r} :=
  fun w hw ↦ (congrArg (· ∈ filtration Y y₀ r) (coe_filtrationMap f hf (r + 1) w)).mpr
    (mapsTo_map_filtration f hf r hw)

/-- The map of pairs `(J_(r+1) X, J_r X) ⟶ (J_(r+1) Y, J_r Y)` induced by a pointed map. -/
def filtrationPairMap (r : ℕ) : filtrationPair X x₀ r ⟶ filtrationPair Y y₀ r :=
  TopPair.ofSubsetMap (TopCat.ofHom (filtrationMap f hf (r + 1))) (mapsTo_filtrationMap f hf r)

theorem filtrationPairMap_fst (r : ℕ) : TopPair.Hom.fst (filtrationPairMap f hf r) =
    TopCat.ofHom (filtrationMap f hf (r + 1)) :=
  TopPair.ofSubsetMap_fst _ _

@[simp]
theorem filtrationPairMap_id (r : ℕ) :
    filtrationPairMap (ContinuousMap.id X) (ContinuousMap.id_apply x₀) r =
      𝟙 (filtrationPair X x₀ r) :=
  TopPair.hom_ext_of_fst _ <| (filtrationPairMap_fst _ _ r).trans
    (congrArg TopCat.ofHom (filtrationMap_id (r + 1)))

theorem filtrationPairMap_comp {Z : Type u} [TopologicalSpace Z] {z₀ : Z} (g : C(Y, Z))
    (hg : g y₀ = z₀) (r : ℕ) :
    filtrationPairMap (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) r =
      filtrationPairMap f hf r ≫ filtrationPairMap g hg r :=
  TopPair.hom_ext_of_fst _ <| by
    rw [TopPair.Hom.fst_comp, filtrationPairMap_fst, filtrationPairMap_fst, filtrationPairMap_fst,
      filtrationMap_comp g hg f hf, TopCat.ofHom_comp]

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
    (hy₀ : HasHomotopyExtensionProperty ({y₀} : Set Y)) (r n : ℕ) :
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
    singularHomologyMap_counitPair_comp_filtrationProdPairHomologyIso_hom_assoc,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp_assoc,
    filtrationProdCounitPair, filtrationMulLetterPair, filtrationPairMap,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hc rfl,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hm rfl]
  refine singularHomologyMap_comp_filtrationProdPairHomologyIso_hom R hy hy₀ _ hc _ hm
    (fun z ↦ ?_) n
  -- Both sides apply `f` to every letter of the word and to the appended letter.
  refine (coe_filtrationMap f hf _ _).trans
    ((congrArg (map f hf) (coe_filtrationMulLetter z)).trans ?_)
  rw [map_mul, map_letter, ← filtrationProdCounit_apply]
  exact congrArg (· * letter _) (coe_filtrationMap f hf (r + 1) _).symm

end Naturality

section Letter

variable (X x₀) in
/-- The map `k(X) ⟶ J_1 X` sending a point to its letter, for the compactly generated topology on
`X`. -/
def filtrationLetter : C(WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X,
    filtration X x₀ (0 + 1)) where
  toFun z := ⟨letter (WithGeneratedByTopology.equiv z), letter_mem_filtration_one _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simpa only [mk_fin_one] using continuous_mk (x₀ := x₀) (g := fun
      (z : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) (_ : Fin 1) ↦
        WithGeneratedByTopology.equiv z)
      (continuous_pi fun _ ↦ WithGeneratedByTopology.continuous_equiv)

@[simp]
theorem coe_filtrationLetter (z : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) :
    (filtrationLetter X x₀ z : JamesReducedProduct X x₀) =
      letter (WithGeneratedByTopology.equiv z) :=
  (rfl)

include h in
/-- When the basepoint is closed, `k(X) ⟶ J_1 X` is a homeomorphism. -/
theorem isHomeomorph_filtrationLetter : IsHomeomorph (filtrationLetter X x₀) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨isQuotientMap_of_forall_exists_lift h
    (filtrationLetter X x₀).continuous fun S g ↦ ?_, fun z z' hz ↦
      WithGeneratedByTopology.equiv.injective (letter_injective (congrArg Subtype.val hz))⟩
  let g' : C(S, X) := ⟨fun t ↦ g t 0, (continuous_apply 0).comp g.continuous⟩
  refine ⟨g'.toGeneratedBy fun K : CompHaus.{u} ↦ K, fun t ↦ ?_⟩
  rw [coe_filtrationLetter, ContinuousMap.toGeneratedBy_apply, Equiv.apply_symm_apply]
  exact (mk_fin_one (g t)).symm

/-- A letter is the empty word exactly when it is the basepoint. -/
theorem filtrationLetter_mem_iff (z : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) :
    (filtrationLetter X x₀ z : JamesReducedProduct X x₀) ∈ filtration X x₀ 0 ↔
      WithGeneratedByTopology.equiv z = x₀ := by
  rw [coe_filtrationLetter, filtration_zero, mem_singleton_iff, letter_eq_one_iff]

variable (X x₀) in
/-- The identity `(k(X), x₀) ⟶ (X, x₀)` from the compactly generated topology of `X`. -/
private def letterCounitPair : TopPair.ofSubset
    (X := TopCat.of (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X))
      (WithGeneratedByTopology.counit (fun K : CompHaus.{u} ↦ K) X ⁻¹' {x₀}) ⟶
        TopPair.ofSubset (X := TopCat.of X) {x₀} :=
  TopPair.ofSubsetMap (TopCat.ofHom (WithGeneratedByTopology.counit _ X)) (mapsTo_preimage _ _)

private theorem isIso_singularHomologyMap_letterCounitPair (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (letterCounitPair X x₀) R n) :=
  TopPair.isIso_singularHomologyMap_ofSubsetMap_generatedByCounit (X := TopCat.of X) R _ {x₀} n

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
  have := isIso_singularHomologyMap_letterCounitPair (x₀ := x₀) R n
  (asIso (TopPair.singularHomologyMap (letterCounitPair X x₀) R n)).symm ≪≫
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
  let g' : Z ⟶ TopCat.of (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) :=
    TopCat.ofHom (g.hom.toGeneratedBy fun K : CompHaus.{u} ↦ K)
  have hz (z : Z) : WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) (g' z) = g z :=
    (congrArg _ (g.hom.toGeneratedBy_apply z)).trans
      (WithGeneratedByTopology.equiv.apply_symm_apply _)
  have hg'S : MapsTo g' S (WithGeneratedByTopology.counit (fun K : CompHaus.{u} ↦ K) X ⁻¹' {x₀}) :=
    fun z hs ↦ mem_preimage.2 <| mem_singleton_iff.2 <|
      ((WithGeneratedByTopology.counit_apply (X := X) _ _).trans (hz z)).trans (hg hs)
  have h₁ : TopPair.ofSubsetMap g' hg'S ≫ letterCounitPair X x₀ = TopPair.ofSubsetMap g hg :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hg
      (TopCat.ext fun z ↦ (WithGeneratedByTopology.counit_apply (X := X) _ _).trans (hz z))
  have h₂ : TopPair.ofSubsetMap g' hg'S ≫ (letterPairIso h).hom = TopPair.ofSubsetMap φ hφS := by
    rw [letterPairIso_hom]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hφS (TopCat.ext fun z ↦ Subtype.ext <|
      (coe_filtrationLetter _).trans ((congrArg letter (hz z)).trans (hφ z).symm))
  have := isIso_singularHomologyMap_letterCounitPair (x₀ := x₀) R n
  rw [← h₁, ← h₂, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
    Category.assoc]
  exact congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc
    (TopPair.singularHomologyMap (letterCounitPair X x₀) R n) _)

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

/-- **The product on the relative homology of the word-length filtration is an isomorphism** when
the modules `Hₚ(J_(r+1) X, J_r X; k)` are projective. They are as soon as the reduced homology of
`X` is projective (`TauCeti.JamesReducedProduct.projective_singularHomology_filtrationPair`). -/
theorem isIso_filtrationHomologyMul_of_projective (r : ℕ)
    [∀ p, Projective ((filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) p)] (n : ℕ) :
    IsIso (filtrationHomologyMul h hx₀ k r n) := by
  obtain ⟨N⟩ := hx₀.nonempty_neighborhoodDeformation
  have hr : range (TopPair.ofSubset (X := TopCat.of X) {x₀}).map = {x₀} :=
    TopPair.range_ofSubset_map
  have := isIso_singularHomologyKunnethPair_of_projective k
    (X := TopCat.of (filtration X x₀ (r + 1))) (Y := TopCat.of X)
    (A := {w | (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r}) (B := {x₀})
    (TopPair.isIso_singularHomologyMap_prodExcisionMap_of_neighborhoodDeformation _ _ _
      (hr.symm ▸ h) (hr.symm ▸ N)) n
  unfold filtrationHomologyMul
  infer_instance

/-- **The product on the relative homology of the word-length filtration is an isomorphism over a
field**, and over any commutative semisimple ring. -/
theorem isIso_filtrationHomologyMul_of_isSemisimpleRing [IsSemisimpleRing k] (r n : ℕ) :
    IsIso (filtrationHomologyMul h hx₀ k r n) :=
  have (p : ℕ) : Projective ((filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) p) :=
    have := Module.projective_of_isSemisimpleRing k
      ((filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) p : ModuleCat.{u} k)
    ModuleCat.projective_of_categoryTheory_projective _
  isIso_filtrationHomologyMul_of_projective h hx₀ k r n

/-- **Naturality** of the product on the relative homology of the word-length filtration, in pointed
maps. -/
@[reassoc]
theorem filtrationHomologyMul_naturality {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y))
    (hf : f x₀ = y₀) (hy : IsClosed ({y₀} : Set Y))
    (hy₀ : HasHomotopyExtensionProperty ({y₀} : Set Y)) (r n : ℕ) :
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
  rw [filtrationHomologyMul, filtrationHomologyMul, Category.assoc,
    ← filtrationProdPairHomologyIso_hom_naturality (ModuleCat.of k k) h hx₀ f hf hy hy₀]
  exact (reassoc_of% hK) _

/-- On the images of absolute classes `a ∈ Hₚ(J_(r+1) X; k)` and `b ∈ H_q(X; k)`, the product on the
relative homology of the word-length filtration is the image of the cross product `a × b` under the
isomorphism induced by multiplication by a letter. -/
theorem filtrationHomologyMul_singularHomologyπ_tmul (r p q n : ℕ) (hpq : p + q = n)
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
  rw [filtrationHomologyMul, ← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact congrArg _ (ι_singularHomologyKunnethPair_singularHomologyπ_tmul k _ _ p q n hpq a b)

variable (X x₀) in
/-- The tensor powers of the reduced homology `H_*(X, x₀; k)` as a graded module:
`reducedHomologyTensorPower X x₀ k r` is the `(r + 1)`-fold power, bracketed to the left. -/
def reducedHomologyTensorPower : ℕ → GradedObject ℕ (ModuleCat.{u} k)
  | 0 => fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q
  | r + 1 => GradedObject.Monoidal.tensorObj (reducedHomologyTensorPower r)
      fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q

/-- The first tensor power is the reduced homology of `X`. -/
theorem reducedHomologyTensorPower_zero : reducedHomologyTensorPower X x₀ k 0 =
    fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q :=
  (rfl)

/-- Each tensor power is the previous one tensored on the right with the reduced homology of `X`. -/
theorem reducedHomologyTensorPower_succ (r : ℕ) : reducedHomologyTensorPower X x₀ k (r + 1) =
    GradedObject.Monoidal.tensorObj (reducedHomologyTensorPower X x₀ k r)
      fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q :=
  (rfl)

section Projective

variable [hX : ∀ q, Projective
  ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q)]

include h hx₀ hX in
/-- If the reduced homology of `X` is projective, so is the relative homology of consecutive stages
of the word-length filtration. -/
theorem projective_singularHomology_filtrationPair (r n : ℕ) :
    Projective ((filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) n) := by
  induction r generalizing n with
  | zero => exact Projective.of_iso (letterHomologyIso (ModuleCat.of k k) h n) (hX n)
  | succ r ih =>
    have := isIso_filtrationHomologyMul_of_projective h hx₀ k r n
    have (p : ℕ) := ModuleCat.projective_of_module_projective
      ((filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) p)
    have (q : ℕ) := ModuleCat.projective_of_module_projective
      ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q)
    have := GradedObject.projective_tensorObj
      (fun p ↦ (filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) p)
      (fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology (ModuleCat.of k k) q) n
    exact Projective.of_iso (asIso (filtrationHomologyMul h hx₀ k r n))
      (ModuleCat.projective_of_categoryTheory_projective _)

/-- **The relative homology of the word-length filtration is the tensor powers of the reduced
homology**: `H_*(X, x₀; k)^{⊗(r + 1)} ≅ H_*(J_(r+1) X, J_r X; k)` as graded modules, for a space `X`
whose basepoint is closed and has the homotopy extension property and whose reduced homology is
projective over `k`. The isomorphism multiplies letters. -/
def reducedHomologyTensorPowerIso : ∀ r : ℕ, reducedHomologyTensorPower X x₀ k r ≅
    fun n ↦ (filtrationPair X x₀ r).singularHomology (ModuleCat.of k k) n
  | 0 => GradedObject.isoMk _ _ fun n ↦ letterHomologyIso (ModuleCat.of k k) h n
  | r + 1 =>
    have := projective_singularHomology_filtrationPair h hx₀ k r
    have := isIso_filtrationHomologyMul_of_projective h hx₀ k r
    GradedObject.Monoidal.tensorIso (reducedHomologyTensorPowerIso r) (Iso.refl _) ≪≫
      GradedObject.isoMk _ _ fun n ↦ asIso (filtrationHomologyMul h hx₀ k r n)

-- In the next two statements the transport along the equation of `reducedHomologyTensorPower` is an
-- identity, since these equations hold by definition.
/-- On the first tensor power the isomorphism sends points to letters. -/
theorem reducedHomologyTensorPowerIso_hom_zero (n : ℕ) :
    (reducedHomologyTensorPowerIso h hx₀ k 0).hom n =
      eqToHom (congrFun (reducedHomologyTensorPower_zero k) n) ≫
        (letterHomologyIso (ModuleCat.of k k) h n).hom :=
  (Category.id_comp _).symm

/-- On the next tensor power the isomorphism is the product with the reduced homology of `X`. -/
theorem reducedHomologyTensorPowerIso_hom_succ (r n : ℕ) :
    (reducedHomologyTensorPowerIso h hx₀ k (r + 1)).hom n =
      eqToHom (congrFun (reducedHomologyTensorPower_succ k r) n) ≫
        GradedObject.Monoidal.tensorHom (reducedHomologyTensorPowerIso h hx₀ k r).hom (𝟙 _) n ≫
          filtrationHomologyMul h hx₀ k r n :=
  (Category.id_comp _).symm

end Projective

end Kunneth

end JamesReducedProduct

end TauCeti
