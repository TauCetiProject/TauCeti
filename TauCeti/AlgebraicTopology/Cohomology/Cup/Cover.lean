/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Ring

/-!
# Products of cohomology classes over finite open covers

Let `k` be a commutative ring and `X` a space, with cohomology ring `H*(X; k) = ⨁ n, Hⁿ(X; k)`.
Say that a class `x` *vanishes on* a subset `U ⊆ X` when its pullback to `U` is zero. This file
proves that products of classes vanish on unions of open sets on which their factors vanish:

* if `x₁, …, x_r` vanish on open sets `U₁, …, U_r`, then the product `x₁ ⋯ x_r` vanishes on
  `U₁ ∪ ⋯ ∪ U_r` (`TopCat.singularCohomologyAlgHom_subtypeVal_list_prod_eq_zero`);
* in particular, when the `Uᵢ` cover `X`, the product `x₁ ⋯ x_r` is zero
  (`TopCat.singularCohomology_list_prod_eq_zero_of_biUnion_eq_univ`).

The case of two factors is the relative cup product `Hᵖ(X, U) × H^q(X, V) ⟶ Hⁿ(X, U ∪ V)`
(`TopCat.singularCohomology_mul_eq_zero_of_union_eq_univ`); the general case follows by
induction on the number of factors, restricting to the union of the last `r - 1` open sets at each
step. A class vanishes on the image of an embedding `f` exactly when its pullback along `f`
vanishes (`TopCat.singularCohomologyAlgHom_subtypeVal_range_eq_zero_iff`), so the open sets may as
well be given as the images of open embeddings.

The file also compares the cohomology of `X` with that of an open subset. If `j : Y ⟶ X` is an
open embedding, `W` an open set with `range j ∪ W = X` and `e` a class vanishing on `W`, then `e`
annihilates the kernel and the cokernel of the restriction `j^* : H*(X; k) → H*(Y; k)`:
`e * x = 0` whenever `j^* x = 0` (`TopCat.mul_eq_zero_of_singularCohomologyAlgHom_eq_zero`), by
the relative cup product for the cover `{W, range j}`, and `j^* e * z` lies in the image of `j^*`
for every class `z` of `Y` (`TopCat.exists_singularCohomologyAlgHom_eq_mul`), by gluing `e * z`
on `range j` with `0` on `W` through Mayer–Vietoris
(`TopCat.exists_singularCohomologyAlgHom_subtypeVal_eq`). This is the form in which the
localization theorem of equivariant cohomology compares a space with a neighbourhood of its fixed
points.

## Main results

* `TopCat.singularCohomologyAlgHom_eq_zero_of_range_subset`: a class vanishing on `U` has zero
  pullback along every map with image in `U`.
* `TopCat.singularCohomologyAlgHom_subtypeVal_range_eq_zero_iff`: a class vanishes on the image of
  an embedding exactly when its pullback along the embedding vanishes.
* `TopCat.singularCohomologyAlgHom_subtypeVal_mul_eq_zero`: classes vanishing on open sets `U` and
  `V` have a product vanishing on `U ∪ V`.
* `TopCat.singularCohomologyAlgHom_subtypeVal_list_prod_eq_zero`: classes vanishing on open sets
  `Uᵢ` have a product vanishing on `⋃ᵢ Uᵢ`.
* `TopCat.singularCohomology_list_prod_eq_zero_of_biUnion_eq_univ`: classes vanishing on the
  members of a finite open cover have zero product.
* `TopCat.mul_eq_zero_of_singularCohomologyAlgHom_eq_zero`,
  `TopCat.exists_singularCohomologyAlgHom_eq_mul`: for an open embedding `j : Y ⟶ X`, a class
  vanishing on an open set `W` with `range j ∪ W = X` kills the kernel and the cokernel of the
  restriction `j^*`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, the relative cup product `Hᵏ(X, A) × Hˡ(X, B) ⟶ Hᵏ⁺ˡ(X, A ∪ B)` for open `A` and `B`.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3 (the localization theorem).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Set Topology

namespace TopCat

variable {k : Type w} [CommRing k] {X Y : TopCat.{w}}

/-! ### Classes vanishing on subsets -/

/-- A class vanishing on `U` has zero pullback along every map `f : Y ⟶ X` with image in `U`,
since `f` factors through the inclusion of `U`. -/
theorem singularCohomologyAlgHom_eq_zero_of_range_subset (f : Y ⟶ X) {U : Set X}
    (hf : range f ⊆ U)
    {x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (hx : singularCohomologyAlgHom (ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩) x = 0) :
    singularCohomologyAlgHom f x = 0 := by
  have hfac : f = ofHom ⟨codRestrict f U fun y ↦ hf ⟨y, rfl⟩,
      f.hom.continuous.codRestrict _⟩ ≫ ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩ :=
    TopCat.ext fun _ ↦ rfl
  rw [hfac, singularCohomologyAlgHom_comp, AlgHom.comp_apply, hx, map_zero]

/-- **Vanishing on the image of an embedding.** For an embedding `f : Y ⟶ X`, a class of `X`
vanishes on the image of `f` exactly when its pullback along `f` vanishes. -/
theorem singularCohomologyAlgHom_subtypeVal_range_eq_zero_iff (f : Y ⟶ X) (hf : IsEmbedding f)
    {x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)} :
    singularCohomologyAlgHom (ofHom ⟨((↑) : range f → X), continuous_subtypeVal⟩) x = 0 ↔
      singularCohomologyAlgHom f x = 0 := by
  refine ⟨singularCohomologyAlgHom_eq_zero_of_range_subset f subset_rfl, fun h ↦ ?_⟩
  -- The inclusion of the image is the inverse of the homeomorphism `Y ≃ₜ range f`, followed by `f`.
  have hfac : ofHom ⟨((↑) : range f → X), continuous_subtypeVal⟩ =
      ofHom hf.toHomeomorph.symm.toContinuousMap ≫ f :=
    TopCat.ext fun y ↦
      (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply y)).symm.trans
        (hf.toHomeomorph_apply_coe _)
  rw [hfac, singularCohomologyAlgHom_comp, AlgHom.comp_apply, h, map_zero]

/-! ### Products over open covers -/

/-- **Products vanish on unions.** If `x` vanishes on an open set `U` and `y` on an open set `V`,
then `x * y` vanishes on every subset `S` of `U ∪ V`. -/
theorem singularCohomologyAlgHom_subtypeVal_mul_eq_zero {U V S : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hS : S ⊆ U ∪ V)
    {x y : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (hx : singularCohomologyAlgHom (ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩) x = 0)
    (hy : singularCohomologyAlgHom (ofHom ⟨((↑) : V → X), continuous_subtypeVal⟩) y = 0) :
    singularCohomologyAlgHom (ofHom ⟨((↑) : S → X), continuous_subtypeVal⟩) (x * y) = 0 := by
  -- On `S`, the preimages of `U` and `V` are open and cover `S`, and the pullbacks of `x` and `y`
  -- vanish on them in every degree.
  have hvan : ∀ {W : Set X} {z : ⨁ n,
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)},
      singularCohomologyAlgHom (ofHom ⟨((↑) : W → X), continuous_subtypeVal⟩) z = 0 → ∀ n,
        TopCat.singularCohomologyMap
          (ofHom ⟨((↑) : ((↑) ⁻¹' W : Set S) → S), continuous_subtypeVal⟩) n
          (singularCohomologyAlgHom (ofHom ⟨((↑) : S → X), continuous_subtypeVal⟩) z n) = 0 := by
    intro W z hz n
    rw [← singularCohomologyAlgHom_apply, ← AlgHom.comp_apply, ← singularCohomologyAlgHom_comp,
      singularCohomologyAlgHom_eq_zero_of_range_subset _ ?_ hz, DirectSum.zero_apply]
    rintro _ ⟨y, rfl⟩
    exact y.property
  rw [map_mul]
  exact singularCohomology_mul_eq_zero_of_union_eq_univ (hU.preimage continuous_subtypeVal)
    (hV.preimage continuous_subtypeVal) (eq_univ_of_forall fun y : S ↦ hS y.property) (hvan hx)
    (hvan hy)

/-- **Products of classes vanishing on open sets.** If each factor `xᵢ`, `i ∈ l`, vanishes on an
open set `Uᵢ`, then the product `∏_{i ∈ l} xᵢ`, taken in the order of the list `l`, vanishes on
every subset `S` of `⋃_{i ∈ l} Uᵢ`. -/
theorem singularCohomologyAlgHom_subtypeVal_list_prod_eq_zero {ι : Type*} {U : ι → Set X}
    {x : ι → ⨁ n,
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    {l : List ι} (hU : ∀ i ∈ l, IsOpen (U i))
    (hx : ∀ i ∈ l,
      singularCohomologyAlgHom (ofHom ⟨((↑) : U i → X), continuous_subtypeVal⟩) (x i) = 0)
    {S : Set X} (hS : S ⊆ ⋃ i ∈ l, U i) :
    singularCohomologyAlgHom (ofHom ⟨((↑) : S → X), continuous_subtypeVal⟩) (l.map x).prod = 0 := by
  induction l generalizing S with
  | nil =>
    -- The empty union is empty, and so is `S`, whose cohomology ring is trivial.
    have : IsEmpty (of S) := ⟨fun y ↦ by simpa using hS y.property⟩
    exact Subsingleton.elim _ _
  | cons i l ih =>
    have hU' : ∀ j ∈ l, IsOpen (U j) := fun j hj ↦ hU j (List.mem_cons_of_mem i hj)
    rw [List.map_cons, List.prod_cons]
    refine singularCohomologyAlgHom_subtypeVal_mul_eq_zero (hU i List.mem_cons_self)
      (isOpen_iUnion fun j ↦ isOpen_iUnion fun hj ↦ hU' j hj) (hS.trans ?_)
      (hx i List.mem_cons_self) (ih hU' (fun j hj ↦ hx j (List.mem_cons_of_mem i hj)) subset_rfl)
    simp only [List.mem_cons, iUnion_or, iUnion_iUnion_eq_left, iUnion_union_distrib]
    exact subset_rfl

/-- **Classes vanishing on the members of a finite open cover have zero product.** If the open
sets `Uᵢ`, `i ∈ l`, cover `X` and each `xᵢ` vanishes on `Uᵢ`, then `∏_{i ∈ l} xᵢ = 0`. -/
theorem singularCohomology_list_prod_eq_zero_of_biUnion_eq_univ {ι : Type*} {U : ι → Set X}
    {x : ι → ⨁ n,
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    {l : List ι} (hU : ∀ i ∈ l, IsOpen (U i))
    (hx : ∀ i ∈ l,
      singularCohomologyAlgHom (ofHom ⟨((↑) : U i → X), continuous_subtypeVal⟩) (x i) = 0)
    (hcover : ⋃ i ∈ l, U i = univ) :
    (l.map x).prod = 0 := by
  have h := singularCohomologyAlgHom_eq_zero_of_range_subset (𝟙 X) (subset_univ _)
    (singularCohomologyAlgHom_subtypeVal_list_prod_eq_zero hU hx hcover.ge)
  rwa [singularCohomologyAlgHom_id, AlgHom.id_apply] at h

/-! ### Classes vanishing on an open neighbourhood of the complement of an open subset -/

/-- **A class vanishing on an open neighbourhood of the complement of an open subset kills classes
vanishing on that subset.** Let `j : Y ⟶ X` be an open embedding and `W` an open set with
`range j ∪ W = X`. If `e` vanishes on `W` and `x` has zero pullback `j^* x`, then `e * x = 0`. So
`e` annihilates the kernel of the restriction `j^* : H*(X; k) → H*(Y; k)`. -/
theorem mul_eq_zero_of_singularCohomologyAlgHom_eq_zero (j : Y ⟶ X) (hj : IsOpenEmbedding j)
    {W : Set X} (hW : IsOpen W) (hcover : range j ∪ W = univ)
    {e x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (he : singularCohomologyAlgHom (ofHom ⟨((↑) : W → X), continuous_subtypeVal⟩) e = 0)
    (hx : singularCohomologyAlgHom j x = 0) : e * x = 0 := by
  rw [← singularCohomologyAlgHom_subtypeVal_range_eq_zero_iff j hj.isEmbedding] at hx
  have hdeg {Z : Set X} {c : ⨁ n,
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
      (hc : singularCohomologyAlgHom (ofHom ⟨((↑) : Z → X), continuous_subtypeVal⟩) c = 0)
      (n : ℕ) :
      TopCat.singularCohomologyMap (ofHom ⟨((↑) : Z → X), continuous_subtypeVal⟩) n (c n) = 0 := by
    rw [← singularCohomologyAlgHom_apply, hc, DirectSum.zero_apply]
  exact singularCohomology_mul_eq_zero_of_union_eq_univ hW hj.isOpen_range
    (by rw [union_comm, hcover]) (hdeg he) (hdeg hx)

/-- **Classes of an open subset extend after multiplication by a class vanishing on an open
neighbourhood of its complement.** Let `j : Y ⟶ X` be an open embedding and `W` an open set with
`range j ∪ W = X`. If `e` vanishes on `W`, then for every class `z` of `Y` the product `j^* e * z`
is the pullback `j^* y` of a class `y` of `X`. So multiplication by `j^* e` carries `H*(Y; k)`
into the image of the restriction `j^* : H*(X; k) → H*(Y; k)`. -/
theorem exists_singularCohomologyAlgHom_eq_mul (j : Y ⟶ X) (hj : IsOpenEmbedding j)
    {W : Set X} (hW : IsOpen W) (hcover : range j ∪ W = univ)
    {e : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (he : singularCohomologyAlgHom (ofHom ⟨((↑) : W → X), continuous_subtypeVal⟩) e = 0)
    (z : ⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) :
    ∃ y : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w),
      singularCohomologyAlgHom j y = singularCohomologyAlgHom j e * z := by
  -- The map `j` is the homeomorphism `h : Y ≃ₜ range j` followed by the inclusion of `range j`.
  let h := hj.isEmbedding.toHomeomorph
  have hj' : singularCohomologyAlgHom (k := k) j =
      (singularCohomologyAlgHom (ofHom h.toContinuousMap)).comp
        (singularCohomologyAlgHom (ofHom ⟨((↑) : range j → X), continuous_subtypeVal⟩)) := by
    rw [← singularCohomologyAlgHom_comp]
    exact congrArg _ (TopCat.ext fun y ↦ (hj.isEmbedding.toHomeomorph_apply_coe y).symm)
  have hid : ofHom h.toContinuousMap ≫ ofHom h.symm.toContinuousMap = 𝟙 Y :=
    TopCat.ext fun y ↦ h.symm_apply_apply y
  -- On `range j ∩ W` the class `e` vanishes, so `e * z` glues with `0` on `W`.
  have he' : singularCohomologyAlgHom
      (ofHom (ContinuousMap.inclusion (inter_subset_left (s := range j) (t := W))))
      (singularCohomologyAlgHom (ofHom ⟨((↑) : range j → X), continuous_subtypeVal⟩) e) = 0 := by
    have hc : ofHom (ContinuousMap.inclusion (inter_subset_left (s := range j) (t := W))) ≫
        ofHom ⟨((↑) : range j → X), continuous_subtypeVal⟩ =
        ofHom (ContinuousMap.inclusion inter_subset_right) ≫
          ofHom ⟨((↑) : W → X), continuous_subtypeVal⟩ :=
      TopCat.ext fun _ ↦ rfl
    rw [← AlgHom.comp_apply, ← singularCohomologyAlgHom_comp, hc, singularCohomologyAlgHom_comp,
      AlgHom.comp_apply, he, map_zero]
  obtain ⟨y, hy, -⟩ := exists_singularCohomologyAlgHom_subtypeVal_eq hj.isOpen_range hW hcover
    (a := singularCohomologyAlgHom (ofHom ⟨((↑) : range j → X), continuous_subtypeVal⟩) e *
      singularCohomologyAlgHom (ofHom h.symm.toContinuousMap) z) (b := 0)
    (by rw [map_zero, map_mul, he', zero_mul])
  have hz : singularCohomologyAlgHom (ofHom h.toContinuousMap)
      (singularCohomologyAlgHom (ofHom h.symm.toContinuousMap) z) = z := by
    rw [← AlgHom.comp_apply, ← singularCohomologyAlgHom_comp, hid, singularCohomologyAlgHom_id,
      AlgHom.id_apply]
  refine ⟨y, ?_⟩
  rw [hj', AlgHom.comp_apply, AlgHom.comp_apply, hy, map_mul, hz]

end TopCat
