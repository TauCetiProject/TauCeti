/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Module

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

The file also compares the cohomology of `X` with that of an open subset. Classes `a` of `U` and
`b` of `V` agreeing on `U ∩ V`, for an open cover `{U, V}` of `X`, are the restrictions of one class
of `X` (`TopCat.exists_singularCohomologyAlgHom_subtypeVal_eq`), by the Mayer–Vietoris sequence in
each degree. Consequently, if `j : Y ⟶ X` is an open embedding, `W` an open set with
`range j ∪ W = X` and `e` a class vanishing on `W`, then `e` annihilates the kernel and the cokernel
of the restriction `j^* : H*(X; k) → H*(Y; k)`: `e * x = 0` whenever `j^* x = 0`
(`TopCat.mul_eq_zero_of_singularCohomologyAlgHom_eq_zero`), and `j^* e * z` lies in the image of
`j^*` for every class `z` of `Y` (`TopCat.exists_singularCohomologyAlgHom_eq_mul`). This is the
form in which the localization theorem of equivariant cohomology compares a space with a
neighbourhood of its fixed points.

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
* `TopCat.exists_singularCohomologyAlgHom_subtypeVal_eq`: classes of two open sets covering `X`
  that agree on their intersection glue to a class of `X`.
* `TopCat.mul_eq_zero_of_singularCohomologyAlgHom_eq_zero`,
  `TopCat.exists_singularCohomologyAlgHom_eq_mul`: a class vanishing off an open subset kills the
  kernel and the cokernel of the restriction to it.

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

/-! ### Gluing over open covers and classes vanishing on one member -/

/-- **Gluing classes over an open cover.** If `U` and `V` are open sets covering `X`, then classes
`a` of `U` and `b` of `V` whose restrictions to `U ∩ V` agree are the restrictions of one class `y`
of `X`. This is the exactness of the Mayer–Vietoris sequence at `Hⁿ(U) × Hⁿ(V)`
(`TopCat.exact_singularCohomologyMayerVietorisToProd_fromProd`), applied in every degree. -/
theorem exists_singularCohomologyAlgHom_subtypeVal_eq {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ)
    {a : ⨁ n, ((of U).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :
      Type w)}
    {b : ⨁ n, ((of V).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :
      Type w)}
    (hab : singularCohomologyAlgHom (ofHom (ContinuousMap.inclusion inter_subset_left)) a =
      singularCohomologyAlgHom (ofHom (ContinuousMap.inclusion inter_subset_right)) b) :
    ∃ y : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w),
      singularCohomologyAlgHom (ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩) y = a ∧
        singularCohomologyAlgHom (ofHom ⟨((↑) : V → X), continuous_subtypeVal⟩) y = b := by
  classical
  -- In each degree, the components of `a` and `b` glue by Mayer–Vietoris.
  have h (n : ℕ) : ∃ y : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n,
      TopCat.singularCohomologyMap (ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩) n y = a n ∧
        TopCat.singularCohomologyMap (ofHom ⟨((↑) : V → X), continuous_subtypeVal⟩) n y = b n := by
    have hn := congrArg (fun x ↦ x n) hab
    simp only [singularCohomologyAlgHom_apply] at hn
    obtain ⟨y, hy⟩ := (exact_singularCohomologyMayerVietorisToProd_fromProd _ k _ hU hV hUV n
      (a n, b n)).1 (by rw [singularCohomologyMayerVietorisFromProd_apply, hn, sub_self])
    rw [singularCohomologyMayerVietorisToProd_apply, Prod.ext_iff] at hy
    exact ⟨y, hy⟩
  choose y hy using h
  -- Sum the glued components over the degrees in which `a` or `b` is nonzero.
  have hsum {Z : Set X} (c : ⨁ n, ((of Z).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) n : Type w)) {S : Finset ℕ} (hS : DFinsupp.support c ⊆ S)
      (hc : ∀ n, TopCat.singularCohomologyMap (ofHom ⟨((↑) : Z → X), continuous_subtypeVal⟩) n
        (y n) = c n) :
      singularCohomologyAlgHom (ofHom ⟨((↑) : Z → X), continuous_subtypeVal⟩)
        (∑ n ∈ S, DirectSum.of _ n (y n)) = c := by
    simp only [map_sum, singularCohomologyAlgHom_of, hc]
    rw [← Finset.sum_subset hS fun n _ hn ↦ by rw [DFinsupp.notMem_support_iff.1 hn, map_zero],
      DirectSum.sum_support_of]
  exact ⟨_, hsum a Finset.subset_union_left fun n ↦ (hy n).1,
    hsum b Finset.subset_union_right fun n ↦ (hy n).2⟩

/-- **A class vanishing on the rest of the space kills classes vanishing on an open subset.** Let
`j : Y ⟶ X` be an open embedding and `W` an open set with `range j ∪ W = X`. If `e` vanishes on `W`
and `x` has zero pullback `j^* x`, then `e * x = 0`. So `e` annihilates the kernel of the
restriction `j^* : H*(X; k) → H*(Y; k)`. -/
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

/-- **Classes of an open subset extend after multiplication by a class vanishing on the rest.** Let
`j : Y ⟶ X` be an open embedding and `W` an open set with `range j ∪ W = X`. If `e` vanishes on `W`,
then for every class `z` of `Y` the product `j^* e * z` is the pullback `j^* y` of a class `y` of
`X`. So multiplication by `j^* e` carries `H*(Y; k)` into the image of the restriction
`j^* : H*(X; k) → H*(Y; k)`. -/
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
