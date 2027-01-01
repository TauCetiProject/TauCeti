/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.Product.Basic
import TauCeti.RepresentationTheory.Tensor.GFinite

/-!
# Automorphic forms on a product of two groups

Let `Γ`, `K` and a height `h` be the data defining automorphic forms on `G × D`, and `Γ'`, `K'`,
`h'` those on `G' × D'`. The product group `(G × G') × (D × D')` carries the subgroup `Γ × Γ'`
(`adelicProd`), the subgroup `K × K'` and the height `h (x) * h' (x')` (`prodHeight`). Replacing
this height, if it is nonnegative, by a nonnegative one that is polynomially equivalent to it does
not change the automorphic forms (`IsAutomorphicForm.height_change`).

* If `h` and `h'` are at least one everywhere, the external product of two automorphic forms is an
  automorphic form on the product (`IsAutomorphicForm.externalProduct`). This gives an injective
  linear map from the algebraic tensor product of the two spaces of automorphic forms
  (`automorphicProduct`).
* Conversely the slices of an automorphic form on the product are automorphic forms on the first
  factor if `h` is nonnegative, and on the second factor if `h'` is nonnegative
  (`IsAutomorphicForm.fstSlice`, `IsAutomorphicForm.sndSlice`).
* If `h` and `h'` are at least one everywhere, an automorphic form on the product is a finite sum of
  external products of automorphic forms exactly when its slices along the first factor span a
  finite-dimensional space (`mem_range_automorphicProduct_iff`,
  `exists_eq_sum_externalProduct_of_finiteDimensional_span_fstSlice`).

For reductive groups over number fields Harish-Chandra's finiteness theorem implies that the slices
of an automorphic form span a finite-dimensional space, since they have a common level, common
`K`-types and a common annihilating ideal. That theorem is not assumed or proved here: the
finite-dimensionality is a hypothesis on the single form.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979), §§1.7, 4.3.
* D. Flath, *Decomposition of representations into tensor products* (1979), Theorems 1–2.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §7.3, Theorem 7.11.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

/-! ### The data on the product group -/

section Data

variable {G D G' D' : Type*}

/-- The product of subgroups `Γ ≤ G × D` and `Γ' ≤ G' × D'`, as a subgroup of
`(G × G') × (D × D')`. If `Γ` and `Γ'` are the groups of rational points of two algebraic groups,
this is the group of rational points of their product. -/
def adelicProd [Group G] [Group D] [Group G'] [Group D'] (Γ : Subgroup (G × D))
    (Γ' : Subgroup (G' × D')) : Subgroup ((G × G') × D × D') :=
  (Γ.prod Γ').comap (MulEquiv.prodProdProdComm G G' D D').toMonoidHom

@[simp]
theorem mem_adelicProd [Group G] [Group D] [Group G'] [Group D'] {Γ : Subgroup (G × D)}
    {Γ' : Subgroup (G' × D')} {x : (G × G') × D × D'} :
    x ∈ adelicProd Γ Γ' ↔ (x.1.1, x.2.1) ∈ Γ ∧ (x.1.2, x.2.2) ∈ Γ' :=
  (Iff.rfl)

/-- The product of two heights, as a height on the product group. -/
def prodHeight (h : G × D → ℝ) (h' : G' × D' → ℝ) (x : (G × G') × D × D') : ℝ :=
  h (x.1.1, x.2.1) * h' (x.1.2, x.2.2)

@[simp]
theorem prodHeight_apply (h : G × D → ℝ) (h' : G' × D' → ℝ) (x : (G × G') × D × D') :
    prodHeight h h' x = h (x.1.1, x.2.1) * h' (x.1.2, x.2.2) :=
  (rfl)

variable {h : G × D → ℝ} {h' : G' × D' → ℝ}

/-- The product of two heights that are at least one is at least one. -/
theorem one_le_prodHeight (hh : ∀ x, 1 ≤ h x) (hh' : ∀ x, 1 ≤ h' x) (x : (G × G') × D × D') :
    1 ≤ prodHeight h h' x :=
  one_le_mul_of_one_le_of_one_le (hh _) (hh' _)

/-- The height of the first component has moderate growth in the product height. -/
theorem hasModerateGrowth_prodHeight_fst (hh : ∀ x, 0 ≤ h x) (hh' : ∀ x, 1 ≤ h' x) :
    HasModerateGrowth (prodHeight h h') fun x ↦ h (x.1.1, x.2.1) := by
  have h₀ x : 0 ≤ prodHeight h h' x := mul_nonneg (hh _) (zero_le_one.trans (hh' _))
  refine (HasModerateGrowth.height h₀).of_norm_le fun x ↦ ?_
  rw [Real.norm_of_nonneg (hh _), Real.norm_of_nonneg (h₀ x)]
  exact le_mul_of_one_le_right (hh _) (hh' _)

/-- The height of the second component has moderate growth in the product height. -/
theorem hasModerateGrowth_prodHeight_snd (hh : ∀ x, 1 ≤ h x) (hh' : ∀ x, 0 ≤ h' x) :
    HasModerateGrowth (prodHeight h h') fun x ↦ h' (x.1.2, x.2.2) := by
  have h₀ x : 0 ≤ prodHeight h h' x := mul_nonneg (zero_le_one.trans (hh _)) (hh' _)
  refine (HasModerateGrowth.height h₀).of_norm_le fun x ↦ ?_
  rw [Real.norm_of_nonneg (hh' _), Real.norm_of_nonneg (h₀ x)]
  exact le_mul_of_one_le_left (hh' _) (hh _)

end Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  {D' : Type*} [Group D'] [TopologicalSpace D'] [ContinuousConstSMul (ConjAct D') D']
  {Γ : Subgroup (G × D)} {K : Subgroup G} {h : G × D → ℝ}
  {Γ' : Subgroup (G' × D')} {K' : Subgroup G'} {h' : G' × D' → ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### External products and slices of automorphic forms -/

/-- **The external product of two automorphic forms is an automorphic form** on the product, if both
heights are at least one everywhere. -/
theorem IsAutomorphicForm.externalProduct {f : adelicSmoothFunctions I G D}
    {f' : adelicSmoothFunctions I' G' D'} (hf : IsAutomorphicForm Γ K h f)
    (hf' : IsAutomorphicForm Γ' K' h' f') (hh : ∀ x, 1 ≤ h x) (hh' : ∀ x, 1 ≤ h' x) :
    IsAutomorphicForm (adelicProd Γ Γ') (K.prod K') (prodHeight h h')
      (externalProduct I G D I' G' D' (f ⊗ₜ f')) where
  left := mem_leftInvariant_iff.2 fun γ hγ x ↦ by
    have h₁ := mem_leftInvariant_iff.1 hf.left _ (mem_adelicProd.1 hγ).1 (x.1.1, x.2.1)
    have h₂ := mem_leftInvariant_iff.1 hf'.left _ (mem_adelicProd.1 hγ).2 (x.1.2, x.2.2)
    simpa using congrArg₂ (· * ·) h₁ h₂
  compactFinite :=
    Representation.IsGFinite.map₂
      (τ := (adelicSmoothFunctions.rightTranslate (I.prod I') (G × G') (D × D')).comp
        ((MonoidHom.inl (G × G') (D × D')).comp (K.prod K').subtype))
      (TensorProduct.curry (adelicSmoothFunctions.externalProduct I G D I' G' D').toLinearMap)
      -- The actions of `K × K'` are restrictions of right translation along inclusions and
      -- projections of subgroups. These evaluate definitionally to translation by `(k, 1)`.
      (fun k v w ↦ (rightTranslate_externalProduct ((k : G × G'), (1 : D × D')) (v ⊗ₜ w)).symm)
      (hf.compactFinite.comp (((MonoidHom.fst G G').comp (K.prod K').subtype).codRestrict K
        fun k ↦ k.property.1))
      (hf'.compactFinite.comp (((MonoidHom.snd G G').comp (K.prod K').subtype).codRestrict K'
        fun k ↦ k.property.2))
  centerFinite := isCenterFinite_externalProduct_tmul hf.centerFinite hf'.centerFinite
  growth := by
    have h₀ x := zero_le_one.trans (one_le_prodHeight hh hh' x)
    have h₁ := hf.growth.comp (φ := fun x : (G × G') × D × D' ↦ (x.1.1, x.2.1))
      (hasModerateGrowth_prodHeight_fst (fun x ↦ zero_le_one.trans (hh x)) hh') h₀
    have h₂ := hf'.growth.comp (φ := fun x : (G × G') × D × D' ↦ (x.1.2, x.2.2))
      (hasModerateGrowth_prodHeight_snd hh fun x ↦ zero_le_one.trans (hh' x)) h₀
    exact h₁.of_norm_le_mul h₂ h₀ fun x ↦ by simp

variable {φ : adelicSmoothFunctions (I.prod I') (G × G') (D × D')}

/-- **The slices of an automorphic form along the first factor are automorphic forms**, if the
height `h` of that factor is nonnegative. -/
theorem IsAutomorphicForm.fstSlice
    (hφ : IsAutomorphicForm (adelicProd Γ Γ') (K.prod K') (prodHeight h h') φ)
    (hh : ∀ x, 0 ≤ h x) (y : G' × D') :
    IsAutomorphicForm Γ K h (fstSlice I G D I' y φ) where
  left := mem_leftInvariant_iff.2 fun γ hγ x ↦ by
    simpa using mem_leftInvariant_iff.1 hφ.left ((γ.1, 1), (γ.2, 1))
      (mem_adelicProd.2 ⟨hγ, one_mem Γ'⟩) ((x.1, y.1), (x.2, y.2))
  compactFinite := by
    let j : K →* K.prod K' :=
      ((MonoidHom.inl G G').comp K.subtype).codRestrict _ fun k ↦ ⟨k.property, one_mem K'⟩
    refine (hφ.compactFinite.comp j).map
      ((adelicSmoothFunctions.fstSlice I G D I' y).intertwiningMap_of_isIntertwiningMap
        _ _ fun k ψ ↦ ?_)
    -- By definition `k ∈ K` acts on `ψ` as the translation by `j k = ((k, 1), 1)`.
    exact (rightTranslate_fstSlice ψ y ((k : G), (1 : D))).symm
  centerFinite := isCenterFinite_fstSlice hφ.centerFinite y
  growth := by
    have hy : HasModerateGrowth h
        (prodHeight h h' ∘ fun x : G × D ↦ ((x.1, y.1), (x.2, y.2))) := by
      convert (HasModerateGrowth.height hh).const_smul (h' y) using 1
      exact funext fun x ↦ by simp [mul_comm]
    have e : (adelicSmoothFunctions.fstSlice I G D I' y φ).val =
        φ.val ∘ fun x ↦ ((x.1, y.1), (x.2, y.2)) :=
      funext fun x ↦ fstSlice_apply φ y x
    rw [e]
    exact hφ.growth.comp hy hh

/-- **The slices of an automorphic form along the second factor are automorphic forms**, if the
height `h'` of that factor is nonnegative. -/
theorem IsAutomorphicForm.sndSlice
    (hφ : IsAutomorphicForm (adelicProd Γ Γ') (K.prod K') (prodHeight h h') φ)
    (hh' : ∀ y, 0 ≤ h' y) (x : G × D) :
    IsAutomorphicForm Γ' K' h' (sndSlice I I' G' D' x φ) where
  left := mem_leftInvariant_iff.2 fun γ hγ y ↦ by
    simpa using mem_leftInvariant_iff.1 hφ.left ((1, γ.1), (1, γ.2))
      (mem_adelicProd.2 ⟨one_mem Γ, hγ⟩) ((x.1, y.1), (x.2, y.2))
  compactFinite := by
    let j : K' →* K.prod K' :=
      ((MonoidHom.inr G G').comp K'.subtype).codRestrict _ fun k ↦ ⟨one_mem K, k.property⟩
    refine (hφ.compactFinite.comp j).map
      ((adelicSmoothFunctions.sndSlice I I' G' D' x).intertwiningMap_of_isIntertwiningMap
        _ _ fun k ψ ↦ ?_)
    -- By definition `k ∈ K'` acts on `ψ` as the translation by `j k = ((1, k), 1)`.
    exact (rightTranslate_sndSlice ψ x ((k : G'), (1 : D'))).symm
  centerFinite := isCenterFinite_sndSlice hφ.centerFinite x
  growth := by
    have hx : HasModerateGrowth h'
        (prodHeight h h' ∘ fun y : G' × D' ↦ ((x.1, y.1), (x.2, y.2))) := by
      convert (HasModerateGrowth.height hh').const_smul (h x) using 1
      exact funext fun y ↦ by simp
    have e : (adelicSmoothFunctions.sndSlice I I' G' D' x φ).val =
        φ.val ∘ fun y ↦ ((x.1, y.1), (x.2, y.2)) :=
      funext fun y ↦ sndSlice_apply φ x y
    rw [e]
    exact hφ.growth.comp hx hh'

/-! ### The tensor product of two spaces of automorphic forms -/

variable (I I' Γ K Γ' K') in
/-- **The external product on automorphic forms**, as a linear map from the algebraic tensor product
of the automorphic forms on the two factors to the automorphic forms on the product group, for
heights that are at least one everywhere. -/
def automorphicProduct (hh : ∀ x, 1 ≤ h x) (hh' : ∀ x, 1 ≤ h' x) :
    automorphicForms I Γ K hh ⊗[ℂ] automorphicForms I' Γ' K' hh' →ₗ[ℂ]
      automorphicForms (I.prod I') (adelicProd Γ Γ') (K.prod K') (one_le_prodHeight hh hh') :=
  ((externalProduct I G D I' G' D').toLinearMap ∘ₗ TensorProduct.map
    (automorphicForms I Γ K hh).subtype (automorphicForms I' Γ' K' hh').subtype).codRestrict _
    fun s ↦ by
      induction s using TensorProduct.inductionOn with
      | tmul f f' =>
        rw [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          Submodule.subtype_apply, Submodule.subtype_apply]
        exact mem_automorphicForms.2 <| (mem_automorphicForms.1 f.property).externalProduct
          (mem_automorphicForms.1 f'.property) hh hh'
      | add s t hs ht => rw [map_add]; exact add_mem hs ht

variable {hh : ∀ x, 1 ≤ h x} {hh' : ∀ x, 1 ≤ h' x}

/-- The underlying function of `automorphicProduct` is the external product. -/
theorem coe_automorphicProduct
    (s : automorphicForms I Γ K hh ⊗[ℂ] automorphicForms I' Γ' K' hh') :
    (automorphicProduct I I' Γ K Γ' K' hh hh' s : adelicSmoothFunctions _ _ _) =
      externalProduct I G D I' G' D' (TensorProduct.map (automorphicForms I Γ K hh).subtype
        (automorphicForms I' Γ' K' hh').subtype s) :=
  (rfl)

@[simp]
theorem coe_automorphicProduct_tmul (f : automorphicForms I Γ K hh)
    (f' : automorphicForms I' Γ' K' hh') :
    (automorphicProduct I I' Γ K Γ' K' hh hh' (f ⊗ₜ f') : adelicSmoothFunctions _ _ _) =
      externalProduct I G D I' G' D' (f.val ⊗ₜ f'.val) :=
  (rfl)

/-- **The external product is injective on the algebraic tensor product of the spaces of
automorphic forms.** -/
theorem automorphicProduct_injective :
    Function.Injective (automorphicProduct I I' Γ K Γ' K' hh hh') := by
  let : AddCommGroup (automorphicForms I' Γ' K' hh') := Module.addCommMonoidToAddCommGroup ℂ
  have : Module.Flat ℂ (automorphicForms I' Γ' K' hh') := inferInstance
  refine fun s t hst ↦ TensorProduct.map_injective_of_flat_flat _ _
    (Submodule.injective_subtype _) (Submodule.injective_subtype _) (externalProduct_injective ?_)
  rw [← coe_automorphicProduct, ← coe_automorphicProduct, hst]

/-- **Which automorphic forms on a product come from the factors.** An automorphic form on the
product group is a finite sum of external products of automorphic forms on the factors exactly when
its slices along the first factor span a finite-dimensional space. -/
theorem mem_range_automorphicProduct_iff
    {φ : automorphicForms (I.prod I') (adelicProd Γ Γ') (K.prod K') (one_le_prodHeight hh hh')} :
    φ ∈ LinearMap.range (automorphicProduct I I' Γ K Γ' K' hh hh') ↔
      FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun y : G' × D' ↦ fstSlice I G D I' y φ.val)) := by
  have hφ := mem_automorphicForms.1 φ.property
  have key := mem_range_externalProduct_comp_map_iff φ.val (V := automorphicForms I Γ K hh)
    (V' := automorphicForms I' Γ' K' hh')
  have hrange : φ ∈ LinearMap.range (automorphicProduct I I' Γ K Γ' K' hh hh') ↔
      φ.val ∈ LinearMap.range ((externalProduct I G D I' G' D').toLinearMap ∘ₗ TensorProduct.map
        (automorphicForms I Γ K hh).subtype (automorphicForms I' Γ' K' hh').subtype) := by
    simp only [LinearMap.mem_range, Subtype.ext_iff, coe_automorphicProduct, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
  rw [hrange, key]
  exact and_iff_left
    ⟨fun y ↦ mem_automorphicForms.2 (hφ.fstSlice (fun x ↦ zero_le_one.trans (hh x)) y),
      fun x ↦ mem_automorphicForms.2 (hφ.sndSlice (fun y ↦ zero_le_one.trans (hh' y)) x)⟩

/-- **Factorization of an automorphic form on a product.** If the slices of an automorphic form `φ`
along the first factor span a finite-dimensional space, then there are finitely many automorphic
forms `f i` on the first factor and `f' i` on the second with `φ (x, y) = ∑ i, f i x * f' i y`. -/
theorem exists_eq_sum_externalProduct_of_finiteDimensional_span_fstSlice
    {φ : automorphicForms (I.prod I') (adelicProd Γ Γ') (K.prod K') (one_le_prodHeight hh hh')}
    (hφ : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun y : G' × D' ↦ fstSlice I G D I' y φ.val))) :
    ∃ (n : ℕ) (f : Fin n → automorphicForms I Γ K hh) (f' : Fin n → automorphicForms I' Γ' K' hh'),
      φ.val = ∑ i, externalProduct I G D I' G' D' ((f i).val ⊗ₜ (f' i).val) := by
  obtain ⟨s, rfl⟩ := (mem_range_automorphicProduct_iff (hh := hh) (hh' := hh')).2 hφ
  obtain ⟨n, f, f', rfl⟩ := TensorProduct.exists_sum_tmul_eq s
  exact ⟨n, f, f', by simp⟩

end TauCeti.adelicSmoothFunctions
