/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Order.Northcott
public import TauCeti.LinearAlgebra.QuadraticForm.LiftBaseChange
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Matrix.PosDef.Northcott
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# The Euclidean space of a quadratic map with Northcott sublevel sets

Let `Q` be a real-valued quadratic map on an abelian group `Γ` that is *Northcott on finitely
generated subgroups*: on every finitely generated subgroup, `Q` has only finitely many values
below any bound. This is the case for the Néron–Tate height of a symmetric ample line bundle on
the points of an abelian variety over an algebraic closure of `ℚ`: a finitely generated group of
algebraic points is defined over a number field, where Northcott's theorem applies.

Such a `Q` extends to a positive definite quadratic form on the real vector space `ℝ ⊗[ℤ] Γ`
(`QuadraticMap.posDef_liftBaseChange_of_northcott`). On a finitely generated subgroup this is
the classical argument that a quadratic form with finite sublevel sets on a lattice has no real
null direction (`Matrix.IsSymm.posDef_of_northcott`); every vector of `ℝ ⊗[ℤ] Γ` already lies in
the span of finitely many independent elements of `Γ`. In particular no finiteness of the rank of
`Γ` is required, and `Γ` need not be finitely generated: a division hull of a finitely generated
group has the same real span.

The inner product attached to this positive definite form makes `ℝ ⊗[ℤ] Γ` a real inner product
space, the *Euclidean model* `QuadraticMap.EuclideanModel Q hQ` of `Q`. Writing `ι` for the
homomorphism `QuadraticMap.euclideanModelMap` from `Γ` to it,

* `‖ι P‖ ^ 2 = Q P` and `⟪ι P, ι R⟫ = (Q (P + R) - Q P - Q R) / 2`;
* `ι P = 0` exactly when `P` is torsion, so points with the same image differ by torsion;
* the image of `Γ` spans, and `ι` sends `ℤ`-linearly independent families to `ℝ`-linearly
  independent ones and back, so the rational span of the image has dimension the rank of `Γ`;
* the dimension of the Euclidean model is the rank of `Γ`;
* an injective homomorphism `Γ' → Γ`, such as the inclusion of a subgroup, induces a linear
  isometry of the Euclidean model of `Q` restricted to `Γ'` into that of `Q`.

For `Q` the Néron–Tate height and `Γ` a subgroup of finite rank `ρ` of the algebraic points of an
abelian variety, this is the `ρ`-dimensional Euclidean space in which the counting arguments of
Vojta's method, as quantified by Rémond, take place: points of `Γ` become vectors whose norm is
the square root of their height, whose angles and norms are compared, and balls of this space are
covered by few smaller balls.

## Main definitions

* `QuadraticMap.EuclideanModel Q hQ`: the real inner product space `ℝ ⊗[ℤ] Γ` with the inner
  product of the extension of `Q`.
* `QuadraticMap.euclideanModelMap Q hQ`: the homomorphism `P ↦ 1 ⊗ P` from `Γ` to it.
* `QuadraticMap.EuclideanModel.map`: the linear isometry induced by an injective homomorphism.

## Main results

* `QuadraticMap.posDef_liftBaseChange_of_northcott`: the extension of `Q` to `ℝ ⊗[ℤ] Γ` is
  positive definite.
* `QuadraticMap.norm_sq_euclideanModelMap`, `QuadraticMap.inner_euclideanModelMap`: the norm and
  inner product on the image of `Γ`.
* `QuadraticMap.euclideanModelMap_eq_zero_iff`: the kernel of `ι` is the torsion of `Γ`.
* `QuadraticMap.linearIndependent_euclideanModelMap_iff`: `ι` preserves and reflects linear
  independence.
* `QuadraticMap.rank_euclideanModel`, `QuadraticMap.finrank_euclideanModel`: the dimension of the
  Euclidean model is the rank of `Γ`.

## References

* Z. Gao, T. Ge, L. Kühne, *The uniform Mordell–Lang conjecture*, Publ. Math. IHÉS 143 (2026),
  Appendix A.5, Step 1.
* V. Dimitrov, Z. Gao, P. Habegger, *Uniformity in Mordell–Lang for curves*, Ann. of Math. 194
  (2021), proof of Proposition 8.1.
* M. Hindry, J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in
  Mathematics 201, Springer, 2000, Part B.5 (the Néron–Tate pairing on `A(K) ⊗ ℝ`).
-/

public section

open scoped TensorProduct Matrix RealInnerProductSpace
open TensorProduct Module

namespace TauCeti

/-- Being Northcott on finitely generated subgroups passes to the restriction along an injective
homomorphism: if a function `h` on `Γ` is Northcott on every finitely generated subgroup of `Γ`,
then so is `h ∘ f` on `Γ'` for any injective `f : Γ' →+ Γ`. -/
theorem northcott_comp_of_injective {Γ Γ' β : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] [LE β]
    {h : Γ → β} (hh : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ h x) {f : Γ' →+ Γ}
    (hf : Function.Injective f) (H : AddSubgroup Γ') (hH : H.FG) :
    Northcott fun x : H ↦ h (f x) := by
  -- `H` embeds into its image, a finitely generated subgroup of `Γ`.
  obtain ⟨S, rfl, hS⟩ := (AddSubgroup.fg_iff H).mp hH
  set K := (AddSubgroup.closure S).map f
  have := hh K ((AddSubgroup.fg_iff K).mpr
    ⟨f '' S, (AddMonoidHom.map_closure f S).symm, hS.image f⟩)
  let g : AddSubgroup.closure S → K := fun x ↦ ⟨f x, AddSubgroup.mem_map_of_mem f x.property⟩
  have hg : Function.Injective g := fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  exact ⟨fun c ↦ (Northcott.finite_le (h := fun x : K ↦ h x) c).preimage hg.injOn⟩

end TauCeti

namespace QuadraticMap

variable {Γ : Type*} [AddCommGroup Γ]

/-! ### Positive definiteness of the real extension -/

/-- The matrix of polar values of a quadratic map that is Northcott on finitely generated
subgroups, at a finite `ℤ`-linearly independent family, is positive definite. -/
private theorem posDef_polar_matrix {κ : Type*} [Finite κ] {Q : QuadraticMap ℤ Γ ℝ}
    (hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x) {γ : κ → Γ}
    (hγ : LinearIndependent ℤ γ) :
    (Matrix.of fun k l ↦ polar Q (γ k) (γ l)).PosDef := by
  let := Fintype.ofFinite κ
  refine Matrix.IsSymm.posDef_of_northcott (Matrix.IsSymm.ext fun k l ↦ polar_comm _ _ _)
    ⟨fun c ↦ ?_⟩
  -- The integer points of the matrix's sublevel set are the coefficient vectors of the points
  -- of the subgroup generated by `γ` at which `Q` is at most `c / 2`; these are finitely many.
  set H := AddSubgroup.closure (Set.range γ)
  have := hQ H ((AddSubgroup.fg_iff _).mpr ⟨Set.range γ, rfl, Set.finite_range γ⟩)
  let f : (κ → ℤ) → H := fun z ↦ ⟨∑ k, z k • γ k, H.sum_mem fun k _ ↦
    H.zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self k)) _⟩
  have hf : Function.Injective f := fun z w h ↦
    linearIndependent_iff_injective_fintypeLinearCombination.mp hγ (by
      simpa [f, Fintype.linearCombination_apply] using congrArg Subtype.val h)
  refine ((Northcott.finite_le (h := fun x : H ↦ Q x) (c / 2)).preimage hf.injOn).subset
    fun z hz ↦ ?_
  have key := two_smul_liftBaseChange_sum_tmul Q (fun k ↦ (z k : ℝ)) γ
  have hsum : ∑ k, ((z k : ℤ) : ℝ) ⊗ₜ[ℤ] γ k = (1 : ℝ) ⊗ₜ (∑ k, z k • γ k) := by
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← zsmul_one, smul_tmul]
  rw [hsum, liftBaseChange_one_tmul] at key
  simp only [smul_eq_mul] at key
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, f] at hz ⊢
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum] at hz
  have : ∑ k, ∑ l, ((z k : ℝ) * z l) * polar Q (γ k) (γ l) ≤ c :=
    hz.trans_eq' (Fintype.sum_congr _ _ fun k ↦ Fintype.sum_congr _ _ fun l ↦ by ring)
  linarith

/-- The extension of `Q` is positive at a nonzero real combination of the vectors `1 ⊗ γ k`, for
a finite `ℤ`-linearly independent family `γ`: if it is not, all coefficients vanish. -/
private theorem eq_zero_of_liftBaseChange_sum_le_zero {κ : Type*} [Fintype κ]
    {Q : QuadraticMap ℤ Γ ℝ} (hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x)
    {γ : κ → Γ} (hγ : LinearIndependent ℤ γ) {d : κ → ℝ}
    (hd : Q.liftBaseChange ℝ (∑ k, d k ⊗ₜ γ k) ≤ 0) : d = 0 := by
  by_contra hd0
  have h := (posDef_polar_matrix hQ hγ).dotProduct_mulVec_pos hd0
  have key := two_smul_liftBaseChange_sum_tmul Q d γ
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum] at h
  simp only [smul_eq_mul] at key
  have : 0 < ∑ k, ∑ l, (d k * d l) * polar Q (γ k) (γ l) :=
    h.trans_eq (Fintype.sum_congr _ _ fun k ↦ Fintype.sum_congr _ _ fun l ↦ by ring)
  linarith

/-- **A quadratic map that is Northcott on finitely generated subgroups extends to a positive
definite real form.** Let `Q` be a real-valued quadratic map on an abelian group `Γ` with only
finitely many values below any bound on each finitely generated subgroup. Then its extension to
the real vector space `ℝ ⊗[ℤ] Γ` is positive definite. The rank of `Γ` need not be finite. -/
theorem posDef_liftBaseChange_of_northcott {Q : QuadraticMap ℤ Γ ℝ}
    (hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x) :
    (Q.liftBaseChange ℝ).PosDef := by
  intro x hx
  obtain ⟨n, e, d, he, rfl⟩ := TauCeti.exists_linearIndependent_eq_sum_tmul x
  by_contra! h
  obtain rfl := eq_zero_of_liftBaseChange_sum_le_zero hQ he h
  simp at hx

/-! ### The Euclidean model -/

variable (Q : QuadraticMap ℤ Γ ℝ) (hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x)

/-- The **Euclidean model** of a real-valued quadratic map `Q` on an abelian group `Γ` that is
Northcott on finitely generated subgroups: the real vector space `ℝ ⊗[ℤ] Γ`, with the inner
product given by the extension of `Q`, which is positive definite
(`QuadraticMap.posDef_liftBaseChange_of_northcott`). For the Néron–Tate height on a subgroup of
finite rank of the algebraic points of an abelian variety, it is the Euclidean space of that
subgroup in Vojta's method. -/
def EuclideanModel (_hQ : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ Q x) : Type _ :=
  ℝ ⊗[ℤ] Γ

namespace EuclideanModel

noncomputable instance : AddCommGroup (Q.EuclideanModel hQ) :=
  inferInstanceAs (AddCommGroup (ℝ ⊗[ℤ] Γ))

noncomputable instance : Module ℝ (Q.EuclideanModel hQ) :=
  inferInstanceAs (Module ℝ (ℝ ⊗[ℤ] Γ))

/-- The Euclidean model of `Q` is, as a real vector space, the scalar extension `ℝ ⊗[ℤ] Γ`. -/
noncomputable def equivTensorProduct : Q.EuclideanModel hQ ≃ₗ[ℝ] ℝ ⊗[ℤ] Γ :=
  LinearEquiv.refl ℝ (ℝ ⊗[ℤ] Γ)

/-- The inner product structure on `ℝ ⊗[ℤ] Γ` given by the bilinear form associated with the
extension of `Q`. -/
@[instance_reducible]
noncomputable def core : InnerProductSpace.Core ℝ (Q.EuclideanModel hQ) where
  inner x y := associated (Q.liftBaseChange ℝ) (equivTensorProduct Q hQ x)
    (equivTensorProduct Q hQ y)
  conj_inner_symm x y := by
    rw [conj_trivial]
    exact associated_isSymm ℝ _ _ _
  re_inner_nonneg x := by
    rw [RCLike.re_to_real, associated_eq_self_apply]
    exact (posDef_liftBaseChange_of_northcott hQ).nonneg _
  add_left x y z := by simp only [map_add, LinearMap.add_apply]
  smul_left x y r := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial]
  definite x hx := by
    rw [associated_eq_self_apply] at hx
    by_contra hne
    exact (posDef_liftBaseChange_of_northcott hQ _
      ((equivTensorProduct Q hQ).map_ne_zero_iff.mpr hne)).ne' hx

noncomputable instance : NormedAddCommGroup (Q.EuclideanModel hQ) :=
  (core Q hQ).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (Q.EuclideanModel hQ) :=
  InnerProductSpace.ofCore (core Q hQ).toCore

variable {Q hQ}

/-- The inner product of the Euclidean model is the bilinear form associated with the extension
of `Q` to `ℝ ⊗[ℤ] Γ`. -/
theorem inner_def (x y : Q.EuclideanModel hQ) :
    ⟪x, y⟫ = associated (Q.liftBaseChange ℝ) (equivTensorProduct Q hQ x)
      (equivTensorProduct Q hQ y) := by
  rfl

/-- The squared norm of a vector of the Euclidean model is the value at it of the extension of
`Q` to `ℝ ⊗[ℤ] Γ`. -/
theorem norm_sq_eq (x : Q.EuclideanModel hQ) :
    ‖x‖ ^ 2 = Q.liftBaseChange ℝ (equivTensorProduct Q hQ x) := by
  rw [← real_inner_self_eq_norm_sq, inner_def, associated_eq_self_apply]

end EuclideanModel

/-- The homomorphism `P ↦ 1 ⊗ P` from `Γ` to the Euclidean model of `Q`. -/
noncomputable def euclideanModelMap : Γ →+ Q.EuclideanModel hQ :=
  ((EuclideanModel.equivTensorProduct Q hQ).symm.toLinearMap.restrictScalars ℤ ∘ₗ
    TensorProduct.mk ℤ ℝ Γ 1).toAddMonoidHom

variable {Q hQ}

/-- Under the identification of the Euclidean model with `ℝ ⊗[ℤ] Γ`, the image of `P` is the pure
tensor `1 ⊗ P`. -/
@[simp]
theorem EuclideanModel.equivTensorProduct_euclideanModelMap (P : Γ) :
    equivTensorProduct Q hQ (euclideanModelMap Q hQ P) = (1 : ℝ) ⊗ₜ P :=
  (rfl)

/-- The inner product of the images of two elements of `Γ` is half the polar value
`Q (P + R) - Q P - Q R`. -/
@[simp]
theorem inner_euclideanModelMap (P R : Γ) :
    ⟪euclideanModelMap Q hQ P, euclideanModelMap Q hQ R⟫ = polar Q P R / 2 := by
  rw [EuclideanModel.inner_def, EuclideanModel.equivTensorProduct_euclideanModelMap,
    EuclideanModel.equivTensorProduct_euclideanModelMap]
  have h := LinearMap.congr_fun₂ (two_nsmul_associated ℝ (Q.liftBaseChange ℝ))
    ((1 : ℝ) ⊗ₜ P) ((1 : ℝ) ⊗ₜ R)
  rw [polarBilin_liftBaseChange, LinearMap.BilinMap.liftBaseChange_tmul, one_mul, one_smul,
    polarBilin_apply_apply, LinearMap.smul_apply, LinearMap.smul_apply, two_nsmul] at h
  linarith

/-- The squared norm of the image of `P ∈ Γ` is `Q P`. -/
@[simp]
theorem norm_sq_euclideanModelMap (P : Γ) : ‖euclideanModelMap Q hQ P‖ ^ 2 = Q P := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanModelMap, polar_self, two_nsmul]
  ring

/-- The norm of the image of `P ∈ Γ` is `√(Q P)`. -/
theorem norm_euclideanModelMap (P : Γ) : ‖euclideanModelMap Q hQ P‖ = √(Q P) := by
  rw [← norm_sq_euclideanModelMap, Real.sqrt_sq (norm_nonneg _)]

/-- **The kernel of `Γ → ℝ ⊗[ℤ] Γ` is the torsion of `Γ`**: an element of `Γ` maps to `0` in
the Euclidean model exactly when it has finite order. -/
@[simp]
theorem euclideanModelMap_eq_zero_iff {P : Γ} :
    euclideanModelMap Q hQ P = 0 ↔ IsOfFinAddOrder P := by
  rw [← (EuclideanModel.equivTensorProduct Q hQ).map_eq_zero_iff,
    EuclideanModel.equivTensorProduct_euclideanModelMap,
    TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder]

/-- Two elements of `Γ` have the same image in the Euclidean model exactly when they differ by
torsion. -/
theorem euclideanModelMap_eq_iff {P R : Γ} :
    euclideanModelMap Q hQ P = euclideanModelMap Q hQ R ↔ IsOfFinAddOrder (P - R) := by
  rw [← sub_eq_zero, ← map_sub, euclideanModelMap_eq_zero_iff]

/-- The image of `Γ` spans its Euclidean model. -/
theorem span_range_euclideanModelMap :
    Submodule.span ℝ (Set.range (euclideanModelMap Q hQ)) = ⊤ := by
  have h := TauCeti.span_one_tmul_eq_top_of_isOfFinAddOrder (A := ℝ) (s := (Set.univ : Set Γ))
    fun x ↦ ⟨x, AddSubgroup.subset_closure (Set.mem_univ x), by simp⟩
  rw [Set.image_univ] at h
  have hrange : Set.range (euclideanModelMap Q hQ) =
      (EuclideanModel.equivTensorProduct Q hQ).symm.toLinearMap ''
        Set.range fun x : Γ ↦ (1 : ℝ) ⊗ₜ[ℤ] x := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun P ↦ ?_)
    simp [LinearEquiv.eq_symm_apply]
  rw [hrange, Submodule.span_image, h, Submodule.map_top,
    LinearMap.range_eq_top.mpr (EuclideanModel.equivTensorProduct Q hQ).symm.surjective]

/-- **The images of a family of elements of `Γ` are linearly independent over `ℝ` exactly when
the family is linearly independent over `ℤ`.** -/
theorem linearIndependent_euclideanModelMap_iff {ι : Type*} {v : ι → Γ} :
    LinearIndependent ℝ (euclideanModelMap Q hQ ∘ v) ↔ LinearIndependent ℤ v := by
  refine ⟨fun h ↦ LinearIndependent.of_comp (euclideanModelMap Q hQ).toIntLinearMap
    (h.restrict_scalars' ℤ), fun hv ↦ ?_⟩
  -- `ℝ` is flat over `ℤ`, so `1 ⊗ v` is linearly independent in `ℝ ⊗[ℤ] Γ`.
  refine LinearIndependent.of_comp (EuclideanModel.equivTensorProduct Q hQ).toLinearMap ?_
  simpa [Function.comp_def] using Module.Flat.linearIndependent_one_tmul (S := ℝ) hv

/-- **The dimension of the Euclidean model is the rank of `Γ`.** -/
@[simp]
theorem rank_euclideanModel : Module.rank ℝ (Q.EuclideanModel hQ) = Module.rank ℤ Γ :=
  (EuclideanModel.equivTensorProduct Q hQ).rank_eq.trans (TensorProduct.isBaseChange ℤ Γ ℝ).rank_eq

/-- **The dimension of the Euclidean model is the rank of `Γ`**, `finrank` version. -/
@[simp]
theorem finrank_euclideanModel : finrank ℝ (Q.EuclideanModel hQ) = finrank ℤ Γ :=
  (EuclideanModel.equivTensorProduct Q hQ).finrank_eq.trans
    (TensorProduct.isBaseChange ℤ Γ ℝ).finrank_eq

/-- The Euclidean model of `Q` is finite-dimensional when `Γ` has finite rank. -/
theorem EuclideanModel.finiteDimensional (h : Module.rank ℤ Γ < Cardinal.aleph0) :
    FiniteDimensional ℝ (Q.EuclideanModel hQ) :=
  Module.rank_lt_aleph0_iff.mp ((rank_euclideanModel (Q := Q) (hQ := hQ)).symm ▸ h)

/-! ### Functoriality -/

variable {Γ' : Type*} [AddCommGroup Γ']

/-- **An injective homomorphism `f : Γ' → Γ` induces a linear isometry of Euclidean models**,
from that of the restriction `Q ∘ f` into that of `Q`. For the inclusion of a subgroup, the
Euclidean model of the subgroup is a subspace of that of `Γ`. -/
noncomputable def EuclideanModel.map (f : Γ' →+ Γ) (hf : Function.Injective f) :
    -- The hypothesis is restated for `Q.comp f.toIntLinearMap`, which is `Q ∘ f` by definition,
    -- so that the instances of the Euclidean model of `Q.comp f.toIntLinearMap` apply.
    (Q.comp f.toIntLinearMap).EuclideanModel
        (show ∀ H : AddSubgroup Γ', H.FG → Northcott fun x : H ↦ Q.comp f.toIntLinearMap x from
          TauCeti.northcott_comp_of_injective hQ hf) →ₗᵢ[ℝ]
      Q.EuclideanModel hQ where
  toLinearMap := (EuclideanModel.equivTensorProduct Q hQ).symm.toLinearMap ∘ₗ
    f.toIntLinearMap.baseChange ℝ ∘ₗ (EuclideanModel.equivTensorProduct _ _).toLinearMap
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanModel.norm_sq_eq, EuclideanModel.norm_sq_eq, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, ← liftBaseChange_comp_baseChange, QuadraticMap.comp_apply]

/-- The isometry induced by `f` sends the image of `P` to the image of `f P`. -/
@[simp]
theorem EuclideanModel.map_euclideanModelMap (f : Γ' →+ Γ) (hf : Function.Injective f) (P : Γ') :
    EuclideanModel.map (hQ := hQ) f hf (euclideanModelMap (Q.comp f.toIntLinearMap) _ P) =
      euclideanModelMap Q hQ (f P) :=
  (EuclideanModel.equivTensorProduct Q hQ).injective (by simp [EuclideanModel.map])

end QuadraticMap
