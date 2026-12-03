/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.Comass
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.CalibratedFrame
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ExternalProduct
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Prod

/-!
# External products of forms on orthogonal direct sums

The external product `φ ⊠ ψ = pr₁*φ ∧ pr₂*ψ` of a real `k`-form `φ` on `E` and a real `l`-form
`ψ` on `F` is the `(k + l)`-form `ContinuousAlternatingMap.externalProduct φ ψ` on the `L²`
product `WithLp 2 (E × F)`; its evaluation on product frames and the comass bounds
`‖φ‖ ‖ψ‖ ≤ ‖φ ⊠ ψ‖ ≤ binomial(k + l, k) ‖φ‖ ‖ψ‖` hold for normed spaces and are in
`TauCeti.Analysis.Normed.Module.Alternating.Wedge.ExternalProduct`. This file treats inner
product spaces, where `E ⊕ F` is the orthogonal direct sum. When one factor is decomposable, the
form `⟪w₁ ∧ ⋯ ∧ w_l, ·⟫` of a simple `l`-vector, the lower bound is attained:
`‖φ ⊠ ψ‖ = ‖φ‖ ‖ψ‖`. In particular the external product of a form of comass at most one with a
unit decomposable form, such as the volume form of an oriented subspace, again has comass at most
one. The same equality holds when one factor is of top degree, a multiple of a volume form of its
factor. The product of calibrated frames of the two factors is a calibrated frame of the external
product. These are the pointwise inputs for products of calibrations on Riemannian products.

Both cases follow Harvey and Lawson. Suppose `ψ` vanishes as soon as one of its arguments lies
in the kernel of a linear map `q` from `F` to a space of dimension at most `l`. Let `u` be an
orthonormal frame of `E ⊕ F` spanning `W`. The vectors of `W` whose second component lies in the
kernel of `q` form a subspace of dimension at least `k`; choose an orthonormal basis of `W` whose
first `k` vectors lie in it. On that basis the value of `φ ⊠ ψ` splits as a value of `φ` times a
value of `ψ`, and its absolute value is at least `|(φ ⊠ ψ)(u)|`, because both frames are
orthonormal bases of `W`. For the form `ψ` of `w₁ ∧ ⋯ ∧ w_l`, `q` is given by the `l` coordinates
`⟪wⱼ, ·⟫`; for `ψ` of top degree, `q` is the identity of `F`.

The same basis gives Harvey and Lawson's product calibration theorem: if `φ` and `ψ` have comass
at most one and `ψ` vanishes on such a kernel, every equality plane of `φ ⊠ ψ` is a product of
equality planes of `φ` and of `ψ`. On a calibrated frame `u` the split value has absolute value
one, so the first components of the first `k` basis vectors, and the second components of the
last `l`, are unit vectors, and the basis is a product frame. Hence a frame calibrated by `φ ⊠ ψ`
has the same wedge as a product of a frame calibrated by `φ` and a frame calibrated by `ψ`.
Positive degrees are needed for general factors: in degree zero the constant `-1` calibrates no
frame, while `(-1) ⊠ ψ = -ψ` calibrates the reversed calibrated frames of `ψ`.

## Main results

* `ContinuousAlternatingMap.norm_externalProduct_of_apply_update_eq_zero`: the comass is the
  product of the comasses when `ψ` vanishes whenever an argument lies in the kernel of a map to a
  space of dimension at most its degree.
* `ContinuousAlternatingMap.norm_externalProduct_alternatingFormEquiv_ιMulti` and
  `ContinuousAlternatingMap.norm_alternatingFormEquiv_ιMulti_externalProduct`: with a decomposable
  factor on either side the comass is the product of the comasses.
* `ContinuousAlternatingMap.norm_externalProduct_of_finrank_le_right` and
  `ContinuousAlternatingMap.norm_externalProduct_of_finrank_le_left`: the same with a top-degree
  factor on either side.
* `ContinuousAlternatingMap.IsCalibratedFrame.externalProduct`: the product of calibrated frames
  is calibrated by the external product.
* `ContinuousAlternatingMap.isCalibratedFrame_externalProduct_iff_of_apply_update_eq_zero`,
  `ContinuousAlternatingMap.isCalibratedFrame_externalProduct_alternatingFormEquiv_ιMulti_iff` and
  `ContinuousAlternatingMap.isCalibratedFrame_externalProduct_iff_of_finrank_le_right`: the product
  calibration theorem, when `ψ` vanishes on such a kernel, is unit decomposable, or is of top
  degree.

## References

* R. Harvey and H. B. Lawson, *Calibrated geometries*, Acta Math. 148 (1982), §II.7,
  Proposition 7.10.
-/

public section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace ContinuousAlternatingMap

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {k l : ℕ}

/-- **Products of calibrated frames are calibrated**: if `v` is calibrated by `φ` and `w` by
`ψ`, the product frame `((v₁, 0), …, (v_k, 0), (0, w₁), …, (0, w_l))` is calibrated by `φ ⊠ ψ`. -/
theorem IsCalibratedFrame.externalProduct {φ : E [⋀^Fin k]→L[ℝ] ℝ} {ψ : F [⋀^Fin l]→L[ℝ] ℝ}
    {v : Fin k → E} {w : Fin l → F} (hv : φ.IsCalibratedFrame v) (hw : ψ.IsCalibratedFrame w) :
    (φ.externalProduct ψ).IsCalibratedFrame (Fin.append (fun i ↦ WithLp.toLp 2 (v i, (0 : F)))
      (fun j ↦ WithLp.toLp 2 ((0 : E), w j))) :=
  ⟨TauCeti.orthonormal_append_toLp_iff.2 ⟨hv.orthonormal, hw.orthonormal⟩, by
    simp [hv.apply_eq_one, hw.apply_eq_one]⟩

/-- **The comass of an external product with a form vanishing on a kernel** is the product of
the comasses: `‖φ ⊠ ψ‖ = ‖φ‖ ‖ψ‖` whenever `ψ` vanishes as soon as one of its arguments lies in the
kernel of a linear map `q` from `F` to a space of dimension at most `l`. -/
theorem norm_externalProduct_of_apply_update_eq_zero (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : F [⋀^Fin l]→L[ℝ] ℝ) {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (q : F →ₗ[ℝ] G) (hq : finrank ℝ G ≤ l)
    (hψ : ∀ x, q x = 0 → ∀ (y : Fin l → F) (j : Fin l), ψ (Function.update y j x) = 0) :
    ‖externalProduct φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  refine le_antisymm ((opNorm_le_iff_le_orthonormal (by positivity)).2 fun u hu ↦ ?_)
    (norm_mul_norm_le_norm_externalProduct φ ψ)
  -- An orthonormal basis of the span of `u` whose first `k` vectors have second components in
  -- the kernel of `q`.
  obtain ⟨c, hc⟩ := hu.exists_orthonormalBasis_span_apply_castAdd_eq_zero
    (q ∘ₗ (WithLp.sndL 2 ℝ E F).toLinearMap) hq
  have hcu : Fin.append (fun i ↦ (c (Fin.castAdd l i) : WithLp 2 (E × F)))
      (fun j ↦ (c (Fin.natAdd k j) : WithLp 2 (E × F))) = fun i ↦ (c i : WithLp 2 (E × F)) :=
    Fin.append_castAdd_natAdd (f := fun i ↦ (c i : WithLp 2 (E × F)))
  have hnorm (i : Fin (k + l)) : ‖(c i : WithLp 2 (E × F))‖ = 1 := by
    rw [Submodule.norm_coe, c.norm_eq_one]
  rw [norm_apply_eq_norm_apply_orthonormalBasis_span _ hu c, ← hcu]
  refine norm_externalProduct_apply_append_le φ ψ (fun i ↦ ?_) (fun j ↦ ?_)
    fun y i j ↦ hψ _ ?_ y j
  · exact (WithLp.norm_fst_le (x := _)).trans (hnorm _).le
  · exact (WithLp.norm_snd_le (x := _)).trans (hnorm _).le
  · simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, WithLp.sndL_apply] using hc i

section Decomposable

variable [FiniteDimensional ℝ F]

/-- The form of `e₁ ∧ ⋯ ∧ e_l` vanishes as soon as one of its arguments lies in the kernel of the
`l` coordinates `⟪eⱼ, ·⟫`. -/
private theorem alternatingFormEquiv_ιMulti_apply_update_eq_zero_of_pi_inner_eq_zero
    (e : Fin l → F) (x : F) (hx : (LinearMap.pi fun j ↦ (innerSL ℝ (e j)).toLinearMap) x = 0)
    (y : Fin l → F) (j : Fin l) :
    TauCeti.alternatingFormEquiv F l (ιMulti ℝ l e) (Function.update y j x) = 0 :=
  TauCeti.alternatingFormEquiv_ιMulti_apply_eq_zero_of_forall_inner_eq_zero e _ (i := j)
    fun j' ↦ by simpa only [Function.update_self, LinearMap.pi_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, Pi.zero_apply] using congr_fun hx j'

/-- **The comass of an external product with a decomposable form** is the product of the
comasses: `‖φ ⊠ ⟪w₁ ∧ ⋯ ∧ w_l, ·⟫‖ = ‖φ‖ ‖w₁ ∧ ⋯ ∧ w_l‖`. -/
theorem norm_externalProduct_alternatingFormEquiv_ιMulti (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (w : Fin l → F) :
    ‖externalProduct φ (TauCeti.alternatingFormEquiv F l (ιMulti ℝ l w))‖ =
      ‖φ‖ * ‖ιMulti ℝ l w‖ := by
  rw [← TauCeti.norm_alternatingFormEquiv_ιMulti w]
  exact norm_externalProduct_of_apply_update_eq_zero φ _
    (LinearMap.pi fun j ↦ (innerSL ℝ (w j)).toLinearMap) (by simp)
    (alternatingFormEquiv_ιMulti_apply_update_eq_zero_of_pi_inner_eq_zero w)

end Decomposable

/-- **The comass of an external product with a decomposable first factor** is the product of
the comasses: `‖⟪w₁ ∧ ⋯ ∧ w_k, ·⟫ ⊠ ψ‖ = ‖w₁ ∧ ⋯ ∧ w_k‖ ‖ψ‖`. -/
theorem norm_alternatingFormEquiv_ιMulti_externalProduct [FiniteDimensional ℝ E] (w : Fin k → E)
    (ψ : F [⋀^Fin l]→L[ℝ] ℝ) :
    ‖externalProduct (TauCeti.alternatingFormEquiv E k (ιMulti ℝ k w)) ψ‖ =
      ‖ιMulti ℝ k w‖ * ‖ψ‖ := by
  rw [norm_externalProduct_comm, norm_externalProduct_alternatingFormEquiv_ιMulti, mul_comm]

/-- Every form vanishes as soon as one of its arguments lies in the kernel of the identity. -/
private theorem apply_update_eq_zero_of_id_eq_zero (ψ : F [⋀^Fin l]→L[ℝ] ℝ) (x : F)
    (hx : (LinearMap.id : F →ₗ[ℝ] F) x = 0) (y : Fin l → F) (j : Fin l) :
    ψ (Function.update y j x) = 0 := by
  rw [LinearMap.id_apply] at hx
  rw [hx, ψ.map_update_zero]

/-- **The comass of an external product with a top-degree form.** If the degree of `ψ` is at
least the dimension of `F`, so that `ψ` is a multiple of a volume form of `F` or zero, then
`‖φ ⊠ ψ‖ = ‖φ‖ ‖ψ‖`. In particular, for a unit volume form `ψ` the external product has the
comass of `φ`. -/
theorem norm_externalProduct_of_finrank_le_right [FiniteDimensional ℝ F] (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : F [⋀^Fin l]→L[ℝ] ℝ) (hl : finrank ℝ F ≤ l) :
    ‖externalProduct φ ψ‖ = ‖φ‖ * ‖ψ‖ :=
  norm_externalProduct_of_apply_update_eq_zero φ ψ LinearMap.id hl
    (apply_update_eq_zero_of_id_eq_zero ψ)

/-- **The comass of an external product with a top-degree first factor**: `‖φ ⊠ ψ‖ = ‖φ‖ ‖ψ‖`
when the degree of `φ` is at least the dimension of `E`. -/
theorem norm_externalProduct_of_finrank_le_left [FiniteDimensional ℝ E] (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : F [⋀^Fin l]→L[ℝ] ℝ) (hk : finrank ℝ E ≤ k) :
    ‖externalProduct φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  rw [norm_externalProduct_comm, norm_externalProduct_of_finrank_le_right ψ φ hk, mul_comm]

/-! ### Calibrated frames of external products -/

section CalibratedFrame

/-- A form of comass at most one has absolute value at most one on vectors of norm at most one. -/
private theorem abs_apply_le_one_of_norm_le_one {φ : E [⋀^Fin k]→L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1)
    {v : Fin k → E} (hv : ∀ i, ‖v i‖ ≤ 1) : |φ v| ≤ 1 := by
  simpa using (φ.le_opNorm v).trans <| (mul_le_of_le_one_left (by positivity) hφ).trans <|
    Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hv i

/-- If a form of comass at most one takes a value of absolute value one on vectors of norm at most
one, they are all unit vectors. -/
private theorem norm_eq_one_of_abs_apply_eq_one {φ : E [⋀^Fin k]→L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1)
    {v : Fin k → E} (hv : ∀ i, ‖v i‖ ≤ 1) (h : |φ v| = 1) (i : Fin k) : ‖v i‖ = 1 := by
  refine le_antisymm (hv i) ?_
  calc 1 = |φ v| := h.symm
    _ ≤ ∏ i, ‖v i‖ := by
      simpa using (φ.le_opNorm v).trans (mul_le_of_le_one_left (by positivity) hφ)
    _ ≤ ‖v i‖ := by
      simpa using Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {i})
        (fun i' _ ↦ norm_nonneg (v i')) fun i' _ _ ↦ hv i'

/-- A frame `τ` of unit vectors of `E ⊕ F` on which `φ` and `ψ`, of comass at most one, satisfy
`|φ v| |ψ w| = 1` for the first components `v` of its first `k` vectors and the second components
`w` of its last `l` vectors is the product frame `((v₁, 0), …, (v_k, 0), (0, w₁), …, (0, w_l))`. -/
private theorem append_toLp_eq_of_abs_mul_abs_eq_one {φ : E [⋀^Fin k]→L[ℝ] ℝ}
    {ψ : F [⋀^Fin l]→L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) (hψ : ‖ψ‖ ≤ 1) {τ : Fin (k + l) → WithLp 2 (E × F)}
    (hτ : ∀ i, ‖τ i‖ = 1)
    (h : |φ fun i ↦ (τ (Fin.castAdd l i)).fst| * |ψ fun j ↦ (τ (Fin.natAdd k j)).snd| = 1) :
    |φ fun i ↦ (τ (Fin.castAdd l i)).fst| = 1 ∧ |ψ fun j ↦ (τ (Fin.natAdd k j)).snd| = 1 ∧
      Fin.append (fun i ↦ WithLp.toLp 2 ((τ (Fin.castAdd l i)).fst, (0 : F)))
        (fun j ↦ WithLp.toLp 2 ((0 : E), (τ (Fin.natAdd k j)).snd)) = τ := by
  set v : Fin k → E := fun i ↦ (τ (Fin.castAdd l i)).fst
  set w : Fin l → F := fun j ↦ (τ (Fin.natAdd k j)).snd
  -- Both values are at most one, as the components have norm at most one.
  have hv1 (i : Fin k) : ‖v i‖ ≤ 1 := WithLp.norm_fst_le (x := τ _) |>.trans (hτ _).le
  have hw1 (j : Fin l) : ‖w j‖ ≤ 1 := WithLp.norm_snd_le (x := τ _) |>.trans (hτ _).le
  have hφv := abs_apply_le_one_of_norm_le_one hφ hv1
  have hψw := abs_apply_le_one_of_norm_le_one hψ hw1
  -- So every bound is an equality: the components `v i` and `w j` are unit vectors.
  have hφ1 : |φ v| = 1 := by nlinarith [abs_nonneg (φ v), abs_nonneg (ψ w)]
  have hψ1 : |ψ w| = 1 := by nlinarith [abs_nonneg (φ v), abs_nonneg (ψ w)]
  have hvn := norm_eq_one_of_abs_apply_eq_one hφ hv1 hφ1
  have hwn := norm_eq_one_of_abs_apply_eq_one hψ hw1 hψ1
  -- Hence the other components vanish, as `‖x‖² = ‖x.fst‖² + ‖x.snd‖²`.
  refine ⟨hφ1, hψ1, funext fun m ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m⟩
  · have h := WithLp.prod_norm_sq_eq_of_L2 (τ (Fin.castAdd l i))
    have h0 : (τ (Fin.castAdd l i)).snd = 0 := by
      rw [← norm_eq_zero]; nlinarith [hτ (Fin.castAdd l i), hvn i]
    simp only [Fin.append_left]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl h0.symm)
  · have h := WithLp.prod_norm_sq_eq_of_L2 (τ (Fin.natAdd k j))
    have h0 : (τ (Fin.natAdd k j)).fst = 0 := by
      rw [← norm_eq_zero]; nlinarith [hτ (Fin.natAdd k j), hwn j]
    simp only [Fin.append_right]
    exact WithLp.ofLp_injective 2 (Prod.ext h0.symm rfl)

/-- A frame calibrated by `φ ⊠ ψ`, where `φ` and `ψ` have comass at most one and `ψ` vanishes on
the kernel of a map to a space of dimension at most its degree, spans the same plane as a product
frame `((v₁, 0), …, (v_k, 0), (0, w₁), …, (0, w_l))` of orthonormal frames on which `φ` and `ψ`
take the values `±1`; the wedges agree up to the sign `φ v * ψ w`. -/
private theorem exists_ιMulti_eq_smul_of_isCalibratedFrame_externalProduct
    {φ : E [⋀^Fin k]→L[ℝ] ℝ} {ψ : F [⋀^Fin l]→L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) (hψ : ‖ψ‖ ≤ 1)
    {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] (q : F →ₗ[ℝ] G)
    (hq : finrank ℝ G ≤ l)
    (hψq : ∀ x, q x = 0 → ∀ (y : Fin l → F) (j : Fin l), ψ (Function.update y j x) = 0)
    {u : Fin (k + l) → WithLp 2 (E × F)} (hu : (externalProduct φ ψ).IsCalibratedFrame u) :
    ∃ (v : Fin k → E) (w : Fin l → F), Orthonormal ℝ v ∧ Orthonormal ℝ w ∧ |φ v| = 1 ∧
      |ψ w| = 1 ∧ ιMulti ℝ (k + l) u = (φ v * ψ w) • ιMulti ℝ (k + l)
        (Fin.append (fun i ↦ WithLp.toLp 2 (v i, (0 : F)))
          fun j ↦ WithLp.toLp 2 ((0 : E), w j)) := by
  -- An orthonormal basis `τ` of the span of `u` whose first `k` vectors have second components in
  -- the kernel of `q`; as oriented frames, `u` is `±τ`.
  obtain ⟨c, hc⟩ := hu.orthonormal.exists_orthonormalBasis_span_apply_castAdd_eq_zero
    (q ∘ₗ (WithLp.sndL 2 ℝ E F).toLinearMap) hq
  let τ : Fin (k + l) → WithLp 2 (E × F) := fun i ↦ c i
  have hτ : Orthonormal ℝ τ := c.orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _)
  have hmem (j : Fin (k + l)) : u j ∈ Submodule.span ℝ (Set.range τ) := by
    have h := congrArg Subtype.val (c.sum_repr' ⟨u j, Submodule.subset_span ⟨j, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hιu := (ιMulti ℝ (k + l)).map_eq_frameSign_smul_of_mem_span hτ hu.orthonormal hmem
  have hvalu := (externalProduct φ ψ).toAlternatingMap.map_eq_frameSign_smul_of_mem_span hτ
    hu.orthonormal hmem
  rw [coe_toAlternatingMap, hu.apply_eq_one, zsmul_eq_mul] at hvalu
  -- On `τ` the external product splits as `φ v * ψ w`.
  set v : Fin k → E := fun i ↦ (τ (Fin.castAdd l i)).fst
  set w : Fin l → F := fun j ↦ (τ (Fin.natAdd k j)).snd
  have hsplit : externalProduct φ ψ τ = φ v * ψ w := by
    rw [← Fin.append_castAdd_natAdd (f := τ)]
    exact externalProduct_apply_append_of_forall φ ψ _ _ fun y i j ↦
      hψq _ (by simpa using hc i) y j
  rw [hsplit] at hvalu
  -- The value one on `u` forces `|φ v| |ψ w| = 1`, so `τ` is the product frame of `v` and `w`.
  have hs := TauCeti.abs_frameSign τ u
  have habs : |φ v| * |ψ w| = 1 := by
    simpa [abs_mul, ← Int.cast_abs, hs] using (congrArg abs hvalu).symm
  obtain ⟨hφ1, hψ1, hτeq⟩ := append_toLp_eq_of_abs_mul_abs_eq_one hφ hψ hτ.1 habs
  have hvw := TauCeti.orthonormal_append_toLp_iff.1 (hτeq ▸ hτ)
  refine ⟨v, w, hvw.1, hvw.2, hφ1, hψ1, ?_⟩
  -- The sign of the change of frame is `φ v * ψ w`, since the value on `u` is one.
  have hsign : (TauCeti.frameSign τ u : ℝ) = φ v * ψ w := by
    rcases abs_eq_abs.1 (hs.trans (abs_one).symm) with h | h <;>
      simp only [h, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hvalu ⊢ <;> linarith
  rw [hιu, hτeq, ← Int.cast_smul_eq_zsmul ℝ, hsign]

/-- Rescaling the `i`-th vector of the first factor of a product frame by `a` rescales its wedge
by `a`. -/
private theorem ιMulti_append_update_left_smul (v : Fin k → E) (w : Fin l → F) (i : Fin k)
    (a : ℝ) :
    ιMulti ℝ (k + l) (Fin.append
      (fun i' ↦ WithLp.toLp 2 (Function.update v i (a • v i) i', (0 : F)))
      fun j ↦ WithLp.toLp 2 ((0 : E), w j)) =
      a • ιMulti ℝ (k + l) (Fin.append (fun i' ↦ WithLp.toLp 2 (v i', (0 : F)))
        fun j ↦ WithLp.toLp 2 ((0 : E), w j)) := by
  set P := Fin.append (fun i' ↦ WithLp.toLp 2 (v i', (0 : F))) fun j ↦ WithLp.toLp 2 ((0 : E), w j)
  have hP : Fin.append (fun i' ↦ WithLp.toLp 2 (Function.update v i (a • v i) i', (0 : F)))
      (fun j ↦ WithLp.toLp 2 ((0 : E), w j)) =
      Function.update P (Fin.castAdd l i) (a • P (Fin.castAdd l i)) := by
    refine funext fun m ↦ Fin.addCases (fun i' ↦ ?_) (fun j ↦ ?_) m
    · rcases eq_or_ne i' i with rfl | hi
      · simp [P, ← WithLp.toLp_smul]
      · simp [P, Function.update_of_ne hi, (Fin.castAdd_injective k l).ne hi]
    · simp [P]
  rw [hP, (ιMulti ℝ (k + l)).map_update_smul, Function.update_eq_self]

/-- Rescaling the `j`-th vector of the second factor of a product frame by `b` rescales its wedge
by `b`. -/
private theorem ιMulti_append_update_right_smul (v : Fin k → E) (w : Fin l → F) (j : Fin l)
    (b : ℝ) :
    ιMulti ℝ (k + l) (Fin.append (fun i ↦ WithLp.toLp 2 (v i, (0 : F)))
      fun j' ↦ WithLp.toLp 2 ((0 : E), Function.update w j (b • w j) j')) =
      b • ιMulti ℝ (k + l) (Fin.append (fun i ↦ WithLp.toLp 2 (v i, (0 : F)))
        fun j' ↦ WithLp.toLp 2 ((0 : E), w j')) := by
  set P := Fin.append (fun i ↦ WithLp.toLp 2 (v i, (0 : F))) fun j' ↦ WithLp.toLp 2 ((0 : E), w j')
  have hP : Fin.append (fun i ↦ WithLp.toLp 2 (v i, (0 : F)))
      (fun j' ↦ WithLp.toLp 2 ((0 : E), Function.update w j (b • w j) j')) =
      Function.update P (Fin.natAdd k j) (b • P (Fin.natAdd k j)) := by
    refine funext fun m ↦ Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) m
    · simp [P]
    · rcases eq_or_ne j' j with rfl | hj
      · simp [P, ← WithLp.toLp_smul]
      · simp [P, Function.update_of_ne hj, (Fin.natAdd_injective l k).ne hj]
  rw [hP, (ιMulti ℝ (k + l)).map_update_smul, Function.update_eq_self]

/-- **The product calibration theorem.** Let `φ` and `ψ` have comass at most one, and let `ψ`
vanish as soon as one of its arguments lies in the kernel of a linear map `q` from `F` to a space
of dimension at most `l`. In positive degrees, a frame of `E ⊕ F` is calibrated by `φ ⊠ ψ` exactly
when it is orthonormal and has the same wedge as a product
`((v₁, 0), …, (v_k, 0), (0, w₁), …, (0, w_l))` of a frame `v` calibrated by `φ` and a frame `w`
calibrated by `ψ`: the equality planes of `φ ⊠ ψ` are the products of those of `φ` and `ψ`. -/
theorem isCalibratedFrame_externalProduct_iff_of_apply_update_eq_zero [NeZero k] [NeZero l]
    {φ : E [⋀^Fin k]→L[ℝ] ℝ} {ψ : F [⋀^Fin l]→L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) (hψ : ‖ψ‖ ≤ 1)
    {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] (q : F →ₗ[ℝ] G)
    (hq : finrank ℝ G ≤ l)
    (hψq : ∀ x, q x = 0 → ∀ (y : Fin l → F) (j : Fin l), ψ (Function.update y j x) = 0)
    {u : Fin (k + l) → WithLp 2 (E × F)} :
    (externalProduct φ ψ).IsCalibratedFrame u ↔ Orthonormal ℝ u ∧
      ∃ (v : Fin k → E) (w : Fin l → F), φ.IsCalibratedFrame v ∧ ψ.IsCalibratedFrame w ∧
        ιMulti ℝ (k + l) u = ιMulti ℝ (k + l) (Fin.append (fun i ↦ WithLp.toLp 2 (v i, (0 : F)))
          fun j ↦ WithLp.toLp 2 ((0 : E), w j)) := by
  refine ⟨fun hu ↦ ⟨hu.orthonormal, ?_⟩, fun ⟨hu, v, w, hv, hw, h⟩ ↦
    (hv.externalProduct hw).of_ιMulti_eq hu h⟩
  obtain ⟨v, w, hv, hw, hφv, hψw, h⟩ :=
    exists_ιMulti_eq_smul_of_isCalibratedFrame_externalProduct hφ hψ q hq hψq hu
  refine ⟨_, _, isCalibratedFrame_update_smul_of_abs_apply_eq_one hv hφv 0,
    isCalibratedFrame_update_smul_of_abs_apply_eq_one hw hψw 0, ?_⟩
  rw [ιMulti_append_update_right_smul, ιMulti_append_update_left_smul, smul_smul, h, mul_comm]

section Decomposable

variable [FiniteDimensional ℝ F]

/-- **The product calibration theorem with a unit decomposable factor.** If `φ` has positive
degree and comass at most one and `‖e₁ ∧ ⋯ ∧ e_l‖ = 1`, a frame of `E ⊕ F` is calibrated by
`φ ⊠ ⟪e₁ ∧ ⋯ ∧ e_l, ·⟫` exactly when it is orthonormal and has the same wedge as a product of a
frame calibrated by `φ` and a frame calibrated by `⟪e₁ ∧ ⋯ ∧ e_l, ·⟫`, that is a positively
oriented orthonormal frame of the span of `e`. -/
theorem isCalibratedFrame_externalProduct_alternatingFormEquiv_ιMulti_iff [NeZero k]
    {φ : E [⋀^Fin k]→L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) {e : Fin l → F} (he : ‖ιMulti ℝ l e‖ = 1)
    {u : Fin (k + l) → WithLp 2 (E × F)} :
    (externalProduct φ (TauCeti.alternatingFormEquiv F l (ιMulti ℝ l e))).IsCalibratedFrame u ↔
      Orthonormal ℝ u ∧ ∃ (v : Fin k → E) (w : Fin l → F), φ.IsCalibratedFrame v ∧
        (TauCeti.alternatingFormEquiv F l (ιMulti ℝ l e)).IsCalibratedFrame w ∧
        ιMulti ℝ (k + l) u = ιMulti ℝ (k + l) (Fin.append (fun i ↦ WithLp.toLp 2 (v i, (0 : F)))
          fun j ↦ WithLp.toLp 2 ((0 : E), w j)) := by
  set ψ := TauCeti.alternatingFormEquiv F l (ιMulti ℝ l e)
  have hψ : ‖ψ‖ ≤ 1 := (TauCeti.norm_alternatingFormEquiv_ιMulti e).trans he |>.le
  have hψq := alternatingFormEquiv_ιMulti_apply_update_eq_zero_of_pi_inner_eq_zero e
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · -- In degree zero the decomposable form is the constant one, so only `φ` needs reorienting.
    refine ⟨fun hu ↦ ⟨hu.orthonormal, ?_⟩, fun ⟨hu, v, w, hv, hw, h⟩ ↦
      (hv.externalProduct hw).of_ιMulti_eq hu h⟩
    obtain ⟨v, w, hv, hw, hφv, -, h⟩ := exists_ιMulti_eq_smul_of_isCalibratedFrame_externalProduct
      hφ hψ _ (by simp) hψq hu
    have hψw : ψ.IsCalibratedFrame w := by
      refine ⟨hw, ?_⟩
      rw [Subsingleton.elim w e, TauCeti.alternatingFormEquiv_apply, real_inner_self_eq_norm_sq,
        he, one_pow]
    refine ⟨_, w, isCalibratedFrame_update_smul_of_abs_apply_eq_one hv hφv 0, hψw, ?_⟩
    rw [ιMulti_append_update_left_smul, h, hψw.apply_eq_one, mul_one]
  · have : NeZero l := ⟨hl.ne'⟩
    exact isCalibratedFrame_externalProduct_iff_of_apply_update_eq_zero hφ hψ _ (by simp) hψq

end Decomposable

/-- **The product calibration theorem with a top-degree factor.** If `φ` and `ψ` have comass at
most one and the degree `l` of `ψ` is at least the dimension of `F`, then in positive degrees the
frames calibrated by `φ ⊠ ψ` are the orthonormal frames with the same wedge as a product of a
frame calibrated by `φ` and a frame calibrated by `ψ`. -/
theorem isCalibratedFrame_externalProduct_iff_of_finrank_le_right [FiniteDimensional ℝ F]
    [NeZero k] [NeZero l] {φ : E [⋀^Fin k]→L[ℝ] ℝ} {ψ : F [⋀^Fin l]→L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1)
    (hψ : ‖ψ‖ ≤ 1) (hl : finrank ℝ F ≤ l) {u : Fin (k + l) → WithLp 2 (E × F)} :
    (externalProduct φ ψ).IsCalibratedFrame u ↔ Orthonormal ℝ u ∧
      ∃ (v : Fin k → E) (w : Fin l → F), φ.IsCalibratedFrame v ∧ ψ.IsCalibratedFrame w ∧
        ιMulti ℝ (k + l) u = ιMulti ℝ (k + l) (Fin.append (fun i ↦ WithLp.toLp 2 (v i, (0 : F)))
          fun j ↦ WithLp.toLp 2 ((0 : E), w j)) :=
  isCalibratedFrame_externalProduct_iff_of_apply_update_eq_zero hφ hψ LinearMap.id hl
    (apply_update_eq_zero_of_id_eq_zero ψ)

end CalibratedFrame

end InnerProduct

end ContinuousAlternatingMap
