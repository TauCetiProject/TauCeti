/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.Subgroup
public import TauCeti.Topology.Algebra.Group.Connected

import Mathlib.Topology.Algebra.ClopenNhdofOne
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.SignApproximation

/-!
# The identity component of the idele class group

Let `K` be a number field and let `D_K = Subgroup.connectedComponentOfOne C_K` be the connected
component of the identity in the idele class group `C_K`.  This file shows that `D_K` is exactly
the part of `C_K` that no ray class group sees, and that the quotient `C_K / D_K` is a profinite
group.

* Every ray subgroup is open, hence contains `D_K`.
* The ideles concentrated at one infinite place with positive real components lie in `D_K`, and
  their idele norms exhaust `ℝ>0`.  Hence `C_K = C_K¹ · D_K`, and `C_K / D_K` is a continuous
  image of the compact norm-one idele class group `C_K¹`.
* `D_K` is a closed normal subgroup, so `C_K / D_K` is Hausdorff, and the quotient of a
  topological group by its identity component is totally disconnected.  Together with
  compactness, these instances make `C_K / D_K` a profinite group (`ProfiniteGrp.of` applies).
* Since the open subgroups of the profinite group `C_K / D_K` separate its points, and every open
  subgroup of `C_K` contains a ray subgroup, `D_K` is the intersection of all ray subgroups.

Before passing to `C_K`, the file describes the identity component of the idele group `𝕀_K` on
the ideles with trivial finite part: such an idele lies in it exactly when its components at the
real places are positive. Multiplying by an element of `Kˣ` with the opposite signs, which weak
approximation provides, therefore writes every idele as a principal idele times an element of
the identity component with trivial finite part times an idele with trivial infinite components.
This is how statements about `C_K` are read on the finite ideles: the identity component and the
principal ideles are invisible to every continuous map from `C_K` to a totally disconnected group,
such as a Galois group.

## Main results

* `TauCeti.GlobalNumberFields.extensionEmbeddingOfIsReal_ideleInfiniteCoord_pos`: an element of
  the identity component of the idele group is positive at every real place.
* `TauCeti.GlobalNumberFields.mem_connectedComponentOfOne_iff_of_toFiniteIdele_eq_one`: an idele
  with trivial finite part lies in the identity component exactly when it is positive at every
  real place.
* `TauCeti.GlobalNumberFields.exists_unitEmbedding_mul_mul_ofFiniteIdele_eq`: every idele is a
  principal idele, times an element of the identity component with trivial finite part, times an
  idele with trivial infinite components.
* `TauCeti.GlobalNumberFields.connectedComponentOfOne_le_raySubgroup`: the identity component
  lies in every ray subgroup.
* `TauCeti.GlobalNumberFields.IdeleClassGroup.exists_mem_connectedComponentOfOne_ideleClassNorm_eq`:
  every positive real number is the idele class norm of an element of the identity component.
* `TauCeti.GlobalNumberFields.IdeleClassGroup.compactSpace_quotient_connectedComponentOfOne`:
  the quotient of `C_K` by its identity component is compact.
* `TauCeti.GlobalNumberFields.iInf_raySubgroup`: the intersection of all ray subgroups is the
  identity component.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter IX.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NumberField NNReal

namespace TauCeti.GlobalNumberFields

section IdeleGroup

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- **The identity component of the idele group is positive at the real places**: at a real place
`w`, the component of an element of the identity component of `𝕀_K` is a positive real number.
The real component is continuous and never zero on the ideles, so it keeps the sign it has at
`1` on the connected set of the identity component. -/
theorem extensionEmbeddingOfIsReal_ideleInfiniteCoord_pos {x : IdeleGroup R K}
    (hx : x ∈ Subgroup.connectedComponentOfOne (IdeleGroup R K)) {w : InfinitePlace K}
    (hw : w.IsReal) :
    0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord x) := by
  set φ : IdeleGroup R K → ℝ := fun y ↦ Completion.extensionEmbeddingOfIsReal hw
    (w.ideleInfiniteCoord y)
  have hφ : Continuous φ := (Completion.isometry_extensionEmbeddingOfIsReal hw).continuous.comp
    (Units.continuous_val.comp (continuous_ideleInfiniteCoord w))
  have hne (y : IdeleGroup R K) : φ y ≠ 0 := (map_ne_zero _).mpr (w.ideleInfiniteCoord y).ne_zero
  -- The image of the identity component is a preconnected set of reals containing `φ 1 = 1` and
  -- not `0`.
  have hpre := (isPreconnected_connectedComponent (x := (1 : IdeleGroup R K))).image φ
    hφ.continuousOn
  refine (hne x).lt_or_gt.resolve_left fun hlt ↦ ?_
  obtain ⟨y, -, hy⟩ := hpre.Icc_subset ⟨x, hx, rfl⟩
    ⟨1, mem_connectedComponent, by simp only [φ, map_one, Units.val_one]⟩ ⟨hlt.le, zero_le_one⟩
  exact hne y hy

variable [NumberField K]

/-- **The identity component of the idele group on ideles with trivial finite part**: an idele
with trivial finite part lies in the identity component of `𝕀_K` exactly when its components at
the real places are positive. -/
theorem mem_connectedComponentOfOne_iff_of_toFiniteIdele_eq_one {x : IdeleGroup R K}
    (hf : IdeleGroup.toFiniteIdele R K x = 1) :
    x ∈ Subgroup.connectedComponentOfOne (IdeleGroup R K) ↔
      ∀ (w : InfinitePlace K) (hw : w.IsReal),
        0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord x) := by
  refine ⟨fun hx w hw ↦ extensionEmbeddingOfIsReal_ideleInfiniteCoord_pos hx hw, fun hpos ↦ ?_⟩
  -- With trivial finite part, `x` is the product of its archimedean components.
  rw [← IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele x, hf, map_one, mul_one]
  exact Subgroup.prod_mem _ fun w _ ↦ ofCompletion_mem_connectedComponentOfOne w _ (hpos w)

/-- **Every idele is principal times identity component times finite**: every idele of a number
field `K` is `z · d · a` with `z ∈ Kˣ`, `d` in the identity component of `𝕀_K` with trivial
finite part, and `a` an idele with trivial infinite components. The element `z` has the signs of
the idele at the real places (`NumberField.exists_ne_zero_neg_iff_mem`). -/
theorem exists_unitEmbedding_mul_mul_ofFiniteIdele_eq (y : IdeleGroup R K) :
    ∃ (z : Kˣ) (d : IdeleGroup R K) (a : (FiniteAdeleRing R K)ˣ),
      d ∈ Subgroup.connectedComponentOfOne (IdeleGroup R K) ∧
        IdeleGroup.toFiniteIdele R K d = 1 ∧
          IdeleGroup.unitEmbedding R K z * d * IdeleGroup.ofFiniteIdele R K a = y := by
  obtain ⟨z, hz0, hz⟩ := exists_ne_zero_neg_iff_mem (K := K)
    {w | Completion.extensionEmbeddingOfIsReal w.property (w.val.ideleInfiniteCoord y) < 0}
  set x := (IdeleGroup.unitEmbedding R K (Units.mk0 z hz0))⁻¹ * y
  set a := IdeleGroup.toFiniteIdele R K x
  have hf : IdeleGroup.toFiniteIdele R K (x * (IdeleGroup.ofFiniteIdele R K a)⁻¹) = 1 := by
    rw [map_mul, map_inv, IdeleGroup.toFiniteIdele_ofFiniteIdele, mul_inv_cancel]
  refine ⟨Units.mk0 z hz0, x * (IdeleGroup.ofFiniteIdele R K a)⁻¹, a,
    (mem_connectedComponentOfOne_iff_of_toFiniteIdele_eq_one hf).mpr fun w hw ↦ ?_, hf, by
      simp only [x, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]⟩
  -- At a real place the component is `y_w / z`, and `z` has the sign of `y_w`.
  have hsign := hz ⟨w, hw⟩
  have hy0 : Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord y) ≠ 0 :=
    (map_ne_zero _).mpr (w.ideleInfiniteCoord y).ne_zero
  have hz0' : embedding_of_isReal hw z ≠ 0 := (map_ne_zero _).mpr hz0
  simp only [Set.mem_ofPred_eq] at hsign
  simp only [x, map_mul, map_inv, InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, inv_one,
    mul_one, InfinitePlace.ideleInfiniteCoord_unitEmbedding, Units.val_mul,
    Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Units.val_mk0, map_inv₀, Completion.extensionEmbeddingOfIsReal_algebraMap]
  rcases hy0.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr (hsign.mpr h)) h
  · exact mul_pos (inv_pos.mpr (hz0'.lt_or_gt.resolve_left fun h' ↦ h.not_gt (hsign.mp h')))
      h

end IdeleGroup

variable {K : Type*} [Field K] [NumberField K]

/-- The identity component of the idele class group lies in every ray subgroup. -/
theorem connectedComponentOfOne_le_raySubgroup (𝔪 : Modulus K) :
    Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) ≤ raySubgroup 𝔪 :=
  -- A ray subgroup is open, hence also closed.
  Subgroup.connectedComponentOfOne_le_of_isOpen (isOpen_raySubgroup 𝔪)

namespace IdeleClassGroup

/-- **The idele class norm is surjective on the identity component**: every positive real number
is the idele class norm of an element of the identity component of the idele class group. -/
theorem exists_mem_connectedComponentOfOne_ideleClassNorm_eq (t : ℝ≥0ˣ) :
    ∃ d ∈ Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K), ideleClassNorm d = t := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  -- An element `x` of normalized absolute value `√t`; its square `x * x` has absolute value `t`
  -- and is positive at a real place.
  obtain ⟨x, hx⟩ := exists_completionNormalizedAbsValue_eq w
    (Real.sqrt_nonneg ((t : ℝ≥0) : ℝ))
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Real.sqrt_eq_zero (t : ℝ≥0).coe_nonneg] at hx
    exact t.ne_zero (NNReal.coe_eq_zero.mp hx)
  let u : w.Completionˣ := Units.mk0 (x * x) (mul_ne_zero hx0 hx0)
  refine ⟨(IdeleGroup.ofCompletion (𝓞 K) K w u : IdeleClassGroup (𝓞 K) K), ?_, ?_⟩
  · refine Subgroup.map_connectedComponentOfOne_le (f := QuotientGroup.mk' _)
      QuotientGroup.continuous_mk ⟨_, ofCompletion_mem_connectedComponentOfOne w u fun hw ↦ ?_, rfl⟩
    rw [Units.val_mk0, map_mul]
    exact mul_self_pos.mpr ((map_ne_zero _).mpr hx0)
  · refine Units.ext (NNReal.eq ?_)
    rw [ideleClassNorm_mk, coe_ideleNorm_ofCompletion, Units.val_mk0, map_mul, hx,
      Real.mul_self_sqrt (t : ℝ≥0).coe_nonneg]

variable (K)

/-- **The quotient of the idele class group by its identity component is compact.**
With the instances `QuotientGroup.instT3Space` and
`QuotientGroup.totallyDisconnectedSpace_connectedComponentOfOne`, this makes the quotient a
profinite group. -/
instance compactSpace_quotient_connectedComponentOfOne :
    CompactSpace (IdeleClassGroup (𝓞 K) K ⧸
      Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K)) := by
  set D := Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K)
  -- Divide each idele class by an element of the identity component with the same norm.
  -- Thus the quotient is the image of the compact norm-one idele class group.
  have himage : QuotientGroup.mk' D '' (normOne K : Set (IdeleClassGroup (𝓞 K) K)) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ ?_
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective D q
    obtain ⟨d, hd, hdc⟩ := exists_mem_connectedComponentOfOne_ideleClassNorm_eq (K := K)
      (ideleClassNorm c)
    refine ⟨c * d⁻¹, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_normOne_iff, map_mul, map_inv, hdc, mul_inv_cancel]
    · rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, eq_comm, QuotientGroup.eq,
        inv_mul_cancel_left]
      exact D.inv_mem hd
  refine ⟨?_⟩
  rw [← himage]
  exact (isCompact_normOne K).image QuotientGroup.continuous_mk

end IdeleClassGroup

/-- The identity component of the idele class group is the intersection of all ray subgroups. -/
theorem iInf_raySubgroup :
    ⨅ 𝔪 : Modulus K, raySubgroup 𝔪 =
      Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) := by
  set D := Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K)
  refine le_antisymm (fun c hc ↦ ?_) (le_iInf connectedComponentOfOne_le_raySubgroup)
  by_contra hcD
  -- An idele class outside `D` is separated from it by an open subgroup of the profinite
  -- quotient. Its preimage is an open subgroup of the idele class group and contains a ray
  -- subgroup.
  have hne : (1 : IdeleClassGroup (𝓞 K) K ⧸ D) ∈ ({(c : IdeleClassGroup (𝓞 K) K ⧸ D)}ᶜ) :=
    Set.mem_compl_singleton_iff.mpr fun h ↦ hcD ((QuotientGroup.eq_one_iff c).mp h.symm)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_compl_singleton hne
  obtain ⟨𝔪, h𝔪⟩ := exists_raySubgroup_le_of_isOpen (H.toSubgroup.comap (QuotientGroup.mk' D))
    (H.isOpen.preimage QuotientGroup.continuous_mk)
  exact hH (h𝔪 (Subgroup.mem_iInf.mp hc 𝔪)) rfl

end TauCeti.GlobalNumberFields
