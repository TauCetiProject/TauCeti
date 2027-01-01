/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Group.Strict

/-!
# The norm quotient of the idele class group

The idele class norm `‖·‖ : C_K → ℝ>0` of a number field `K` has a continuous homomorphic
section. Fix an infinite place `w` of `K`, with multiplicity `m_w ∈ {1, 2}`. The idele whose
`w`-coordinate is the positive real number `t ^ (1 / m_w)` and whose other coordinates are `1`
(`TauCeti.GlobalNumberFields.ideleNormSection`) has idele norm `t`, because the normalized absolute
value at `w` is `|·| ^ m_w`; its class is a section of the idele class norm.

A continuous map with a continuous right inverse is a quotient map, and a quotient homomorphism of
topological groups is open. So the idele norm and the idele class norm are open quotient maps,
and the topological first isomorphism theorem identifies the **norm quotient**
`C_K / C_K¹` with `ℝ>0` as a topological group. This refines the non-compactness of the full
idele class group (`TauCeti.GlobalNumberFields.IdeleClassGroup.noncompactSpace`), in contrast to
the compact norm-one idele class group `C_K¹`. The section also splits the idele class group as a
topological group: `C_K ≃ C_K¹ × ℝ>0`. As `C_K¹` is compact, the idele class norm is proper, and
every idele is the product of a power of `2_∞`, an idele of a fixed compact set and a principal
idele. Since the relative norm `C_L → C_K` of an extension `L/K` preserves the idele class norm, it
is proper too.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleClassNormSection`: the continuous section of the idele class
  norm at an infinite place, the class of `TauCeti.GlobalNumberFields.ideleNormSection`.
* `TauCeti.GlobalNumberFields.quotientNormOneEquiv`: the isomorphism of
  topological groups `C_K / C_K¹ ≃ₜ* ℝ>0` induced by the idele class norm.
* `TauCeti.GlobalNumberFields.normOneProdEquiv`: the splitting
  `C_K ≃ₜ* C_K¹ × ℝ>0` determined by an infinite place, an instance of
  `ContinuousMulEquiv.kerProdOfRightInverse`.

## Main results

* `TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection`: the section is right
  inverse to the idele class norm.
* `TauCeti.GlobalNumberFields.isOpenQuotientMap_ideleNorm` and
  `TauCeti.GlobalNumberFields.isOpenQuotientMap_ideleClassNorm`: the norms are open quotient maps.
* `TauCeti.GlobalNumberFields.isQuotientMap_log_ideleClassNorm`: the logarithm of the idele class
  norm is a quotient map.
* `TauCeti.GlobalNumberFields.quotientNormOneEquiv_mk`: the norm quotient
  isomorphism is induced by the idele class norm.
* `TauCeti.GlobalNumberFields.isProperMap_ideleClassNorm`,
  `TauCeti.GlobalNumberFields.isCompact_preimage_ideleClassNorm`: the idele class norm is proper.
* `TauCeti.GlobalNumberFields.isProperMap_ideleClassNormMap`: the relative norm `C_L → C_K` is a
  proper map.
* `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_twoInf_zpow_mul_eq`: modulo `K^×` and
  the powers of `2_∞`, the ideles are represented by a compact set.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### The section at one infinite place -/

variable (K) in
/-- The continuous section of the idele class norm at the infinite place `w`: the class of
`ideleNormSection K w t`. -/
def ideleClassNormSection (w : InfinitePlace K) : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K where
  toMonoidHom := (QuotientGroup.mk' _).comp (ideleNormSection K w).toMonoidHom
  continuous_toFun := continuous_quot_mk.comp (ideleNormSection K w).continuous

/-- The section of the idele class norm at `w` is the class of the section of the idele norm. -/
theorem ideleClassNormSection_apply (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    ideleClassNormSection K w t = (ideleNormSection K w t : IdeleClassGroup (𝓞 K) K) :=
  (rfl)

/-- The section of the idele class norm at `w` is the class of the idele concentrated at `w`
with coordinate `completionNormSection w t`. -/
theorem ideleClassNormSection_eq_ofCompletion (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    ideleClassNormSection K w t =
      IdeleClassGroup.ofCompletion (𝓞 K) K w (completionNormSection w t) := by
  rw [ideleClassNormSection_apply, ideleNormSection_apply, ← IdeleClassGroup.ofCompletion_apply]

/-- **The section is right inverse to the idele class norm.** -/
@[simp]
theorem ideleClassNorm_ideleClassNormSection (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    ideleClassNorm (ideleClassNormSection K w t) = t := by
  rw [ideleClassNormSection_apply, ideleClassNorm_mk, ideleNorm_ideleNormSection]

/-! ### The norms are open quotient maps -/

/-- The idele norm is an open quotient map onto `ℝ>0`: it has a continuous section. -/
theorem isOpenQuotientMap_ideleNorm : IsOpenQuotientMap (ideleNorm (K := K)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse (ideleNormSection K w).continuous continuous_ideleNorm
      (ideleNorm_ideleNormSection w)

/-- The idele class norm is an open quotient map onto `ℝ>0`: it has a continuous section. -/
theorem isOpenQuotientMap_ideleClassNorm : IsOpenQuotientMap (ideleClassNorm (K := K)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse (ideleClassNormSection K w).continuous continuous_ideleClassNorm
      (ideleClassNorm_ideleClassNormSection w)

/-- The logarithm of the idele class norm is a quotient map to the real line. -/
theorem isQuotientMap_log_ideleClassNorm : Topology.IsQuotientMap
    fun c : IdeleClassGroup (𝓞 K) K ↦ Real.log (ideleClassNorm c : ℝ≥0) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let e (t : ℝ) : ℝ≥0ˣ := Units.mk0 (Real.exp t).toNNReal (Real.toNNReal_pos.2 (Real.exp_pos t)).ne'
  have he : Continuous e := Units.isEmbedding_val₀.continuous_iff.2
    (continuous_real_toNNReal.comp Real.continuous_exp)
  refine .of_inverse (f := fun t ↦ ideleClassNormSection K w (e t))
    ((ideleClassNormSection K w).continuous.comp he) continuous_log_ideleClassNorm fun t ↦ ?_
  rw [ideleClassNorm_ideleClassNormSection, Units.val_mk0, Real.coe_toNNReal _ (Real.exp_pos t).le,
    Real.log_exp]

/-! ### The norm quotient -/

section NormQuotient

open IdeleClassGroup

variable (K) in
/-- **The norm quotient of the idele class group is `ℝ>0`**: the idele class norm induces an
isomorphism of topological groups `C_K / C_K¹ ≃ₜ* ℝ>0`. -/
def quotientNormOneEquiv : IdeleClassGroup (𝓞 K) K ⧸ normOne K ≃ₜ* ℝ≥0ˣ :=
  -- `normOne K` is the kernel of the idele class norm, but not by unfolding outside its module.
  ((ContinuousMulEquiv.refl _).quotientCongr (normOne K) (ideleClassNorm (K := K)).ker <|
    Subgroup.ext fun _ ↦ by simp).trans <|
  ContinuousMulEquiv.quotientKerEquivOfSurjective (ideleClassNorm (K := K))
    ((isOpenQuotientMap_ideleClassNorm (K := K)).isOpenMap.isStrictMap
      (continuous_ideleClassNorm (K := K)))
    ideleClassNorm_surjective

/-- The norm quotient isomorphism sends the class of an idele class to its idele class norm. -/
@[simp]
theorem quotientNormOneEquiv_mk (c : IdeleClassGroup (𝓞 K) K) :
    quotientNormOneEquiv K (c : IdeleClassGroup (𝓞 K) K ⧸ normOne K) = ideleClassNorm c := by
  rw [quotientNormOneEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.quotientCongr_mk,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk, ContinuousMulEquiv.refl_apply]

/-! ### The splitting `C_K ≃ C_K¹ × ℝ>0` -/

/-- **The idele class group splits as `C_K¹ × ℝ>0`.** The infinite place `w` determines the
isomorphism of topological groups sending an idele class `c` to its norm-one part
`c · s(‖c‖)⁻¹` and its norm `‖c‖`, where `s = ideleClassNormSection K w`. -/
def normOneProdEquiv (w : InfinitePlace K) :
    IdeleClassGroup (𝓞 K) K ≃ₜ* normOne K × ℝ≥0ˣ :=
  -- The hypotheses are stated before use: unifying them inside the application has to match
  -- the commutative-group instance of `IdeleClassGroup` with the quotient group instance.
  let f : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ := .mk ideleClassNorm continuous_ideleClassNorm
  have hs : Function.RightInverse (ideleClassNormSection K w) f :=
    ideleClassNorm_ideleClassNormSection w
  have hN (c : IdeleClassGroup (𝓞 K) K) : c ∈ normOne K ↔ f c = 1 := mem_normOne_iff
  ContinuousMulEquiv.kerProdOfRightInverse (G := IdeleClassGroup (𝓞 K) K) (H := ℝ≥0ˣ) f
    (ideleClassNormSection K w) hs hN

/-- The norm-one component of the splitting at `w` is `c · s(‖c‖)⁻¹`. -/
@[simp]
theorem coe_normOneProdEquiv_fst (w : InfinitePlace K) (c : IdeleClassGroup (𝓞 K) K) :
    ((normOneProdEquiv w c).1 : IdeleClassGroup (𝓞 K) K) =
      c * (ideleClassNormSection K w (ideleClassNorm c))⁻¹ := by
  rw [normOneProdEquiv, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]
  rfl

/-- The `ℝ>0` component of the splitting is the idele class norm. -/
@[simp]
theorem normOneProdEquiv_snd (w : InfinitePlace K) (c : IdeleClassGroup (𝓞 K) K) :
    (normOneProdEquiv w c).2 = ideleClassNorm c := by
  rw [normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]
  rfl

/-- The inverse of the splitting multiplies a norm-one idele class by the section at `w`. -/
@[simp]
theorem normOneProdEquiv_symm_apply (w : InfinitePlace K) (p : normOne K × ℝ≥0ˣ) :
    (normOneProdEquiv w).symm p = p.1 * ideleClassNormSection K w p.2 := by
  rw [normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

/-- **Every idele class splits at `w`**: it is its norm-one component times the section at `w`
of its norm. -/
theorem coe_normOneProdEquiv_fst_mul_ideleClassNormSection (w : InfinitePlace K)
    (c : IdeleClassGroup (𝓞 K) K) :
    ((normOneProdEquiv w c).1 : IdeleClassGroup (𝓞 K) K) *
      ideleClassNormSection K w (ideleClassNorm c) = c := by
  rw [← normOneProdEquiv_snd w c, ← normOneProdEquiv_symm_apply,
    ContinuousMulEquiv.symm_apply_apply]

end NormQuotient

/-! ### Properness of the norm -/

/-- **The idele class norm `C_K → ℝ>0` is a proper map**, because its kernel `C_K¹` is compact. -/
theorem isProperMap_ideleClassNorm : IsProperMap (ideleClassNorm (K := K)) :=
  (MonoidHom.isProperMap_iff_isCompact_ker isOpenQuotientMap_ideleClassNorm.isQuotientMap).2 <| by
    convert IdeleClassGroup.isCompact_normOne K using 2
    exact Subgroup.ext fun _ ↦ IdeleClassGroup.mem_normOne_iff.symm

variable (K) in
/-- **The norm `C_L → C_K` of an extension of number fields is a proper map.** In particular its
kernel is compact. -/
theorem isProperMap_ideleClassNormMap (L : Type*) [Field L] [NumberField L] [Algebra K L] :
    IsProperMap (ideleClassNormMap K L) :=
  isProperMap_of_comp_of_t2 (continuous_ideleClassNormMap K L) continuous_ideleClassNorm <| by
    simpa only [Function.comp_def, ideleClassNorm_ideleClassNormMap] using
      isProperMap_ideleClassNorm (K := L)

/-- **The idele class norm is proper**: the idele classes with norm in a compact subset of `ℝ>0`
form a compact set, because the norm-one group is compact. -/
theorem isCompact_preimage_ideleClassNorm {S : Set ℝ≥0ˣ} (hS : IsCompact S) :
    IsCompact (ideleClassNorm (K := K) ⁻¹' S) :=
  isProperMap_ideleClassNorm.isCompact_preimage hS

/-- The idele classes with norm in a closed interval `[x, y]`, for `x > 0`, form a compact set. -/
theorem isCompact_setOf_ideleClassNorm_mem_Icc {x : ℝ} (hx : 0 < x) (y : ℝ) :
    IsCompact {c : IdeleClassGroup (𝓞 K) K | ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Icc x y} := by
  have h : Topology.IsEmbedding fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ) :=
    NNReal.isEmbedding_coe.comp Units.isEmbedding_val₀
  have hS : IsCompact ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Set.Icc x y) := by
    rw [h.isCompact_iff, Set.image_preimage_eq_of_subset fun t ht ↦ ?_]
    · exact isCompact_Icc
    · have ht0 := hx.trans_le ht.1
      lift t to ℝ≥0 using ht0.le
      exact ⟨Units.mk0 t (NNReal.coe_ne_zero.1 ht0.ne'), congrArg NNReal.toReal (Units.val_mk0 _)⟩
  simpa only [Set.preimage, Set.mem_ofPred_eq] using isCompact_preimage_ideleClassNorm hS

/-- Dividing an idele class by the class of `2_∞ ^ k`, of norm `q ^ k` for `q = 2 ^ [K : ℚ]`, moves
the shell `q ^ k ≤ ‖c‖ ≤ q ^ (k + 1)` to the shell `1 ≤ ‖c‖ ≤ q`. -/
theorem ideleClassNorm_inv_twoInf_zpow_mul_mem_Icc_iff (k : ℤ) (c : IdeleClassGroup (𝓞 K) K) :
    ((ideleClassNorm (((twoInf K ^ k : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K)⁻¹ * c) :
        ℝ≥0) : ℝ) ∈ Set.Icc 1 ((2 : ℝ) ^ Module.finrank ℚ K) ↔
      ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Icc (((2 : ℝ) ^ Module.finrank ℚ K) ^ k)
        (((2 : ℝ) ^ Module.finrank ℚ K) ^ (k + 1)) := by
  have hk : (0 : ℝ) < ((2 : ℝ) ^ Module.finrank ℚ K) ^ k := by positivity
  have h : ((ideleClassNorm (((twoInf K ^ k : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K)⁻¹ *
      c) : ℝ≥0) : ℝ) = ((ideleClassNorm c : ℝ≥0) : ℝ) / ((2 : ℝ) ^ Module.finrank ℚ K) ^ k := by
    rw [← coe_ideleNorm_twoInf_zpow]
    simp [div_eq_inv_mul]
  rw [h, Set.mem_Icc, Set.mem_Icc, one_le_div hk, div_le_iff₀' hk, zpow_add_one₀ (by positivity)]

/-- **Compact representatives of ideles modulo `K^×` and dyadic scaling.** There is a compact set
`E` of ideles such that every idele is `2_∞ ^ k e γ` with `k ∈ ℤ`, `e ∈ E` and `γ ∈ K^×`. -/
theorem exists_isCompact_forall_exists_twoInf_zpow_mul_eq :
    ∃ E : Set (IdeleGroup (𝓞 K) K), IsCompact E ∧ ∀ a : IdeleGroup (𝓞 K) K,
      ∃ (k : ℤ) (e : IdeleGroup (𝓞 K) K) (γ : Kˣ), e ∈ E ∧
        twoInf K ^ k * e * IdeleGroup.unitEmbedding (𝓞 K) K γ = a := by
  set q : ℝ := 2 ^ Module.finrank ℚ K
  have hq : 1 < q := one_lt_pow₀ one_lt_two Module.finrank_pos.ne'
  obtain ⟨E, hE, hSE⟩ := QuotientGroup.exists_isCompact_subset_image_mk
    (isCompact_setOf_ideleClassNorm_mem_Icc (K := K) one_pos q)
  refine ⟨E, hE, fun a ↦ ?_⟩
  obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow (coe_ideleNorm_pos a) hq
  obtain ⟨e, he, hea⟩ := hSE ((ideleClassNorm_inv_twoInf_zpow_mul_mem_Icc_iff k
    (a : IdeleClassGroup (𝓞 K) K)).2 (by rw [ideleClassNorm_mk]; exact ⟨hk, hk'.le⟩))
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at hea
  obtain ⟨γ, hγ⟩ := QuotientGroup.eq.1 hea
  exact ⟨k, e, γ, he, by rw [hγ]; group⟩

end TauCeti.GlobalNumberFields
