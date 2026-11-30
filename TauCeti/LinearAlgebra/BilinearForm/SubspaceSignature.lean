/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.BilinearForm.Causal
public import TauCeti.LinearAlgebra.BilinearForm.Signature
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Orthogonal subspaces, null hyperplanes, and subspace signatures

This file develops the subspace and hyperplane theory for symmetric bilinear forms of arbitrary
signature: radicals of restrictions, additivity of inertia indices across complementary orthogonal
subspaces, hyperplane duality and null-hyperplane quotient signatures, sharp admissibility bounds
`p' + r' ≤ p` and `q' + r' ≤ q`, and realization and classification of subspaces over `ℝ`.

## Main results

* `LinearMap.BilinForm.IsRefl.map_subtype_ker_restrict_eq_inf_orthogonal`: for a reflexive form,
  the radical of `B.restrict W` inside `V` is `W ⊓ B.orthogonal W`.
* `LinearMap.BilinForm.IsSymm.sigPos_restrict_add_sigPos_restrict_orthogonal` and
  `LinearMap.BilinForm.IsSymm.sigNeg_restrict_add_sigNeg_restrict_orthogonal`: signatures add across
  `W` and `B.orthogonal W` whenever `B.restrict W` is nondegenerate.
* `LinearMap.BilinForm.orthogonal_span_singleton_toDual_symm`,
  `LinearMap.BilinForm.IsRefl.orthogonal_ker_eq_span_singleton_toDual_symm`,
  `LinearMap.BilinForm.IsRefl.nondegenerate_restrict_ker_iff`, and
  `LinearMap.BilinForm.IsRefl.map_subtype_ker_restrict_ker_eq_span_singleton`: duality for
  hyperplanes `LinearMap.ker ξ`, showing degeneracy occurs exactly when `(B.toDual hnd).symm ξ` is
  null, with radical equal to its span.
* Hyperplane signature formulas for positive, negative, and null normals (`sigPos` and `sigNeg` on
  `LinearMap.ker ξ`, and nondegeneracy and signature `(p - 1, q - 1)` on the radical quotient in
  the null case).
* `LinearMap.BilinForm.IsSymm.sigPos_restrict_add_finrank_ker_le` and
  `LinearMap.BilinForm.IsSymm.sigNeg_restrict_add_finrank_ker_le`: the sharp admissibility bounds
  `p' + r' ≤ p` and `q' + r' ≤ q` for arbitrary subspaces over any ordered field.
* `LinearMap.BilinForm.IsSymm.exists_submodule_sigPos_eq_and_sigNeg_eq_and_finrank_ker_eq`,
  `LinearMap.BilinForm.IsSymm.exists_le_orthogonal_finrank_eq_iff`, and
  `LinearMap.BilinForm.IsSymm.equivalent_restrict_iff`: over `ℝ`, every triple `(p', q', r')` with
  `p' + r' ≤ p` and `q' + r' ≤ q` (and every totally isotropic dimension `r' ≤ min p q`) is
  realized by a subspace, and restricted forms are classified by `(p', q', r')`.

## References

* B. O'Neill, *Semi-Riemannian Geometry* (1983), Chapter 2.
-/

public section
noncomputable section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module

section RadicalAndAdditivity

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For a reflexive bilinear form `B`, a vector of `W` belongs to the kernel of `B.restrict W` if
and only if it lies in `B.orthogonal W`. -/
theorem IsRefl.mem_ker_restrict_iff_mem_orthogonal {B : BilinForm R V} (hB : B.IsRefl)
    {W : Submodule R V} (x : W) :
    x ∈ LinearMap.ker (B.restrict W) ↔ (x : V) ∈ B.orthogonal W := by
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, restrict_apply, LinearMap.zero_apply,
    mem_orthogonal_iff, Subtype.forall]
  exact forall₂_congr fun w _ ↦ ⟨fun h ↦ hB _ _ h, fun h ↦ hB _ _ h⟩

/-- For a reflexive bilinear form `B`, the kernel of `B.restrict W` is the preimage of
`B.orthogonal W` under the subspace inclusion. -/
theorem IsRefl.ker_restrict_eq_comap_orthogonal {B : BilinForm R V} (hB : B.IsRefl)
    (W : Submodule R V) :
    LinearMap.ker (B.restrict W) = (B.orthogonal W).comap W.subtype := by
  ext x
  exact hB.mem_ker_restrict_iff_mem_orthogonal x

/-- For a reflexive bilinear form `B`, the radical of `B.restrict W` inside `V` is
`W ⊓ B.orthogonal W`. -/
theorem IsRefl.map_subtype_ker_restrict_eq_inf_orthogonal {B : BilinForm R V} (hB : B.IsRefl)
    (W : Submodule R V) :
    (LinearMap.ker (B.restrict W)).map W.subtype = W ⊓ B.orthogonal W := by
  rw [hB.ker_restrict_eq_comap_orthogonal W, Submodule.map_comap_subtype]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Scaling a bilinear form by a nonzero field element preserves orthogonal complements. -/
@[simp]
theorem orthogonal_smul_of_ne_zero (B : BilinForm K V) {a : K} (ha : a ≠ 0)
    (W : Submodule K V) : (a • B).orthogonal W = B.orthogonal W := by
  ext x
  simp [mem_orthogonal_iff, ha]

/-- The radical dimension of `B.restrict W` equals the dimension of `W ⊓ B.orthogonal W`. -/
theorem IsRefl.finrank_ker_restrict_eq_finrank_inf_orthogonal {B : BilinForm K V} (hB : B.IsRefl)
    (W : Submodule K V) :
    finrank K (LinearMap.ker (B.restrict W)) = finrank K ↥(W ⊓ B.orthogonal W) := by
  rw [← hB.map_subtype_ker_restrict_eq_inf_orthogonal W,
    Submodule.finrank_map_subtype_eq W (LinearMap.ker (B.restrict W))]

end Field

section OrderedField

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem IsSymm.isCompl_orthogonal_toQuadraticMap_polarBilin {B : BilinForm K V}
    (hB : B.IsSymm) {W : Submodule K V} (hW : (B.restrict W).Nondegenerate) :
    IsCompl W (LinearMap.BilinForm.orthogonal B.toQuadraticMap.polarBilin W) := by
  have hpolar : B.toQuadraticMap.polarBilin = (2 : K) • B :=
    LinearMap.BilinMap.polarBilin_toQuadraticMap_of_flip (isSymm_iff_flip.mp hB)
  rw [hpolar, B.orthogonal_smul_of_ne_zero two_ne_zero W]
  exact B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hW

/-- The quadratic form of a symmetric bilinear form splits as the orthogonal product of its
restrictions to `W` and `B.orthogonal W` whenever `B.restrict W` is nondegenerate. -/
theorem IsSymm.equivalent_prod_restrict_orthogonal {B : BilinForm K V} (hB : B.IsSymm)
    {W : Submodule K V} (hW : (B.restrict W).Nondegenerate) :
    B.toQuadraticMap.Equivalent
      ((B.restrict W).toQuadraticMap.prod (B.restrict (B.orthogonal W)).toQuadraticMap) := by
  have hpolar : B.toQuadraticMap.polarBilin = (2 : K) • B :=
    LinearMap.BilinMap.polarBilin_toQuadraticMap_of_flip (isSymm_iff_flip.mp hB)
  have horth : LinearMap.BilinForm.orthogonal B.toQuadraticMap.polarBilin W = B.orthogonal W := by
    rw [hpolar, B.orthogonal_smul_of_ne_zero two_ne_zero W]
  have hequiv :
      B.toQuadraticMap.Equivalent
        ((B.toQuadraticMap.restrict W).prod
          (B.toQuadraticMap.restrict
            (LinearMap.BilinForm.orthogonal B.toQuadraticMap.polarBilin W))) :=
    ⟨(QuadraticMap.IsometryEquiv.prodRestrictOrthogonal B.toQuadraticMap W
      (hB.isCompl_orthogonal_toQuadraticMap_polarBilin hW)).symm⟩
  rw [horth] at hequiv
  simpa only [toQuadraticMap_restrict] using hequiv

/-- For a symmetric bilinear form `B` and a subspace `W` on which `B` is nondegenerate, the
positive indices of `B.restrict W` and `B.restrict (B.orthogonal W)` sum to `sigPos`. -/
theorem IsSymm.sigPos_restrict_add_sigPos_restrict_orthogonal {B : BilinForm K V} (hB : B.IsSymm)
    {W : Submodule K V} (hW : (B.restrict W).Nondegenerate) :
    _root_.sigPos (B.restrict W).toQuadraticMap +
      _root_.sigPos (B.restrict (B.orthogonal W)).toQuadraticMap =
      _root_.sigPos B.toQuadraticMap := by
  rw [(hB.equivalent_prod_restrict_orthogonal hW).sigPos_eq, QuadraticForm.sigPos_prod]

/-- For a symmetric bilinear form `B` and a subspace `W` on which `B` is nondegenerate, the
negative indices of `B.restrict W` and `B.restrict (B.orthogonal W)` sum to `sigNeg`. -/
theorem IsSymm.sigNeg_restrict_add_sigNeg_restrict_orthogonal {B : BilinForm K V} (hB : B.IsSymm)
    {W : Submodule K V} (hW : (B.restrict W).Nondegenerate) :
    _root_.sigNeg (B.restrict W).toQuadraticMap +
      _root_.sigNeg (B.restrict (B.orthogonal W)).toQuadraticMap =
      _root_.sigNeg B.toQuadraticMap := by
  rw [(hB.equivalent_prod_restrict_orthogonal hW).sigNeg_eq, QuadraticForm.sigNeg_prod]

end OrderedField

end RadicalAndAdditivity

section Hyperplanes

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Under a nondegenerate bilinear form `B`, the orthogonal complement of the line spanned by the
dual vector `(B.toDual hnd).symm ξ` is `LinearMap.ker ξ`. -/
theorem orthogonal_span_singleton_toDual_symm {B : BilinForm K V} (hnd : B.Nondegenerate)
    (ξ : Module.Dual K V) :
    B.orthogonal (K ∙ (B.toDual hnd).symm ξ) = LinearMap.ker ξ := by
  ext x
  simp only [mem_orthogonal_iff, Submodule.mem_span_singleton, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, ?_⟩
  · simpa only [BilinForm.apply_toDual_symm_apply] using h _ ⟨1, one_smul _ _⟩
  · rintro hx _ ⟨a, rfl⟩
    simp only [smul_left, BilinForm.apply_toDual_symm_apply, hx, mul_zero]

/-- For a reflexive nondegenerate bilinear form `B`, the orthogonal complement of `LinearMap.ker ξ`
is the line spanned by `(B.toDual hnd).symm ξ`. -/
theorem IsRefl.orthogonal_ker_eq_span_singleton_toDual_symm {B : BilinForm K V} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) (ξ : Module.Dual K V) :
    B.orthogonal (LinearMap.ker ξ) = K ∙ (B.toDual hnd).symm ξ := by
  rw [← orthogonal_span_singleton_toDual_symm hnd ξ, orthogonal_orthogonal hnd hB]

/-- For a reflexive nondegenerate bilinear form `B`, the radical of `B` restricted to
`LinearMap.ker ξ` is `LinearMap.ker ξ ⊓ (K ∙ (B.toDual hnd).symm ξ)`. -/
theorem IsRefl.map_subtype_ker_restrict_ker {B : BilinForm K V} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) (ξ : Module.Dual K V) :
    (LinearMap.ker (B.restrict (LinearMap.ker ξ))).map (LinearMap.ker ξ).subtype =
      LinearMap.ker ξ ⊓ (K ∙ (B.toDual hnd).symm ξ) := by
  rw [hB.map_subtype_ker_restrict_eq_inf_orthogonal,
    hB.orthogonal_ker_eq_span_singleton_toDual_symm hnd ξ]

/-- For a reflexive nondegenerate bilinear form `B`, `B` restricts nondegenerately to
`LinearMap.ker ξ` if and only if `(B.toDual hnd).symm ξ` is not null (covering both `ξ = 0` and
non-null nonzero covectors). -/
theorem IsRefl.nondegenerate_restrict_ker_iff {B : BilinForm K V} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) (ξ : Module.Dual K V) :
    (B.restrict (LinearMap.ker ξ)).Nondegenerate ↔ ¬ B.IsNull ((B.toDual hnd).symm ξ) := by
  rw [restrict_nondegenerate_iff_disjoint_orthogonal hB,
    hB.orthogonal_ker_eq_span_singleton_toDual_symm hnd ξ, disjoint_iff]
  set v := (B.toDual hnd).symm ξ
  constructor
  · intro hdisj hnull
    have hvker : v ∈ LinearMap.ker ξ := by
      rw [LinearMap.mem_ker, ← BilinForm.apply_toDual_symm_apply (hB := hnd) ξ v]
      exact hnull.apply_self_eq_zero
    have hbot : v ∈ (⊥ : Submodule K V) := hdisj.le ⟨hvker, Submodule.mem_span_singleton_self v⟩
    exact hnull.ne_zero (by simpa using hbot)
  · intro hnot
    rw [eq_bot_iff]
    rintro x ⟨hxker, hxspan⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxspan
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hcv : c * B v v = 0 := by
        have hx0 := LinearMap.mem_ker.mp hxker
        rw [map_smul, smul_eq_mul, ← BilinForm.apply_toDual_symm_apply (hB := hnd) ξ v] at hx0
        exact hx0
      have hvne0 : B v v ≠ 0 := fun h ↦ hnot (IsNull.of_apply_self_eq_zero h hv0)
      rcases mul_eq_zero.mp hcv with rfl | h0
      · simp
      · exact absurd h0 hvne0

/-- For a nonzero covector `ξ`, `B.restrict (LinearMap.ker ξ)` is nondegenerate if and only if
`B v v ≠ 0` where `v = (B.toDual hnd).symm ξ`. -/
theorem IsRefl.nondegenerate_restrict_ker_iff_of_ne_zero {B : BilinForm K V} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) {ξ : Module.Dual K V} (hξ : ξ ≠ 0) :
    (B.restrict (LinearMap.ker ξ)).Nondegenerate ↔
      B ((B.toDual hnd).symm ξ) ((B.toDual hnd).symm ξ) ≠ 0 := by
  have hvne : (B.toDual hnd).symm ξ ≠ 0 := by simpa using hξ
  rw [hB.nondegenerate_restrict_ker_iff hnd ξ, isNull_iff]
  tauto

/-- When `(B.toDual hnd).symm ξ` is null, the radical of `B.restrict (LinearMap.ker ξ)` inside `V`
is the line spanned by `(B.toDual hnd).symm ξ`. -/
theorem IsRefl.map_subtype_ker_restrict_ker_eq_span_singleton {B : BilinForm K V}
    (hB : B.IsRefl) (hnd : B.Nondegenerate) {ξ : Module.Dual K V}
    (hnull : B.IsNull ((B.toDual hnd).symm ξ)) :
    (LinearMap.ker (B.restrict (LinearMap.ker ξ))).map (LinearMap.ker ξ).subtype =
      K ∙ (B.toDual hnd).symm ξ := by
  rw [hB.map_subtype_ker_restrict_ker hnd ξ, inf_eq_right, Submodule.span_singleton_le_iff_mem,
    LinearMap.mem_ker, ← BilinForm.apply_toDual_symm_apply (hB := hnd) ξ _]
  exact hnull.apply_self_eq_zero

end Field

section HyperplaneSignatures

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
private theorem sigPos_and_sigNeg_span_singleton_of_pos {B : BilinForm K V} (hB : B.IsSymm)
    {v : V} (hv : 0 < B v v) :
    _root_.sigPos (B.restrict (K ∙ v)).toQuadraticMap = 1 ∧
      _root_.sigNeg (B.restrict (K ∙ v)).toQuadraticMap = 0 ∧
      (B.restrict (K ∙ v)).Nondegenerate := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hpos : (B.restrict (K ∙ v)).toQuadraticMap.PosDef := by
    rw [toQuadraticMap_restrict]
    exact QuadraticMap.posDef_restrict_span_singleton hv
  obtain ⟨hneg, hrad⟩ :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos
  have hqnd : (B.restrict (K ∙ v)).toQuadraticMap.Nondegenerate :=
    QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad
  have hnd : (B.restrict (K ∙ v)).Nondegenerate :=
    (nondegenerate_toQuadraticMap_iff (hB.restrict _)).mp hqnd
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hqnd
  rw [hneg, add_zero, finrank_span_singleton hv0] at hsum
  exact ⟨hsum, hneg, hnd⟩

/-- If `(B.toDual hnd).symm ξ` has positive self-pairing, then `B.restrict (LinearMap.ker ξ)` has
positive index `sigPos B.toQuadraticMap - 1` (written additively). -/
theorem IsSymm.sigPos_restrict_ker_add_one_of_pos {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (ξ : Module.Dual K V)
    (hv : 0 < B ((B.toDual hnd).symm ξ) ((B.toDual hnd).symm ξ)) :
    _root_.sigPos (B.restrict (LinearMap.ker ξ)).toQuadraticMap + 1 =
      _root_.sigPos B.toQuadraticMap := by
  obtain ⟨hp, -, hndv⟩ := sigPos_and_sigNeg_span_singleton_of_pos hB hv
  have hadd := hB.sigPos_restrict_add_sigPos_restrict_orthogonal hndv
  rw [orthogonal_span_singleton_toDual_symm hnd ξ, hp, add_comm] at hadd
  exact hadd

/-- If `(B.toDual hnd).symm ξ` has positive self-pairing, then `B.restrict (LinearMap.ker ξ)` has
the same negative index as `B`. -/
theorem IsSymm.sigNeg_restrict_ker_eq_of_pos {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (ξ : Module.Dual K V)
    (hv : 0 < B ((B.toDual hnd).symm ξ) ((B.toDual hnd).symm ξ)) :
    _root_.sigNeg (B.restrict (LinearMap.ker ξ)).toQuadraticMap =
      _root_.sigNeg B.toQuadraticMap := by
  obtain ⟨-, hn, hndv⟩ := sigPos_and_sigNeg_span_singleton_of_pos hB hv
  have hadd := hB.sigNeg_restrict_add_sigNeg_restrict_orthogonal hndv
  rw [orthogonal_span_singleton_toDual_symm hnd ξ, hn, zero_add] at hadd
  exact hadd

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem toDual_symm_neg {B : BilinForm K V} (hnd : B.Nondegenerate)
    (hndNeg : (-B).Nondegenerate) (ξ : Module.Dual K V) :
    ((-B).toDual hndNeg).symm ξ = -((B.toDual hnd).symm ξ) := by
  apply ((-B).toDual hndNeg).injective
  rw [LinearEquiv.apply_symm_apply]
  ext x
  change ξ x = (-B) (-((B.toDual hnd).symm ξ)) x
  simp [BilinForm.apply_toDual_symm_apply]

/-- If `(B.toDual hnd).symm ξ` is timelike (`B v v < 0`), then `B.restrict (LinearMap.ker ξ)` has
the same positive index as `B`. -/
theorem IsSymm.sigPos_restrict_ker_eq_of_isTimelike {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (ξ : Module.Dual K V)
    (hv : B.IsTimelike ((B.toDual hnd).symm ξ)) :
    _root_.sigPos (B.restrict (LinearMap.ker ξ)).toQuadraticMap =
      _root_.sigPos B.toQuadraticMap := by
  have hndNeg : (-B).Nondegenerate := TauCeti.BilinForm.nondegenerate_neg_iff.mpr hnd
  have hv' : 0 < (-B) (((-B).toDual hndNeg).symm ξ) (((-B).toDual hndNeg).symm ξ) := by
    rw [toDual_symm_neg hnd hndNeg ξ]
    simpa using hv.lt_zero
  have h := hB.neg.sigNeg_restrict_ker_eq_of_pos hndNeg ξ hv'
  have hq : ((-B).restrict (LinearMap.ker ξ)).toQuadraticMap =
      -(B.restrict (LinearMap.ker ξ)).toQuadraticMap := by
    ext x
    simp
  rwa [hq, _root_.sigNeg_neg, LinearMap.BilinMap.toQuadraticMap_neg, _root_.sigNeg_neg] at h

/-- If `(B.toDual hnd).symm ξ` is timelike (`B v v < 0`), then `B.restrict (LinearMap.ker ξ)` has
negative index `sigNeg B.toQuadraticMap - 1` (written additively). -/
theorem IsSymm.sigNeg_restrict_ker_add_one_of_isTimelike {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (ξ : Module.Dual K V)
    (hv : B.IsTimelike ((B.toDual hnd).symm ξ)) :
    _root_.sigNeg (B.restrict (LinearMap.ker ξ)).toQuadraticMap + 1 =
      _root_.sigNeg B.toQuadraticMap := by
  have hndNeg : (-B).Nondegenerate := TauCeti.BilinForm.nondegenerate_neg_iff.mpr hnd
  have hv' : 0 < (-B) (((-B).toDual hndNeg).symm ξ) (((-B).toDual hndNeg).symm ξ) := by
    rw [toDual_symm_neg hnd hndNeg ξ]
    simpa using hv.lt_zero
  have h := hB.neg.sigPos_restrict_ker_add_one_of_pos hndNeg ξ hv'
  have hq : ((-B).restrict (LinearMap.ker ξ)).toQuadraticMap =
      -(B.restrict (LinearMap.ker ξ)).toQuadraticMap := by
    ext x
    simp
  rwa [hq, _root_.sigPos_neg, LinearMap.BilinMap.toQuadraticMap_neg, _root_.sigPos_neg] at h

omit [FiniteDimensional K V] in
private theorem IsSymm.exists_hyperbolic_pair_of_isNull {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {v : V} (hv : B.IsNull v) :
    ∃ w : V, B w w = 0 ∧ B v w = 1 := by
  obtain ⟨u, hu⟩ := hnd.exists_apply_ne_zero hv.ne_zero
  let w₀ : V := (B v u)⁻¹ • u
  have hvw₀ : B v w₀ = 1 := by simp [w₀, hu]
  let w : V := w₀ - (B w₀ w₀ / 2) • v
  refine ⟨w, ?_, ?_⟩
  · have hw₀v : B w₀ v = 1 := by rw [hB.eq w₀ v, hvw₀]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hvw₀, hw₀v, hv.apply_self_eq_zero, mul_one, mul_zero, sub_zero]
    field_simp
    ring
  · simp [w, hvw₀, hv.apply_self_eq_zero]

private theorem IsSymm.hyperbolic_plane_nondegenerate_and_signature {B : BilinForm K V}
    (hB : B.IsSymm) {v w : V} (hv : B v v = 0) (hw : B w w = 0) (hvw : B v w = 1) :
    let H : Submodule K V := Submodule.span K {v, w}
    (B.restrict H).Nondegenerate ∧
      _root_.sigPos (B.restrict H).toQuadraticMap = 1 ∧
      _root_.sigNeg (B.restrict H).toQuadraticMap = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  intro H
  have hwv : B w v = 1 := by rw [hB.eq w v, hvw]
  have hvH : v ∈ H := Submodule.subset_span (by simp)
  have hwH : w ∈ H := Submodule.subset_span (by simp)
  have hvne : v ≠ 0 := by rintro rfl; simp at hvw
  have hndH : (B.restrict H).Nondegenerate := by
    refine .ofSeparatingLeft fun x hx ↦ Subtype.ext ?_
    obtain ⟨a, b, hxeq⟩ := Submodule.mem_span_pair.mp x.property
    have hb : b = 0 := by simpa [← hxeq, hv, hwv] using hx ⟨v, hvH⟩
    have ha : a = 0 := by simpa [← hxeq, hvw, hw] using hx ⟨w, hwH⟩
    simp [← hxeq, ha, hb]
  let A : Subspace K H := K ∙ (⟨v, hvH⟩ : H)
  let C : Subspace K H := K ∙ (⟨w, hwH⟩ : H)
  have hAC : IsCompl A C := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxA hxC ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxA
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxC
      have h0 := congrArg (fun y : H ↦ B v y.val) hb
      simp only [Submodule.coe_smul, map_smul, smul_eq_mul, hv, mul_zero, hvw, mul_one] at h0
      rw [← hb, h0, zero_smul]
    · rintro ⟨x, hx⟩ -
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
      exact Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self _))
  have hqnd : (B.restrict H).toQuadraticMap.Nondegenerate :=
    ((B.restrict H).nondegenerate_toQuadraticMap_iff (hB.restrict H)).mpr hndH
  have hA : (B.restrict H).toQuadraticMap.IsTotallyIsotropic A :=
    QuadraticMap.isTotallyIsotropic_span_singleton_iff.mpr (by simp [hv])
  have hC : (B.restrict H).toQuadraticMap.IsTotallyIsotropic C :=
    QuadraticMap.isTotallyIsotropic_span_singleton_iff.mpr (by simp [hw])
  have hrankA : finrank K A = 1 :=
    finrank_span_singleton (by simpa [Subtype.ext_iff] using hvne)
  exact ⟨hndH,
    (QuadraticForm.sigPos_eq_finrank_of_isCompl _ hqnd hAC hA hC).trans hrankA,
    (QuadraticForm.sigNeg_eq_finrank_of_isCompl _ hqnd hAC hA hC).trans hrankA⟩

/-- If `(B.toDual hnd).symm ξ` is null, then `B.restrict (LinearMap.ker ξ)` has positive index
`sigPos B.toQuadraticMap - 1` (written additively). -/
theorem IsSymm.sigPos_restrict_ker_add_one_of_isNull {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {ξ : Module.Dual K V}
    (hnull : B.IsNull ((B.toDual hnd).symm ξ)) :
    _root_.sigPos (B.restrict (LinearMap.ker ξ)).toQuadraticMap + 1 =
      _root_.sigPos B.toQuadraticMap := by
  set v := (B.toDual hnd).symm ξ
  obtain ⟨w, hw0, hvw1⟩ := hB.exists_hyperbolic_pair_of_isNull hnd hnull
  let H : Submodule K V := Submodule.span K {v, w}
  obtain ⟨hndH, hpH, -⟩ :=
    hB.hyperbolic_plane_nondegenerate_and_signature hnull.apply_self_eq_zero hw0 hvw1
  have hvH : v ∈ H := Submodule.subset_span (by simp)
  have hwH : w ∈ H := Submodule.subset_span (by simp)
  have hvker (x : LinearMap.ker ξ) : B v x.val = 0 := by
    rw [BilinForm.apply_toDual_symm_apply]
    exact LinearMap.mem_ker.mp x.property
  let f : LinearMap.ker ξ →ₗ[K] B.orthogonal H :=
    { toFun := fun x ↦ ⟨x.val - B w x.val • v, mem_orthogonal_iff.mpr fun u hu ↦ by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
        have hvx := hvker x
        simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hvx, hnull.apply_self_eq_zero, hvw1, hB.eq w v, mul_zero, mul_one]
        ring⟩
      map_add' := fun x y ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add]; module)
      map_smul' := fun c x ↦ Subtype.ext (by
        simp only [SetLike.val_smul, map_smul, smul_eq_mul, RingHom.id_apply]; module) }
  have hf_surj : Function.Surjective f := fun y ↦
    ⟨⟨y.val, by
      rw [LinearMap.mem_ker, ← BilinForm.apply_toDual_symm_apply (hB := hnd) ξ y.val]
      exact mem_orthogonal_iff.mp y.property v hvH⟩,
     Subtype.ext (by simp [f, mem_orthogonal_iff.mp y.property w hwH])⟩
  have hcomp : (B.restrict (B.orthogonal H)).toQuadraticMap.comp f =
      (B.restrict (LinearMap.ker ξ)).toQuadraticMap := by
    ext x
    have hvx := hvker x
    simp [f, hvx, hB.eq x.val v, hnull.apply_self_eq_zero]
  rw [← hcomp, QuadraticForm.sigPos_comp_of_surjective _ hf_surj]
  have hadd := hB.sigPos_restrict_add_sigPos_restrict_orthogonal hndH
  rwa [hpH, add_comm] at hadd

/-- If `(B.toDual hnd).symm ξ` is null, then `B.restrict (LinearMap.ker ξ)` has negative index
`sigNeg B.toQuadraticMap - 1` (written additively). -/
theorem IsSymm.sigNeg_restrict_ker_add_one_of_isNull {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {ξ : Module.Dual K V}
    (hnull : B.IsNull ((B.toDual hnd).symm ξ)) :
    _root_.sigNeg (B.restrict (LinearMap.ker ξ)).toQuadraticMap + 1 =
      _root_.sigNeg B.toQuadraticMap := by
  have hndNeg : (-B).Nondegenerate := TauCeti.BilinForm.nondegenerate_neg_iff.mpr hnd
  have hnull' : (-B).IsNull (((-B).toDual hndNeg).symm ξ) := by
    rw [toDual_symm_neg hnd hndNeg ξ]
    exact IsNull.of_apply_self_eq_zero
      (by simp only [LinearMap.neg_apply, map_neg, neg_neg, hnull.apply_self_eq_zero, neg_zero])
      (neg_ne_zero.mpr hnull.ne_zero)
  have h := hB.neg.sigPos_restrict_ker_add_one_of_isNull hndNeg hnull'
  have hq : ((-B).restrict (LinearMap.ker ξ)).toQuadraticMap =
      -(B.restrict (LinearMap.ker ξ)).toQuadraticMap := by
    ext x
    simp
  rwa [hq, _root_.sigPos_neg, LinearMap.BilinMap.toQuadraticMap_neg, _root_.sigPos_neg] at h

omit [FiniteDimensional K V] in
/-- For a null hyperplane `LinearMap.ker ξ`, descending
`(B.restrict (LinearMap.ker ξ)).toQuadraticMap` to the quotient by its radical produces a
nondegenerate quadratic form. -/
theorem IsSymm.nondegenerate_lift_radical_restrict_ker {B : BilinForm K V} (_ : B.IsSymm)
    (_ : B.Nondegenerate) (ξ : Module.Dual K V) :
    ((B.restrict (LinearMap.ker ξ)).toQuadraticMap.lift
      (B.restrict (LinearMap.ker ξ)).toQuadraticMap.radical le_rfl).Nondegenerate := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  exact QuadraticMap.nondegenerate_lift_radical _

/-- For a null hyperplane `LinearMap.ker ξ`, the descended regular quadratic form on
`LinearMap.ker ξ ⧸ radical` has positive index `sigPos B.toQuadraticMap - 1` (written
additively). -/
theorem IsSymm.sigPos_lift_radical_restrict_ker_add_one_of_isNull {B : BilinForm K V}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {ξ : Module.Dual K V}
    (hnull : B.IsNull ((B.toDual hnd).symm ξ)) :
    _root_.sigPos ((B.restrict (LinearMap.ker ξ)).toQuadraticMap.lift
      (B.restrict (LinearMap.ker ξ)).toQuadraticMap.radical le_rfl) + 1 =
      _root_.sigPos B.toQuadraticMap := by
  rw [QuadraticForm.sigPos_lift_radical]
  exact hB.sigPos_restrict_ker_add_one_of_isNull hnd hnull

/-- For a null hyperplane `LinearMap.ker ξ`, the descended regular quadratic form on
`LinearMap.ker ξ ⧸ radical` has negative index `sigNeg B.toQuadraticMap - 1` (written
additively). -/
theorem IsSymm.sigNeg_lift_radical_restrict_ker_add_one_of_isNull {B : BilinForm K V}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {ξ : Module.Dual K V}
    (hnull : B.IsNull ((B.toDual hnd).symm ξ)) :
    _root_.sigNeg ((B.restrict (LinearMap.ker ξ)).toQuadraticMap.lift
      (B.restrict (LinearMap.ker ξ)).toQuadraticMap.radical le_rfl) + 1 =
      _root_.sigNeg B.toQuadraticMap := by
  rw [QuadraticForm.sigNeg_lift_radical]
  exact hB.sigNeg_restrict_ker_add_one_of_isNull hnd hnull

end HyperplaneSignatures

end Hyperplanes

section SubspaceClassification

section Necessity

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For any subspace `W` of a symmetric nondegenerate bilinear space `(V, B)` over an ordered field,
the positive index and radical dimension of `B.restrict W` satisfy `p' + r' ≤ p`. -/
theorem IsSymm.sigPos_restrict_add_finrank_ker_le {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (W : Subspace K V) :
    _root_.sigPos (B.restrict W).toQuadraticMap +
      finrank K (LinearMap.ker (B.restrict W)) ≤ _root_.sigPos B.toQuadraticMap := by
  obtain ⟨U, hUrank, hUpos⟩ :=
    QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef (B.restrict W).toQuadraticMap
  let A : Subspace K V := U.map W.subtype
  let R : Subspace K V := (LinearMap.ker (B.restrict W)).map W.subtype
  have hdisj : Disjoint A R := by
    rw [Submodule.disjoint_def]
    rintro x ⟨u, hu, rfl⟩ hxR
    dsimp [R] at hxR
    rw [hB.isRefl.map_subtype_ker_restrict_eq_inf_orthogonal W] at hxR
    obtain ⟨-, hxOrth⟩ := hxR
    by_contra hu0
    have hpos := hUpos ⟨u, hu⟩
      (fun h ↦ hu0 ((congrArg (fun z : U ↦ W.subtype z.val) h).trans (map_zero W.subtype)))
    have h0 : (B.restrict W).toQuadraticMap u = 0 := by
      simpa using mem_orthogonal_iff.mp hxOrth u.val u.property
    exact hpos.ne' (by simpa using h0)
  have hrank_sup : finrank K ↥(A ⊔ R) =
      _root_.sigPos (B.restrict W).toQuadraticMap + finrank K (LinearMap.ker (B.restrict W)) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A R
    rw [hdisj.eq_bot, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq W U,
      Submodule.finrank_map_subtype_eq W _, hUrank] at hsum
    exact hsum
  have hnonneg : ∀ x ∈ A ⊔ R, (-B.toQuadraticMap) x ≤ 0 := by
    intro x hx
    obtain ⟨a, ⟨u, _, rfl⟩, z, hzR, rfl⟩ := Submodule.mem_sup.mp hx
    dsimp [R] at hzR
    rw [hB.isRefl.map_subtype_ker_restrict_eq_inf_orthogonal W] at hzR
    obtain ⟨hzW, hzOrth⟩ := hzR
    have huz : B u.val z = 0 := mem_orthogonal_iff.mp hzOrth u.val u.property
    have hzu : B z u.val = 0 := (hB.eq z u.val).trans huz
    have hzz : B z z = 0 := mem_orthogonal_iff.mp hzOrth z hzW
    have hu_nonneg : 0 ≤ B u.val u.val := by simpa using hUpos.nonneg ⟨u, ‹_›⟩
    simpa [huz, hzu, hzz] using hu_nonneg
  have hle := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -B.toQuadraticMap) hnonneg
  rw [_root_.sigPos_neg, hrank_sup,
    ← hB.sigPos_toQuadraticMap_add_sigNeg_toQuadraticMap_of_nondegenerate hnd] at hle
  omega

/-- For any subspace `W` of a symmetric nondegenerate bilinear space `(V, B)` over an ordered field,
the negative index and radical dimension of `B.restrict W` satisfy `q' + r' ≤ q`. -/
theorem IsSymm.sigNeg_restrict_add_finrank_ker_le {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (W : Subspace K V) :
    _root_.sigNeg (B.restrict W).toQuadraticMap +
      finrank K (LinearMap.ker (B.restrict W)) ≤ _root_.sigNeg B.toQuadraticMap := by
  have hndNeg : (-B).Nondegenerate := TauCeti.BilinForm.nondegenerate_neg_iff.mpr hnd
  have h := hB.neg.sigPos_restrict_add_finrank_ker_le hndNeg W
  have hq : ((-B).restrict W).toQuadraticMap = -(B.restrict W).toQuadraticMap := by
    ext x
    simp
  have hker : LinearMap.ker ((-B).restrict W) = LinearMap.ker (B.restrict W) := by
    ext x
    simp [LinearMap.ext_iff]
  rwa [hq, _root_.sigPos_neg, hker, LinearMap.BilinMap.toQuadraticMap_neg, _root_.sigPos_neg] at h

/-- A totally isotropic subspace (`W ≤ B.orthogonal W`) of a symmetric nondegenerate bilinear space
has dimension at most `min sigPos sigNeg`. -/
theorem IsSymm.finrank_le_min_sigPos_sigNeg_of_le_orthogonal {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {W : Subspace K V} (hiso : W ≤ B.orthogonal W) :
    finrank K W ≤ min (_root_.sigPos B.toQuadraticMap) (_root_.sigNeg B.toQuadraticMap) := by
  have hker : finrank K (LinearMap.ker (B.restrict W)) = finrank K W := by
    rw [hB.isRefl.finrank_ker_restrict_eq_finrank_inf_orthogonal W, inf_eq_left.mpr hiso]
  have hp := hB.sigPos_restrict_add_finrank_ker_le hnd W
  have hq := hB.sigNeg_restrict_add_finrank_ker_le hnd W
  rw [hker] at hp hq
  exact le_min (by omega) (by omega)

end Necessity

section RealRealizability

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private def subspaceModelVec {p q p' q' r' : ℕ} (hp' : p' + r' ≤ p) (hq' : q' + r' ≤ q)
    (e : Fin p ⊕ Fin q → V) : (Fin p' ⊕ Fin q') ⊕ Fin r' → V :=
  Sum.elim
    (Sum.elim (fun i ↦ e (Sum.inl ⟨i, by omega⟩)) (fun j ↦ e (Sum.inr ⟨j, by omega⟩)))
    (fun k ↦ e (Sum.inl ⟨p' + k, by omega⟩) + e (Sum.inr ⟨q' + k, by omega⟩))

private theorem fin_inl_val_eq {p q i j : ℕ} {hi : i < p} {hj : j < p}
    (h : (Sum.inl ⟨i, hi⟩ : Fin p ⊕ Fin q) = Sum.inl ⟨j, hj⟩) : i = j := by
  cases h; rfl

private theorem fin_inr_val_eq {p q i j : ℕ} {hi : i < q} {hj : j < q}
    (h : (Sum.inr ⟨i, hi⟩ : Fin p ⊕ Fin q) = Sum.inr ⟨j, hj⟩) : i = j := by
  cases h; rfl

omit [FiniteDimensional ℝ V] in
private theorem iIsOrtho_subspaceModelVec {B : BilinForm ℝ V} {p q p' q' r' : ℕ}
    (hp' : p' + r' ≤ p) (hq' : q' + r' ≤ q) {e : Basis (Fin p ⊕ Fin q) ℝ V}
    (heOrtho : B.iIsOrtho e) : B.iIsOrtho (subspaceModelVec hp' hq' e) := by
  have heInlInr (a : Fin p) (b : Fin q) : B (e (Sum.inl a)) (e (Sum.inr b)) = 0 :=
    heOrtho Sum.inl_ne_inr
  have heInrInl (a : Fin q) (b : Fin p) : B (e (Sum.inr a)) (e (Sum.inl b)) = 0 :=
    heOrtho Sum.inr_ne_inl
  rintro ((i | j) | k) ((i' | j') | k') hne
  all_goals dsimp [Function.onFun, subspaceModelVec]
  · exact heOrtho fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (fin_inl_val_eq h)))
  · exact heInlInr _ _
  · have h1 : B (e (Sum.inl ⟨i.val, by omega⟩)) (e (Sum.inl ⟨p' + k'.val, by omega⟩)) = 0 :=
      heOrtho fun h ↦ by have := i.isLt; have := fin_inl_val_eq h; omega
    rw [map_add, h1, heInlInr, add_zero]
  · exact heInrInl _ _
  · exact heOrtho fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (fin_inr_val_eq h)))
  · have h2 : B (e (Sum.inr ⟨j.val, by omega⟩)) (e (Sum.inr ⟨q' + k'.val, by omega⟩)) = 0 :=
      heOrtho fun h ↦ by have := j.isLt; have := fin_inr_val_eq h; omega
    rw [map_add, heInrInl, h2, zero_add]
  · have h1 : B (e (Sum.inl ⟨p' + k.val, by omega⟩)) (e (Sum.inl ⟨i'.val, by omega⟩)) = 0 :=
      heOrtho fun h ↦ by have := i'.isLt; have := fin_inl_val_eq h; omega
    rw [map_add, LinearMap.add_apply, h1, heInrInl, add_zero]
  · have h2 : B (e (Sum.inr ⟨q' + k.val, by omega⟩)) (e (Sum.inr ⟨j'.val, by omega⟩)) = 0 :=
      heOrtho fun h ↦ by have := j'.isLt; have := fin_inr_val_eq h; omega
    rw [map_add, LinearMap.add_apply, heInlInr, h2, zero_add]
  · have hk : k.val ≠ k'.val := Fin.val_ne_of_ne (fun h ↦ hne (congrArg Sum.inr h))
    have h1 : B (e (Sum.inl ⟨p' + k.val, by omega⟩)) (e (Sum.inl ⟨p' + k'.val, by omega⟩)) = 0 :=
      heOrtho fun h ↦ by have := fin_inl_val_eq h; omega
    have h2 : B (e (Sum.inr ⟨q' + k.val, by omega⟩)) (e (Sum.inr ⟨q' + k'.val, by omega⟩)) = 0 :=
      heOrtho fun h ↦ by have := fin_inr_val_eq h; omega
    simp only [map_add, LinearMap.add_apply, h1, h2, heInlInr, heInrInl, add_zero]

omit [FiniteDimensional ℝ V] in
private theorem linearIndependent_subspaceModelVec {B : BilinForm ℝ V} {p q p' q' r' : ℕ}
    (hp' : p' + r' ≤ p) (hq' : q' + r' ≤ q) {e : Basis (Fin p ⊕ Fin q) ℝ V}
    (heOrtho : B.iIsOrtho e)
    (hee : ∀ t, B (e t) (e t) = Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -1) t) :
    LinearIndependent ℝ (subspaceModelVec hp' hq' e) := by
  have hvOrtho := iIsOrtho_subspaceModelVec hp' hq' heOrtho
  have heInlInr (a : Fin p) (b : Fin q) : B (e (Sum.inl a)) (e (Sum.inr b)) = 0 :=
    heOrtho Sum.inl_ne_inr
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpair (t : Fin p ⊕ Fin q) : ∑ x, c x * B (e t) (subspaceModelVec hp' hq' e x) = 0 := by
    simpa [map_sum, map_smul, smul_eq_mul] using congrArg (fun z ↦ B (e t) z) hc
  rintro ((i | j) | k)
  · have h0 := hpair (Sum.inl ⟨i.val, by omega⟩)
    rw [Finset.sum_eq_single (Sum.inl (Sum.inl i))] at h0
    · simpa [subspaceModelVec, hee] using h0
    · intro x _ hne
      rw [show e (Sum.inl ⟨i.val, by omega⟩) =
        subspaceModelVec hp' hq' e (Sum.inl (Sum.inl i)) from rfl, hvOrtho hne.symm, mul_zero]
    · simp
  · have h0 := hpair (Sum.inr ⟨j.val, by omega⟩)
    rw [Finset.sum_eq_single (Sum.inl (Sum.inr j))] at h0
    · simpa [subspaceModelVec, hee] using h0
    · intro x _ hne
      rw [show e (Sum.inr ⟨j.val, by omega⟩) =
        subspaceModelVec hp' hq' e (Sum.inl (Sum.inr j)) from rfl, hvOrtho hne.symm, mul_zero]
    · simp
  · have h0 := hpair (Sum.inl ⟨p' + k.val, by omega⟩)
    rw [Finset.sum_eq_single (Sum.inr k)] at h0
    · simpa [subspaceModelVec, hee, heInlInr] using h0
    · rintro ((i' | j') | k') _ hne <;> dsimp [subspaceModelVec]
      · have h1 : B (e (Sum.inl ⟨p' + k.val, by omega⟩)) (e (Sum.inl ⟨i'.val, by omega⟩)) = 0 :=
          heOrtho fun h ↦ by have := i'.isLt; have := fin_inl_val_eq h; omega
        rw [h1, mul_zero]
      · rw [heInlInr, mul_zero]
      · have hkk : k.val ≠ k'.val := Fin.val_ne_of_ne (fun h ↦ hne (congrArg Sum.inr h.symm))
        have h1 :
            B (e (Sum.inl ⟨p' + k.val, by omega⟩)) (e (Sum.inl ⟨p' + k'.val, by omega⟩)) = 0 :=
          heOrtho fun h ↦ by have := fin_inl_val_eq h; omega
        rw [map_add, h1, heInlInr, add_zero, mul_zero]
    · simp

private theorem IsSymm.exists_submodule_weights_basis_real {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {p' q' r' : ℕ}
    (hp' : p' + r' ≤ _root_.sigPos B.toQuadraticMap)
    (hq' : q' + r' ≤ _root_.sigNeg B.toQuadraticMap) :
    ∃ W : Subspace ℝ V, ∃ b : Basis ((Fin p' ⊕ Fin q') ⊕ Fin r') ℝ W,
      (B.restrict W).iIsOrtho b ∧
      (∀ i : Fin p', B (b (Sum.inl (Sum.inl i))) (b (Sum.inl (Sum.inl i))) = 1) ∧
      (∀ j : Fin q', B (b (Sum.inl (Sum.inr j))) (b (Sum.inl (Sum.inr j))) = -1) ∧
      (∀ k : Fin r', B (b (Sum.inr k)) (b (Sum.inr k)) = 0) := by
  obtain ⟨e, heMat, heOrtho⟩ := hB.exists_basis_toMatrix_eq_diagonal_sumElim hnd
  have hee : ∀ t, B (e t) (e t) = Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -1) t := fun t ↦ by
    simpa [toMatrix_apply] using congrFun (congrFun heMat t) t
  let v := subspaceModelVec hp' hq' e
  let b := Basis.span (linearIndependent_subspaceModelVec hp' hq' heOrtho hee)
  have hb (x : (Fin p' ⊕ Fin q') ⊕ Fin r') : (b x : V) = v x := Basis.coe_span_apply _ x
  refine ⟨Submodule.span ℝ (Set.range v), b, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp [Function.onFun]
    simp only [restrict_apply, LinearMap.domRestrict_apply, hb]
    exact iIsOrtho_subspaceModelVec hp' hq' heOrtho hxy
  · intro i
    rw [hb]
    simpa [v, subspaceModelVec] using hee (Sum.inl ⟨i.val, by omega⟩)
  · intro j
    rw [hb]
    simpa [v, subspaceModelVec] using hee (Sum.inr ⟨j.val, by omega⟩)
  · intro k
    rw [hb]
    dsimp [v, subspaceModelVec]
    simp only [map_add, LinearMap.add_apply, hee, Sum.elim_inl, Sum.elim_inr,
      heOrtho Sum.inl_ne_inr, heOrtho Sum.inr_ne_inl, add_zero, zero_add]
    ring

/-- Over `ℝ`, every triple `(p', q', r')` satisfying the admissibility bounds `p' + r' ≤ sigPos`
and `q' + r' ≤ sigNeg` is realized as the positive index, negative index, and radical dimension
of `B.restrict W` for some subspace `W`. -/
theorem IsSymm.exists_submodule_sigPos_eq_and_sigNeg_eq_and_finrank_ker_eq {B : BilinForm ℝ V}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {p' q' r' : ℕ}
    (hp' : p' + r' ≤ _root_.sigPos B.toQuadraticMap)
    (hq' : q' + r' ≤ _root_.sigNeg B.toQuadraticMap) :
    ∃ W : Subspace ℝ V,
      _root_.sigPos (B.restrict W).toQuadraticMap = p' ∧
      _root_.sigNeg (B.restrict W).toQuadraticMap = q' ∧
      finrank ℝ (LinearMap.ker (B.restrict W)) = r' := by
  obtain ⟨W, b, hbOrtho, h1, hm1, h0⟩ :=
    hB.exists_submodule_weights_basis_real hnd hp' hq'
  let w : (Fin p' ⊕ Fin q') ⊕ Fin r' → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)) (fun _ ↦ 0)
  have hw_diag : ∀ x, B (b x) (b x) = w x := by
    rintro ((i | j) | k) <;> simp [w, h1, hm1, h0]
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hasso :
      (QuadraticMap.associated (R := ℝ) (B.restrict W).toQuadraticMap).IsOrthoᵢ b := by
    intro i j hij
    dsimp [Function.onFun]
    simp only [QuadraticMap.associated_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      restrict_apply, LinearMap.domRestrict_apply, map_add, LinearMap.add_apply]
    have hij' : B (b i) (b j) = 0 := hbOrtho hij
    have hji' : B (b j) (b i) = 0 := by rw [hB.eq, hij']
    simp [hij', hji']
  have hrepr : (B.restrict W).toQuadraticMap.basisRepr b = QuadraticMap.weightedSumSquares ℝ w := by
    rw [QuadraticMap.basisRepr_eq_of_iIsOrtho _ b hasso]
    congr 1; ext i; exact hw_diag i
  have hequiv : (B.restrict W).toQuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℝ w) :=
    hrepr ▸ ⟨(B.restrict W).toQuadraticMap.isometryEquivBasisRepr b⟩
  have hsigPos : _root_.sigPos (B.restrict W).toQuadraticMap = p' := by
    rw [hequiv.sigPos_eq, QuadraticForm.sigPos_weightedSumSquares]
    have hset : {x : (Fin p' ⊕ Fin q') ⊕ Fin r' | 0 < w x} = (Sum.inl ∘ Sum.inl) '' Set.univ := by
      ext ((i | j) | k) <;> simp [w]
    rw [hset, Set.ncard_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsigNeg : _root_.sigNeg (B.restrict W).toQuadraticMap = q' := by
    rw [hequiv.sigNeg_eq, QuadraticForm.sigNeg_weightedSumSquares]
    have hset : {x : (Fin p' ⊕ Fin q') ⊕ Fin r' | w x < 0} = (Sum.inl ∘ Sum.inr) '' Set.univ := by
      ext ((i | j) | k) <;> simp [w]
    rw [hset, Set.ncard_image_of_injective _ (Sum.inl_injective.comp Sum.inr_injective),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum := (hB.restrict W).sigPos_toQuadraticMap_add_sigNeg_toQuadraticMap_add_finrank_ker
  have hdim : finrank ℝ W = p' + q' + r' := by
    rw [finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  exact ⟨W, hsigPos, hsigNeg, by omega⟩

/-- Over `ℝ`, a symmetric nondegenerate bilinear space admits a totally isotropic subspace of
dimension `r'` if and only if `r' ≤ min sigPos sigNeg`. -/
theorem IsSymm.exists_le_orthogonal_finrank_eq_iff {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (r' : ℕ) :
    (∃ W : Subspace ℝ V, W ≤ B.orthogonal W ∧ finrank ℝ W = r') ↔
      r' ≤ min (_root_.sigPos B.toQuadraticMap) (_root_.sigNeg B.toQuadraticMap) := by
  constructor
  · rintro ⟨W, hiso, rfl⟩
    exact hB.finrank_le_min_sigPos_sigNeg_of_le_orthogonal hnd hiso
  · intro hr'
    obtain ⟨W, hp0, hq0, hker⟩ := hB.exists_submodule_sigPos_eq_and_sigNeg_eq_and_finrank_ker_eq hnd
      (p' := 0) (q' := 0) (r' := r')
      (by simpa using le_trans hr' (min_le_left _ _))
      (by simpa using le_trans hr' (min_le_right _ _))
    have hsum := (hB.restrict W).sigPos_toQuadraticMap_add_sigNeg_toQuadraticMap_add_finrank_ker
    rw [hp0, hq0, zero_add, zero_add] at hsum
    have hkerTop : LinearMap.ker (B.restrict W) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hsum
    have hiso : W ≤ B.orthogonal W := fun x hx ↦
      (hB.isRefl.mem_ker_restrict_iff_mem_orthogonal ⟨x, hx⟩).mp (hkerTop ▸ Submodule.mem_top)
    exact ⟨W, hiso, by rw [← hsum, hker]⟩

/-- Two subspaces of a real symmetric bilinear space carry isometric restricted forms if and only
if their positive indices, negative indices, and radical dimensions agree. -/
theorem IsSymm.equivalent_restrict_iff {B : BilinForm ℝ V} (hB : B.IsSymm)
    (W₁ W₂ : Subspace ℝ V) :
    (B.restrict W₁).Equivalent (B.restrict W₂) ↔
      _root_.sigPos (B.restrict W₁).toQuadraticMap =
        _root_.sigPos (B.restrict W₂).toQuadraticMap ∧
      _root_.sigNeg (B.restrict W₁).toQuadraticMap =
        _root_.sigNeg (B.restrict W₂).toQuadraticMap ∧
      finrank ℝ (LinearMap.ker (B.restrict W₁)) =
        finrank ℝ (LinearMap.ker (B.restrict W₂)) := by
  rw [(hB.restrict W₁).equivalent_iff_finrank_eq_and_sigPos_eq_and_sigNeg_eq (hB.restrict W₂)]
  have h1 := (hB.restrict W₁).sigPos_toQuadraticMap_add_sigNeg_toQuadraticMap_add_finrank_ker
  have h2 := (hB.restrict W₂).sigPos_toQuadraticMap_add_sigNeg_toQuadraticMap_add_finrank_ker
  constructor
  · rintro ⟨hdim, hp, hq⟩
    exact ⟨hp, hq, by omega⟩
  · rintro ⟨hp, hq, hr⟩
    exact ⟨by omega, hp, hq⟩

end RealRealizability

end SubspaceClassification

end LinearMap.BilinForm
