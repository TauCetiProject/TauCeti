/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Semilocal
public import TauCeti.NumberTheory.ClassFieldTheory.Local.NormCharacter.Reciprocity
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.QuadraticCharacter
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
public import TauCeti.RingTheory.Etale.Reduced
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import TauCeti.Analysis.Normed.Field.Powers
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
/-! # Local components of quadratic characters of number fields

Finite signs cover split quadratic algebras. The infinite kernel formula covers
all nonzero finite algebras.
For a quadratic extension of number fields the local signs are the quadratic signs of the
local Artin symbols. Their kernels are the norm images of the completed algebras, equivalently
of any one completion above the place. They are trivial at split places, at unramified
infinite places and on integral units at unramified finite places. At a real place becoming
complex they detect positivity. A quadratic field of negative discriminant has sign `-1` at `-1`.
See Milne, *Class Field Theory*, V, Proposition 5.2. -/
public noncomputable section
namespace TauCeti.ClassFieldTheory
open IsDedekindDomain _root_.NumberField GlobalNumberFields Algebra.IsQuadraticExtension
open scoped TensorProduct AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver
section Finite
variable (K : Type) (L : Type*) [Field K] [NumberField K] [CommRing L] [Algebra K L]
  [IsReduced L] [Algebra.IsQuadraticExtension K L]
/-- The local norm character at a finite place, including the split case. -/
def finiteNormCharacter (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ →* ℤˣ :=
  haveI : Algebra.Etale K L := algebraEtale_iff_finite_and_isReduced.mpr ⟨inferInstance, ‹_›⟩
  (localNormCharacter (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
    (finrank_eq_two _ _)).toMonoidHom
/-- The finite local character is the norm character of the completed algebra. -/
theorem finiteNormCharacter_def (v : HeightOneSpectrum (𝓞 K)) :
    finiteNormCharacter K L v = normCharacter (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := by
  have : Algebra.Etale K L := algebraEtale_iff_finite_and_isReduced.mpr ⟨inferInstance, ‹_›⟩
  rw [finiteNormCharacter, ContinuousMonoidHom.coe_toMonoidHom, coe_localNormCharacter]
/-- The finite local sign is continuous. -/
theorem continuous_finiteNormCharacter (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (finiteNormCharacter K L v) := by
  rw [finiteNormCharacter, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]
  exact map_continuous _
/-- A globally split quadratic algebra gives the trivial finite sign. -/
@[simp] theorem finiteNormCharacter_prod_self (v : HeightOneSpectrum (𝓞 K)) :
    finiteNormCharacter K (K × K) v = 1 := by
  rw [finiteNormCharacter_def]
  apply normCharacter_eq_one_of_range_eq_top
  rw [← normGroup_def, normGroup_baseChange_prod_self_left]
/-- The finite local character kills norms from the completed algebra. -/
@[simp↓] theorem finiteNormCharacter_normUnits (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K ⊗[K] L)ˣ) :
    finiteNormCharacter K L v (Algebra.normUnits (v.adicCompletion K) u) = 1 := by
  rw [finiteNormCharacter_def, normCharacter_normUnits]
/-- The finite local kernel is the norm image of the full completed algebra. -/
@[simp] theorem ker_finiteNormCharacter (v : HeightOneSpectrum (𝓞 K)) :
    (finiteNormCharacter K L v).ker =
      normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := by
  have : Algebra.Etale K L := algebraEtale_iff_finite_and_isReduced.mpr ⟨inferInstance, ‹_›⟩
  rw [finiteNormCharacter, ContinuousMonoidHom.coe_toMonoidHom, ker_localNormCharacter]
/-- The sign is 1 exactly on norms from the full algebra `Kᵥ ⊗[K] L`. -/
@[simp] theorem finiteNormCharacter_eq_one_iff_mem_normGroup_baseChange
    (v : HeightOneSpectrum (𝓞 K)) {x : (v.adicCompletion K)ˣ} :
    finiteNormCharacter K L v x = 1 ↔ x ∈
      normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := by
  rw [← MonoidHom.mem_ker, ker_finiteNormCharacter]
/-- The sign is −1 exactly on non-norms from the full algebra `Kᵥ ⊗[K] L`. -/
@[simp] theorem finiteNormCharacter_eq_neg_one_iff_notMem_normGroup_baseChange
    (v : HeightOneSpectrum (𝓞 K)) {x : (v.adicCompletion K)ˣ} :
    finiteNormCharacter K L v x = -1 ↔
      x ∉ normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := by
  rw [← Int.units_ne_iff_eq_neg, ne_eq,
    finiteNormCharacter_eq_one_iff_mem_normGroup_baseChange]
variable {K L} {M : Type*} [CommRing M] [IsReduced M] [Algebra K M]
  [Algebra.IsQuadraticExtension K M] in
/-- Isomorphic quadratic algebras have the same finite local signs. -/
theorem _root_.AlgEquiv.finiteNormCharacter_eq (e : L ≃ₐ[K] M) :
    finiteNormCharacter K L = finiteNormCharacter K M := by
  funext v
  rw [finiteNormCharacter_def, finiteNormCharacter_def]
  exact (Algebra.TensorProduct.congr (S := v.adicCompletion K) .refl e).normCharacter_eq
end Finite
section Infinite
variable (K L : Type*) [Field K] [Ring L] [Algebra K L]
/-- The local norm character at an infinite place. -/
def infiniteNormCharacter (v : InfinitePlace K) : v.Completionˣ →* ℤˣ :=
  normCharacter v.Completion (v.Completion ⊗[K] L)
/-- The infinite local character is the norm character of the completed algebra. -/
theorem infiniteNormCharacter_def (v : InfinitePlace K) :
    infiniteNormCharacter K L v = normCharacter v.Completion (v.Completion ⊗[K] L) := (rfl)
/-- The infinite local sign is continuous. -/
theorem continuous_infiniteNormCharacter (v : InfinitePlace K) :
    Continuous (infiniteNormCharacter K L v) :=
  (infiniteNormCharacter K L v).continuous_intUnits_of_two_ne_zero two_ne_zero
/-- A globally split quadratic algebra gives the trivial infinite sign. -/
@[simp] theorem infiniteNormCharacter_prod_self (v : InfinitePlace K) :
    infiniteNormCharacter K (K × K) v = 1 := by
  rw [infiniteNormCharacter_def]
  apply normCharacter_eq_one_of_range_eq_top
  rw [← normGroup_def, normGroup_baseChange_prod_self_left]
/-- The infinite local character kills norms from the completed algebra. -/
@[simp↓]
theorem infiniteNormCharacter_normUnits (v : InfinitePlace K) (u : (v.Completion ⊗[K] L)ˣ) :
    infiniteNormCharacter K L v (Algebra.normUnits v.Completion u) = 1 := by
  rw [infiniteNormCharacter_def, normCharacter_normUnits]
variable [Module.Finite K L] [Nontrivial L]
/-- The infinite local kernel is the norm image of the full completed algebra. -/
@[simp] theorem ker_infiniteNormCharacter (v : InfinitePlace K) :
    (infiniteNormCharacter K L v).ker = normGroup v.Completion (v.Completion ⊗[K] L) := by
  rw [infiniteNormCharacter_def, normGroup_def]
  apply ker_normCharacter
  rw [← normGroup_def]
  exact index_normGroup_completion_baseChange_dvd_two K L v
/-- The sign is 1 exactly on norms from the full algebra `Kᵥ ⊗[K] L`. -/
@[simp] theorem infiniteNormCharacter_eq_one_iff_mem_normGroup_baseChange
    (v : InfinitePlace K) {x : v.Completionˣ} :
    infiniteNormCharacter K L v x = 1 ↔ x ∈ normGroup v.Completion (v.Completion ⊗[K] L) := by
  rw [← MonoidHom.mem_ker, ker_infiniteNormCharacter]
/-- The sign is −1 exactly on non-norms from the full algebra `Kᵥ ⊗[K] L`. -/
@[simp] theorem infiniteNormCharacter_eq_neg_one_iff_notMem_normGroup_baseChange
    (v : InfinitePlace K) {x : v.Completionˣ} :
    infiniteNormCharacter K L v x = -1 ↔ x ∉ normGroup v.Completion (v.Completion ⊗[K] L) := by
  rw [← Int.units_ne_iff_eq_neg, ne_eq,
    infiniteNormCharacter_eq_one_iff_mem_normGroup_baseChange]
variable {K L} {M : Type*} [Ring M] [Algebra K M] in
omit [Module.Finite K L] [Nontrivial L] in
/-- Isomorphic algebras have the same infinite local signs. -/
theorem _root_.AlgEquiv.infiniteNormCharacter_eq (e : L ≃ₐ[K] M) :
    infiniteNormCharacter K L = infiniteNormCharacter K M := by
  funext v
  rw [infiniteNormCharacter_def, infiniteNormCharacter_def]
  exact (Algebra.TensorProduct.congr (S := v.Completion) .refl e).normCharacter_eq
end Infinite
variable (K : Type) (L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]
/-- A finite place with two extensions has trivial character. -/
@[simp] theorem finiteNormCharacter_eq_one_of_nontrivial_placesOver (v : HeightOneSpectrum (𝓞 K))
    [Nontrivial {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}] :
    finiteNormCharacter K L v = 1 := by
  have := NumberField.of_module_finite K L
  rw [finiteNormCharacter_def]
  exact (v.adicCompletionSemilocalEquiv K (𝓞 L) L).normCharacter_eq_one_of_pi_of_finrank_eq_two
    (finrank_eq_two _ _)
/-- An infinite place with two extensions has trivial character. -/
@[simp] theorem infiniteNormCharacter_eq_one_of_nontrivial_placesOver (v : InfinitePlace K)
    [Nontrivial {w : InfinitePlace L // w.LiesOver v}] :
    infiniteNormCharacter K L v = 1 := by
  have := NumberField.of_module_finite K L
  rw [infiniteNormCharacter_def]
  exact (infiniteSemilocalEquiv L v).normCharacter_eq_one_of_pi_of_finrank_eq_two
    (finrank_eq_two _ _)
open _root_.NumberField.Chebotarev
/-- Local units have trivial sign at an unramified place. -/
theorem finiteNormCharacter_eq_one_of_notMem_ramifiedPrimes_of_mem_unitFiltration_zero
    (v : HeightOneSpectrum (𝓞 K))
    (hv : haveI := NumberField.of_module_finite K L
          v ∉ Chebotarev.ramifiedPrimes K L) {x : (v.adicCompletion K)ˣ}
    (hx : x ∈ unitFiltration (v.adicCompletion K) 0) : finiteNormCharacter K L v x = 1 := by
  have := NumberField.of_module_finite K L
  rw [finiteNormCharacter_eq_one_iff_mem_normGroup_baseChange, normGroup_def,
    mem_range_normUnits_adicCompletion_iff]
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  obtain ⟨u, hu, -⟩ := exists_unit_preimages_of_isUnramifiedAt K L _ _
    ((HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff _).mp hx)
    ⟨⟨w, inferInstance⟩, (under_notMem_ramifiedPrimes_iff_isUnramifiedAt w).mp hv⟩
  exact ⟨u, hu⟩
/-- At an unramified finite place the norm sign of minus one is positive. -/
theorem finiteNormCharacter_neg_one_of_notMem_ramifiedPrimes (v : HeightOneSpectrum (𝓞 K))
    (hv : haveI := NumberField.of_module_finite K L
          v ∉ Chebotarev.ramifiedPrimes K L) :
    finiteNormCharacter K L v (-1) = 1 := by
  apply finiteNormCharacter_eq_one_of_notMem_ramifiedPrimes_of_mem_unitFiltration_zero K L v hv
  simp
open InfinitePlace
/-- The infinite norm character is trivial at an unramified place. -/
theorem infiniteNormCharacter_eq_one_of_isUnramified (v : InfinitePlace K)
    (w : InfinitePlace L) [w.LiesOver v] (hw : w.IsUnramified K) :
    infiniteNormCharacter K L v = 1 := by
  have := NumberField.of_module_finite K L
  ext x : 1
  rw [one_apply, infiniteNormCharacter_eq_one_iff_mem_normGroup_baseChange, normGroup_def]
  exact mem_range_normUnits_completion_of_finrank_eq_one K L v
    ⟨⟨w, inferInstance⟩, hw.finrank_eq_one v⟩ x
/-- An extension unramified at infinity has trivial infinite signs. -/
theorem infiniteNormCharacter_eq_one_of_isUnramifiedAtInfinitePlaces
    [IsUnramifiedAtInfinitePlaces K L] (v : InfinitePlace K) :
    infiniteNormCharacter K L v = 1 := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  exact infiniteNormCharacter_eq_one_of_isUnramified K L _ w (w.isUnramified K)
/-- For a totally real upper field the norm character is trivial at every infinite place. -/
@[simp]
theorem infiniteNormCharacter_eq_one_of_isTotallyReal [IsTotallyReal L] (v : InfinitePlace K) :
    infiniteNormCharacter K L v = 1 := by
  have : IsUnramifiedAtInfinitePlaces K L := IsTotallyReal.isUnramifiedAtInfinitePlaces
  exact infiniteNormCharacter_eq_one_of_isUnramifiedAtInfinitePlaces K L v
variable (L : Type) [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
/-- The finite local norm character is the quadratic sign of the local Artin symbol. -/
theorem finiteNormCharacter_apply (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) :
    finiteNormCharacter K L v x = quadraticSign K L (localArtinAt K L v x) := by
  rw [finiteNormCharacter_def]
  exact normCharacter_eq_of_normGroup_eq_ker _ _ (localArtinAt K L v)
    (quadraticSign K L).toMonoidHom (quadraticSign K L).injective
    (normGroup_adicCompletion_baseChange_eq_ker_localArtinAt K L v) x
/-- The infinite local norm character is the quadratic sign of the infinite Artin symbol. -/
theorem infiniteNormCharacter_apply (v : InfinitePlace K) (x : v.Completionˣ) :
    infiniteNormCharacter K L v x = quadraticSign K L (infiniteLocalArtinAt K L v x) := by
  rw [infiniteNormCharacter_def]
  exact normCharacter_eq_of_normGroup_eq_ker _ _ (infiniteLocalArtinAt K L v)
    (quadraticSign K L).toMonoidHom (quadraticSign K L).injective
    (normGroup_completion_baseChange_eq_ker_infiniteLocalArtinAt K L v) x
/-- At an infinite place any one of the completions detects the local norm condition. -/
theorem infiniteNormCharacter_eq_one_iff_mem_normGroup_completion (v : InfinitePlace K)
    (w : InfinitePlace L) [w.LiesOver v] (x : v.Completionˣ) :
    infiniteNormCharacter K L v x = 1 ↔ x ∈ normGroup v.Completion w.Completion := by
  rw [infiniteNormCharacter_apply, EmbeddingLike.map_eq_one_iff,
    infiniteLocalArtinAt_eq_one_iff_mem_normGroup v w]
/-- At a real place becoming complex the local norm character detects positivity. -/
theorem infiniteNormCharacter_eq_one_iff_of_isRamified
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] (hr : w.IsRamified K)
    (x : v.Completionˣ) : infiniteNormCharacter K L v x = 1 ↔
      0 < Completion.extensionEmbeddingOfIsReal (hr.liesOver_isReal_under w v)
        (x : v.Completion) := by
  rw [infiniteNormCharacter_eq_one_iff_mem_normGroup_completion K L v w,
    Completion.mem_normGroup_iff_of_isRamified hr (hr.liesOver_isReal_under w v)]
/-- At a real place becoming complex the sign is negative exactly on negative units. -/
theorem infiniteNormCharacter_eq_neg_one_iff_of_isRamified
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] (hr : w.IsRamified K)
    (x : v.Completionˣ) : infiniteNormCharacter K L v x = -1 ↔
      Completion.extensionEmbeddingOfIsReal (hr.liesOver_isReal_under w v) x < 0 := by
  rw [← Int.units_ne_iff_eq_neg, Ne, infiniteNormCharacter_eq_one_iff_of_isRamified K L v w hr,
    not_lt, le_iff_lt_or_eq, or_iff_left ((map_ne_zero _).mpr x.ne_zero)]
/-- At a real place becoming complex the local sign of `-1` is negative. -/
theorem infiniteNormCharacter_neg_one_of_isRamified
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] (hr : w.IsRamified K) :
    infiniteNormCharacter K L v (-1) = -1 := by
  rw [infiniteNormCharacter_eq_neg_one_iff_of_isRamified K L v w hr]
  simp
variable (L : Type*) [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L] in
/-- For a totally complex upper field the sign of minus one is negative at every real place. -/
theorem infiniteNormCharacter_neg_one_of_isTotallyComplex [IsTotallyComplex L]
    (w : InfinitePlace K) (hw : w.IsReal) : infiniteNormCharacter K L w (-1) = -1 := by
  obtain ⟨E, _, ⟨e⟩⟩ := exists_equiv_separableClosure K L
  rw [e.infiniteNormCharacter_eq]
  obtain ⟨v, rfl⟩ := InfinitePlace.comap_surjective (K := E) w
  exact infiniteNormCharacter_neg_one_of_isRamified K E _ v
    (isRamified_iff.mpr ⟨IsComplex.of_comap e.toRingHom (IsTotallyComplex.isComplex _), hw⟩)
variable (L : Type*) [Field L] [CharZero L] [Algebra.IsQuadraticExtension ℚ L] in
/-- For negative discriminant the real character sends minus one to minus one. -/
theorem infiniteNormCharacter_neg_one_of_discr_neg (h : discr L < 0) (w : InfinitePlace ℚ) :
    infiniteNormCharacter ℚ L w (-1) = -1 := by
  have := IsTotallyComplex.of_discr_lt_zero h (finrank_eq_two ℚ L)
  exact infiniteNormCharacter_neg_one_of_isTotallyComplex ℚ L w (IsTotallyReal.isReal w)
end TauCeti.ClassFieldTheory
