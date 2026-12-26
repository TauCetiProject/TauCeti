/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Germ.Idempotent
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Spectrum
public import Mathlib.Algebra.Module.Submodule.Invariant
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Riesz idempotents

Let `a` be an element of a complex Banach algebra `A`, and let `K` be a clopen part of its
spectrum `σ(a)`. The *Riesz idempotent* `rieszIdempotent a K` is the value of the holomorphic
calculus at the indicator germ of `K`, a function equal to `1` near `K` and to `0` near
`σ(a) \ K`. Equivalently (`TauCeti.holomorphicCalculus_ofFun_eq_integral`), it is
`(2πi)⁻¹ ∫_Γ χ(z) (z1 - a)⁻¹ dz` for such a function `χ` and any admissible cycle `Γ` around
`σ(a)` (`TauCeti.rieszIdempotent_eq_integral`).

Since the calculus is a unital algebra homomorphism, the Riesz idempotents inherit the Boolean
algebra of clopen parts of `σ(a)`: for a finite partition of `σ(a)` into clopen parts they are
complete orthogonal idempotents, that is, pairwise orthogonal idempotents summing to `1`. They
commute with every element commuting with `a`. The spectral mapping theorem shows that
`rieszIdempotent a K` vanishes exactly when `K` is empty, so distinct clopen parts have
distinct Riesz idempotents.

The idempotent `p = rieszIdempotent a K` cuts out the part `K` of the spectrum: in the corner
ring `p A p` (`IsIdempotentElem.Corner`), whose unit is `p`, the compression of `μ - a` is a
unit exactly when `μ ∉ K` (`TauCeti.isUnit_compress_rieszIdempotent_iff`), so the spectrum of
the compression of `a` in this corner is `K` (`TauCeti.spectrum_compress_rieszIdempotent`).
Equivalently, `(μ - a) p + (1 - p)` is a unit of `A` exactly when `μ ∉ K`.

When `K` is the part `{μ}` of the spectrum, this pins `p` down: `a - μ` is quasinilpotent on the
range of `p` and invertible on the range of `1 - p`, and these two properties characterize `p`
among the idempotents commuting with `a` (`TauCeti.rieszIdempotent_eq_iff`). For a compact operator
and `μ ≠ 0`, this identifies `p` with the projection of the stable Riesz splitting of `T - μ`
(`IsCompactOperator.exists_forall_range_rieszIdempotent_eq_ker_pow`).

For a bounded operator `T` on a complex Banach space, the ranges of the Riesz idempotents of `K`
and of its complement are closed topological complements, each invariant under every operator
commuting with `T`. Hence an operator with disconnected spectrum has a nonzero proper closed
hyperinvariant subspace.

## Main results

* `TauCeti.rieszIdempotent`: the Riesz idempotent of a clopen part of the spectrum, with its
  contour-integral formula `TauCeti.rieszIdempotent_eq_integral`.
* `TauCeti.rieszIdempotent_inf`, `TauCeti.rieszIdempotent_compl`,
  `TauCeti.rieszIdempotent_mul_rieszIdempotent_of_disjoint` and
  `TauCeti.sum_rieszIdempotent_eq_one`: products, complements, orthogonality and sum one.
* `TauCeti.orthogonalIdempotents_rieszIdempotent` and
  `TauCeti.completeOrthogonalIdempotents_rieszIdempotent`: the same facts in the language of
  Mathlib's `OrthogonalIdempotents` and `CompleteOrthogonalIdempotents`.
* `Commute.rieszIdempotent_right`: commutation with the commutant of `a`.
* `AlgHom.map_rieszIdempotent`: naturality for continuous algebra homomorphisms.
* `TauCeti.rieszIdempotent_eq_zero_iff` and `TauCeti.rieszIdempotent_eq_one_iff`, and the
  injectivity of `K ↦ rieszIdempotent a K` (`TauCeti.rieszIdempotent_injective`).
* `TauCeti.isUnit_sub_mul_rieszIdempotent_add_iff` and
  `TauCeti.isUnit_compress_rieszIdempotent_iff`: the corner spectrum of `a` cut out by
  `rieszIdempotent a K` is `K`, stated as an equality in
  `TauCeti.spectrum_compress_rieszIdempotent`.
* `TauCeti.spectralRadius_sub_mul_rieszIdempotent_eq_zero`,
  `TauCeti.isUnit_sub_mul_one_sub_rieszIdempotent_add` and `TauCeti.rieszIdempotent_eq_iff`: the
  Riesz idempotent of `{μ}` is the unique idempotent commuting with `a` on whose range `a - μ` is
  quasinilpotent and on whose complementary range it is invertible.
* `ContinuousLinearMap.ker_rieszIdempotent`,
  `ContinuousLinearMap.isTopCompl_range_rieszIdempotent_range_rieszIdempotent_compl` and
  `Commute.range_rieszIdempotent_mem_invtSubmodule`: the spectral decomposition of a bounded
  operator into closed hyperinvariant subspaces.
* `exists_isClosed_ne_bot_ne_top_forall_commute_mem_invtSubmodule_of_not_isPreconnected`
  (in the `ContinuousLinearMap` namespace): an operator with disconnected spectrum has a
  nonzero proper closed hyperinvariant subspace.

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, §2.4.
* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4.
-/

public noncomputable section

open Function Set TopologicalSpace

namespace TauCeti

open holomorphicGerms

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The **Riesz idempotent** of a clopen part `K` of the spectrum of `a`: the value of the
holomorphic calculus at a function equal to `1` near `K` and to `0` near the rest of the
spectrum. -/
def rieszIdempotent (a : A) (K : Clopens (spectrum ℂ a)) : A :=
  holomorphicCalculus a (indicator K)

theorem rieszIdempotent_def (a : A) (K : Clopens (spectrum ℂ a)) :
    rieszIdempotent a K = holomorphicCalculus a (indicator K) := (rfl)

theorem isIdempotentElem_rieszIdempotent (a : A) (K : Clopens (spectrum ℂ a)) :
    IsIdempotentElem (rieszIdempotent a K) :=
  (isIdempotentElem_indicator K).map _

open Complex Real in
/-- **Riesz integral formula.** If `χ` is holomorphic and idempotent on an open neighbourhood `U`
of the spectrum and equals `1` on the spectrum exactly on `K`, the Riesz idempotent of `K` is
`(2πi)⁻¹ ∫_Γ χ(z) (z1 - a)⁻¹ dz` for any admissible cycle `Γ` in `U` around the spectrum. -/
theorem rieszIdempotent_eq_integral (a : A) (K : Clopens (spectrum ℂ a)) {U : Set ℂ}
    (hU : IsOpen U) (ha : spectrum ℂ a ⊆ U) {χ : ℂ → ℂ} (hχ : DifferentiableOn ℂ χ U)
    (hidem : ∀ z ∈ U, IsIdempotentElem (χ z))
    (hK : ∀ (x : ℂ) (hx : x ∈ spectrum ℂ a), χ x = 1 ↔ (⟨x, hx⟩ : spectrum ℂ a) ∈ K)
    (Γ : Contour.Cycle) (hΓ : Γ.IsIn (U \ spectrum ℂ a)) (hn : Γ.IsNullHomologous U)
    (hw : ∀ z ∈ spectrum ℂ a, Contour.Cycle.windingNumber z Γ = 1) :
    rieszIdempotent a K =
      (2 * π * I)⁻¹ • Contour.Cycle.integral (fun z ↦ χ z • resolvent a z) Γ := by
  rw [rieszIdempotent_def,
    indicator_eq_ofFun ((hχ.analyticOnNhd hU).mono ha)
      (Filter.mem_of_superset (hU.mem_nhdsSet.mpr ha) hidem) hK,
    holomorphicCalculus_ofFun_eq_integral a hU ha χ hχ Γ hΓ hn hw]

@[simp]
theorem rieszIdempotent_bot (a : A) : rieszIdempotent a ⊥ = 0 := by
  simp [rieszIdempotent_def]

@[simp]
theorem rieszIdempotent_top (a : A) : rieszIdempotent a ⊤ = 1 := by
  simp [rieszIdempotent_def]

@[simp]
theorem rieszIdempotent_inf (a : A) (K L : Clopens (spectrum ℂ a)) :
    rieszIdempotent a (K ⊓ L) = rieszIdempotent a K * rieszIdempotent a L := by
  simp [rieszIdempotent_def]

@[simp]
theorem rieszIdempotent_compl (a : A) (K : Clopens (spectrum ℂ a)) :
    rieszIdempotent a Kᶜ = 1 - rieszIdempotent a K := by
  simp [rieszIdempotent_def]

theorem rieszIdempotent_sup (a : A) (K L : Clopens (spectrum ℂ a)) :
    rieszIdempotent a (K ⊔ L) =
      rieszIdempotent a K + rieszIdempotent a L - rieszIdempotent a K * rieszIdempotent a L := by
  simp [rieszIdempotent_def, indicator_sup]

/-- Riesz idempotents of disjoint clopen parts of the spectrum are orthogonal. -/
theorem rieszIdempotent_mul_rieszIdempotent_of_disjoint (a : A) {K L : Clopens (spectrum ℂ a)}
    (h : Disjoint K L) : rieszIdempotent a K * rieszIdempotent a L = 0 := by
  rw [← rieszIdempotent_inf, h.eq_bot, rieszIdempotent_bot]

theorem rieszIdempotent_sup_of_disjoint (a : A) {K L : Clopens (spectrum ℂ a)}
    (h : Disjoint K L) :
    rieszIdempotent a (K ⊔ L) = rieszIdempotent a K + rieszIdempotent a L := by
  simp [rieszIdempotent_def, indicator_sup_of_disjoint h]

/-- The Riesz idempotent of a finite pairwise disjoint union of clopen parts of the spectrum is
the sum of their Riesz idempotents. -/
theorem rieszIdempotent_finsetSup (a : A) {ι : Type*} {t : Finset ι}
    {K : ι → Clopens (spectrum ℂ a)} (hK : (t : Set ι).PairwiseDisjoint K) :
    rieszIdempotent a (t.sup K) = ∑ i ∈ t, rieszIdempotent a (K i) := by
  simp [rieszIdempotent_def, indicator_finsetSup hK]

/-- The Riesz idempotents of a finite partition of the spectrum into clopen parts sum to `1`. -/
theorem sum_rieszIdempotent_eq_one (a : A) {ι : Type*} [Fintype ι]
    {K : ι → Clopens (spectrum ℂ a)} (hK : Pairwise (Disjoint on K))
    (hcover : ∀ x : spectrum ℂ a, ∃ i, x ∈ K i) :
    ∑ i, rieszIdempotent a (K i) = 1 := by
  simp [rieszIdempotent_def, ← map_sum, sum_indicator_eq_one hK hcover]

/-- The Riesz idempotents of a pairwise disjoint family of clopen parts of the spectrum are
orthogonal idempotents. -/
theorem orthogonalIdempotents_rieszIdempotent (a : A) {ι : Type*}
    {K : ι → Clopens (spectrum ℂ a)} (hK : Pairwise (Disjoint on K)) :
    OrthogonalIdempotents fun i ↦ rieszIdempotent a (K i) where
  idem i := isIdempotentElem_rieszIdempotent a (K i)
  ortho _ _ hij := rieszIdempotent_mul_rieszIdempotent_of_disjoint a (hK hij)

/-- The Riesz idempotents of a finite partition of the spectrum into clopen parts are complete
orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_rieszIdempotent (a : A) {ι : Type*} [Fintype ι]
    {K : ι → Clopens (spectrum ℂ a)} (hK : Pairwise (Disjoint on K))
    (hcover : ∀ x : spectrum ℂ a, ∃ i, x ∈ K i) :
    CompleteOrthogonalIdempotents fun i ↦ rieszIdempotent a (K i) where
  __ := orthogonalIdempotents_rieszIdempotent a hK
  complete := sum_rieszIdempotent_eq_one a hK hcover

theorem commute_rieszIdempotent_rieszIdempotent (a : A) (K L : Clopens (spectrum ℂ a)) :
    Commute (rieszIdempotent a K) (rieszIdempotent a L) :=
  (Commute.all _ _).map _

end TauCeti

open TauCeti

/-- Every element commuting with `a` commutes with the Riesz idempotents of `a`. -/
theorem Commute.rieszIdempotent_right {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a b : A} (hb : Commute b a) (K : Clopens (spectrum ℂ a)) :
    Commute b (rieszIdempotent a K) :=
  hb.holomorphicCalculus_right _

/-- **Naturality of Riesz idempotents**: a continuous homomorphism `φ` of Banach algebras sends the
Riesz idempotent of the part `K` of the spectrum of `a` to that of the part `L` of the spectrum of
`φ a`, a subset of the spectrum of `a`, when `L` consists of the points of `K` in this subset. -/
theorem AlgHom.map_rieszIdempotent {F A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [FunLike F A B]
    [AlgHomClass F ℂ A B] (φ : F) (hφ : Continuous φ) (a : A)
    {K : Clopens (spectrum ℂ a)} {L : Clopens (spectrum ℂ (φ a))}
    (h : ∀ x : spectrum ℂ (φ a),
      x ∈ L ↔ (⟨x, AlgHom.spectrum_apply_subset φ a x.property⟩ : spectrum ℂ a) ∈ K) :
    φ (rieszIdempotent a K) = rieszIdempotent (φ a) L := by
  rw [rieszIdempotent_def, rieszIdempotent_def, AlgHom.map_holomorphicCalculus φ hφ]
  congr 1
  refine holomorphicGerms.eq_indicator_of_isIdempotentElem
    ((holomorphicGerms.isIdempotentElem_indicator K).map _) fun x hx ↦ ?_
  rw [holomorphicGerms.eval_restrict, holomorphicGerms.eval_indicator_eq_one_iff, h ⟨x, hx⟩]

namespace TauCeti

open holomorphicGerms

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem commute_rieszIdempotent (a : A) (K : Clopens (spectrum ℂ a)) :
    Commute a (rieszIdempotent a K) :=
  (Commute.refl a).rieszIdempotent_right K

/-- `1` lies in the spectrum of the Riesz idempotent of `K` exactly when `K` is nonempty. -/
theorem one_mem_spectrum_rieszIdempotent_iff (a : A) (K : Clopens (spectrum ℂ a)) :
    1 ∈ spectrum ℂ (rieszIdempotent a K) ↔ K ≠ ⊥ := by
  rw [rieszIdempotent_def, spectrum_holomorphicCalculus, spectrum_eq]
  simp only [mem_ofPred_eq, eval_indicator_eq_one_iff]
  refine ⟨fun ⟨x, hx, hxK⟩ hK ↦ ?_, fun hK ↦ not_forall_not.mp fun h ↦ hK (Clopens.ext ?_)⟩
  · simp [hK, ← SetLike.mem_coe] at hxK
  · exact eq_empty_of_forall_notMem fun y hy ↦ h y ⟨y.property, hy⟩

/-- `0` lies in the spectrum of the Riesz idempotent of `K` exactly when `K` is not the whole
spectrum. -/
theorem zero_mem_spectrum_rieszIdempotent_iff (a : A) (K : Clopens (spectrum ℂ a)) :
    0 ∈ spectrum ℂ (rieszIdempotent a K) ↔ K ≠ ⊤ := by
  rw [rieszIdempotent_def, spectrum_holomorphicCalculus, spectrum_eq]
  simp only [mem_ofPred_eq, eval_indicator_eq_zero_iff]
  refine ⟨fun ⟨x, hx, hxK⟩ hK ↦ hxK (by simp [hK, ← SetLike.mem_coe]), fun hK ↦
    not_forall_not.mp fun h ↦ hK (Clopens.ext ?_)⟩
  exact eq_univ_of_forall fun y ↦ not_not.mp (h y ∘ fun hy ↦ ⟨y.property, hy⟩)

/-- A Riesz idempotent vanishes exactly when its part of the spectrum is empty. -/
@[simp]
theorem rieszIdempotent_eq_zero_iff (a : A) (K : Clopens (spectrum ℂ a)) :
    rieszIdempotent a K = 0 ↔ K = ⊥ := by
  refine ⟨fun h ↦ not_not.mp fun hK ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 := (one_mem_spectrum_rieszIdempotent_iff a K).mpr hK
  rw [h, spectrum.mem_iff] at h1
  simp at h1

/-- A Riesz idempotent is `1` exactly when its part of the spectrum is the whole spectrum. -/
@[simp]
theorem rieszIdempotent_eq_one_iff (a : A) (K : Clopens (spectrum ℂ a)) :
    rieszIdempotent a K = 1 ↔ K = ⊤ := by
  rw [← compl_eq_bot, ← rieszIdempotent_eq_zero_iff, rieszIdempotent_compl, sub_eq_zero, eq_comm]

/-- Distinct clopen parts of the spectrum have distinct Riesz idempotents. -/
theorem rieszIdempotent_injective (a : A) : Injective (rieszIdempotent a) := by
  have hle {K L : Clopens (spectrum ℂ a)} (h : rieszIdempotent a K = rieszIdempotent a L) :
      K ≤ L := by
    rw [← disjoint_compl_right_iff, disjoint_iff, ← rieszIdempotent_eq_zero_iff]
    simp only [rieszIdempotent_inf, rieszIdempotent_compl, h,
      (isIdempotentElem_rieszIdempotent a L).mul_one_sub_self]
  exact fun K L h ↦ le_antisymm (hle h) (hle h.symm)

@[simp]
theorem rieszIdempotent_inj {a : A} {K L : Clopens (spectrum ℂ a)} :
    rieszIdempotent a K = rieszIdempotent a L ↔ K = L :=
  (rieszIdempotent_injective a).eq_iff

/-- **Corner spectrum**, unit form: for `p = rieszIdempotent a K`, the element
`(μ - a) p + (1 - p)` is a unit exactly when `μ` lies outside `K`. -/
theorem isUnit_sub_mul_rieszIdempotent_add_iff (a : A) (K : Clopens (spectrum ℂ a)) (μ : ℂ) :
    IsUnit ((algebraMap ℂ A μ - a) * rieszIdempotent a K + (1 - rieszIdempotent a K)) ↔
      μ ∉ ((↑) '' (K : Set (spectrum ℂ a)) : Set ℂ) := by
  have h : (algebraMap ℂ A μ - a) * rieszIdempotent a K + (1 - rieszIdempotent a K) =
      holomorphicCalculus a ((algebraMap ℂ _ μ - ofFun id analyticOnNhd_id) *
        holomorphicGerms.indicator K + (1 - holomorphicGerms.indicator K)) := by
    simp [rieszIdempotent_def]
  rw [h, isUnit_holomorphicCalculus_iff]
  simp only [mem_image, SetLike.mem_coe, not_exists, not_and]
  refine ⟨fun h ⟨x, hx⟩ hxK hxμ ↦ h x hx ?_, fun h x hx ↦ ?_⟩
  · simp [eval_indicator_of_mem hxK, ← hxμ]
  · by_cases hxK : (⟨x, hx⟩ : spectrum ℂ a) ∈ K
    · simpa [eval_indicator_of_mem hxK, sub_eq_zero] using fun h' ↦ h _ hxK h'.symm
    · simp [eval_indicator_of_notMem hxK]

/-- **Corner spectrum**: for `p = rieszIdempotent a K`, the compression `p (μ - a) p` of `μ - a`
is a unit of the corner ring `p A p`, whose unit is `p`, exactly when `μ` lies outside `K`. Thus
the spectrum of `a` in this corner is `K` (`TauCeti.spectrum_compress_rieszIdempotent`). -/
theorem isUnit_compress_rieszIdempotent_iff (a : A) (K : Clopens (spectrum ℂ a)) (μ : ℂ) :
    IsUnit ((isIdempotentElem_rieszIdempotent a K).compress (algebraMap ℂ A μ - a)) ↔
      μ ∉ ((↑) '' (K : Set (spectrum ℂ a)) : Set ℂ) := by
  rw [IsIdempotentElem.isUnit_compress_iff_of_commute _
    ((Algebra.commute_algebraMap_left μ _).sub_left (commute_rieszIdempotent a K)).symm,
    add_comm, isUnit_sub_mul_rieszIdempotent_add_iff]

/-- **Exact corner spectrum**: for `p = rieszIdempotent a K`, the spectrum of the compression
`p a p` of `a` in the corner ring `p A p` is `K`. -/
theorem spectrum_compress_rieszIdempotent (a : A) (K : Clopens (spectrum ℂ a)) :
    spectrum ℂ ((isIdempotentElem_rieszIdempotent a K).compress a) =
      ((↑) '' (K : Set (spectrum ℂ a)) : Set ℂ) := by
  ext μ
  rw [spectrum.mem_iff, ← IsIdempotentElem.compress_algebraMap, ← IsIdempotentElem.compress_sub,
    isUnit_compress_rieszIdempotent_iff, not_not]

/-- If the part `K` of the spectrum lies in `{μ}`, then `a - μ` is quasinilpotent on the range of
`p = rieszIdempotent a K`: the spectral radius of `(μ - a) p` vanishes. -/
theorem spectralRadius_sub_mul_rieszIdempotent_eq_zero (a : A) {K : Clopens (spectrum ℂ a)}
    {μ : ℂ} (hK : ∀ x ∈ K, (x : ℂ) = μ) :
    spectralRadius ℂ ((algebraMap ℂ A μ - a) * rieszIdempotent a K) = 0 := by
  have h : (algebraMap ℂ A μ - a) * rieszIdempotent a K =
      holomorphicCalculus a
        ((algebraMap ℂ _ μ - ofFun id analyticOnNhd_id) * holomorphicGerms.indicator K) := by
    simp [rieszIdempotent_def]
  rw [h, spectralRadius_eq_zero_iff_spectrum_subset_singleton_zero, spectrum_holomorphicCalculus,
    spectrum_eq]
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxK : (⟨x, hx⟩ : spectrum ℂ a) ∈ K
  · simp [eval_indicator_of_mem hxK, ← hK _ hxK]
  · simp [eval_indicator_of_notMem hxK]

/-- If the part `K` of the spectrum contains `μ` whenever `μ` is a spectral value, then `a - μ`
is invertible on the range of `1 - p` for `p = rieszIdempotent a K`: the element
`(μ - a) (1 - p) + p` is a unit. -/
theorem isUnit_sub_mul_one_sub_rieszIdempotent_add (a : A) {K : Clopens (spectrum ℂ a)} {μ : ℂ}
    (hK : ∀ x : spectrum ℂ a, (x : ℂ) = μ → x ∈ K) :
    IsUnit ((algebraMap ℂ A μ - a) * (1 - rieszIdempotent a K) + rieszIdempotent a K) := by
  have h := (isUnit_sub_mul_rieszIdempotent_add_iff a Kᶜ μ).mpr fun ⟨x, hx, hxμ⟩ ↦
    (SetLike.mem_coe.mp hx : x ∈ Kᶜ) (hK x hxμ)
  rwa [rieszIdempotent_compl, sub_sub_cancel] at h

/-- **The Riesz idempotent of an isolated point.** Let `K` be the part `{μ}` of the spectrum of
`a`, empty when `μ` is not a spectral value. Then `q` is the Riesz idempotent of `K` exactly when
`q` is an idempotent commuting with `a` such that `a - μ` is quasinilpotent on the range of `q`
and invertible on the range of `1 - q`. -/
theorem rieszIdempotent_eq_iff (a : A) {K : Clopens (spectrum ℂ a)} {μ : ℂ}
    (hK : ∀ x : spectrum ℂ a, x ∈ K ↔ (x : ℂ) = μ) {q : A} :
    rieszIdempotent a K = q ↔ IsIdempotentElem q ∧ Commute q a ∧
      spectralRadius ℂ ((algebraMap ℂ A μ - a) * q) = 0 ∧
      IsUnit ((algebraMap ℂ A μ - a) * (1 - q) + q) := by
  refine ⟨?_, fun ⟨hq, hqa, hrad, hunit⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isIdempotentElem_rieszIdempotent a K, (commute_rieszIdempotent a K).symm,
      spectralRadius_sub_mul_rieszIdempotent_eq_zero a fun x hx ↦ (hK x).mp hx,
      isUnit_sub_mul_one_sub_rieszIdempotent_add a fun x hx ↦ (hK x).mpr hx⟩
  set p := rieszIdempotent a K
  have hp : IsIdempotentElem p := isIdempotentElem_rieszIdempotent a K
  have hqp : Commute q p := hqa.rieszIdempotent_right K
  have hcp : Commute (algebraMap ℂ A μ - a) p :=
    (Algebra.commute_algebraMap_left μ p).sub_left (commute_rieszIdempotent a K)
  have hcq : Commute (algebraMap ℂ A μ - a) q :=
    (Algebra.commute_algebraMap_left μ q).sub_left hqa.symm
  have hpunit : IsUnit ((algebraMap ℂ A μ - a) * (1 - p) + (1 - (1 - p))) := by
    rw [sub_sub_cancel]
    exact isUnit_sub_mul_one_sub_rieszIdempotent_add a fun x hx ↦ (hK x).mpr hx
  have hprad := spectralRadius_sub_mul_rieszIdempotent_eq_zero a fun x hx ↦ (hK x).mp hx
  have h1 : (1 - p) * q = 0 :=
    hp.one_sub.mul_eq_zero_of_isUnit_of_gelfandRadius_eq_zero hq
      ((Commute.one_left q).sub_left hqp.symm) ((Commute.one_right _).sub_right hcp) hcq
      hpunit (spectralRadius_eq_zero_iff_gelfandRadius_eq_zero.mp hrad)
  have h2 : (1 - q) * p = 0 :=
    hq.one_sub.mul_eq_zero_of_isUnit_of_gelfandRadius_eq_zero hp
      ((Commute.one_left p).sub_left hqp) ((Commute.one_right _).sub_right hcq) hcp
      (by rwa [sub_sub_cancel]) (spectralRadius_eq_zero_iff_gelfandRadius_eq_zero.mp hprad)
  rw [sub_mul, one_mul, sub_eq_zero] at h1 h2
  rw [h2, hqp.eq, ← h1]

end TauCeti

/-- The range of the Riesz idempotent of `K` is invariant under every operator commuting with
`T`: it is a hyperinvariant subspace of `T`. -/
theorem Commute.range_rieszIdempotent_mem_invtSubmodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T S : E →L[ℂ] E} (hS : Commute S T)
    (K : Clopens (spectrum ℂ T)) :
    (rieszIdempotent T K).range ∈ Module.End.invtSubmodule S.toLinearMap :=
  ((ContinuousLinearMap.IsIdempotentElem.commute_iff (isIdempotentElem_rieszIdempotent T K)).mp
    (hS.rieszIdempotent_right K).symm).1

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

open Module.End

/-- The range of a Riesz idempotent of `T` is invariant under `T`. -/
theorem mapsTo_range_rieszIdempotent (T : E →L[ℂ] E) (K : Clopens (spectrum ℂ T)) :
    ∀ x ∈ (rieszIdempotent T K).range, T x ∈ (rieszIdempotent T K).range :=
  (mem_invtSubmodule_iff_forall_mem_of_mem _).mp
    ((Commute.refl T).range_rieszIdempotent_mem_invtSubmodule K)

/-- The kernel of the Riesz idempotent of `K` is the range of the Riesz idempotent of the
complementary part `Kᶜ` of the spectrum. -/
theorem ker_rieszIdempotent (T : E →L[ℂ] E) (K : Clopens (spectrum ℂ T)) :
    (rieszIdempotent T K).ker = (rieszIdempotent T Kᶜ).range := by
  have hP : IsIdempotentElem ((rieszIdempotent T K : E →L[ℂ] E) : E →ₗ[ℂ] E) :=
    (isIdempotentElem_rieszIdempotent T K).map toLinearMapRingHom
  rw [rieszIdempotent_compl, LinearMap.IsIdempotentElem.ker_eq_range_one_sub hP, toLinearMap_sub,
    toLinearMap_one]

/-- **Spectral decomposition** of a bounded operator: for a clopen part `K` of the spectrum of
`T`, the ranges of the Riesz idempotents of `K` and of its complement are topological
complements. Both are closed and hyperinvariant
(`Commute.range_rieszIdempotent_mem_invtSubmodule`). -/
theorem isTopCompl_range_rieszIdempotent_range_rieszIdempotent_compl (T : E →L[ℂ] E)
    (K : Clopens (spectrum ℂ T)) :
    Submodule.IsTopCompl (rieszIdempotent T K).range (rieszIdempotent T Kᶜ).range :=
  ker_rieszIdempotent T K ▸ IsIdempotentElem.isTopCompl (isIdempotentElem_rieszIdempotent T K)

/-- The range of a Riesz idempotent is zero exactly when its part of the spectrum is empty. -/
theorem range_rieszIdempotent_eq_bot_iff (T : E →L[ℂ] E) (K : Clopens (spectrum ℂ T)) :
    (rieszIdempotent T K).range = ⊥ ↔ K = ⊥ := by
  rw [LinearMap.range_eq_bot, ← rieszIdempotent_eq_zero_iff T K, ← toLinearMap_zero, coe_inj]

/-- The range of a Riesz idempotent is the whole space exactly when its part of the spectrum is
the whole spectrum. -/
theorem range_rieszIdempotent_eq_top_iff (T : E →L[ℂ] E) (K : Clopens (spectrum ℂ T)) :
    (rieszIdempotent T K).range = ⊤ ↔ K = ⊤ := by
  rw [← compl_eq_bot, ← range_rieszIdempotent_eq_bot_iff T Kᶜ]
  have h := (isTopCompl_range_rieszIdempotent_range_rieszIdempotent_compl T K).isCompl
  exact ⟨fun h' ↦ by rw [← h.inf_eq_bot, h', top_inf_eq],
    fun h' ↦ by rw [← h.sup_eq_top, h', sup_bot_eq]⟩

/-- A bounded operator on a complex Banach space whose spectrum is not preconnected has a nonzero
proper closed hyperinvariant subspace, namely the range of a nontrivial Riesz idempotent. -/
theorem exists_isClosed_ne_bot_ne_top_forall_commute_mem_invtSubmodule_of_not_isPreconnected
    (T : E →L[ℂ] E) (hT : ¬IsPreconnected (spectrum ℂ T)) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : E →L[ℂ] E, Commute S T → M ∈ invtSubmodule S.toLinearMap := by
  rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_clopen] at hT
  push Not at hT
  obtain ⟨K, hK, hK0, hK1⟩ := hT
  refine ⟨(rieszIdempotent T ⟨K, hK⟩).range,
    IsIdempotentElem.isClosed_range (isIdempotentElem_rieszIdempotent T _), ?_, ?_,
    fun S hS ↦ hS.range_rieszIdempotent_mem_invtSubmodule _⟩
  · rw [Ne, range_rieszIdempotent_eq_bot_iff, ← SetLike.coe_set_eq]
    exact hK0.ne_empty
  · rw [Ne, range_rieszIdempotent_eq_top_iff, ← SetLike.coe_set_eq]
    exact hK1

end ContinuousLinearMap
