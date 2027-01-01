/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Tower

/-!
# The canonical element at a ramified real place

Let `L / K` be a Galois extension and `w` a complex place of `L` lying above a real place of `K`,
that is a place with `w.IsRamified K`. Exactly one nonidentity automorphism of `L / K` conjugates
the embedding attached to `w`, and this file names it `complexConjugationAt K w hw`.

The place is part of the input. In a general Galois extension there is no place-independent
conjugation element: Mathlib's `IsCMField.complexConj` picks one by choosing an embedding once
and for all, which is available only for a CM field. Indexing by the place is what makes the
element canonical in general, and the indexing is exactly what the API below records.

Everything here rests on Mathlib's embedding-level theory of `ComplexEmbedding.IsConj`, which
already supplies existence at a ramified place (`exists_isConj_of_isRamified`), uniqueness
(`ComplexEmbedding.IsConj.ext`), order two, and the description of the stabilizer. This file
transports that theory to the place `w` itself and gives the resulting element a name; it does
not restate any of it.

⚠ This element is not a Frobenius. At an infinite place the local Galois group is `Gal(ℂ/ℝ)`:
there is no residue field, and no congruence `σ x ≡ x ^ q`.

## Main definitions

* `TauCeti.NumberField.complexConjugationAt`: the conjugation attached to a ramified place.

## Main results

* `TauCeti.NumberField.isConj_complexConjugationAt`: it conjugates `w.embedding`.
* `TauCeti.NumberField.eq_complexConjugationAt`: it is the only automorphism that does, so the
  name is justified.
* `TauCeti.NumberField.complexConjugationAt_ne_one` and
  `TauCeti.NumberField.orderOf_complexConjugationAt`: it is nontrivial, of order two.
* `TauCeti.NumberField.isUnramifiedAtInfinitePlaces_of_isMulTorsionFree`: a Galois extension
  with torsion-free Galois group is unramified at all infinite places.
* `TauCeti.NumberField.coe_stabilizer_eq_pair`: the stabilizer of `w` is exactly the pair
  `{1, c}`, with `TauCeti.NumberField.complexConjugationAt_mem_stabilizer` recording the
  membership, `TauCeti.NumberField.complexConjugationAt_smul_self` the same fact as the equation
  `c • w = w`, and `TauCeti.NumberField.eq_complexConjugationAt_of_mem_stabilizer_of_ne_one` the
  resulting uniqueness among nonidentity elements.
* `TauCeti.NumberField.complexConjugationAt_smul`: the conjugation transforms by conjugacy,
  `c (σ • w) = σ * c w * σ⁻¹`.
* `TauCeti.NumberField.complexConjugationAt_restrictNormal_of_isComplex` and
  `TauCeti.NumberField.complexConjugationAt_restrictNormal_eq_one_of_isReal`: restriction to an
  intermediate field, in both branches. The restriction is the conjugation at the induced place
  when that place stays complex, and is trivial when the induced place is real.
* `NumberField.ComplexEmbedding.IsConj.zpowers_eq_stabilizer_mk`: the complex conjugation of an
  embedding generates the stabilizer of its place.
* `NumberField.ComplexEmbedding.isConj_restrictScalars_iff`: being a complex conjugation does not
  depend on the base field.
* `NumberField.ComplexEmbedding.IsConj.restrictNormalHom`: restricting a complex conjugation along
  an embedding of a normal extension gives the complex conjugation of the restricted embedding.
* `TauCeti.NumberField.isTotallyComplex_fixedField_of_complexConjugationAt_notMem`: the fixed field
  of a subgroup of the Galois group of a totally complex field, containing no complex
  conjugation, is totally complex.
* `NumberField.ComplexEmbedding.IsConj.notMem_range_restrictScalarsHom`: conversely, in a tower
  `F ⊆ K ⊆ Ω` with `K` totally complex, no complex conjugation in `Gal(Ω/F)` comes from
  `Gal(Ω/K)`.
* `NumberField.ComplexEmbedding.IsConj.exists_apply_algebraMap_ne`: conjugation moves
  some element of any totally complex subfield.
* `NumberField.ComplexEmbedding.IsConj.apply_mul_apply`: if `σ` conjugates the embedding `φ`, then
  `φ (x * σ x) = ‖φ x‖ ^ 2`, so that a rational number of the form `x * σ x` is nonnegative
  (`NumberField.ComplexEmbedding.IsConj.nonneg_of_mul_apply_eq_ratCast`).

The general tower facts these rest on — equivariance of the action along the tower, and the
ramification of a complex induced place — are in
`TauCeti/NumberTheory/NumberField/InfinitePlace/Tower.lean`.

`NumberField.ComplexEmbedding.IsConj.notMem_range_restrictScalarsHom` is adapted from
`New.Selmer.notMem_range_toGalPlus` in `src/New/Congruences/FirstOrder/KummerMaps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where `K` is a CM field, `F` its maximal real
subfield and `Ω` the algebraic closure of `ℚ`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter III, §3.
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti.NumberField

variable (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L] [IsGalois K L]

/-- **The canonical conjugation at a ramified place.** For `w` a place of `L` ramified over `K`,
this is the unique nonidentity element of `Gal(L/K)` conjugating the embedding of `w`.

The hypothesis `hw` is data of the statement, not decoration: at an unramified place any
automorphism conjugating the embedding would have to be the identity, and there is nothing to
name. -/
noncomputable def complexConjugationAt (w : InfinitePlace L) (hw : w.IsRamified K) : L ≃ₐ[K] L :=
  (exists_isConj_of_isRamified (k := K) (φ := w.embedding) (by rwa [mk_embedding])).choose

/-- `complexConjugationAt K w hw` conjugates the embedding attached to `w`. -/
@[simp]
theorem isConj_complexConjugationAt (w : InfinitePlace L) (hw : w.IsRamified K) :
    ComplexEmbedding.IsConj w.embedding (complexConjugationAt K w hw) :=
  (exists_isConj_of_isRamified (k := K) (φ := w.embedding) (by rwa [mk_embedding])).choose_spec

/-- **Uniqueness.** Any automorphism conjugating the embedding of `w` is `complexConjugationAt`,
so the definition does not depend on the choice made to produce it. -/
theorem eq_complexConjugationAt {w : InfinitePlace L} (hw : w.IsRamified K) {σ : L ≃ₐ[K] L}
    (hσ : ComplexEmbedding.IsConj w.embedding σ) : σ = complexConjugationAt K w hw :=
  hσ.ext (isConj_complexConjugationAt K w hw)

/-- The conjugation at a ramified place is not the identity: were it, the place would be
unramified. -/
@[simp]
theorem complexConjugationAt_ne_one (w : InfinitePlace L) (hw : w.IsRamified K) :
    complexConjugationAt K w hw ≠ 1 := by
  rw [ne_eq, ← (isConj_complexConjugationAt K w hw).isUnramified_mk_iff, mk_embedding]
  exact hw

/-- **The conjugation at a ramified place has order two**, matching `Gal(ℂ/ℝ)`. -/
@[simp]
theorem orderOf_complexConjugationAt (w : InfinitePlace L) (hw : w.IsRamified K) :
    orderOf (complexConjugationAt K w hw) = 2 :=
  ComplexEmbedding.orderOf_isConj_two_of_ne_one (isConj_complexConjugationAt K w hw)
    (complexConjugationAt_ne_one K w hw)

/-- In a Galois extension with torsion-free Galois group, every real place stays real.
This applies to infinite as well as finite Galois extensions. -/
theorem isUnramifiedAtInfinitePlaces_of_isMulTorsionFree [IsMulTorsionFree Gal(L/K)] :
    IsUnramifiedAtInfinitePlaces K L := by
  refine ⟨fun w ↦ ?_⟩
  by_contra hw
  exact complexConjugationAt_ne_one K w hw
    (orderOf_ne_zero_iff.mp (by rw [orderOf_complexConjugationAt]; decide)).eq_one'

/-- **The stabilizer of a ramified place is the pair `{1, c}`**, for `c` the conjugation at that
place. -/
theorem coe_stabilizer_eq_pair (w : InfinitePlace L) (hw : w.IsRamified K) :
    (MulAction.stabilizer (L ≃ₐ[K] L) w : Set (L ≃ₐ[K] L)) =
      {1, complexConjugationAt K w hw} := by
  have h := (isConj_complexConjugationAt K w hw).coe_stabilizer_mk
  rwa [mk_embedding] at h

/-- The conjugation at `w` fixes `w`. -/
theorem complexConjugationAt_mem_stabilizer (w : InfinitePlace L) (hw : w.IsRamified K) :
    complexConjugationAt K w hw ∈ MulAction.stabilizer (L ≃ₐ[K] L) w := by
  rw [← SetLike.mem_coe, coe_stabilizer_eq_pair K w hw]
  exact Set.mem_insert_of_mem _ rfl

/-- **The conjugation at `w` fixes `w`**, as an equation. This is the `simp` normal form of
`complexConjugationAt_mem_stabilizer`: `MulAction.mem_stabilizer_iff` rewrites that membership to
this equation, so this is the shape `simp` can discharge. -/
@[simp]
theorem complexConjugationAt_smul_self (w : InfinitePlace L) (hw : w.IsRamified K) :
    complexConjugationAt K w hw • w = w :=
  MulAction.mem_stabilizer_iff.mp (complexConjugationAt_mem_stabilizer K w hw)

/-- **Uniqueness among nonidentity stabilizer elements.** An automorphism fixing a ramified place
is either the identity or the conjugation at that place. -/
theorem eq_complexConjugationAt_of_mem_stabilizer_of_ne_one (w : InfinitePlace L)
    (hw : w.IsRamified K) {σ : L ≃ₐ[K] L}
    (hmem : σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) w) (hne : σ ≠ 1) :
    σ = complexConjugationAt K w hw := by
  have hin : σ ∈ ({1, complexConjugationAt K w hw} : Set (L ≃ₐ[K] L)) := by
    rw [← coe_stabilizer_eq_pair K w hw]; exact hmem
  rcases hin with h1 | h2
  · exact absurd h1 hne
  · exact h2

/-- **Conjugacy covariance.** Moving the place by `σ` conjugates the element by `σ`. -/
theorem complexConjugationAt_smul (w : InfinitePlace L) (hw : w.IsRamified K)
    (σ : L ≃ₐ[K] L) :
    complexConjugationAt K (σ • w) ((not_congr isUnramified_smul_iff).mpr hw)
      = σ * complexConjugationAt K w hw * σ⁻¹ := by
  -- Avoid comparing `(σ • w).embedding` with `w.embedding`, which agree only up to the choice of
  -- representative: the conjugate lies in the stabilizer of `σ • w` and is nontrivial, so
  -- uniqueness among nonidentity stabilizer elements identifies it.
  refine (eq_complexConjugationAt_of_mem_stabilizer_of_ne_one K (σ • w) _ ?_ ?_).symm
  · have hc := complexConjugationAt_mem_stabilizer K w hw
    simp only [MulAction.mem_stabilizer_iff] at hc ⊢
    rw [mul_smul, mul_smul, inv_smul_smul, hc]
  · simp

/-! ### Restriction in a normal tower -/

section Tower

variable {F : Type*} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]

/-- The conjugation at `w` restricts trivially when the induced place on `F` is real. -/
@[simp]
theorem complexConjugationAt_restrictNormal_eq_one_of_isReal [Normal K F] (w : InfinitePlace L)
    (hw : w.IsRamified K) (hv : (w.comap (algebraMap F L)).IsReal) :
    (complexConjugationAt K w hw).restrictNormal F = 1 := by
  have hmem : (complexConjugationAt K w hw).restrictNormal F
      ∈ MulAction.stabilizer (F ≃ₐ[K] F) (w.comap (algebraMap F L)) := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.restrictNormal_smul_comap,
      complexConjugationAt_smul_self]
  rwa [(hv.isUnramified (k := K)).stabilizer_eq_bot, Subgroup.mem_bot] at hmem

/-- The conjugation at `w` restricts to the conjugation at the induced complex place on `F`. -/
@[simp]
theorem complexConjugationAt_restrictNormal_of_isComplex [Normal K F] (w : InfinitePlace L)
    (hw : w.IsRamified K) (hv : (w.comap (algebraMap F L)).IsComplex) :
    letI : Algebra.IsSeparable K F :=
      Algebra.isSeparable_tower_bot_of_isSeparable K F L
    letI : IsGalois K F := ⟨⟩
    (complexConjugationAt K w hw).restrictNormal F
      = complexConjugationAt K (w.comap (algebraMap F L))
          (isRamified_comap_of_isComplex K hw.isReal hv) := by
  let hsep : Algebra.IsSeparable K F :=
    Algebra.isSeparable_tower_bot_of_isSeparable K F L
  let hgalois : IsGalois K F := { to_isSeparable := hsep }
  refine @eq_complexConjugationAt_of_mem_stabilizer_of_ne_one K _ F _ _ hgalois _ _ _ ?_ ?_
  · rw [MulAction.mem_stabilizer_iff, AlgEquiv.restrictNormal_smul_comap,
      complexConjugationAt_smul_self]
  · intro h1
    exact complexConjugationAt_ne_one K w hw
      (eq_one_of_restrictNormal_eq_one K (isUnramified_iff.mpr (Or.inr hv))
        (complexConjugationAt_smul_self K w hw) h1)

/-- The fixed field of a subgroup of the Galois group of a totally complex number field `L`
over `K` is totally complex as soon as the subgroup contains no complex conjugation of a place of
`L` ramified over `K`. -/
theorem isTotallyComplex_fixedField_of_complexConjugationAt_notMem [NumberField L]
    [IsTotallyComplex L] (H : Subgroup (L ≃ₐ[K] L))
    (hH : ∀ (w : InfinitePlace L) (hw : w.IsRamified K), complexConjugationAt K w hw ∉ H) :
    IsTotallyComplex (IntermediateField.fixedField H) := ⟨fun v ↦ by
  have : CharZero K := (algebraMap K L).charZero
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  rw [← not_isReal_iff_isComplex]
  intro hv
  obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) v
  have hwreal : (w.comap (algebraMap (IntermediateField.fixedField H) L)).IsReal := by
    simpa only [hw] using hv
  have hbase : (w.comap (algebraMap K L)).IsReal := by
    simpa only [InfinitePlace.comap_comp, IsScalarTower.algebraMap_eq K
      (IntermediateField.fixedField H) L] using hwreal.comap (algebraMap K _)
  have hram : w.IsRamified K := isRamified_iff.mpr ⟨IsTotallyComplex.isComplex w, hbase⟩
  refine hH w hram ?_
  rw [← IntermediateField.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  -- The embedding of `w` is real on the fixed field, so conjugating it there changes nothing.
  have hreal := ComplexEmbedding.isReal_iff.mp
    (InfinitePlace.isReal_iff.mp hwreal)
  rw [InfinitePlace.comap_embedding_of_isReal _ hwreal] at hreal
  have hconj := (isConj_complexConjugationAt K w hram).eq
  refine w.embedding.injective ?_
  have h2 := RingHom.congr_fun hreal ⟨x, hx⟩
  rw [hconj x]
  simpa [ComplexEmbedding.conjugate_coe_eq] using h2⟩

end Tower

/-- In a tower `F ⊆ K ⊆ Ω`, an automorphism of `Ω/K` is the complex conjugation of an embedding
exactly when it is so as an automorphism of `Ω/F`. -/
@[simp]
theorem _root_.NumberField.ComplexEmbedding.isConj_restrictScalars_iff
    {F K Ω : Type*} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra K Ω] [Algebra F Ω]
    [IsScalarTower F K Ω] {ι : Ω →+* ℂ} {τ : Gal(Ω/K)} :
    ComplexEmbedding.IsConj ι (τ.restrictScalars F) ↔ ComplexEmbedding.IsConj ι τ := by
  simp [ComplexEmbedding.IsConj, RingHom.ext_iff]

/-- **A complex conjugation does not fix a totally complex subfield.** In a tower `F ⊆ K ⊆ Ω` with
`K` totally complex, a complex conjugation in `Gal(Ω/F)` does not come from `Gal(Ω/K)`. -/
theorem _root_.NumberField.ComplexEmbedding.IsConj.notMem_range_restrictScalarsHom
    {F K Ω : Type*} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra K Ω] [Algebra F Ω]
    [IsScalarTower F K Ω] [IsTotallyComplex K] {ι : Ω →+* ℂ} {c : Gal(Ω/F)}
    (hc : ComplexEmbedding.IsConj ι c) :
    c ∉ (AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)).range := by
  rintro ⟨τ, rfl⟩
  rw [AlgEquiv.restrictScalarsHom_apply, ComplexEmbedding.isConj_restrictScalars_iff] at hc
  exact not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) (isReal_mk_iff.2 hc.isReal_comp)

end TauCeti.NumberField

namespace NumberField.ComplexEmbedding

/-- Complex conjugation moves some element of every totally complex subfield of `Ω`. -/
theorem IsConj.exists_apply_algebraMap_ne {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (K : Type*) [Field K] [Algebra K Ω] [IsTotallyComplex K] {φ : Ω →+* ℂ} {τ : Gal(Ω/F)}
    (hφ : IsConj φ τ) :
    ∃ x : K, τ (algebraMap K Ω x) ≠ algebraMap K Ω x := by
  by_contra! h
  apply IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap K Ω))
  rw [isReal_iff]
  ext x
  simpa [h] using (hφ.eq (algebraMap K Ω x)).symm

/-- The complex conjugation of an embedding `φ` generates the stabilizer of the place of `φ`. -/
theorem IsConj.zpowers_eq_stabilizer_mk {k K : Type*} [Field k] [Field K] [Algebra k K]
    {φ : K →+* ℂ} {σ : Gal(K/k)} (h : IsConj φ σ) :
    Subgroup.zpowers σ = MulAction.stabilizer Gal(K/k) (InfinitePlace.mk φ) := by
  refine le_antisymm (Subgroup.zpowers_le.2 ?_) fun g hg ↦ ?_
  · rw [← SetLike.mem_coe, h.coe_stabilizer_mk]
    simp
  · rw [← SetLike.mem_coe, h.coe_stabilizer_mk] at hg
    obtain rfl | rfl := hg
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

/-- If `σ` is the conjugation under the complex embedding `φ`, then `φ` sends `x * σ x` to the
squared absolute value `‖φ x‖ ^ 2`. -/
theorem IsConj.apply_mul_apply {k K : Type*} [Field k] [Field K] [Algebra k K] {φ : K →+* ℂ}
    {σ : Gal(K/k)} (hσ : IsConj φ σ) (x : K) : φ (x * σ x) = (‖φ x‖ : ℂ) ^ 2 := by
  rw [map_mul, hσ.eq, Complex.star_def, Complex.mul_conj']

/-- If `σ` is the conjugation under the complex embedding `φ` and `x * σ x` is a rational number
`s`, then `s` is nonnegative, being `‖φ x‖ ^ 2`. -/
theorem IsConj.nonneg_of_mul_apply_eq_ratCast {k K : Type*} [Field k] [Field K] [Algebra k K]
    {φ : K →+* ℂ} {σ : Gal(K/k)} (hσ : IsConj φ σ) {x : K} {s : ℚ} (hs : x * σ x = s) :
    0 ≤ s := by
  have h : ((s : ℝ) : ℂ) = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_ratCast, ← map_ratCast φ, ← hs, hσ.apply_mul_apply, Complex.ofReal_pow]
  exact_mod_cast (Complex.ofReal_injective h).symm ▸ sq_nonneg _

/-- **Complex conjugation restricts to complex conjugation.** Let `f : M →ₐ[k] K` embed a normal
extension `M/k` into `K`. If `σ ∈ Gal(K/k)` is the complex conjugation of the embedding
`φ : K →+* ℂ`, then its restriction `f.restrictNormalHom σ ∈ Gal(M/k)` along `f` is the complex
conjugation of the embedding `φ ∘ f` of `M`. -/
theorem IsConj.restrictNormalHom {k K M : Type*} [Field k] [Field K] [Field M] [Algebra k K]
    [Algebra k M] [Normal k M] {φ : K →+* ℂ} {σ : Gal(K/k)} (hσ : IsConj φ σ) (f : M →ₐ[k] K) :
    IsConj (φ.comp (f : M →+* K)) (f.restrictNormalHom σ) := by
  ext x
  simp [hσ.eq]

end NumberField.ComplexEmbedding
