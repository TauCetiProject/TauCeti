/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Orbit
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Basic
public import TauCeti.RingTheory.Perfect.Localization
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Witt vector flags are locally translates of the standard chain

Let `S` be a perfect ring of characteristic `p`. A point over `S` of the Witt vector affine flag
variety of `GL_n` is a tuple `Λ` of `W(S)`-lattices in `W(S)[1/p]ⁿ` which, over every perfect field,
becomes a translate `g L` of the standard chain `L`. This file shows that `Λ` is itself a translate
of the standard chain locally on `Spec S`. In other words, the orbit map `g ↦ g L` from
`GL_n(W(-)[1/p])` to the affine flag variety is surjective Zariski locally. Statements about flags
which are local on the base can therefore be proved for the flags `g L`.

Locally, the last member of `Λ` is a translate of the standard lattice, so that one may take it to
be the standard lattice. At a given field point of `S`, a matrix which carries `L` to `Λ` can be
changed by an element of the Iwahori subgroup so that its `j`-th column is the image of an element
of `Λ_j`. These elements are the columns of a matrix `Y` with entries in `W(S)`. At each field point
where `det Y` is a unit, `Y` carries `L` to `Λ`. Modulo `p`, this is the locus where the zeroth Witt
coordinate of `det Y` does not vanish.

## Main results

* `TauCeti.AffineGrassmannian.forall_isStandardChain_awayNatCastBaseChange_iff`: a tuple of lattices
  over `S` is a translate of the standard chain at all perfect field points if and only if it is one
  over `S[1/f]`, for finitely many `f` that generate the unit ideal.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open scoped WittVector

open Matrix TauCeti.GeneralLinear TauCeti.ProjectiveLattice

namespace TauCeti.AffineGrassmannian

universe u

variable {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  {ι : Type*} [Fintype ι] [LinearOrder ι]
  {Λ : ι → ProjectiveLattice (WittVector p S) (Localization.Away (p : WittVector p S))
    (ι → Localization.Away (p : WittVector p S))}

local notation "𝕎" => WittVector p

omit [CharP S p] [PerfectRing S p] in
/-- Base change of matrices over `W(S)` is compatible with the zeroth Witt coordinate of the
determinant. -/
private theorem coeff_zero_det_map {T : Type*} [CommRing T] (Y : Matrix ι ι (𝕎 S)) (ψ : S →+* T) :
    (Y.map (WittVector.map ψ)).det.coeff 0 = ψ (Y.det.coeff 0) := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, WittVector.map_coeff]

omit [CharP S p] in
/-- Let `Λ` be a flag over `S` whose last member is the standard lattice, and let `Y` be a matrix
over `W(S)` whose `j`-th column lies in `Λ j`. Over every perfect `S`-algebra in which the zeroth
Witt coordinate of `det Y` is a unit, `Y` carries the standard chain to `Λ`. -/
private theorem isStandardChain_of_isUnit_coeff_zero_det
    (hΛ : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
    {m : ι} (hm : IsTop m) (hΛm : Λ m = standard (𝕎 S) _ ι) {Y : Matrix ι ι (𝕎 S)}
    (hY : ∀ j, (Y.map (algebraMap (𝕎 S) _)).col j ∈ Λ j)
    {T : Type u} [CommRing T] [CharP T p] [PerfectRing T p] (ψ : S →+* T)
    (hψ : IsUnit (ψ (Y.det.coeff 0))) :
    IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T))
      fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map ψ) := by
  have hunit {T : Type u} [CommRing T] [CharP T p] (ψ : S →+* T)
      (hψ : IsUnit (ψ (Y.det.coeff 0))) : IsUnit (Y.map (WittVector.map ψ)).det :=
    WittVector.isUnit_iff_isUnit_coeff_zero.2 (coeff_zero_det_map Y ψ ▸ hψ)
  -- Over a field this is the criterion for a matrix to carry the standard chain to a flag.
  have hK {K : Type u} [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K)
      (hφ : IsUnit (φ (Y.det.coeff 0))) (i : ι) :
      GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))
        (GeneralLinearGroup.mk'' _ (hunit φ hφ)) •
      standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) i =
        (Λ i).awayNatCastBaseChange (WittVector.map φ) := by
    refine (hΛ φ).forall_smul_standardChain_eq hm.isMax ?_ (fun j ↦ ?_) i
    · rw [map_smul_standard, hΛm, awayNatCastBaseChange_standard]
    · convert compLeft_mem_awayNatCastBaseChange (WittVector.map φ) (hY j) using 1
      ext k
      simp
  -- In general, equality of lattices can be tested at the perfect field points.
  refine isStandardChain_iff.2 ⟨GeneralLinearGroup.map (algebraMap _ _)
    (GeneralLinearGroup.mk'' _ (hunit ψ hψ)), fun i ↦ ?_⟩
  refine (eq_iff_forall_perfectField (CharP.cast_eq_zero T p)).2 fun κ _ _ _ χ ↦ ?_
  rw [← awayNatCastBaseChange_comp, ← WittVector.map_comp, ← hK (χ.comp ψ) (hψ.map χ) i,
    awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standardChain _ _
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 κ))]
  congr 1
  ext j k
  simp [WittVector.map_comp]

/-- Let `Λ` be a flag over `S` whose last member is the standard lattice, and let `φ` be a field
point of `S`. Then there is a matrix `Y` over `W(S)` whose `j`-th column lies in `Λ j` and such that
the zeroth Witt coordinate of `det Y` does not vanish at `φ`. -/
private theorem exists_forall_col_mem_and_map_coeff_zero_det_ne_zero
    (hΛ : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
    {m : ι} (hm : IsTop m) (hΛm : Λ m = standard (𝕎 S) _ ι)
    {K : Type u} [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K) :
    ∃ Y : Matrix ι ι (𝕎 S), (∀ j, (Y.map (algebraMap (𝕎 S) _)).col j ∈ Λ j) ∧
      φ (Y.det.coeff 0) ≠ 0 := by
  obtain ⟨g, hg⟩ := isStandardChain_iff.1 (hΛ φ)
  obtain ⟨X, y, hXΛ, hX, -⟩ :=
    exists_forall_col_mem_and_map_eq _ (WittVector.irreducible p).not_isUnit hg
  -- The columns of `X` are integral.
  have hint (j : ι) : X.col j ∈ standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι := by
    rw [← hΛm]
    refine (?_ : Λ j ≤ Λ m) (hXΛ j)
    refine (le_iff_forall_perfectField (CharP.cast_eq_zero S p)).2 fun K _ _ _ φ ↦ ?_
    obtain ⟨g, hg⟩ := isStandardChain_iff.1 (hΛ φ)
    rw [← hg, ← hg, ProjectiveLattice.smul_le_smul_iff]
    exact standardChain_mono _ (hm j)
  choose Y hY using fun j ↦ mem_standard.1 (hint j)
  obtain rfl : (of Y)ᵀ.map (algebraMap _ _) = X := by
    ext i j
    exact hY j i
  refine ⟨(of Y)ᵀ, hXΛ, ?_⟩
  -- The matrix `g` is integral, because it preserves the standard lattice.
  have hstd : g ∈ MulAction.stabilizer (GL ι _)
      (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι) := by
    rw [MulAction.mem_stabilizer_iff, ← standardChain_of_isMax
      (hξ := IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) hm.isMax, hg, hΛm,
      awayNatCastBaseChange_standard, standardChain_of_isMax hm.isMax]
  rw [stabilizer_standard] at hstd
  obtain ⟨g, rfl⟩ := hstd
  have hmap : ((of Y)ᵀ.map (algebraMap _ (Localization.Away (p : 𝕎 S)))).map
      (Localization.awayNatCastMap p (WittVector.map φ)) =
        ((of Y)ᵀ.map (WittVector.map φ)).map (algebraMap _ (Localization.Away (p : 𝕎 K))) := by
    ext i j
    simp
  rw [hmap, ← map_mul, GeneralLinearGroup.val_map_apply] at hX
  rw [← coeff_zero_det_map, Matrix.map_injective
    (FaithfulSMul.algebraMap_injective (𝕎 K) (Localization.Away (p : 𝕎 K))) hX]
  exact (WittVector.isUnit_iff_isUnit_coeff_zero.1 (isUnits_det_units _)).ne_zero

/-- A flag over `S` is a translate of the standard chain on a principal open neighbourhood of any
given field point `φ`. -/
private theorem exists_map_ne_zero_and_isStandardChain
    (hΛ : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
    {K : Type u} [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K) :
    ∃ f : S, φ f ≠ 0 ∧
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 (Localization.Away f)))
        fun i ↦ (Λ i).awayNatCastBaseChange
          (WittVector.map (algebraMap S (Localization.Away f))) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, by simp, isStandardChain_iff.2 ⟨1, isEmptyElim⟩⟩
  obtain ⟨m, hm⟩ : ∃ m : ι, ∀ l, l ≤ m := Finite.exists_max id
  have := isReduced_of_perfectRing S p
  -- First trivialize the last member of the chain over `S[1/f]`.
  obtain ⟨s, hs, hsΛ⟩ :=
    exists_finset_span_eq_top_GL_smul_standard_eq (CharP.cast_eq_zero S p) (Λ m)
  obtain ⟨f, hfs, hf : φ f ≠ 0⟩ := Set.not_subset.1 fun h ↦
    RingHom.ker_ne_top φ (top_le_iff.1 (hs ▸ Ideal.span_le.2 h))
  obtain ⟨h, hh⟩ := hsΛ f hfs
  let φ₁ : Localization.Away f →+* K := IsLocalization.Away.lift f (isUnit_iff_ne_zero.2 hf)
  have := φ₁.domain_nontrivial
  have : CharP (Localization.Away f) p := charP_of_ringHom_of_prime (algebraMap S _) p
  have hΛ' ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : Localization.Away f →+* K) :
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) fun i ↦
        (h⁻¹ • (Λ i).awayNatCastBaseChange (WittVector.map (algebraMap S (Localization.Away f))))
          |>.awayNatCastBaseChange (WittVector.map φ) := by
    simp only [awayNatCastBaseChange_GL_smul, isStandardChain_smul_iff,
      ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
    exact hΛ _
  have hm' := inv_smul_eq_iff.2 hh.symm
  obtain ⟨Y, hY, hφY⟩ :=
    exists_forall_col_mem_and_map_coeff_zero_det_ne_zero hΛ' hm hm' φ₁
  -- Then shrink this chart to the locus where the determinant is a unit.
  set a := (IsLocalization.Away.sec f (Y.det.coeff 0)).1
  have ha : Associated (algebraMap S _ a) (Y.det.coeff 0) :=
    IsLocalization.Away.associated_sec_fst f _
  have hφa : φ (f * a) ≠ 0 := by
    rw [map_mul, ← IsLocalization.Away.lift_eq (S := Localization.Away f) f
      (isUnit_iff_ne_zero.2 hf) a]
    exact mul_ne_zero hf ((ha.map φ₁).ne_zero_iff.2 hφY)
  have hfa := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f * a)) (f * a)
  rw [map_mul] at hfa
  let ψ : Localization.Away f →+* Localization.Away (f * a) :=
    IsLocalization.Away.lift f (isUnit_of_mul_isUnit_left hfa)
  have hψ : ψ.comp (algebraMap S _) = algebraMap S _ := IsLocalization.Away.lift_comp f _
  have := (IsLocalization.Away.lift (S := Localization.Away (f * a)) (f * a)
    (isUnit_iff_ne_zero.2 hφa)).domain_nontrivial
  have : CharP (Localization.Away (f * a)) p := charP_of_ringHom_of_prime (algebraMap S _) p
  refine ⟨f * a, hφa, ?_⟩
  simpa only [awayNatCastBaseChange_GL_smul, isStandardChain_smul_iff,
    ← awayNatCastBaseChange_comp, ← WittVector.map_comp, hψ] using
    isStandardChain_of_isUnit_coeff_zero_det hΛ' hm hm' hY ψ <| (ha.map ψ).isUnit <| by
      rw [← RingHom.comp_apply, hψ]
      exact isUnit_of_mul_isUnit_right hfa

/-- **Flags are translates of the standard chain locally on `Spec S`.** Let `Λ` be a tuple of Witt
vector lattices over a perfect ring `S` of characteristic `p`. Its base change to every perfect
field is a translate of the standard chain if and only if there are finitely many `f ∈ S` which
generate the unit ideal such that the base change of `Λ` to each `S[1/f]` is one. -/
theorem forall_isStandardChain_awayNatCastBaseChange_iff :
    (∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)) ↔
    ∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ f ∈ s,
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 (Localization.Away f)))
        fun i ↦ (Λ i).awayNatCastBaseChange
          (WittVector.map (algebraMap S (Localization.Away f))) := by
  refine ⟨fun hΛ ↦ ?_, fun ⟨s, hs, hΛ⟩ K _ _ _ φ ↦ ?_⟩
  · suffices h : Ideal.span {f : S | IsStandardChain
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 (Localization.Away f)))
          fun i ↦ (Λ i).awayNatCastBaseChange
            (WittVector.map (algebraMap S (Localization.Away f)))} = ⊤ by
      obtain ⟨s, hs, hs'⟩ := (Ideal.span_eq_top_iff_finite _).1 h
      exact ⟨s, hs', hs⟩
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨K, _, _, _, φ, hφ⟩ := M.exists_ringHom_perfectField_ker_eq (CharP.cast_eq_zero S p)
    obtain ⟨f, hφf, hf⟩ := exists_map_ne_zero_and_isStandardChain hΛ φ
    exact hφf (hφ.ge (hle (Ideal.subset_span hf)))
  · obtain ⟨f, hfs, hf : φ f ≠ 0⟩ := Set.not_subset.1 fun h ↦
      RingHom.ker_ne_top φ (top_le_iff.1 (hs ▸ Ideal.span_le.2 h))
    let ψ : Localization.Away f →+* K := IsLocalization.Away.lift f (isUnit_iff_ne_zero.2 hf)
    have hψ : ψ.comp (algebraMap S _) = φ := IsLocalization.Away.lift_comp f _
    simpa only [← awayNatCastBaseChange_comp, ← WittVector.map_comp, hψ] using
      (hΛ f hfs).awayNatCastBaseChange (WittVector.map ψ)
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))

end TauCeti.AffineGrassmannian
