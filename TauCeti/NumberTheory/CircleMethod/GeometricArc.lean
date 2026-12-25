/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.NumberTheory.CircleMethod.DeterminantalArc
public import TauCeti.RingTheory.FittingIdeal.Matrix
import Mathlib.Algebra.Order.Disjointed
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.RingTheory.FittingIdeal.Span
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The closed filtration by Hankel-rank arcs

In the geometric circle method, the frequency space is filtered by closed subschemes.
The minors of size `m + 1` of the universal Hankel matrix define the determinantal
model `D_m`. Its ideal sheaf `hankelDeterminantalIdealSheaf` commutes with coefficient change.
The geometric strata use the reduced closed subschemes `A_m` defined by
`reducedHankelArcIdealSheaf`, taking the reduction over the chosen base.

Even before reduction the schemes are nested. Removing the first column from the next
Hankel matrix leaves a row restriction of the previous one. The minor ideals of column
spaces from `Submodule.minorsIdeal` control both operations. The zero ideal first occurs
at the ceiling of half the frequency length over a field, so for odd length the final
stratum cannot be omitted from the minor arcs.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math.
  (2) 191 (2020), 893–948, Definition 2.3, Lemma 2.4 and the end of §5.
-/

public section

noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti

universe u v

variable (R : Type u) [CommRing R] (L m : ℕ)

/-- The determinantal ideal is the ideal of size-`m + 1` minors of the Hankel column space. -/
theorem hankelDeterminantalIdeal_eq_minorsIdeal : hankelDeterminantalIdeal R L m =
    (LinearMap.range (frequencyHankelMatrix L m (X (R := R))).mulVecLin).minorsIdeal (m + 1) := by
  apply le_antisymm
  · exact hankelDeterminantalIdeal_le_iff.mpr (Matrix.det_submatrix_mem_minorsIdeal_range _)
  · rw [Matrix.minorsIdeal_range_eq_span_det_submatrix, Ideal.span_le, Set.range_subset_iff]
    exact fun rc ↦ det_submatrix_mem_hankelDeterminantalIdeal rc.1 rc.2

variable {R} {S : Type v} [CommRing S] in
/-- Specializing the frequency coordinates specializes the whole ideal of minors. -/
theorem map_hankelDeterminantalIdeal_eq_minorsIdeal (φ : MvPolynomial (Fin L) R →+* S) :
    (hankelDeterminantalIdeal R L m).map φ =
      (LinearMap.range (frequencyHankelMatrix L m (φ ∘ X)).mulVecLin).minorsIdeal (m + 1) := by
  rw [hankelDeterminantalIdeal_eq_minorsIdeal, ← Matrix.minorsIdeal_range_map_mulVecLin,
    frequencyHankelMatrix_map]

/-- The determinantal ideals decrease with the level, even over a nonreduced base. -/
theorem hankelDeterminantalIdeal_antitone : Antitone (hankelDeterminantalIdeal R L) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let A := MvPolynomial (Fin L) R
  let drop : (Fin (L - n) → A) →ₗ[A] (Fin (L - (n + 1)) → A) :=
    LinearMap.pi fun i ↦ LinearMap.proj ⟨i.val + 1, by omega⟩
  -- The tail columns of the next matrix drop the first row of the current columns.
  have htail : Fin.tail (frequencyHankelMatrix L (n + 1) (X (R := R))).col =
      drop ∘ (frequencyHankelMatrix L n X).col := by
    funext j i
    rw [Function.comp_apply]
    simp [drop, Fin.tail, Matrix.col, ← add_assoc, add_right_comm]
  simp only [hankelDeterminantalIdeal_eq_minorsIdeal, Matrix.range_mulVecLin]
  rw [Fin.range_fin_succ, Submodule.span_insert, sup_comm]
  rw [htail, Set.range_comp, ← Submodule.map_span]
  exact (Submodule.minorsIdeal_sup_span_singleton_succ_le _ _ _).trans
    (Submodule.minorsIdeal_map_le _ _ _)

/-- The ideal sheaf defining the determinantal closed subscheme `D_m` of affine frequency space.
Its closed immersion is `(hankelDeterminantalIdealSheaf R L m).subschemeι`. -/
def hankelDeterminantalIdealSheaf : (Spec (.of (MvPolynomial (Fin L) R))).IdealSheafData :=
  ofIdealSpec (hankelDeterminantalIdeal R L m)

theorem hankelDeterminantalIdealSheaf_def : hankelDeterminantalIdealSheaf R L m =
    ofIdealSpec (hankelDeterminantalIdeal R L m) := (rfl)

/-- The determinantal closed immersion pulls back to the same model under coefficient change. -/
@[simp]
theorem comap_hankelDeterminantalIdealSheaf {T : Type u} [CommRing T] (φ : R →+* T) :
    (hankelDeterminantalIdealSheaf R L m).comap
        (Spec.map (CommRingCat.ofHom (MvPolynomial.map φ))) =
      hankelDeterminantalIdealSheaf T L m := by
  rw [hankelDeterminantalIdealSheaf_def, comap_ofIdealSpec, CommRingCat.hom_ofHom,
    map_hankelDeterminantalIdeal, hankelDeterminantalIdealSheaf_def]

/-- Scheme-theoretic nesting of the determinantal models. -/
theorem hankelDeterminantalIdealSheaf_antitone : Antitone (hankelDeterminantalIdealSheaf R L) := by
  intro i j hij
  rw [hankelDeterminantalIdealSheaf_def, hankelDeterminantalIdealSheaf_def, ofIdealSpec_le_iff]
  exact hankelDeterminantalIdeal_antitone R L hij

/-- A field-valued point factors through `D_m` exactly when its coordinates have Hankel rank
at most `m`. -/
theorem hankelDeterminantalIdealSheaf_le_ker_iff {K : Type u} [Field K]
    (φ : MvPolynomial (Fin L) R →+* K) :
    hankelDeterminantalIdealSheaf R L m ≤ (Spec.map (CommRingCat.ofHom φ)).ker ↔
      φ ∘ X ∈ hankelArc K L m := by
  rw [hankelDeterminantalIdealSheaf_def, ofIdealSpec, Ideal.ofIdealTop_le_ker_Spec_map_iff,
    CommRingCat.hom_ofHom]
  exact hankelDeterminantalIdeal_le_ker_iff_mem_hankelArc φ

/-- The underlying closed locus at an arbitrary prime is tested by Hankel rank over its
residue field. This applies also to nonclosed points. -/
theorem mem_support_hankelDeterminantalIdealSheaf_iff (p : PrimeSpectrum (MvPolynomial (Fin L) R)) :
    p ∈ ((hankelDeterminantalIdealSheaf R L m).support :
      Set (Spec (.of (MvPolynomial (Fin L) R)))) ↔
      algebraMap (MvPolynomial (Fin L) R) p.asIdeal.ResidueField ∘ X ∈
        hankelArc p.asIdeal.ResidueField L m := by
  rw [Function.comp_def, ← hankelDeterminantalIdeal_le_ker_iff_mem_hankelArc,
    Ideal.ker_algebraMap_residueField]
  simp only [hankelDeterminantalIdealSheaf_def, ofIdealSpec, coe_support_ofIdealTop,
    Spec_zeroLocus, ← Ideal.coe_comap,
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv)]
  exact PrimeSpectrum.mem_zeroLocus _ _

/-- At and beyond the ceiling of half the length, the determinantal scheme is the whole
frequency space. This includes every level past the length. -/
theorem hankelDeterminantalIdealSheaf_eq_bot (h : L ≤ 2 * m) :
    hankelDeterminantalIdealSheaf R L m = ⊥ := by
  simp [hankelDeterminantalIdealSheaf_def, ofIdealSpec, hankelDeterminantalIdeal_eq_bot h]

/-- The ideal sheaf of the reduced closed arc `A_i`. Negative levels give the empty scheme,
so that the first stratum is `A_0 ∖ A_(-1)`. -/
def reducedHankelArcIdealSheaf (i : ℤ) :
    (Spec (.of (MvPolynomial (Fin L) R))).IdealSheafData :=
  if i < 0 then ⊤ else (hankelDeterminantalIdealSheaf R L i.toNat).radical

/-- The negative stages are empty. -/
@[simp]
theorem reducedHankelArcIdealSheaf_of_neg {i : ℤ} (hi : i < 0) :
    reducedHankelArcIdealSheaf R L i = ⊤ := by
  simp [reducedHankelArcIdealSheaf, hi]

/-- At a natural level the reduced arc is the reduction of the determinantal model. -/
theorem reducedHankelArcIdealSheaf_natCast :
    reducedHankelArcIdealSheaf R L m = (hankelDeterminantalIdealSheaf R L m).radical := by
  simp [reducedHankelArcIdealSheaf]

/-- Reduction leaves the underlying closed arc unchanged. -/
@[simp]
theorem support_reducedHankelArcIdealSheaf :
    (reducedHankelArcIdealSheaf R L m).support = (hankelDeterminantalIdealSheaf R L m).support := by
  rw [reducedHankelArcIdealSheaf_natCast, support_radical]

instance (i : ℤ) : IsReduced (reducedHankelArcIdealSheaf R L i).subscheme := by
  rw [reducedHankelArcIdealSheaf]
  split
  · rw [← vanishingIdeal_bot]
    infer_instance
  · rw [← vanishingIdeal_support]
    infer_instance

/-- The inclusions of the reduced major arcs, expressed in the opposite order on their ideal
sheaves. Applying `Scheme.IdealSheafData.inclusion` gives the closed immersions. -/
theorem reducedHankelArcIdealSheaf_antitone : Antitone (reducedHankelArcIdealSheaf R L) := by
  intro i j hij
  by_cases hi : i < 0
  · rw [reducedHankelArcIdealSheaf_of_neg R L hi]
    exact le_top
  have hj : ¬j < 0 := by omega
  simp only [reducedHankelArcIdealSheaf, ite_eq_right hi, ite_eq_right hj,
    ← vanishingIdeal_support]
  exact vanishingIdeal_antimono (support_antitone (hankelDeterminantalIdealSheaf_antitone R L
    (Int.toNat_le_toNat hij)))

/-- A field-valued point factors through the reduced arc precisely under the same rank test
as for the determinantal scheme. -/
theorem reducedHankelArcIdealSheaf_le_ker_iff {K : Type u} [Field K]
    (φ : MvPolynomial (Fin L) R →+* K) :
    reducedHankelArcIdealSheaf R L m ≤ (Spec.map (CommRingCat.ofHom φ)).ker ↔
      φ ∘ X ∈ hankelArc K L m := by
  rw [← hankelDeterminantalIdealSheaf_le_ker_iff, reducedHankelArcIdealSheaf_natCast]
  refine ⟨fun h ↦ (le_radical _).trans h, fun h ↦ ?_⟩
  rw [← vanishingIdeal_support]
  exact vanishingIdeal_le_ker_of_range_subset _ (Set.Subset.trans
    (Scheme.Hom.range_subset_ker_support _) (support_antitone h))

variable (K : Type u) [Field K]

/-- The exact automatic-full threshold for the reduced closed schemes. -/
theorem reducedHankelArcIdealSheaf_eq_bot_iff :
    reducedHankelArcIdealSheaf K L m = ⊥ ↔ L ≤ 2 * m := by
  constructor
  · intro h
    rw [← hankelArc_eq_univ_iff (K := K)]
    refine Set.eq_univ_of_forall fun b ↦ ?_
    have hb := (reducedHankelArcIdealSheaf_le_ker_iff K L m (eval b)).mp (h ▸ bot_le)
    simpa [Function.comp_def] using hb
  · intro h
    rw [reducedHankelArcIdealSheaf_natCast, hankelDeterminantalIdealSheaf_eq_bot K L m h,
      radical_bot, Scheme.nilradical_eq_bot]

/-- Over a reduced base the reduced zeroth arc is the origin. -/
@[simp]
theorem reducedHankelArcIdealSheaf_zero [_root_.IsReduced R] :
    reducedHankelArcIdealSheaf R L 0 = ofIdealSpec (idealOfVars (Fin L) R) := by
  rw [← Nat.cast_zero (R := ℤ), reducedHankelArcIdealSheaf_natCast,
    hankelDeterminantalIdealSheaf_def, hankelDeterminantalIdeal_zero]
  rw [← isReduced_subscheme_iff_radical_eq, Ideal.isReduced_ofIdealSpec_subscheme_iff,
    ← ker_constantCoeff, RingHom.ker_eq_comap_bot]
  exact Ideal.isRadical_bot.comap _

/-! ## The exact strata and the minor arcs -/

/-- The underlying closed subsets of frequency space form an increasing filtration. -/
theorem support_hankelDeterminantalIdealSheaf_mono :
    Monotone fun n ↦ ((hankelDeterminantalIdealSheaf R L n).support :
      Set (Spec (.of (MvPolynomial (Fin L) R)))) :=
  fun _ _ h ↦ support_antitone (hankelDeterminantalIdealSheaf_antitone R L h)

/-- The locally closed stratum of frequencies first appearing at level `m`. -/
def hankelArcStratum : Set (Spec (.of (MvPolynomial (Fin L) R))) :=
  disjointed (fun n ↦ ((hankelDeterminantalIdealSheaf R L n).support : Set _)) m

/-- A frequency belongs to the exact stratum if it belongs to this arc and no earlier one. -/
theorem mem_hankelArcStratum_iff {p : Spec (.of (MvPolynomial (Fin L) R))} :
    p ∈ hankelArcStratum R L m ↔ p ∈ (hankelDeterminantalIdealSheaf R L m).support ∧
      ∀ j < m, p ∉ (hankelDeterminantalIdealSheaf R L j).support := by
  simp [hankelArcStratum, disjointed_eq_inter_compl]

/-- Each stratum is the difference of successive reduced arcs, including level zero. -/
theorem hankelArcStratum_eq_sdiff : hankelArcStratum R L m =
    ((reducedHankelArcIdealSheaf R L m).support : Set _) \
      (reducedHankelArcIdealSheaf R L (m - 1 : ℤ)).support := by
  cases m with
  | zero =>
    rw [support_reducedHankelArcIdealSheaf, reducedHankelArcIdealSheaf_of_neg R L (by decide)]
    simp [hankelArcStratum]
  | succ m =>
    rw [Nat.cast_succ, add_sub_cancel_right, support_reducedHankelArcIdealSheaf,
      ← Nat.cast_succ, support_reducedHankelArcIdealSheaf]
    exact (support_hankelDeterminantalIdealSheaf_mono R L).disjointed_add_one m

/-- Each piece of the filtration is locally closed in affine frequency space. -/
theorem isLocallyClosed_hankelArcStratum : IsLocallyClosed (hankelArcStratum R L m) := by
  rw [hankelArcStratum_eq_sdiff, Set.sdiff_eq]
  exact (reducedHankelArcIdealSheaf R L m).support.isClosed.isLocallyClosed.inter
    (reducedHankelArcIdealSheaf R L (m - 1 : ℤ)).support.isClosed.isOpen_compl.isLocallyClosed

open scoped Function in
/-- Distinct levels have disjoint exact strata. -/
theorem pairwise_disjoint_hankelArcStratum :
    Pairwise (Disjoint on hankelArcStratum R L) :=
  disjoint_disjointed (fun n ↦ ((hankelDeterminantalIdealSheaf R L n).support :
    Set (Spec (.of (MvPolynomial (Fin L) R)))))

/-- **Finite stratification of the minor arcs.** The complement of the major arc at level `d`
is the disjoint union of the strata at levels `d + 1` through `⌈L / 2⌉`. The union is empty
when `d` has already reached the full stage. -/
theorem biUnion_hankelArcStratum_eq_compl (d : ℕ) :
    ⋃ n ∈ Finset.Ioc d ((L + 1) / 2), hankelArcStratum R L n =
      ((reducedHankelArcIdealSheaf R L d).support : Set _)ᶜ := by
  rw [support_reducedHankelArcIdealSheaf]
  rcases le_or_gt d ((L + 1) / 2) with hd | hd
  · unfold hankelArcStratum
    rw [biUnion_Ioc_disjointed_of_monotone (support_hankelDeterminantalIdealSheaf_mono R L) hd,
      hankelDeterminantalIdealSheaf_eq_bot R L _ (by omega)]
    simp [Set.sdiff_eq]
  · simp [Finset.Ioc_eq_empty_of_le hd.le, hankelDeterminantalIdealSheaf_eq_bot R L d (by omega)]

/-- At length nine the frequency supported at the fifth coefficient misses the fourth arc. -/
example :
    ¬ reducedHankelArcIdealSheaf K 9 4 ≤
      (Spec.map (CommRingCat.ofHom (eval (Pi.single (4 : Fin 9) (1 : K))))).ker := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := 4), reducedHankelArcIdealSheaf_le_ker_iff]
  simpa [Function.comp_def] using pi_single_notMem_hankelArc (K := K) (L := 9) (m := 4) (by decide)

end TauCeti
