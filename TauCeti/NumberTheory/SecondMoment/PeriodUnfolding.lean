/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.RealAndFinitePoints
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.SplitChar
public import TauCeti.NumberTheory.SecondMoment.RealHomeomorph
public import TauCeti.NumberTheory.SecondMoment.StdPrincipalLevel
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Approximation

/-!
# Class-by-class unfolding of integrals over the Bessel quotient

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`) with `ϱ` hyperbolic
planes, definite index set `κ` with distinguished element `k₀`, prime `N`, level primes `p₀, p₁`,
and free level `K_X = S.level`, together with a framed hermitian space `V` carrying a standardly
indexed odd-length grading `Y` of norm `N` (`Y.indexEquiv = (gradedSplitEquiv κ ϱ).symm`) and a
finite adelic point `η` of `U(X₀)(𝔸_f)` for which `S.finiteEquiv` identifies the standard
principal level `J = S.stdPrincipalLevel` with the lattice-basis principal level
`K(M) = S.principalLevel`.

When `K_X = ι⁻¹(K(M))`, the double coset space `[R] / J'`, where `[R] = R(E) \ R(𝔸)` is the
adelic Bessel quotient of `Y` and `J' = R(𝔸_f) ∩ J`, decomposes as the disjoint union over the
classes `c : S.Classes` of the real quotients `U_c(M) \ R_∞`:

* `S.classPoint` lifts `(ι(η))⁻¹ h_c` back to a finite point of `R_f = V.besselFinite Y`, equal to
  the finite part of the Levi section at `c.out * η⁻¹`; `S.classSection` embeds `R_∞` into `R(𝔸)`
  as `s ↦ (s, h_c)`.
* Every element of `R(𝔸)` is moved by `R(E)` into `R_∞ × h_c J` for some class `c`
  (`exists_besselRationalPoints_mul_mem_coset`), by strong approximation for the unipotent Bessel
  group `besselU` (`TauCeti.exists_besselU_mem_conj_level`).
* An element of `R(E)` moving a point of `R_∞ × h_d J` into `R_∞ × h_c J` forces `c = d` and lies
  in the rational unipotent subgroup `U_c(M) = S.classUnipotent k₀ c`
  (`eq_and_exists_classUnipotent_of_mem_coset`), proved via the lattice-basis class separation
  lemma `eq_and_mem_classUnipotent_of_besselS`.
* Consequently, given measurable cutoffs `β_c` on `∏_v G₁` for the action of `U_c(M)` via
  `S.ratToInf Φ`, the sum over `c` of `S.classWeight` (which is `β_c(r_∞)` on `R_∞ × h_c J` and
  `0` elsewhere) is a measurable orbit cutoff for `R(E)` on `R(𝔸)`
  (`isOrbitCutoff_sum_classWeight`).
* Reducing each class term from `R(𝔸)` to `R_∞` via
  `FramedHermitianSpace.exists_integral_eq_smul_integral_besselInfinite` yields a nonzero real
  constant `volJ'` such that every measurable function `F` on `R(𝔸)` that is left `R(E)`-invariant,
  right `J'`-invariant, and integrable over `[R]` has `s ↦ (β_c s).toReal • F (s, h_c)` integrable
  on `R_∞` for every `c` and `∫_{[R]} F = volJ' • ∑ c, ∫_{R_∞} (β_c s).toReal • F (s, h_c)`
  (`exists_integral_besselCutoffMeasure_eq_sum`).

## Main definitions

* `TauCeti.SecondMoment.Filling.classPoint`: the finite point `h_c ∈ R_f` of a class `c`.
* `TauCeti.SecondMoment.Filling.classSection`: the embedding `s ↦ (s, h_c)` from `R_∞` to `R(𝔸)`.
* `TauCeti.SecondMoment.Filling.classUnipotentToBesselInfinite`: the homomorphism `u ↦ u_∞` from
  `U_c(M)` to `R_∞`.
* `TauCeti.SecondMoment.Filling.classWeight`: the class cutoff weight on `R(𝔸)`.

## Main results

* `TauCeti.SecondMoment.Filling.toLatticeBasis_mem_besselU_iff`,
  `TauCeti.SecondMoment.Filling.inclHFin_mem_besselH`,
  `TauCeti.SecondMoment.Filling.mem_principalLevel_of_besselU_mul`,
  `TauCeti.SecondMoment.Filling.eq_and_mem_classUnipotent_of_besselS`: lattice-basis Bessel
  structure and class separation.
* `TauCeti.SecondMoment.Filling.exists_besselRationalPoints_mul_mem_coset`,
  `TauCeti.SecondMoment.Filling.eq_and_exists_classUnipotent_of_mem_coset`: covering and
  disjointness of the class cosets `R_∞ × h_c J` under `R(E)`.
* `TauCeti.SecondMoment.Filling.isOrbitCutoff_sum_classWeight`: the sum of the class weights is
  an orbit cutoff for `R(E)` on `R(𝔸)`.
* `TauCeti.SecondMoment.Filling.exists_integral_besselCutoffMeasure_eq_sum`: the class-by-class
  unfolding formula for integrals over `[R]`.

## References

* Adapted from `New.Filling.eq_and_mem_classUnipotent_of_besselS` in
  `grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean` and
  `New.Filling.Fits.classPoint_eq_inclXFin`, `New.Filling.Fits.classPoint_mem_besselFin`,
  `New.Filling.Fits.inv_classPoint_mul_mem_iff`, `New.Filling.Fits.classSection`,
  `New.Filling.Fits.classUnipotentToReal`, `New.Filling.Fits.exists_ratEquiv_mul_classPoint`,
  `New.Filling.Fits.exists_ratBessel_mul_mem_coset`,
  `New.Filling.Fits.eq_and_exists_classUnipotent_of_mem_coset`, `New.Filling.Fits.classWeight`,
  `New.Filling.Fits.measurable_classWeight`, `New.Filling.Fits.isCutoff_sum_classWeight`, and
  `New.Filling.Fits.exists_integral_besselMeasure_eq_sum` in
  `grh/src/New/Spanning/Unfolding/SeriesPeriod.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix MeasureTheory Measure NumberField NumberField.IsCMField Subgroup
open scoped ENNReal NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### Lattice-basis Bessel subgroups and class separation -/

/-- The change of basis `S.toLatticeBasis k₀` preserves the unipotent Bessel subgroup `besselU`,
because `besselLatticeBasis` is block upper triangular for `splitLevel`. -/
theorem toLatticeBasis_mem_besselU_iff (k₀ : κ)
    {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])))} :
    S.toLatticeBasis k₀ g ∈ besselU ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) ↔
      g ∈ besselU ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])) := by
  have hb := besselLatticeBasis_mem_blockTriangularGroup (κ := κ) (k₀ := k₀) ϱ S.π
  simp only [mem_besselU, ← mem_unitriangularSubgroup, coe_toLatticeBasis]
  refine ⟨fun h ↦ ?_, fun h ↦ conj_mem_unitriangularSubgroup hb h⟩
  have h' := conj_mem_unitriangularSubgroup (inv_mem hb) h
  simpa [mul_assoc] using h'

/-- The image of `U(X₀)(𝔸_f)` under `S.inclHFin k₀` lies in `besselH` of the lattice-basis unitary
group: `besselLatticeBasis` fixes `e_a`, `z`, and `e*_a`. -/
theorem inclHFin_mem_besselH (k₀ : κ) (h : finiteAdelicUnitaryGroup E κ) :
    S.inclHFin k₀ h ∈ besselH ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
  rw [besselH, mem_floorFixingSubgroup]
  intro i j hj
  have hfix : ∀ l : BesselIndex ϱ κ, besselFloor l < ϱ + 1 →
      ((besselLatticeBasis κ k₀ ϱ S.π : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *ᵥ Pi.single l 1 = Pi.single l 1 := by
    intro l hl
    funext m
    rw [Matrix.mulVec_single_one]
    rcases l with a | (x | ⟨⟩) | a
    · rcases m with b | (y | ⟨⟩) | b <;>
        simp [coe_besselLatticeBasis, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp only [besselFloor_x] at hl; omega
    · rcases m with b | (y | ⟨⟩) | b <;>
        simp [coe_besselLatticeBasis]
    · rcases m with b | (y | ⟨⟩) | b <;>
        simp [coe_besselLatticeBasis, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hfix_inv : ∀ l : BesselIndex ϱ κ, besselFloor l < ϱ + 1 →
      (((besselLatticeBasis κ k₀ ϱ S.π)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *ᵥ Pi.single l 1 = Pi.single l 1 := by
    intro l hl
    have hmul : (((besselLatticeBasis κ k₀ ϱ S.π)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        ((besselLatticeBasis κ k₀ ϱ S.π : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc _ = _ *ᵥ (_ *ᵥ Pi.single l 1) := by rw [hfix l hl]
      _ = (1 : Matrix _ _ 𝔸ᶠ[E]) *ᵥ Pi.single l 1 := by rw [Matrix.mulVec_mulVec, hmul]
      _ = Pi.single l 1 := Matrix.one_mulVec _
  have hsplit : ((splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv h) :
      GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *ᵥ
      Pi.single j 1 = Pi.single j 1 := by
    funext m
    rw [Matrix.mulVec_single_one]
    have hmj := (mem_floorFixingSubgroup ϱ _).1
      (splitInclusion_mem_floorFixingSubgroup (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv h)) m j hj
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using hmj
  have hcol : (((S.inclHFin k₀ h : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *ᵥ Pi.single j 1) i =
      (Pi.single (M := fun _ ↦ 𝔸ᶠ[E]) j 1) i := by
    rw [coe_inclHFin, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hfix j hj, hsplit, hfix_inv j hj]
  rw [Matrix.mulVec_single_one] at hcol
  exact hcol.trans (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])

/-- If `u * h ∈ S.principalLevel k₀` with `u ∈ besselU` and `h ∈ besselH` in the lattice-basis
unitary group, then `h ∈ S.principalLevel k₀`. -/
theorem mem_principalLevel_of_besselU_mul {k₀ : κ} {u h : S.latticeUnitaryGroup k₀}
    (hu : u ∈ besselU ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])))
    (hh : h ∈ besselH ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])))
    (huh : u * h ∈ S.principalLevel k₀) : h ∈ S.principalLevel k₀ := by
  obtain ⟨hint, hval⟩ := S.mem_principalLevel_iff_entries.1 huh
  rw [S.mem_principalLevel_iff_entries]
  refine ⟨fun a b ↦ ?_, fun i w hw a b ↦ ?_⟩
  · rcases apply_eq_or_of_mem_besselH hu hh a b with e | e <;> rw [e]
    · exact hint a b
    · by_cases hab : a = b <;> simp [Matrix.one_apply, hab, zero_mem, one_mem]
  · rcases apply_eq_or_of_mem_besselH hu hh a b with e | e <;> rw [e]
    · exact hval i w hw a b
    · simp

/-- Factoring an element of `besselS` over `E` as `u * splitInclusion ϱ N a` with `u ∈ besselU`
and `a ∈ U(κ)(E)`. -/
private theorem exists_mem_besselU_mul_splitInclusion_rat
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ besselS ϱ (middleGram (κ := κ) (S.N : E))) :
    ∃ u ∈ besselU ϱ (middleGram (κ := κ) (S.N : E)), ∃ a : unitaryGroup κ E,
      γ = u * splitInclusion ϱ (S.N : E) a := by
  let e := (splitGramGrading κ ϱ (S.N : E)).unitaryGroupEquiv
  have hγ' : e γ ∈ gradedBesselGroup κ (2 * ϱ + 1) (S.N : E) :=
    splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff.2 hγ
  let a : unitaryGroup κ E := gradedBesselProj κ (2 * ϱ + 1) (S.N : E) ⟨e γ, hγ'⟩
  have hu' : e γ * (gradedInclusion κ (2 * ϱ + 1) (S.N : E) a)⁻¹ ∈
      gradedUnipotent κ (2 * ϱ + 1) (S.N : E) :=
    mul_inv_gradedInclusion_mem_gradedUnipotent
      (isRegular_iff_ne_zero.2 (Nat.cast_ne_zero.2 S.prime_N.ne_zero)).left ⟨e γ, hγ'⟩
  refine ⟨γ * (splitInclusion ϱ (S.N : E) a)⁻¹, ?_, a, (inv_mul_cancel_right _ _).symm⟩
  have h_eq : e.symm (e γ * (gradedInclusion κ (2 * ϱ + 1) (S.N : E) a)⁻¹) =
      γ * (splitInclusion ϱ (S.N : E) a)⁻¹ := by
    rw [map_mul, map_inv, MulEquiv.symm_apply_apply,
      ← splitGramGrading_unitaryGroupEquiv_splitInclusion, MulEquiv.symm_apply_apply]
  rw [← h_eq]
  exact splitGramGrading_unitaryGroupEquiv_symm_mem_besselU_iff.2 hu'

/-- `S.ratToFin k₀` carries `besselU` over `E` into `besselU` in the lattice-basis unitary group. -/
private theorem ratToFin_mem_besselU (k₀ : κ)
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ besselU ϱ (middleGram (κ := κ) (S.N : E))) :
    S.ratToFin k₀ u ∈ besselU ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
  have hb := besselLatticeBasis_mem_blockTriangularGroup (κ := κ) (k₀ := k₀) ϱ S.π
  rw [mem_besselU, ← mem_unitriangularSubgroup, coe_ratToFin]
  refine conj_mem_unitriangularSubgroup hb (mem_unitriangularSubgroup _ |>.2 ?_)
  rw [GeneralLinearGroup.val_map_apply]
  exact ((mem_besselU ϱ _).1 hu).map (algebraMap E 𝔸ᶠ[E])

/-- `S.ratToFin k₀` carries `splitInclusion ϱ N a` to `S.inclHFin k₀` of the finite rational
embedding of `a` in the standard space `I_κ`. -/
private theorem ratToFin_splitInclusion (k₀ : κ) (a : unitaryGroup κ E) :
    S.ratToFin k₀ (splitInclusion ϱ (S.N : E) a) =
      S.inclHFin k₀ ((FramedHermitianSpace.standard E κ).finiteRationalEmbedding
        ((unitaryEquivOfEq (by
          rw [FramedHermitianSpace.gram_standard]; exact unitaryGroupOf_one)).symm a)) := by
  apply Subtype.ext
  simp only [coe_ratToFin, coe_inclHFin]
  congr 2
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | (i | ⟨⟩) | i <;> rcases j with j | (j | ⟨⟩) | j
  all_goals first
    | (by_cases h : i = j <;> simp [coe_splitInclusion, GeneralLinearGroup.map_apply, h])
    | simp [coe_splitInclusion, GeneralLinearGroup.map_apply]

/-- **Class separation in the lattice basis.** Assume `ι⁻¹(K(M)) ≤ K_X`. If a rational element `γ`
of `besselS` satisfies `h_c⁻¹ γ h_d ∈ K(M)`, then `c = d` and `γ ∈ U_c(M)`. -/
theorem eq_and_mem_classUnipotent_of_besselS {k₀ : κ}
    (hlevel : (S.principalLevel k₀).comap (S.inclHFin k₀) ≤ S.level)
    {c d : S.Classes} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ besselS ϱ (middleGram (κ := κ) (S.N : E)))
    (hγ_level : S.translateByClassReps k₀ c d γ ∈ S.principalLevel k₀) :
    c = d ∧ γ ∈ S.classUnipotent k₀ c := by
  obtain ⟨u, hu, a, rfl⟩ := S.exists_mem_besselU_mul_splitInclusion_rat hγ
  let e : unitaryGroupOf (FramedHermitianSpace.standard E κ).gram ≃* unitaryGroup κ E :=
    unitaryEquivOfEq (by rw [FramedHermitianSpace.gram_standard]; exact unitaryGroupOf_one)
  let a' := e.symm a
  have hsplit : S.translateByClassReps k₀ c d (u * splitInclusion ϱ (S.N : E) a) =
      S.translateByClassReps k₀ c c u *
        S.inclHFin k₀ ((Quotient.out c)⁻¹ *
          (FramedHermitianSpace.standard E κ).finiteRationalEmbedding a' * Quotient.out d) := by
    simp only [translateByClassReps_def, classRep_def, map_mul, map_inv,
      S.ratToFin_splitInclusion k₀ a, a', e, mul_assoc, mul_inv_cancel_left]
  have hu_lat : S.translateByClassReps k₀ c c u ∈
      besselU ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
    have hc_S : S.classRep k₀ c ∈ besselS ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) :=
      S.classRep_def k₀ c ▸ besselH_le_besselS (S.inclHFin_mem_besselH k₀ (Quotient.out c))
    simpa [translateByClassReps_def, mul_assoc] using
      conj_mem_besselU_of_mem_besselS (inv_mem hc_S) (S.ratToFin_mem_besselU k₀ hu)
  have ha_level : (Quotient.out c)⁻¹ *
      (FramedHermitianSpace.standard E κ).finiteRationalEmbedding a' * Quotient.out d ∈ S.level :=
    hlevel (S.mem_principalLevel_of_besselU_mul hu_lat (S.inclHFin_mem_besselH k₀ _)
      (hsplit ▸ hγ_level))
  have ha'_mem : (FramedHermitianSpace.standard E κ).finiteRationalEmbedding a' ∈
      (FramedHermitianSpace.standard E κ).finiteRationalPoints :=
    (FramedHermitianSpace.standard E κ).finiteRationalPoints_def ▸ ⟨a', rfl⟩
  have hcd : c = d := by
    rw [← Quotient.out_eq c, ← Quotient.out_eq d]
    exact Quotient.sound (DoubleCoset.rel_iff.2 ⟨_, inv_mem ha'_mem, _, ha_level, by group⟩)
  subst hcd
  have hm : (FramedHermitianSpace.standard E κ).finiteRationalEmbedding a' ∈
      mackeySubgroup (Quotient.out c) S.level
        (FramedHermitianSpace.standard E κ).finiteRationalPoints :=
    mem_mackeySubgroup_iff.2 ⟨ha'_mem, by simpa [mul_assoc] using ha_level⟩
  rw [S.free (Quotient.out c), Subgroup.mem_bot] at hm
  have ha_eq : a = 1 := by
    simpa [a'] using congrArg e <|
      (FramedHermitianSpace.standard E κ).finiteRationalEmbedding_injective
        (hm.trans (map_one _).symm)
  subst ha_eq
  exact ⟨rfl, S.mem_classUnipotent_iff.2 ⟨by simpa using hu, by simpa using hγ_level⟩⟩

/-! ### Class points, sections, and the quotient `[R] / J'` -/

section Fits

variable {ε : BesselIndex ϱ κ → ℤˣ} (k₀ : κ) (V : FramedHermitianSpace E ε) {c₀ : E}
  (Y : V.gram.Grading κ (2 * ϱ + 1) (S.N : E) c₀)
  (hY : Y.indexEquiv = (gradedSplitEquiv κ ϱ).symm)
  (η : finiteAdelicUnitaryGroup E κ)

/-- The finite point `h_c ∈ G_f` representing the class `c : S.Classes` in the orthonormal basis
of `V`: the preimage of `(S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c` under `S.finiteEquiv`. -/
def classPoint (c : S.Classes) : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ) :=
  (S.finiteEquiv k₀ V (Y.eq_splitGram hY) η).symm ((S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c)

/-- Unfolding lemma for `classPoint`. -/
theorem classPoint_def (c : S.Classes) :
    S.classPoint k₀ V Y hY η c =
      (S.finiteEquiv k₀ V (Y.eq_splitGram hY) η).symm ((S.inclHFin k₀ η)⁻¹ * S.classRep k₀ c) :=
  (rfl)

/-- For a standardly indexed grading `Y`, `S.finiteEquiv` agrees with `V.finiteSplitCoords Y`
followed by `S.toLatticeBasis k₀` and conjugation by `(S.inclHFin k₀ η)⁻¹`. -/
theorem finiteEquiv_eq_conj_toLatticeBasis_finiteSplitCoords
    (g : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) :
    S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g =
      (S.inclHFin k₀ η)⁻¹ *
        S.toLatticeBasis k₀
          (MulEquiv.subgroupCongr (congrArg unitaryGroupOf (by rw [map_natCast]))
            (V.finiteSplitCoords Y (adelicUnitaryGroup.ofFinite E ε g))) *
        S.inclHFin k₀ η := by
  have hmid : ((MulEquiv.subgroupCongr (congrArg unitaryGroupOf (by rw [map_natCast]))
        (V.finiteSplitCoords Y (adelicUnitaryGroup.ofFinite E ε g)) :
        unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])))) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      V.frame.2 * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * V.frame.2⁻¹ := by
    apply Units.ext
    ext i j
    simp only [MulEquiv.subgroupCongr_apply, V.finiteSplitCoords_apply,
      Matrix.Grading.coe_unitaryGroupEquiv_symm, splitGramGrading_indexEquiv,
      V.coe_finiteGradedCoords, hY, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id,
      adelicUnitaryGroup.coe_ofFinite]
  apply Subtype.ext
  simp only [coe_finiteEquiv, Subgroup.coe_mul, Subgroup.coe_inv, coe_toLatticeBasis, hmid]

/-- `S.finiteEquiv` carries the finite part of the Levi section `V.besselLeviSection Y` at `a` to
`(S.inclHFin k₀ η)⁻¹ * S.inclHFin k₀ a * S.inclHFin k₀ η`. -/
theorem finiteEquiv_finitePart_besselLeviSection (a : finiteAdelicUnitaryGroup E κ) :
    S.finiteEquiv k₀ V (Y.eq_splitGram hY) η
        (adelicUnitaryGroup.finitePart E ε
          (V.besselLeviSection Y (adelicUnitaryGroup.ofFinite E 1 a))) =
      (S.inclHFin k₀ η)⁻¹ * S.inclHFin k₀ a * S.inclHFin k₀ η := by
  have hfin : V.finiteSplitCoords Y
      (adelicUnitaryGroup.ofFinite E ε (adelicUnitaryGroup.finitePart E ε
        (V.besselLeviSection Y (adelicUnitaryGroup.ofFinite E 1 a)))) =
      splitInclusion ϱ (algebraMap E 𝔸ᶠ[E] (S.N : E)) (unitaryEquivOfEq rfl a) := by
    have h1 := V.finiteSplitCoords_besselLeviSection Y (adelicUnitaryGroup.ofFinite E 1 a)
    rw [adelicUnitaryGroup.finitePart_ofFinite] at h1
    rw [V.finiteSplitCoords_apply, V.finiteGradedCoords_ofFinite_finitePart,
      ← V.finiteSplitCoords_apply]
    exact h1
  rw [S.finiteEquiv_eq_conj_toLatticeBasis_finiteSplitCoords k₀ V Y hY η, hfin]
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_toLatticeBasis, coe_inclHFin,
    MulEquiv.subgroupCongr_apply]
  congr 2
  apply Units.ext
  ext i j
  simp [coe_splitInclusion, coe_unitaryEquivOfEq]

/-- The class point `h_c = S.classPoint c` is the finite part of the Levi section at
`c.out * η⁻¹`. -/
theorem classPoint_eq_finitePart_besselLeviSection (c : S.Classes) :
    S.classPoint k₀ V Y hY η c =
      adelicUnitaryGroup.finitePart E ε
        (V.besselLeviSection Y (adelicUnitaryGroup.ofFinite E 1 (Quotient.out c * η⁻¹))) := by
  rw [classPoint_def, MulEquiv.symm_apply_eq,
    S.finiteEquiv_finitePart_besselLeviSection k₀ V Y hY η, classRep_def, map_mul, map_inv]
  simp [mul_assoc]

/-- The class point `h_c` lies in `R_f = V.besselFinite Y`. -/
theorem classPoint_mem_besselFinite (c : S.Classes) :
    S.classPoint k₀ V Y hY η c ∈ V.besselFinite Y := by
  rw [S.classPoint_eq_finitePart_besselLeviSection k₀ V Y hY η c]
  exact ((V.mem_besselGroup_iff_infinitePart_finitePart Y).1
    (V.besselLeviSection_mem_besselGroup Y _)).2

/-- Under the fitting level condition `hstd`, a finite point `t` lies in `h_c J` iff
`S.inclHFin k₀ η * S.finiteEquiv t` lies in `S.classRep k₀ c * K(M)`. -/
theorem inv_classPoint_mul_mem_stdPrincipalLevel_iff
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel ↔
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀)
    (c : S.Classes) (t : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) :
    (S.classPoint k₀ V Y hY η c)⁻¹ * t ∈ S.stdPrincipalLevel ↔
      (S.classRep k₀ c)⁻¹ * (S.inclHFin k₀ η * S.finiteEquiv k₀ V (Y.eq_splitGram hY) η t) ∈
        S.principalLevel k₀ := by
  rw [hstd, map_mul, map_inv, classPoint_def, MulEquiv.apply_symm_apply, _root_.mul_inv_rev,
    inv_inv, mul_assoc]

/-- For a rational element `γ` of the split unitary group, `S.ratEquiv γ` lies in `R(𝔸)` iff
`γ ∈ besselS`. -/
theorem ratEquiv_mem_besselGroup_iff
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    (S.ratEquiv V (Y.eq_splitGram hY) γ : adelicUnitaryGroup E ε) ∈ V.besselGroup Y ↔
      γ ∈ besselS ϱ (middleGram (κ := κ) (S.N : E)) := by
  rw [coe_ratEquiv, V.rationalEmbedding_mem_besselGroup_iff Y,
    ← splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff]
  have h_eq : Y.unitaryGroupEquiv
      (MulEquiv.subgroupCongr (congrArg unitaryGroupOf (Y.eq_splitGram hY).symm) γ) =
      (splitGramGrading κ ϱ (S.N : E)).unitaryGroupEquiv γ := by
    ext i j
    simp [Matrix.Grading.coe_unitaryGroupEquiv, hY]
  rw [h_eq]

/-- For a rational element `u ∈ besselU`, `S.ratEquiv u` lies in `V.besselGroup Y`. -/
theorem ratEquiv_mem_besselGroup_of_mem_besselU
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ besselU ϱ (middleGram (κ := κ) (S.N : E))) :
    (S.ratEquiv V (Y.eq_splitGram hY) u : adelicUnitaryGroup E ε) ∈ V.besselGroup Y :=
  (S.ratEquiv_mem_besselGroup_iff V Y hY).2 (besselU_le_partialUnitriangularSubgroup _ hu)

/-- The point `(s, h_c)` of `R(𝔸)` attached to a class `c` and a real point `s ∈ R_∞`. -/
def classSection (c : S.Classes) (s : V.besselInfinite Y) : V.besselGroup Y :=
  V.besselProdEquiv Y (s, ⟨S.classPoint k₀ V Y hY η c, S.classPoint_mem_besselFinite k₀ V Y hY η c⟩)

/-- Unfolding lemma for `classSection`. -/
theorem classSection_def (c : S.Classes) (s : V.besselInfinite Y) :
    S.classSection k₀ V Y hY η c s =
      V.besselProdEquiv Y
        (s, ⟨S.classPoint k₀ V Y hY η c, S.classPoint_mem_besselFinite k₀ V Y hY η c⟩) :=
  (rfl)

/-- The homomorphism `u ↦ u_∞` from `U_c(M) = S.classUnipotent k₀ c` to
`R_∞ = V.besselInfinite Y`. -/
def classUnipotentToBesselInfinite (c : S.Classes) :
    S.classUnipotent k₀ c →* V.besselInfinite Y where
  toFun u :=
    ⟨adelicUnitaryGroup.infinitePart E ε (S.ratEquiv V (Y.eq_splitGram hY) u.val),
      ((V.mem_besselGroup_iff_infinitePart_finitePart Y).1
        (S.ratEquiv_mem_besselGroup_of_mem_besselU V Y hY
          (S.mem_classUnipotent_iff.1 u.property).1)).1⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp)

/-- On rational points read through `S.ratEquiv`, `S.finiteEquiv` agrees with `S.ratToFin k₀`
conjugated by `(S.inclHFin k₀ η)⁻¹`. -/
private theorem finiteEquiv_finitePart_ratEquiv
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.finiteEquiv k₀ V (Y.eq_splitGram hY) η
        (adelicUnitaryGroup.finitePart E ε (S.ratEquiv V (Y.eq_splitGram hY) γ)) =
      (S.inclHFin k₀ η)⁻¹ * S.ratToFin k₀ γ * S.inclHFin k₀ η := by
  rw [coe_ratEquiv, FramedHermitianSpace.finitePart_rationalEmbedding,
    S.finiteEquiv_finiteRationalEmbedding]
  congr 2

/-- An element `u ∈ U_c(M)` moves `(s, h_c)` to `(u_∞ s, h_c)` up to a right factor in `R_f ∩ J`. -/
theorem exists_ratEquiv_mul_classSection
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel ↔
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀)
    {c : S.Classes} (u : S.classUnipotent k₀ c) :
    ∃ k : V.besselFinite Y,
      (k : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) ∈ S.stdPrincipalLevel ∧
      ∀ s : V.besselInfinite Y,
        (S.ratEquiv V (Y.eq_splitGram hY) u.val : adelicUnitaryGroup E ε) *
            (S.classSection k₀ V Y hY η c s : adelicUnitaryGroup E ε) =
          (S.classSection k₀ V Y hY η c
              (S.classUnipotentToBesselInfinite k₀ V Y hY c u * s) : adelicUnitaryGroup E ε) *
            adelicUnitaryGroup.ofFinite E ε k := by
  have hu_mem := S.ratEquiv_mem_besselGroup_of_mem_besselU V Y hY
    (S.mem_classUnipotent_iff.1 u.property).1
  have hu_fin : adelicUnitaryGroup.finitePart E ε (S.ratEquiv V (Y.eq_splitGram hY) u.val) ∈
      V.besselFinite Y :=
    ((V.mem_besselGroup_iff_infinitePart_finitePart Y).1 hu_mem).2
  have hc_fin : S.classPoint k₀ V Y hY η c ∈ V.besselFinite Y :=
    S.classPoint_mem_besselFinite k₀ V Y hY η c
  let k : V.besselFinite Y :=
    ⟨(S.classPoint k₀ V Y hY η c)⁻¹ *
        (adelicUnitaryGroup.finitePart E ε (S.ratEquiv V (Y.eq_splitGram hY) u.val) *
          S.classPoint k₀ V Y hY η c),
      mul_mem (inv_mem hc_fin) (mul_mem hu_fin hc_fin)⟩
  refine ⟨k, ?_, fun s ↦ ?_⟩
  · rw [S.inv_classPoint_mul_mem_stdPrincipalLevel_iff k₀ V Y hY η hstd, map_mul,
      S.finiteEquiv_finitePart_ratEquiv k₀ V Y hY η u.val, classPoint_def,
      MulEquiv.apply_symm_apply]
    simpa [translateByClassReps_def, mul_assoc] using (S.mem_classUnipotent_iff.1 u.property).2
  · apply (adelicUnitaryGroup.prodEquiv E ε).injective
    ext : 1
    · simp [classSection_def, classUnipotentToBesselInfinite, adelicUnitaryGroup.prodEquiv_apply]
    · simp [classSection_def, k, adelicUnitaryGroup.prodEquiv_apply, mul_assoc]

/-- The change of basis from finite split-form coordinates to `S.latticeUnitaryGroup k₀`. -/
private def splitToLatticeBasis :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (algebraMap E 𝔸ᶠ[E] (S.N : E)))) ≃*
      S.latticeUnitaryGroup k₀ :=
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf (by rw [map_natCast]))).trans
    (S.toLatticeBasis k₀)

private theorem inclHFin_mul_finiteEquiv_finitePart (g : adelicUnitaryGroup E ε) :
    S.inclHFin k₀ η * S.finiteEquiv k₀ V (Y.eq_splitGram hY) η
        (adelicUnitaryGroup.finitePart E ε g) =
      S.splitToLatticeBasis k₀ (V.finiteSplitCoords Y g) * S.inclHFin k₀ η := by
  rw [S.finiteEquiv_eq_conj_toLatticeBasis_finiteSplitCoords k₀ V Y hY η]
  have hfin_g : V.finiteSplitCoords Y
      (adelicUnitaryGroup.ofFinite E ε (adelicUnitaryGroup.finitePart E ε g)) =
      V.finiteSplitCoords Y g := by
    rw [V.finiteSplitCoords_apply, V.finiteGradedCoords_ofFinite_finitePart,
      ← V.finiteSplitCoords_apply]
  rw [hfin_g]
  simp [splitToLatticeBasis, mul_assoc]

private theorem splitToLatticeBasis_finiteSplitCoords_besselLeviSection
    (b : adelicUnitaryGroup E (1 : κ → ℤˣ)) :
    S.splitToLatticeBasis k₀ (V.finiteSplitCoords Y (V.besselLeviSection Y b)) =
      S.inclHFin k₀ (adelicUnitaryGroup.finitePart E 1 b) := by
  rw [V.finiteSplitCoords_besselLeviSection Y b]
  apply Subtype.ext
  simp only [splitToLatticeBasis, MulEquiv.trans_apply, coe_toLatticeBasis, coe_inclHFin,
    MulEquiv.subgroupCongr_apply]
  congr 2
  apply Units.ext
  ext i j
  simp [coe_splitInclusion, coe_unitaryEquivOfEq]

private theorem continuous_splitToLatticeBasis : Continuous (S.splitToLatticeBasis k₀) := by
  have h : (Subtype.val ∘ S.splitToLatticeBasis k₀) =
      fun x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (algebraMap E 𝔸ᶠ[E] (S.N : E)))) ↦
        (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ * x.val * besselLatticeBasis κ k₀ ϱ S.π :=
    funext fun x ↦ S.coe_toLatticeBasis k₀ _
  rw [continuous_induced_rng, h]
  exact (continuous_const.mul continuous_subtypeVal).mul continuous_const

private theorem splitToLatticeBasis_splitInclusion (g : finiteAdelicUnitaryGroup E κ) :
    S.splitToLatticeBasis k₀
        (splitInclusion ϱ (algebraMap E 𝔸ᶠ[E] (S.N : E)) (unitaryEquivOfEq rfl g)) =
      S.inclHFin k₀ g := by
  apply Subtype.ext
  simp only [splitToLatticeBasis, MulEquiv.trans_apply, coe_toLatticeBasis, coe_inclHFin,
    MulEquiv.subgroupCongr_apply]
  congr 2; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  simp [coe_splitInclusion, coe_unitaryEquivOfEq]

private theorem splitToLatticeBasis_finiteSplitCoords_ratEquiv_besselU
    (u : besselU ϱ (middleGram (κ := κ) (S.N : E))) :
    S.splitToLatticeBasis k₀ (V.finiteSplitCoords Y (S.ratEquiv V (Y.eq_splitGram hY) u.val⁻¹)) =
      (S.splitToLatticeBasis k₀ (besselU.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
        (map_middleGram (algebraMap E 𝔸ᶠ[E]) (S.N : E)) u).val)⁻¹ := by
  rw [← map_inv]
  congr 1
  apply Subtype.ext
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  have hrat : (V.finiteSplitCoords Y (S.ratEquiv V (Y.eq_splitGram hY) u.val⁻¹)).val.val =
      ((u.val⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))).val.val).map
        (algebraMap E 𝔸ᶠ[E]) := by
    rw [coe_ratEquiv, V.finiteSplitCoords_apply, Matrix.Grading.coe_unitaryGroupEquiv_symm,
      splitGramGrading_indexEquiv, V.coe_finiteGradedCoords_rationalEmbedding]
    refine Matrix.ext fun a b ↦ ?_
    simp [Matrix.Grading.coe_unitaryGroupEquiv, hY]
  have hinv : (((besselU.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
      (map_middleGram (algebraMap E 𝔸ᶠ[E]) (S.N : E)) u).val⁻¹ :
      unitaryGroupOf _).val.val) =
      ((u.val⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))).val.val).map
        (algebraMap E 𝔸ᶠ[E]) := by
    have h1 : (besselU.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
        (map_middleGram (algebraMap E 𝔸ᶠ[E]) (S.N : E)) u).val⁻¹ =
        (besselU.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
          (map_middleGram (algebraMap E 𝔸ᶠ[E]) (S.N : E)) u⁻¹).val := by
      rw [map_inv]; rfl
    rw [h1, besselU.val_map_apply]
    rfl
  exact congrFun₂ (hrat.trans hinv.symm) i j

/-- **Covering `[R]` by the class cosets `R_∞ × h_c J`.** Assume `K_X ≤ ι⁻¹(K(M))` and `hstd`.
Every point `r ∈ R(𝔸)` is moved by some rational point `γ ∈ R(E)` so that the finite part of
`γ * r` lies in `h_c J` for some class `c : S.Classes`. -/
theorem exists_besselRationalPoints_mul_mem_coset
    (hlevel : S.level ≤ (S.principalLevel k₀).comap (S.inclHFin k₀))
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel ↔
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀)
    (r : V.besselGroup Y) :
    ∃ γ ∈ V.besselRationalPoints Y, ∃ c : S.Classes,
      (S.classPoint k₀ V Y hY η c)⁻¹ * adelicUnitaryGroup.finitePart E ε (γ * r) ∈
        S.stdPrincipalLevel := by
  let a : adelicUnitaryGroup E (1 : κ → ℤˣ) := V.besselLevi Y r
  let n : adelicUnitaryGroup E ε := r.val * (V.besselLeviSection Y a)⁻¹
  have hn_besselU : V.finiteSplitCoords Y n ∈
      besselU ϱ (middleGram (κ := κ) (algebraMap E 𝔸ᶠ[E] (S.N : E))) :=
    ((V.mem_besselUnipotent_iff_splitCoords_mem_besselU Y).1
      (V.mul_inv_besselLeviSection_besselLevi_mem_besselUnipotent Y
        (Nat.cast_ne_zero.2 S.prime_N.ne_zero) r)).2
  let c : S.Classes := DoubleCoset.mk _ _ (adelicUnitaryGroup.finitePart E 1 a * η)
  obtain ⟨δf, hδf, kf, hkf, hdec⟩ := DoubleCoset.rel_iff.1 (Quotient.exact (Quotient.out_eq c))
  obtain ⟨δ, rfl⟩ := (FramedHermitianSpace.standard E κ).finiteRationalPoints_def ▸ hδf
  let y := splitInclusion ϱ (algebraMap E 𝔸ᶠ[E] (S.N : E))
    (unitaryEquivOfEq rfl (adelicUnitaryGroup.finitePart E 1 a * η))
  obtain ⟨u, hu_approx⟩ := exists_besselU_mem_conj_level
    (K := (S.principalLevel k₀).comap (S.splitToLatticeBasis k₀).toMonoidHom)
    (Nat.cast_ne_zero.2 S.prime_N.ne_zero) (by simp) ⟨V.finiteSplitCoords Y n, hn_besselU⟩ y
    ((S.isOpen_principalLevel k₀).preimage (S.continuous_splitToLatticeBasis k₀))
  let δ' := (FramedHermitianSpace.standard E κ).rationalEmbedding δ⁻¹
  have hu_rat : (S.ratEquiv V (Y.eq_splitGram hY) u.val⁻¹ : adelicUnitaryGroup E ε) ∈
      V.besselRationalPoints Y :=
    V.besselRationalPoints_def Y ▸ Subgroup.mem_inf.2
      ⟨(S.ratEquiv V (Y.eq_splitGram hY) u.val⁻¹).property,
        S.ratEquiv_mem_besselGroup_of_mem_besselU V Y hY (inv_mem u.property)⟩
  refine ⟨V.besselLeviSection Y δ' * S.ratEquiv V (Y.eq_splitGram hY) u.val⁻¹,
    mul_mem (V.besselLeviSection_mem_besselRationalPoints Y
      ((FramedHermitianSpace.standard E κ).rationalPoints_def ▸ ⟨δ⁻¹, rfl⟩)) hu_rat, c, ?_⟩
  rw [S.inv_classPoint_mul_mem_stdPrincipalLevel_iff k₀ V Y hY η hstd]
  have h_eq : (S.classRep k₀ c)⁻¹ * (S.inclHFin k₀ η *
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η
        (adelicUnitaryGroup.finitePart E ε
          (V.besselLeviSection Y δ' * S.ratEquiv V (Y.eq_splitGram hY) u.val⁻¹ * r.val))) =
      S.inclHFin k₀ kf * (S.splitToLatticeBasis k₀ (y⁻¹ * (V.finiteSplitCoords Y n)⁻¹ *
        (besselU.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
          (map_middleGram (algebraMap E 𝔸ᶠ[E]) (S.N : E)) u).val * y))⁻¹ := by
    rw [S.inclHFin_mul_finiteEquiv_finitePart k₀ V Y hY η,
      show r.val = n * V.besselLeviSection Y a from (inv_mul_cancel_right _ _).symm,
      map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      S.splitToLatticeBasis_finiteSplitCoords_besselLeviSection k₀ V Y,
      S.splitToLatticeBasis_finiteSplitCoords_besselLeviSection k₀ V Y,
      S.splitToLatticeBasis_finiteSplitCoords_ratEquiv_besselU k₀ V Y hY u]
    simp only [map_mul, map_inv, y, S.splitToLatticeBasis_splitInclusion k₀,
      FramedHermitianSpace.finitePart_rationalEmbedding, classRep_def, δ', mul_assoc]
    rw [← map_mul (S.inclHFin k₀), hdec]
    simp only [map_mul]; group
  exact h_eq ▸ mul_mem (hlevel hkf) (inv_mem hu_approx)

/-- **Disjointness of the class cosets `R_∞ × h_c J` under `R(E)`.** Assume `ι⁻¹(K(M)) ≤ K_X`
and `hstd`. If `g_f ∈ h_d J`, `γ ∈ R(E)`, and `(γ g)_f ∈ h_c J`, then `c = d` and `γ` is the
image under `S.ratEquiv` of some `u ∈ U_c(M)`. -/
theorem eq_and_exists_classUnipotent_of_mem_coset
    (hlevel : (S.principalLevel k₀).comap (S.inclHFin k₀) ≤ S.level)
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel ↔
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀)
    {c d : S.Classes} {g γ : adelicUnitaryGroup E ε}
    (hg : (S.classPoint k₀ V Y hY η d)⁻¹ * adelicUnitaryGroup.finitePart E ε g ∈
      S.stdPrincipalLevel)
    (hγ : γ ∈ V.besselRationalPoints Y)
    (hγg : (S.classPoint k₀ V Y hY η c)⁻¹ * adelicUnitaryGroup.finitePart E ε (γ * g) ∈
      S.stdPrincipalLevel) :
    c = d ∧ ∃ u : S.classUnipotent k₀ c,
      (S.ratEquiv V (Y.eq_splitGram hY) u.val : adelicUnitaryGroup E ε) = γ := by
  have hγ_rat : γ ∈ V.rationalPoints := V.besselRationalPoints_le_rationalPoints Y hγ
  have hγ_bessel : γ ∈ V.besselGroup Y := V.besselRationalPoints_le_besselGroup Y hγ
  let σ := (S.ratEquiv V (Y.eq_splitGram hY)).symm ⟨γ, hγ_rat⟩
  have hσ_eq : (S.ratEquiv V (Y.eq_splitGram hY) σ : adelicUnitaryGroup E ε) = γ := by
    simp [σ]
  have hσ_bes : σ ∈ besselS ϱ (middleGram (κ := κ) (S.N : E)) :=
    (S.ratEquiv_mem_besselGroup_iff V Y hY).1 (hσ_eq.symm ▸ hγ_bessel)
  have hσ_level : S.translateByClassReps k₀ c d σ ∈ S.principalLevel k₀ := by
    rw [S.inv_classPoint_mul_mem_stdPrincipalLevel_iff k₀ V Y hY η hstd] at hg hγg
    have hmul := mul_mem hγg (inv_mem hg)
    have hrat : S.finiteEquiv k₀ V (Y.eq_splitGram hY) η
        (adelicUnitaryGroup.finitePart E ε γ) =
        (S.inclHFin k₀ η)⁻¹ * S.ratToFin k₀ σ * S.inclHFin k₀ η := by
      rw [← hσ_eq, S.finiteEquiv_finitePart_ratEquiv k₀ V Y hY η σ]
    have hcalc : (S.classRep k₀ c)⁻¹ * (S.inclHFin k₀ η *
        S.finiteEquiv k₀ V (Y.eq_splitGram hY) η (adelicUnitaryGroup.finitePart E ε (γ * g))) *
        ((S.classRep k₀ d)⁻¹ * (S.inclHFin k₀ η *
          S.finiteEquiv k₀ V (Y.eq_splitGram hY) η (adelicUnitaryGroup.finitePart E ε g)))⁻¹ =
        S.translateByClassReps k₀ c d σ := by
      rw [map_mul, map_mul, hrat, translateByClassReps_def]
      group
    rwa [hcalc] at hmul
  obtain ⟨rfl, hσ_unip⟩ := S.eq_and_mem_classUnipotent_of_besselS hlevel hσ_bes hσ_level
  exact ⟨rfl, ⟨σ, hσ_unip⟩, hσ_eq⟩

/-! ### The class cutoff weight and unfolding of integrals over `[R]` -/

section Cutoff

variable (Φ : CMType E) {p : GL (BesselIndex ϱ κ) ℂ}
  (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
    splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
    diagonal fun i ↦ ((ε i : ℤ) : ℂ))

open scoped Classical in
/-- The weight on `R(𝔸)` attached to a family `β` of cutoffs on `∏_v G₁` for the `U_c(M)`: it
equals `β c (realHomeomorph r_∞)` when `r_f ∈ h_c J`, and `0` otherwise. -/
def classWeight
    (β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞)
    (c : S.Classes) (r : V.besselGroup Y) : ℝ≥0∞ :=
  if (S.classPoint k₀ V Y hY η c)⁻¹ * adelicUnitaryGroup.finitePart E ε r ∈ S.stdPrincipalLevel
  then β c (S.realHomeomorph V Φ (Y.eq_splitGram hY) hp (adelicUnitaryGroup.infinitePart E ε r))
  else 0

/-- For each class `c`, `S.classWeight` is measurable when `β c` is measurable. -/
theorem measurable_classWeight [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    {β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞}
    (c : S.Classes) (hβ : Measurable (β c)) :
    Measurable (S.classWeight k₀ V Y hY η Φ hp β c) := by
  classical
  have hset : MeasurableSet {r : V.besselGroup Y |
      (S.classPoint k₀ V Y hY η c)⁻¹ * adelicUnitaryGroup.finitePart E ε r ∈
        S.stdPrincipalLevel} :=
    (S.stdPrincipalLevel.isOpen.preimage
      (continuous_const.mul ((adelicUnitaryGroup.continuous_finitePart ε).comp
        continuous_subtypeVal))).measurableSet
  have hval : Measurable (fun r : V.besselGroup Y ↦
      β c (S.realHomeomorph V Φ (Y.eq_splitGram hY) hp
        (adelicUnitaryGroup.infinitePart E ε r))) :=
    hβ.comp ((S.realHomeomorph V Φ (Y.eq_splitGram hY) hp).continuous.comp
      ((adelicUnitaryGroup.continuous_infinitePart ε).comp continuous_subtypeVal)).measurable
  exact Measurable.ite hset hval measurable_const

/-- On a point `r` with `r_f ∈ h_d J`, left translation by `u ∈ U_d(M)` acts on `classWeight d`
by left multiplication by `S.ratToInf Φ u` on `realHomeomorph r_∞`. -/
private theorem classWeight_ratEquiv_mul
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel ↔
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀)
    {β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞}
    {d : S.Classes} {r : V.besselGroup Y}
    (hd : (S.classPoint k₀ V Y hY η d)⁻¹ * adelicUnitaryGroup.finitePart E ε r ∈
      S.stdPrincipalLevel)
    (u : S.classUnipotent k₀ d) :
    let γ : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y) :=
      have hu_g := S.ratEquiv_mem_besselGroup_of_mem_besselU V Y hY
        (S.mem_classUnipotent_iff.1 u.property).1
      ⟨⟨S.ratEquiv V (Y.eq_splitGram hY) u.val, hu_g⟩,
        V.besselRationalPoints_def Y ▸ Subgroup.mem_inf.2
          ⟨(S.ratEquiv V (Y.eq_splitGram hY) u.val).property, hu_g⟩⟩
    S.classWeight k₀ V Y hY η Φ hp β d (γ • r) =
      β d (S.ratToInf Φ u.val *
        S.realHomeomorph V Φ (Y.eq_splitGram hY) hp (adelicUnitaryGroup.infinitePart E ε r)) := by
  intro γ
  obtain ⟨k, hk, h_eq⟩ := S.exists_ratEquiv_mul_classSection k₀ V Y hY η hstd u
  have h_fin : adelicUnitaryGroup.finitePart E ε (S.ratEquiv V (Y.eq_splitGram hY) u.val) *
      S.classPoint k₀ V Y hY η d = S.classPoint k₀ V Y hY η d * k := by
    simpa [classSection_def] using congrArg (adelicUnitaryGroup.finitePart E ε) (h_eq 1)
  have h_mem : (S.classPoint k₀ V Y hY η d)⁻¹ *
      adelicUnitaryGroup.finitePart E ε ((γ • r : V.besselGroup Y) : adelicUnitaryGroup E ε) ∈
      S.stdPrincipalLevel := by
    have h_fin' : (S.classPoint k₀ V Y hY η d)⁻¹ *
        adelicUnitaryGroup.finitePart E ε (S.ratEquiv V (Y.eq_splitGram hY) u.val) =
        k * (S.classPoint k₀ V Y hY η d)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h_fin, mul_assoc, mul_inv_cancel, mul_one]
    have hmul : (S.classPoint k₀ V Y hY η d)⁻¹ *
        (adelicUnitaryGroup.finitePart E ε (S.ratEquiv V (Y.eq_splitGram hY) u.val) *
          adelicUnitaryGroup.finitePart E ε r) =
        k * ((S.classPoint k₀ V Y hY η d)⁻¹ * adelicUnitaryGroup.finitePart E ε r) := by
      rw [← mul_assoc, h_fin', mul_assoc]
    have hcoe : ((γ • r : V.besselGroup Y) : adelicUnitaryGroup E ε) =
        (S.ratEquiv V (Y.eq_splitGram hY) u.val : adelicUnitaryGroup E ε) * r := rfl
    rw [hcoe, map_mul, hmul]
    exact mul_mem hk hd
  rw [classWeight, ite_eq_left h_mem]
  congr 1
  have hcoe : ((γ • r : V.besselGroup Y) : adelicUnitaryGroup E ε) =
      (S.ratEquiv V (Y.eq_splitGram hY) u.val : adelicUnitaryGroup E ε) * r := rfl
  rw [hcoe, map_mul]
  exact S.realHomeomorph_ratEquiv_mul V Φ (Y.eq_splitGram hY) hp u.val
    (adelicUnitaryGroup.infinitePart E ε r)

/-- **The sum of the class weights is an orbit cutoff for `R(E)` on `R(𝔸)`.** Assume
`K_X = ι⁻¹(K(M))` and `hstd`. Given measurable cutoffs `β c` on `∏_v G₁` whose
`S.ratToInf Φ`-translates by `U_c(M)` sum to `1`, the function
`r ↦ ∑ c, S.classWeight ... β c r` is an orbit cutoff for counting measure on `R(E)`. -/
theorem isOrbitCutoff_sum_classWeight
    [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (hlevel : S.level = (S.principalLevel k₀).comap (S.inclHFin k₀))
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel ↔
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀)
    {β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞}
    (hβ_meas : ∀ c, Measurable (β c))
    (hβ_one : ∀ c y, ∑' u : S.classUnipotent k₀ c, β c (S.ratToInf Φ u.val * y) = 1) :
    IsOrbitCutoff
      (count : Measure ((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)))
      (fun r : V.besselGroup Y ↦ ∑ᶠ c : S.Classes, S.classWeight k₀ V Y hY η Φ hp β c r) := by
  classical
  let _ : Fintype S.Classes := Fintype.ofFinite S.Classes
  simp_rw [finsum_eq_sum_of_fintype]
  refine ⟨Finset.measurable_sum _ fun c _ ↦ S.measurable_classWeight k₀ V Y hY η Φ hp c (hβ_meas c),
    fun r ↦ ?_⟩
  rw [lintegral_count]
  wlog hr : ∃ d : S.Classes,
      (S.classPoint k₀ V Y hY η d)⁻¹ * adelicUnitaryGroup.finitePart E ε r ∈ S.stdPrincipalLevel
    generalizing r with h_moved
  · obtain ⟨γ, hγ, d, hd⟩ :=
      S.exists_besselRationalPoints_mul_mem_coset k₀ V Y hY η hlevel.le hstd r
    let γ' : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y) :=
      ⟨⟨γ, V.besselRationalPoints_le_besselGroup Y hγ⟩, hγ⟩
    rw [← (Equiv.mulRight γ').tsum_eq]
    simpa only [Equiv.coe_mulRight, mul_smul] using h_moved (γ' • r) ⟨d, hd⟩
  obtain ⟨d, hd⟩ := hr
  let ι (u : S.classUnipotent k₀ d) : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y) :=
    have hu_g := S.ratEquiv_mem_besselGroup_of_mem_besselU V Y hY
      (S.mem_classUnipotent_iff.1 u.property).1
    ⟨⟨S.ratEquiv V (Y.eq_splitGram hY) u.val, hu_g⟩,
      V.besselRationalPoints_def Y ▸ Subgroup.mem_inf.2
        ⟨(S.ratEquiv V (Y.eq_splitGram hY) u.val).property, hu_g⟩⟩
  have hι : Function.Injective ι := fun u u' h ↦ Subtype.ext <|
    (S.ratEquiv V (Y.eq_splitGram hY)).injective <| Subtype.ext <|
      congrArg (fun γ ↦ (γ.val : adelicUnitaryGroup E ε)) h
  have h_ne (γ : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)) (c : S.Classes)
      (hc : S.classWeight k₀ V Y hY η Φ hp β c (γ • r) ≠ 0) : c = d ∧ γ ∈ Set.range ι := by
    obtain ⟨rfl, u, hu⟩ := S.eq_and_exists_classUnipotent_of_mem_coset k₀ V Y hY η hlevel.ge hstd
      hd γ.property (by_contra fun hnot ↦ hc (ite_eq_right hnot))
    exact ⟨rfl, u, Subtype.ext (Subtype.ext hu)⟩
  calc ∑' γ : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y),
          ∑ c, S.classWeight k₀ V Y hY η Φ hp β c (γ • r)
      = ∑' γ : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y),
          S.classWeight k₀ V Y hY η Φ hp β d (γ • r) :=
        tsum_congr fun γ ↦ Finset.sum_eq_single d
          (fun c _ hc ↦ by_contra fun hnz ↦ hc (h_ne γ c hnz).1) (by simp)
    _ = ∑' u : S.classUnipotent k₀ d, S.classWeight k₀ V Y hY η Φ hp β d (ι u • r) :=
        (hι.tsum_eq fun γ hγ ↦ (h_ne γ d hγ).2).symm
    _ = 1 := by
        convert hβ_one d
          (S.realHomeomorph V Φ (Y.eq_splitGram hY) hp (adelicUnitaryGroup.infinitePart E ε r))
          using 1
        exact tsum_congr fun u ↦ S.classWeight_ratEquiv_mul k₀ V Y hY η Φ hp hstd hd u

/-- Each summand `(classWeight c).toReal • F` is integrable when `(∑ d, classWeight d).toReal • F`
is integrable and the sum is finite almost everywhere. -/
private theorem integrable_classWeight_smul
    [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    {μR : Measure (V.besselGroup Y)}
    {β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞}
    (hβ_meas : ∀ c, Measurable (β c))
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : V.besselGroup Y → E'}
    (h_fin : ∀ᵐ r ∂μR, ∑ᶠ d : S.Classes, S.classWeight k₀ V Y hY η Φ hp β d r < ⊤)
    (h_sum : Integrable
      (fun r ↦ (∑ᶠ d : S.Classes, S.classWeight k₀ V Y hY η Φ hp β d r).toReal • F r) μR)
    (c : S.Classes) :
    Integrable (fun r ↦ (S.classWeight k₀ V Y hY η Φ hp β c r).toReal • F r) μR := by
  let _ : Fintype S.Classes := Fintype.ofFinite S.Classes
  simp_rw [finsum_eq_sum_of_fintype] at h_fin h_sum
  have h_wmeas : ∀ d, Measurable (S.classWeight k₀ V Y hY η Φ hp β d) :=
    fun d ↦ S.measurable_classWeight k₀ V Y hY η Φ hp d (hβ_meas d)
  have h_ratio : Measurable (fun r : V.besselGroup Y ↦
      (S.classWeight k₀ V Y hY η Φ hp β c r).toReal /
        (∑ d : S.Classes, S.classWeight k₀ V Y hY η Φ hp β d r).toReal) :=
    (h_wmeas c).ennreal_toReal.div (Finset.measurable_sum _ fun d _ ↦ h_wmeas d).ennreal_toReal
  have h_aesm : AEStronglyMeasurable
      (fun r ↦ (S.classWeight k₀ V Y hY η Φ hp β c r).toReal • F r) μR :=
    (h_ratio.aestronglyMeasurable.smul h_sum.aestronglyMeasurable).congr (h_fin.mono fun r hr ↦ by
      simp only [Pi.smul_apply', smul_smul]
      by_cases h0 : (∑ d : S.Classes, S.classWeight k₀ V Y hY η Φ hp β d r).toReal = 0
      · have hc0 : (S.classWeight k₀ V Y hY η Φ hp β c r).toReal = 0 :=
          le_antisymm (h0 ▸ ENNReal.toReal_mono hr.ne
            (Finset.single_le_sum (f := fun d ↦ S.classWeight k₀ V Y hY η Φ hp β d r)
              (fun _ _ ↦ zero_le) (Finset.mem_univ c))) ENNReal.toReal_nonneg
        simp [h0, hc0]
      · rw [div_mul_cancel₀ _ h0])
  refine h_sum.mono h_aesm (h_fin.mono fun r hr ↦ ?_)
  simp only [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  gcongr
  exacts [hr.ne, Finset.single_le_sum (f := fun d ↦ S.classWeight k₀ V Y hY η Φ hp β d r)
    (fun _ _ ↦ zero_le) (Finset.mem_univ c)]

/-- **Class-by-class unfolding of integrals over `[R] = R(E) \ R(𝔸)`.** Assume `K_X = ι⁻¹(K(M))`
and `hstd`, and fix Haar measures `μR` on `R(𝔸)` and `νR` on `R_∞`, together with measurable
cutoffs `β c` on `∏_v G₁` whose `S.ratToInf Φ`-translates by `U_c(M)` sum to `1`.

There is a nonzero real constant `volJ'` such that for every measurable function `F : R(𝔸) → E'`
(into a normed real vector space `E'`) that is left invariant under `R(E)`, right invariant under
`R_f ∩ J`, and integrable for
`((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μR`:
each class slice `s ↦ (β c (realHomeomorph s)).toReal • F (s, h_c)` is `νR`-integrable on `R_∞`,
and `∫_{[R]} F = volJ' • ∑ c, ∫_{R_∞} (β c (realHomeomorph s)).toReal • F (s, h_c) ∂νR`. -/
theorem exists_integral_besselCutoffMeasure_eq_sum
    [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
    [MeasurableSpace (V.besselInfinite Y)] [BorelSpace (V.besselInfinite Y)]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (μR : Measure (V.besselGroup Y)) [μR.IsHaarMeasure]
    (νR : Measure (V.besselInfinite Y)) [νR.IsHaarMeasure]
    (hlevel : S.level = (S.principalLevel k₀).comap (S.inclHFin k₀))
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel ↔
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀)
    {β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞}
    (hβ_meas : ∀ c, Measurable (β c))
    (hβ_one : ∀ c y, ∑' u : S.classUnipotent k₀ c, β c (S.ratToInf Φ u.val * y) = 1)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] :
    ∃ volJ' : ℝ, volJ' ≠ 0 ∧ ∀ {F : V.besselGroup Y → E'}, Measurable F →
      (∀ (γ : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)) (r : V.besselGroup Y),
        F (γ • r) = F r) →
      (∀ (r : V.besselGroup Y) (k : V.besselFinite Y),
        (k : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) ∈ S.stdPrincipalLevel →
        F (r * V.besselProdEquiv Y (1, k)) = F r) →
      Integrable F (((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μR) →
        (∀ c : S.Classes, Integrable (fun s : V.besselInfinite Y ↦
          (β c (S.realHomeomorph V Φ (Y.eq_splitGram hY) hp s)).toReal •
            F (S.classSection k₀ V Y hY η c s)) νR) ∧
        ∫ r : V.besselGroup Y, F r
            ∂(((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μR) =
          volJ' • ∑ᶠ c : S.Classes, ∫ s : V.besselInfinite Y,
            (β c (S.realHomeomorph V Φ (Y.eq_splitGram hY) hp s)).toReal •
              F (S.classSection k₀ V Y hY η c s) ∂νR := by
  classical
  let _ : Fintype S.Classes := Fintype.ofFinite S.Classes
  borelize ↥(V.besselFinite Y)
  obtain ⟨volJ', h_vol, h_coset⟩ :=
    V.exists_integral_eq_smul_integral_besselInfinite Y μR νR (F := E')
      S.isUnitaryLevel_stdPrincipalLevel
  refine ⟨volJ', h_vol, fun {F} hF hF_rat hF_level hF_int ↦ ?_⟩
  let Φc (c : S.Classes) (s : V.besselInfinite Y) : E' :=
    (β c (S.realHomeomorph V Φ (Y.eq_splitGram hY) hp s)).toReal •
      F (S.classSection k₀ V Y hY η c s)
  have h_cut := S.isOrbitCutoff_sum_classWeight k₀ V Y hY η Φ hp hlevel hstd hβ_meas hβ_one
  have h_fin := h_cut.ae_lt_top (μ := μR)
  have h_int (c : S.Classes) :
      Integrable (fun r : V.besselGroup Y ↦
        (S.classWeight k₀ V Y hY η Φ hp β c r).toReal • F r) μR :=
    S.integrable_classWeight_smul k₀ V Y hY η Φ hp hβ_meas h_fin
      ((h_cut.integrable_cutoffMeasure_iff hF hF_rat).1 hF_int) c
  have h_class (c : S.Classes) : Integrable (Φc c) νR ∧
      ∫ r, (S.classWeight k₀ V Y hY η Φ hp β c r).toReal • F r ∂μR =
        volJ' • ∫ s, Φc c s ∂νR :=
    h_coset ⟨S.classPoint k₀ V Y hY η c, S.classPoint_mem_besselFinite k₀ V Y hY η c⟩ (fun s k ↦ by
      have hsec : V.besselProdEquiv Y (s, ⟨S.classPoint k₀ V Y hY η c,
            S.classPoint_mem_besselFinite k₀ V Y hY η c⟩ * k) =
          S.classSection k₀ V Y hY η c s * V.besselProdEquiv Y (1, k) := by
        rw [classSection_def, ← map_mul, Prod.mk_mul_mk, mul_one]
      by_cases hk : (k : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) ∈ S.stdPrincipalLevel
      · rw [hsec, hF_level _ k hk]; simp [Φc, classWeight, classSection_def, hk]
      · simp [classWeight, hk]) (h_int c)
  refine ⟨fun c ↦ (h_class c).1, ?_⟩
  have h_eq := h_cut.integral_cutoffMeasure (μ := μR) hF hF_rat
  simp_rw [finsum_eq_sum_of_fintype] at h_fin h_eq ⊢
  calc ∫ r, F r ∂(((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).cutoffMeasure μR)
      = ∫ r, (∑ c : S.Classes, S.classWeight k₀ V Y hY η Φ hp β c r).toReal • F r ∂μR := h_eq
    _ = ∫ r, ∑ c : S.Classes, (S.classWeight k₀ V Y hY η Φ hp β c r).toReal • F r ∂μR :=
        integral_congr_ae (h_fin.mono fun r hr ↦ by
          simp only [ENNReal.toReal_sum fun c hc ↦ (ENNReal.sum_lt_top.mp hr c hc).ne,
            Finset.sum_smul])
    _ = ∑ c : S.Classes, ∫ r, (S.classWeight k₀ V Y hY η Φ hp β c r).toReal • F r ∂μR :=
        integral_finsetSum _ fun c _ ↦ h_int c
    _ = volJ' • ∑ c : S.Classes, ∫ s, Φc c s ∂νR := by
        simp only [fun c ↦ (h_class c).2, Finset.smul_sum]

end Cutoff

end Fits

end TauCeti.SecondMoment.Filling
