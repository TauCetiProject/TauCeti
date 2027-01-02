/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.RealAndFinitePoints
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.SplitChar
public import TauCeti.NumberTheory.SecondMoment.RealHomeomorph
public import TauCeti.NumberTheory.SecondMoment.StdPrincipalLevel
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

Write `h_c^lat = S.classRep k₀ c` for the lattice-basis representative of a class `c : S.Classes`
in `S.latticeUnitaryGroup k₀`. When `K_X = ι⁻¹(K(M))`, the double coset space `[R] / J'`, where
`[R] = R(E) \ R(𝔸)` is the adelic Bessel quotient of `Y` and `J' = R(𝔸_f) ∩ J`, decomposes as the
disjoint union over the classes `c : S.Classes` of the real quotients `U_c(M) \ R_∞`:

* `h_c = S.classPoint k₀ V Y hY η c` lifts `(ι(η))⁻¹ h_c^lat` back to a finite point of
  `R_f = V.besselFinite Y`, equal to the finite part of the Levi section at `c.out * η⁻¹`;
  `S.classSection` embeds `R_∞` into `R(𝔸)` as `s ↦ (s, h_c)`.
* Every element of `R(𝔸)` is moved by `R(E)` into `R_∞ × h_c J` for some class `c`
  (`exists_besselRationalPoints_mul_mem_coset`), by strong approximation for the unipotent Bessel
  group `besselU` (`TauCeti.exists_besselU_mem_conj_level`).
* An element of `R(E)` moving a point of `R_∞ × h_d J` into `R_∞ × h_c J` forces `c = d` and lies
  in the rational unipotent subgroup `U_c(M) = S.classUnipotent k₀ c`
  (`eq_and_exists_classUnipotent_of_mem_coset`), proved via the lattice-basis class separation
  lemma `TauCeti.SecondMoment.Filling.eq_and_mem_classUnipotent_of_besselS`.
* Consequently, given measurable cutoffs `β_c` on `∏_v G₁` normalized on `realHomeomorph '' R_∞`
  for the action of `U_c(M)` via `S.ratToInf Φ`, the sum over `c` of `S.classWeight` (which is
  `β_c (realHomeomorph r_∞)` on `R_∞ × h_c J` and `0` elsewhere) is a measurable orbit cutoff for
  `R(E)` on `R(𝔸)` (`isOrbitCutoff_sum_classWeight`).
* Reducing each class term from `R(𝔸)` to `R_∞` via
  `FramedHermitianSpace.exists_integral_eq_smul_integral_besselInfinite` yields a nonzero real
  constant `volJ'` such that every measurable function `F` on `R(𝔸)` that is left `R(E)`-invariant,
  right `J'`-invariant, and integrable over `[R]` has
  `s ↦ (β_c (realHomeomorph s)).toReal • F (s, h_c)` integrable on `R_∞` for every `c` and
  `∫_{[R]} F = volJ' • ∑ c, ∫_{R_∞} (β_c (realHomeomorph s)).toReal • F (s, h_c)`
  (`exists_integral_besselCutoffMeasure_eq_sum`).

## Main definitions

* `TauCeti.SecondMoment.Filling.classPoint`: the finite point `h_c ∈ R_f` of a class `c`.
* `TauCeti.SecondMoment.Filling.classSection`: the embedding `s ↦ (s, h_c)` from `R_∞` to `R(𝔸)`.
* `TauCeti.SecondMoment.Filling.classUnipotentToBesselInfinite`: the homomorphism `u ↦ u_∞` from
  `U_c(M)` to `R_∞`.
* `TauCeti.SecondMoment.Filling.classWeight`: the class cutoff weight on `R(𝔸)`.

## Main results

* `TauCeti.SecondMoment.Filling.exists_besselRationalPoints_mul_mem_coset`,
  `TauCeti.SecondMoment.Filling.eq_and_exists_classUnipotent_of_mem_coset`: covering and
  disjointness of the class cosets `R_∞ × h_c J` under `R(E)`.
* `TauCeti.SecondMoment.Filling.isOrbitCutoff_sum_classWeight`: the sum of the class weights is
  an orbit cutoff for `R(E)` on `R(𝔸)`.
* `TauCeti.SecondMoment.Filling.exists_integral_besselCutoffMeasure_eq_sum`: the class-by-class
  unfolding formula for integrals over `[R]`.

## References

* Adapted from `New.Filling.Fits.classPoint_eq_inclXFin`,
  `New.Filling.Fits.classPoint_mem_besselFin`, `New.Filling.Fits.inv_classPoint_mul_mem_iff`,
  `New.Filling.Fits.classSection`, `New.Filling.Fits.classUnipotentToReal`,
  `New.Filling.Fits.exists_ratEquiv_mul_classPoint`,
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

/-- The change of basis from finite split-form coordinates to `S.latticeUnitaryGroup k₀`. -/
private def splitToLatticeBasis :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (algebraMap E 𝔸ᶠ[E] (S.N : E)))) ≃*
      S.latticeUnitaryGroup k₀ :=
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf (by rw [map_natCast]))).trans
    (S.toLatticeBasis k₀)

private theorem continuous_splitToLatticeBasis : Continuous (S.splitToLatticeBasis k₀) :=
  (S.continuous_toLatticeBasis k₀).comp (continuous_subtypeVal.subtype_mk _)

private theorem splitToLatticeBasis_splitInclusion (g : finiteAdelicUnitaryGroup E κ) :
    S.splitToLatticeBasis k₀
        (splitInclusion ϱ (algebraMap E 𝔸ᶠ[E] (S.N : E)) (unitaryEquivOfEq rfl g)) =
      S.inclHFin k₀ g := by
  apply Subtype.ext
  simp only [splitToLatticeBasis, MulEquiv.trans_apply, coe_toLatticeBasis, coe_inclHFin,
    MulEquiv.subgroupCongr_apply]
  congr 2; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  simp [coe_splitInclusion, coe_unitaryEquivOfEq]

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

/-- `S.finiteEquiv` carries the finite part of the Levi section `V.besselLeviSection Y` at `a` to
`(S.inclHFin k₀ η)⁻¹ * S.inclHFin k₀ a * S.inclHFin k₀ η`. -/
theorem finiteEquiv_finitePart_besselLeviSection (a : finiteAdelicUnitaryGroup E κ) :
    S.finiteEquiv k₀ V (Y.eq_splitGram hY) η
        (adelicUnitaryGroup.finitePart E ε
          (V.besselLeviSection Y (adelicUnitaryGroup.ofFinite E 1 a))) =
      (S.inclHFin k₀ η)⁻¹ * S.inclHFin k₀ a * S.inclHFin k₀ η := by
  have h := S.inclHFin_mul_finiteEquiv_finitePart k₀ V Y hY η
    (V.besselLeviSection Y (adelicUnitaryGroup.ofFinite E 1 a))
  rw [V.finiteSplitCoords_besselLeviSection, adelicUnitaryGroup.finitePart_ofFinite,
    S.splitToLatticeBasis_splitInclusion] at h
  rw [← inv_mul_cancel_left (S.inclHFin k₀ η) (S.finiteEquiv _ _ _ _ _), h, mul_assoc]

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
@[simp high]
theorem classPoint_mem_besselFinite (c : S.Classes) :
    S.classPoint k₀ V Y hY η c ∈ V.besselFinite Y := by
  rw [S.classPoint_eq_finitePart_besselLeviSection k₀ V Y hY η c]
  exact ((V.mem_besselGroup_iff_infinitePart_finitePart Y).1
    (V.besselLeviSection_mem_besselGroup Y _)).2

/-- `S.finiteEquiv` maps `(h_c)⁻¹ * t` to `(h_c^lat)⁻¹ * (ι(η) * S.finiteEquiv t)`. -/
private theorem finiteEquiv_inv_classPoint_mul (c : S.Classes)
    (t : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) :
    S.finiteEquiv k₀ V (Y.eq_splitGram hY) η ((S.classPoint k₀ V Y hY η c)⁻¹ * t) =
      (S.classRep k₀ c)⁻¹ * (S.inclHFin k₀ η * S.finiteEquiv k₀ V (Y.eq_splitGram hY) η t) := by
  rw [map_mul, map_inv, classPoint_def, MulEquiv.apply_symm_apply, _root_.mul_inv_rev,
    inv_inv, mul_assoc]

/-- Under the fitting level condition `hstd`, a finite point `t` lies in `h_c J` iff
`S.inclHFin k₀ η * S.finiteEquiv t` lies in `S.classRep k₀ c * K(M)`. -/
theorem inv_classPoint_mul_mem_stdPrincipalLevel_iff
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel ↔
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀)
    (c : S.Classes) (t : finiteAdelicUnitaryGroup E (BesselIndex ϱ κ)) :
    (S.classPoint k₀ V Y hY η c)⁻¹ * t ∈ S.stdPrincipalLevel ↔
      (S.classRep k₀ c)⁻¹ * (S.inclHFin k₀ η * S.finiteEquiv k₀ V (Y.eq_splitGram hY) η t) ∈
        S.principalLevel k₀ := by
  rw [hstd, S.finiteEquiv_inv_classPoint_mul]

/-- The point `(s, h_c)` of `R(𝔸)` attached to a class `c` and a real point `s ∈ R_∞`. -/
def classSection (c : S.Classes) (s : V.besselInfinite Y) : V.besselGroup Y :=
  V.besselProdEquiv Y (s, ⟨S.classPoint k₀ V Y hY η c, S.classPoint_mem_besselFinite k₀ V Y hY η c⟩)

/-- Unfolding lemma for `classSection`. -/
theorem classSection_def (c : S.Classes) (s : V.besselInfinite Y) :
    S.classSection k₀ V Y hY η c s =
      V.besselProdEquiv Y
        (s, ⟨S.classPoint k₀ V Y hY η c, S.classPoint_mem_besselFinite k₀ V Y hY η c⟩) :=
  (rfl)

/-- The canonical embedding of `U_c(M) = S.classUnipotent k₀ c` into the rational Bessel subgroup
`R(E) ∩ R(𝔸)` viewed inside `R(𝔸)`. -/
private def classUnipotentToBesselRational (c : S.Classes) :
    S.classUnipotent k₀ c →* (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y) :=
  (((V.rationalPoints.subtype.comp (S.ratEquiv V (Y.eq_splitGram hY)).toMonoidHom).comp
      (S.classUnipotent k₀ c).subtype).codRestrict
    (V.besselGroup Y) fun u ↦ S.ratEquiv_mem_besselGroup_of_mem_besselU V Y hY
      (S.mem_classUnipotent_iff.1 u.property).1).codRestrict
    ((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)) fun u ↦
      V.besselRationalPoints_def Y ▸ Subgroup.mem_inf.2
        ⟨(S.ratEquiv V (Y.eq_splitGram hY) u.val).property,
         S.ratEquiv_mem_besselGroup_of_mem_besselU V Y hY
           (S.mem_classUnipotent_iff.1 u.property).1⟩

private theorem coe_classUnipotentToBesselRational_smul {c : S.Classes}
    (u : S.classUnipotent k₀ c) (r : V.besselGroup Y) :
    ((S.classUnipotentToBesselRational k₀ V Y hY c u • r : V.besselGroup Y) :
      adelicUnitaryGroup E ε) =
      (S.ratEquiv V (Y.eq_splitGram hY) u.val : adelicUnitaryGroup E ε) * r := by
  simp [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, classUnipotentToBesselRational]

/-- The homomorphism `u ↦ u_∞` from `U_c(M) = S.classUnipotent k₀ c` to
`R_∞ = V.besselInfinite Y`. -/
def classUnipotentToBesselInfinite (c : S.Classes) :
    S.classUnipotent k₀ c →* V.besselInfinite Y :=
  (MonoidHom.fst (V.besselInfinite Y) (V.besselFinite Y)).comp <|
    (V.besselProdEquiv Y).symm.toMonoidHom.comp <|
      ((V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)).subtype.comp
        (S.classUnipotentToBesselRational k₀ V Y hY c)

/-- The underlying infinite adelic matrix of `S.classUnipotentToBesselInfinite c u` is the
infinite part of `S.ratEquiv u`. -/
@[simp]
theorem coe_classUnipotentToBesselInfinite (c : S.Classes) (u : S.classUnipotent k₀ c) :
    (S.classUnipotentToBesselInfinite k₀ V Y hY c u : infiniteAdelicUnitaryGroup E ε) =
      adelicUnitaryGroup.infinitePart E ε (S.ratEquiv V (Y.eq_splitGram hY) u.val) :=
  V.coe_besselProdEquiv_symm_fst Y _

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
    (hstd : ∀ g, S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀ →
      g ∈ S.stdPrincipalLevel)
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
  · apply hstd
    rw [S.finiteEquiv_inv_classPoint_mul, map_mul,
      S.finiteEquiv_finitePart_ratEquiv k₀ V Y hY η u.val, classPoint_def,
      MulEquiv.apply_symm_apply]
    simpa [translateByClassReps_def, mul_assoc] using (S.mem_classUnipotent_iff.1 u.property).2
  · apply (adelicUnitaryGroup.prodEquiv E ε).injective
    ext : 1
    · simp [classSection_def, adelicUnitaryGroup.prodEquiv_apply]
    · simp [classSection_def, k, adelicUnitaryGroup.prodEquiv_apply, mul_assoc]

private theorem ratToFin_eq_splitToLatticeBasis_besselU_map
    (u : besselU ϱ (middleGram (κ := κ) (S.N : E))) :
    S.ratToFin k₀ u.val =
      S.splitToLatticeBasis k₀ (besselU.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
        (map_middleGram (algebraMap E 𝔸ᶠ[E]) (S.N : E)) u).val := by
  apply Subtype.ext
  simp only [coe_ratToFin, splitToLatticeBasis, MulEquiv.trans_apply, coe_toLatticeBasis,
    MulEquiv.subgroupCongr_apply]
  congr 2
  apply Units.ext
  rw [GeneralLinearGroup.val_map_apply, besselU.val_map_apply]

private theorem splitToLatticeBasis_finiteSplitCoords_ratEquiv
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.splitToLatticeBasis k₀ (V.finiteSplitCoords Y (S.ratEquiv V (Y.eq_splitGram hY) γ)) =
      S.ratToFin k₀ γ := by
  have h1 := S.inclHFin_mul_finiteEquiv_finitePart k₀ V Y hY 1 (S.ratEquiv V (Y.eq_splitGram hY) γ)
  rw [S.finiteEquiv_finitePart_ratEquiv k₀ V Y hY 1 γ] at h1
  simpa using h1.symm

/-- **Covering `[R]` by the class cosets `R_∞ × h_c J`.** Assume `K_X ≤ ι⁻¹(K(M))` and that
`S.finiteEquiv` pulls `K(M)` back into `J`. Every point `r ∈ R(𝔸)` is moved by some rational point
`γ ∈ R(E)` so that the finite part of `γ * r` lies in `h_c J` for some class `c : S.Classes`. -/
theorem exists_besselRationalPoints_mul_mem_coset
    (hlevel : S.level ≤ (S.principalLevel k₀).comap (S.inclHFin k₀))
    (hstd : ∀ g, S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀ →
      g ∈ S.stdPrincipalLevel)
    (r : V.besselGroup Y) :
    ∃ γ ∈ V.besselRationalPoints Y, ∃ c : S.Classes,
      (S.classPoint k₀ V Y hY η c)⁻¹ * adelicUnitaryGroup.finitePart E ε (γ * r) ∈
        S.stdPrincipalLevel := by
  let a : adelicUnitaryGroup E (1 : κ → ℤˣ) := V.besselLevi Y r
  let n : adelicUnitaryGroup E ε := r.val * (V.besselLeviSection Y a)⁻¹
  have hr_fac : r.val = n * V.besselLeviSection Y a := by simp [n]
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
  apply hstd
  rw [S.finiteEquiv_inv_classPoint_mul]
  have h_eq : (S.classRep k₀ c)⁻¹ * (S.inclHFin k₀ η *
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η
        (adelicUnitaryGroup.finitePart E ε
          (V.besselLeviSection Y δ' * S.ratEquiv V (Y.eq_splitGram hY) u.val⁻¹ * r.val))) =
      S.inclHFin k₀ kf * (S.splitToLatticeBasis k₀ (y⁻¹ * (V.finiteSplitCoords Y n)⁻¹ *
        (besselU.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
          (map_middleGram (algebraMap E 𝔸ᶠ[E]) (S.N : E)) u).val * y))⁻¹ := by
    rw [S.inclHFin_mul_finiteEquiv_finitePart k₀ V Y hY η, hr_fac]
    simp only [map_mul, map_inv, Subgroup.coe_inv, V.finiteSplitCoords_besselLeviSection,
      S.splitToLatticeBasis_splitInclusion k₀,
      S.splitToLatticeBasis_finiteSplitCoords_ratEquiv k₀ V Y hY,
      S.ratToFin_eq_splitToLatticeBasis_besselU_map k₀ u,
      y, FramedHermitianSpace.finitePart_rationalEmbedding, classRep_def, δ', mul_assoc]
    rw [← map_mul (S.inclHFin k₀), hdec]
    simp only [map_mul]; group
  exact h_eq ▸ mul_mem (hlevel hkf) (inv_mem hu_approx)

/-- **Disjointness of the class cosets `R_∞ × h_c J` under `R(E)`.** Assume `ι⁻¹(K(M)) ≤ K_X`
and that `S.finiteEquiv` maps `J` into `K(M)`. If `g_f ∈ h_d J`, `γ ∈ R(E)`, and
`(γ g)_f ∈ h_c J`, then `c = d` and `γ` is the image under `S.ratEquiv` of some `u ∈ U_c(M)`. -/
theorem eq_and_exists_classUnipotent_of_mem_coset
    (hlevel : (S.principalLevel k₀).comap (S.inclHFin k₀) ≤ S.level)
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel →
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
    have hg' := S.finiteEquiv_inv_classPoint_mul k₀ V Y hY η d _ ▸ hstd _ hg
    have hγg' := S.finiteEquiv_inv_classPoint_mul k₀ V Y hY η c _ ▸ hstd _ hγg
    have hmul := mul_mem hγg' (inv_mem hg')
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

open scoped Classical in
/-- Unfolding lemma for `classWeight`. -/
theorem classWeight_def
    (β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞)
    (c : S.Classes) (r : V.besselGroup Y) :
    S.classWeight k₀ V Y hY η Φ hp β c r =
      if (S.classPoint k₀ V Y hY η c)⁻¹ * adelicUnitaryGroup.finitePart E ε r ∈ S.stdPrincipalLevel
      then β c (S.realHomeomorph V Φ (Y.eq_splitGram hY) hp (adelicUnitaryGroup.infinitePart E ε r))
      else 0 :=
  (rfl)

/-- On the coset `R_∞ × h_c J`, `S.classWeight` evaluates to `β c (realHomeomorph r_∞)`. -/
@[simp]
theorem classWeight_of_mem
    {β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞}
    {c : S.Classes} {r : V.besselGroup Y}
    (hr : (S.classPoint k₀ V Y hY η c)⁻¹ * adelicUnitaryGroup.finitePart E ε r ∈
      S.stdPrincipalLevel) :
    S.classWeight k₀ V Y hY η Φ hp β c r =
      β c (S.realHomeomorph V Φ (Y.eq_splitGram hY) hp
        (adelicUnitaryGroup.infinitePart E ε r)) := by
  classical
  exact ite_eq_left hr

/-- Off the coset `R_∞ × h_c J`, `S.classWeight` vanishes. -/
@[simp]
theorem classWeight_of_notMem
    {β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞}
    {c : S.Classes} {r : V.besselGroup Y}
    (hr : (S.classPoint k₀ V Y hY η c)⁻¹ * adelicUnitaryGroup.finitePart E ε r ∉
      S.stdPrincipalLevel) :
    S.classWeight k₀ V Y hY η Φ hp β c r = 0 := by
  classical
  exact ite_eq_right hr

/-- For each class `c`, `S.classWeight` is measurable when `β c` is measurable. -/
theorem measurable_classWeight [MeasurableSpace (V.besselGroup Y)]
    [OpensMeasurableSpace (V.besselGroup Y)]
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
    (hstd : ∀ g, S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀ →
      g ∈ S.stdPrincipalLevel)
    {β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞}
    {d : S.Classes} {r : V.besselGroup Y}
    (hd : (S.classPoint k₀ V Y hY η d)⁻¹ * adelicUnitaryGroup.finitePart E ε r ∈
      S.stdPrincipalLevel)
    (u : S.classUnipotent k₀ d) :
    S.classWeight k₀ V Y hY η Φ hp β d (S.classUnipotentToBesselRational k₀ V Y hY d u • r) =
      β d (S.ratToInf Φ u.val *
        S.realHomeomorph V Φ (Y.eq_splitGram hY) hp (adelicUnitaryGroup.infinitePart E ε r)) := by
  obtain ⟨k, hk, h_eq⟩ := S.exists_ratEquiv_mul_classSection k₀ V Y hY η hstd u
  have h_fin : adelicUnitaryGroup.finitePart E ε (S.ratEquiv V (Y.eq_splitGram hY) u.val) *
      S.classPoint k₀ V Y hY η d = S.classPoint k₀ V Y hY η d * k := by
    simpa [classSection_def] using congrArg (adelicUnitaryGroup.finitePart E ε) (h_eq 1)
  have hcoe := S.coe_classUnipotentToBesselRational_smul k₀ V Y hY u r
  have h_mem : (S.classPoint k₀ V Y hY η d)⁻¹ *
      adelicUnitaryGroup.finitePart E ε
        ((S.classUnipotentToBesselRational k₀ V Y hY d u • r : V.besselGroup Y) :
          adelicUnitaryGroup E ε) ∈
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
    rw [hcoe, map_mul, hmul]
    exact mul_mem hk hd
  rw [S.classWeight_of_mem k₀ V Y hY η Φ hp h_mem]
  congr 1
  rw [hcoe, map_mul]
  exact S.realHomeomorph_ratEquiv_mul V Φ (Y.eq_splitGram hY) hp u.val
    (adelicUnitaryGroup.infinitePart E ε r)

/-- **The sum of the class weights is an orbit cutoff for `R(E)` on `R(𝔸)`.** Assume
`K_X = ι⁻¹(K(M))` and `hstd`. Given measurable cutoffs `β c` on `∏_v G₁` whose
`S.ratToInf Φ`-translates by `U_c(M)` sum to `1` on `realHomeomorph '' R_∞`, the function
`r ↦ ∑ c, S.classWeight ... β c r` is an orbit cutoff for counting measure on `R(E)`. -/
theorem isOrbitCutoff_sum_classWeight
    [MeasurableSpace (V.besselGroup Y)] [OpensMeasurableSpace (V.besselGroup Y)]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (hlevel : S.level = (S.principalLevel k₀).comap (S.inclHFin k₀))
    (hstd : ∀ g, g ∈ S.stdPrincipalLevel ↔
      S.finiteEquiv k₀ V (Y.eq_splitGram hY) η g ∈ S.principalLevel k₀)
    {β : S.Classes → (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞}
    (hβ_meas : ∀ c, Measurable (β c))
    (hβ_one : ∀ (c : S.Classes) (s : V.besselInfinite Y),
      ∑' u : S.classUnipotent k₀ c,
        β c (S.ratToInf Φ u.val * S.realHomeomorph V Φ (Y.eq_splitGram hY) hp s) = 1) :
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
      S.exists_besselRationalPoints_mul_mem_coset k₀ V Y hY η hlevel.le (fun g ↦ (hstd g).2) r
    let γ' : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y) :=
      ⟨⟨γ, V.besselRationalPoints_le_besselGroup Y hγ⟩, hγ⟩
    rw [← (Equiv.mulRight γ').tsum_eq]
    simpa only [Equiv.coe_mulRight, mul_smul] using h_moved (γ' • r) ⟨d, hd⟩
  obtain ⟨d, hd⟩ := hr
  let ι := S.classUnipotentToBesselRational k₀ V Y hY d
  have hι : Function.Injective ι := fun u u' h ↦ Subtype.ext <|
    (S.ratEquiv V (Y.eq_splitGram hY)).injective <| Subtype.ext <|
      congrArg (fun γ ↦ (γ.val : adelicUnitaryGroup E ε)) h
  have h_ne (γ : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y)) (c : S.Classes)
      (hc : S.classWeight k₀ V Y hY η Φ hp β c (γ • r) ≠ 0) : c = d ∧ γ ∈ Set.range ι := by
    obtain ⟨rfl, u, hu⟩ := S.eq_and_exists_classUnipotent_of_mem_coset k₀ V Y hY η hlevel.ge
      (fun g ↦ (hstd g).1) hd γ.property (by_contra fun hnot ↦ hc (S.classWeight_of_notMem
        k₀ V Y hY η Φ hp hnot))
    exact ⟨rfl, u, Subtype.ext (Subtype.ext hu)⟩
  let rinf : V.besselInfinite Y :=
    ⟨adelicUnitaryGroup.infinitePart E ε r,
      ((V.mem_besselGroup_iff_infinitePart_finitePart Y).1 r.property).1⟩
  calc ∑' γ : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y),
          ∑ c, S.classWeight k₀ V Y hY η Φ hp β c (γ • r)
      = ∑' γ : (V.besselRationalPoints Y).subgroupOf (V.besselGroup Y),
          S.classWeight k₀ V Y hY η Φ hp β d (γ • r) :=
        tsum_congr fun γ ↦ Finset.sum_eq_single d
          (fun c _ hc ↦ by_contra fun hnz ↦ hc (h_ne γ c hnz).1) (by simp)
    _ = ∑' u : S.classUnipotent k₀ d, S.classWeight k₀ V Y hY η Φ hp β d (ι u • r) :=
        (hι.tsum_eq fun γ hγ ↦ (h_ne γ d hγ).2).symm
    _ = ∑' u : S.classUnipotent k₀ d,
          β d (S.ratToInf Φ u.val * S.realHomeomorph V Φ (Y.eq_splitGram hY) hp rinf) :=
        tsum_congr fun u ↦ S.classWeight_ratEquiv_mul k₀ V Y hY η Φ hp (fun g ↦ (hstd g).2) hd u
    _ = 1 := hβ_one d rinf

/-- Each summand `(classWeight c).toReal • F` is integrable when `(∑ d, classWeight d).toReal • F`
is integrable and the sum is finite almost everywhere. -/
private theorem integrable_classWeight_smul
    [MeasurableSpace (V.besselGroup Y)] [OpensMeasurableSpace (V.besselGroup Y)]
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
  have h_le : S.classWeight k₀ V Y hY η Φ hp β c ≤
      fun r ↦ ∑ d : S.Classes, S.classWeight k₀ V Y hY η Φ hp β d r := fun r ↦
    Finset.single_le_sum (f := fun d ↦ S.classWeight k₀ V Y hY η Φ hp β d r)
      (fun _ _ ↦ zero_le) (Finset.mem_univ c)
  have h_cfin : ∀ᵐ r ∂μR, S.classWeight k₀ V Y hY η Φ hp β c r < ⊤ :=
    h_fin.mono fun r hr ↦ (h_le r).trans_lt hr
  rw [← integrable_withDensity_iff_integrable_smul' (h_wmeas c) h_cfin]
  exact ((integrable_withDensity_iff_integrable_smul'
    (Finset.measurable_sum _ fun d _ ↦ h_wmeas d) h_fin).2 h_sum).mono_measure
    (withDensity_mono (.of_forall h_le))

/-- **Class-by-class unfolding of integrals over `[R] = R(E) \ R(𝔸)`.** Assume `K_X = ι⁻¹(K(M))`
and `hstd`, and fix Haar measures `μR` on `R(𝔸)` and `νR` on `R_∞`, together with measurable
cutoffs `β c` on `∏_v G₁` whose `S.ratToInf Φ`-translates by `U_c(M)` sum to `1` on
`realHomeomorph '' R_∞`.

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
    (hβ_one : ∀ (c : S.Classes) (s : V.besselInfinite Y),
      ∑' u : S.classUnipotent k₀ c,
        β c (S.ratToInf Φ u.val * S.realHomeomorph V Φ (Y.eq_splitGram hY) hp s) = 1)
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
      · rw [hsec, hF_level _ k hk]; simp [Φc, classSection_def, hk]
      · simp [hk]) (h_int c)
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
