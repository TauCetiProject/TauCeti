/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import TauCeti.NumberTheory.ModularForms.Adelization.Group
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.FundamentalDomain
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The constant term on `GL₂(𝔸)` over `ℚ`

Let `N` be the group of the matrices `n(x) = [[1, x], [0, 1]]`, the unipotent radical of the upper
triangular Borel subgroup of `GL₂`. The constant term of a left `GL₂(ℚ)`-invariant function `φ` on
`GL₂(𝔸)` is

`φ_N(x) = ∫_{N(ℚ) \ N(𝔸)} φ(n x) dn`

for the invariant measure of total mass one, the constant term `Subgroup.constantTerm` for the
subgroups `GL₂(ℚ)` and `N(𝔸)` of `GL₂(𝔸)`. Since `GL₂` has only one conjugacy class of proper
parabolic subgroups over `ℚ`, this is the constant term that decides whether an automorphic form on
`GL₂` is cuspidal.

If `φ` is right invariant under an open subgroup of `GL₂(𝔸_f)`, its constant term is a mean over a
compact real interval: for every `u ∈ GL₂(𝔸_f)` there is an integer `m > 0` with

`φ_N(g u) = m⁻¹ ∫₀ᵐ φ(n(t) g u) dt` for all `g ∈ GL₂(ℝ)`,

where `n(t)` has trivial finite part. This uses the fundamental domain `[0, m) × m Ô` for `ℚ` in
`𝔸`.

## Main definitions

* `TauCeti.AdelicGL2.unipotentRadical`: the subgroup `N(𝔸)` of `GL₂(𝔸)`.
* `TauCeti.AdelicGL2.constantTerm`: the constant term along `N`.

## Main results

* `TauCeti.AdelicGL2.compactSpace_unipotentRadical_quotient`: `N(ℚ)` is cocompact in `N(𝔸)`. It is
  discrete because `GL₂(ℚ)` is discrete in `GL₂(𝔸)`, so the general results on
  `Subgroup.constantTerm` apply.
* `TauCeti.AdelicGL2.exists_constantTerm_eq_intervalAverage`: the constant term as a mean over an
  interval.
* `TauCeti.AdelicGL2.constantTerm_ofRat_mul`: it is left invariant under `B(ℚ)`.
* `TauCeti.AdelicGL2.constantTerm_eq_zero_of_forall_det_pos`: it vanishes if it does so on
  `GL₂⁺(ℝ) × GL₂(𝔸_f)`.

## References

* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definition 6.13.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Matrix.GeneralLinearGroup
  MeasureTheory MeasureTheory.Measure NumberField TauCeti.GlobalNumberFields
open scoped MatrixGroups Pointwise

namespace TauCeti

open UpperUnitriangularGroup

namespace AdelicGL2

/-- The adelic points `N(𝔸)` of the unipotent radical of the upper triangular Borel subgroup of
`GL₂`: the matrices `[[1, x], [0, 1]]` with `x ∈ 𝔸`. -/
abbrev unipotentRadical : Subgroup (GL (Fin 2) (AdeleRing ℤ ℚ)) :=
  upperUnitriangularGroup (Fin 2) (AdeleRing ℤ ℚ)

/-- The **constant term** of a function on `GL₂(𝔸)` along the upper triangular Borel subgroup:
`φ_N(x) = ∫ φ(n x) dn` over the compact quotient `N(ℚ) \ N(𝔸)`, of total mass one. It has this
meaning when `φ` is continuous and left invariant under `N(ℚ)`. -/
abbrev constantTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : GL (Fin 2) (AdeleRing ℤ ℚ) → E) : GL (Fin 2) (AdeleRing ℤ ℚ) → E :=
  ofRat.range.constantTerm unipotentRadical φ

/-! ### Unipotent matrices and the quotient `N(ℚ) \ N(𝔸)` -/

/-- The components of the adelic matrix `[[1, a], [0, 1]]`. -/
-- Not a simp lemma: Mathlib's simp lemma `upperRightHom_apply` unfolds the left-hand side.
theorem glEquiv_upperRightHom (a : AdeleRing ℤ ℚ) :
    glEquiv (upperRightHom a) = (upperRightHom (AdeleRing.ratRealComponent a),
      upperRightHom a.2) :=
  glEquiv_eq_of_apply fun i j ↦ by
    fin_cases i <;> fin_cases j <;> ext <;> simp

/-- The rational matrix `[[1, q], [0, 1]]` in `GL₂(𝔸)`. -/
-- Not a simp lemma, for the same reason.
theorem ofRat_upperRightHom (q : ℚ) :
    ofRat (upperRightHom q) = upperRightHom (algebraMap ℚ (AdeleRing ℤ ℚ) q) := by
  rw [ofRat_def, map_upperRightHom]

/-- The matrix `[[1, a], [0, 1]]` is rational exactly when `a` is. -/
private theorem upperRight_mem_subgroupOf_iff {a : Multiplicative (AdeleRing ℤ ℚ)} :
    finTwoContinuousMulEquiv a ∈ ofRat.range.subgroupOf unipotentRadical ↔
      ∃ q : ℚ, algebraMap ℚ (AdeleRing ℤ ℚ) q = a.toAdd := by
  rw [Subgroup.mem_subgroupOf, coe_finTwoContinuousMulEquiv_apply]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ 0 1, by simpa [ofRat_def] using congrArg (fun g : GL (Fin 2) _ ↦ g 0 1) hγ⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, hq ▸ ofRat_upperRightHom q⟩

private theorem upperRight_ofAdd_algebraMap_mem (q : ℚ) :
    finTwoContinuousMulEquiv (.ofAdd (algebraMap ℚ (AdeleRing ℤ ℚ) q)) ∈
      ofRat.range.subgroupOf unipotentRadical :=
  upperRight_mem_subgroupOf_iff.2 ⟨q, rfl⟩

/-- **A fundamental domain for `N(ℚ)` in `N(𝔸)`**: the matrices `[[1, a], [0, 1]]` with
`a ∈ [0, m) × m Ô`. -/
private theorem isFundamentalDomain_preimage_ratFundamentalDomain
    {mN : MeasurableSpace unipotentRadical} [BorelSpace unipotentRadical] {m : ℤ} (hm : 0 < m)
    (ν : Measure unipotentRadical) :
    IsFundamentalDomain (ofRat.range.subgroupOf unipotentRadical)
      {u : unipotentRadical |
        (finTwoContinuousMulEquiv.symm u).toAdd ∈ ratFundamentalDomain m} ν := by
  have hcont : Continuous fun u : unipotentRadical ↦ (finTwoContinuousMulEquiv.symm u).toAdd :=
    continuous_toAdd.comp finTwoContinuousMulEquiv.symm.continuous
  refine .mk' (hcont.measurable (measurableSet_ratFundamentalDomain m)).nullMeasurableSet fun u ↦ ?_
  obtain ⟨a, rfl⟩ := finTwoContinuousMulEquiv.surjective u
  have hsmul (b : AdeleRing ℤ ℚ) :
      (finTwoContinuousMulEquiv.symm
        (finTwoContinuousMulEquiv (.ofAdd b) * finTwoContinuousMulEquiv a)).toAdd =
          b + a.toAdd := by
    rw [← map_mul, ContinuousMulEquiv.symm_apply_apply, toAdd_mul, toAdd_ofAdd]
  obtain ⟨q, hq, hq'⟩ := existsUnique_sub_algebraMap_mem_ratFundamentalDomain hm a.toAdd
  refine ⟨⟨_, upperRight_ofAdd_algebraMap_mem (-q)⟩, ?_, ?_⟩
  · simpa only [Subgroup.smul_def, smul_eq_mul, Set.mem_ofPred_eq, hsmul, map_neg,
      neg_add_eq_sub] using hq
  · rintro ⟨γ, hγ⟩ hγa
    obtain ⟨b, rfl⟩ := finTwoContinuousMulEquiv.surjective γ
    obtain ⟨r, hr⟩ := upperRight_mem_subgroupOf_iff.1 hγ
    obtain rfl : b = .ofAdd (algebraMap ℚ (AdeleRing ℤ ℚ) r) := hr ▸ (ofAdd_toAdd b).symm
    simp only [Subgroup.smul_def, smul_eq_mul, Set.mem_ofPred_eq, hsmul] at hγa
    have hr' : -r = q := hq' (-r) (by
      simpa only [map_neg, sub_neg_eq_add, add_comm] using hγa)
    simp only [← hr', neg_neg]

/-- The quotient `N(𝔸) / N(ℚ)` is compact. -/
instance compactSpace_unipotentRadical_quotient :
    CompactSpace (unipotentRadical ⧸ ofRat.range.subgroupOf unipotentRadical) := by
  have hC : IsCompact (AdeleRing.ratEquiv.symm ''
      (Set.Icc (0 : ℝ) 1 ×ˢ (integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)))) :=
    (isCompact_Icc.prod isCompact_integralAdeles).image AdeleRing.continuous_ratEquiv_symm
  refine QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ.2
    ⟨_, hC.image ((map_continuous (finTwoContinuousMulEquiv (R := AdeleRing ℤ ℚ))).comp
      continuous_ofAdd),
      Set.eq_univ_of_forall fun u ↦ ?_⟩
  obtain ⟨a, rfl⟩ := finTwoContinuousMulEquiv.surjective u
  obtain ⟨q, hq, -⟩ := existsUnique_sub_algebraMap_mem_ratFundamentalDomain one_pos a.toAdd
  simp only [mem_ratFundamentalDomain_iff, Int.cast_one, inv_one, map_one, one_mul] at hq
  refine Set.mem_mul.2 ⟨_, upperRight_ofAdd_algebraMap_mem q, _, Set.mem_image_of_mem _
    ⟨_, ⟨?_, ?_⟩, AdeleRing.ratEquiv.symm_apply_apply (a.toAdd - algebraMap ℚ (AdeleRing ℤ ℚ) q)⟩,
      ?_⟩
  · rw [AdeleRing.ratEquiv_fst]
    exact Set.Ico_subset_Icc_self hq.1
  · rw [AdeleRing.ratEquiv_snd]
    exact hq.2
  · rw [Function.comp_apply, ← map_mul, ← ofAdd_add, add_sub_cancel, ofAdd_toAdd]

/-! ### The constant term as a mean over an interval -/

/-- A function which is left invariant under the matrices `[[1, q], [0, 1]]` with `q ∈ ℚ` is left
invariant under `GL₂(ℚ) ∩ N(𝔸)`. -/
private theorem apply_mul_of_mem_ofRat_range_inf {W : Type*}
    {ψ : GL (Fin 2) (AdeleRing ℤ ℚ) → W}
    (hinv : ∀ (q : ℚ) x, ψ (ofRat (upperRightHom q) * x) = ψ x) :
    ∀ γ ∈ ofRat.range ⊓ unipotentRadical, ∀ x, ψ (γ * x) = ψ x := by
  rintro γ ⟨hγ, hγN⟩ x
  obtain ⟨a, ha⟩ := finTwoContinuousMulEquiv.surjective ⟨γ, hγN⟩
  have hmem : finTwoContinuousMulEquiv a ∈
      ofRat.range.subgroupOf unipotentRadical := by
    rw [ha]
    exact Subgroup.mem_subgroupOf.2 hγ
  obtain ⟨q, hq⟩ := upperRight_mem_subgroupOf_iff.1 hmem
  obtain rfl : upperRightHom a.toAdd = γ :=
    (coe_finTwoContinuousMulEquiv_apply a).symm.trans (congrArg Subtype.val ha)
  rw [← hq, ← ofRat_upperRightHom, hinv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → E}

/-- The real and finite parts of the adelic matrix `[[1, a], [0, 1]]`. -/
private theorem upperRightHom_eq_ofReal_mul_ofFinite (a : AdeleRing ℤ ℚ) :
    upperRightHom a =
      ofReal (upperRightHom (AdeleRing.ratRealComponent a)) * ofFinite (upperRightHom a.2) :=
  glEquiv.injective <| by
    rw [map_mul, glEquiv_ofReal, glEquiv_ofFinite, glEquiv_upperRightHom, Prod.mk_mul_mk, mul_one,
      one_mul]

omit [NormedSpace ℝ E] in
/-- If `φ(n(t) n_f(b) x) = φ(n(t) x)` for `t ∈ ℝ` and `b ∈ m Ô`, and `t ↦ φ(n(t) x)` is Borel
measurable on `ℝ`, then `n ↦ φ(n x)` is Borel measurable on `N(𝔸)`: on each of the countably many
rational translates of `[0, m) × m Ô` it depends only on the real component. -/
private theorem measurable_apply_coe_mul {mN : MeasurableSpace unipotentRadical}
    [BorelSpace unipotentRadical]
    (hinv : ∀ (q : ℚ) x, φ (ofRat (upperRightHom q) * x) = φ x) {m : ℤ} (hm : 0 < m)
    {x : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (hx : ∀ (t : ℝ) (b : FiniteAdeleRing ℤ ℚ),
      algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles ℤ ℚ →
        φ (ofReal (upperRightHom t) * ofFinite (upperRightHom b) * x) =
          φ (ofReal (upperRightHom t) * x))
    (hφ : Measurable[_, borel E] fun t : ℝ ↦ φ (ofReal (upperRightHom t) * x)) :
    Measurable[_, borel E] fun n : unipotentRadical ↦ φ (n * x) := by
  borelize E
  let c (q : ℚ) (n : unipotentRadical) : AdeleRing ℤ ℚ :=
    (finTwoContinuousMulEquiv.symm n).toAdd - algebraMap ℚ (AdeleRing ℤ ℚ) q
  have hc (q : ℚ) : Continuous (c q) :=
    (continuous_toAdd.comp finTwoContinuousMulEquiv.symm.continuous).sub continuous_const
  have hval (q : ℚ) (n : unipotentRadical) (hn : c q n ∈ ratFundamentalDomain m) :
      φ (n * x) = φ (ofReal (upperRightHom (AdeleRing.ratRealComponent (c q n))) * x) := by
    have hnq : (n : GL (Fin 2) (AdeleRing ℤ ℚ)) =
        ofRat (upperRightHom q) * upperRightHom (c q n) := by
      rw [ofRat_upperRightHom, ← AddChar.map_add_eq_mul, add_sub_cancel,
        ← coe_finTwoContinuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
    rw [hnq, mul_assoc, hinv, upperRightHom_eq_ofReal_mul_ofFinite,
      hx _ _ (mem_ratFundamentalDomain_iff.1 hn).2]
  intro s hs
  have hs' : (fun n : unipotentRadical ↦ φ (n * x)) ⁻¹' s =
      ⋃ q : ℚ, c q ⁻¹' (ratFundamentalDomain m ∩
        (fun a ↦ φ (ofReal (upperRightHom (AdeleRing.ratRealComponent a)) * x)) ⁻¹' s) := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff]
    refine ⟨fun hn ↦ ?_, fun ⟨q, hq, hn⟩ ↦ hval q n hq ▸ hn⟩
    obtain ⟨q, hq, -⟩ := existsUnique_sub_algebraMap_mem_ratFundamentalDomain hm
      (finTwoContinuousMulEquiv.symm n).toAdd
    exact ⟨q, hq, hval q n hq ▸ hn⟩
  rw [hs']
  exact .iUnion fun q ↦ (hc q).measurable <| (measurableSet_ratFundamentalDomain m).inter <|
    (hφ.comp AdeleRing.continuous_ratRealComponent.measurable) hs

/-- If `φ(n(t) n_f(b) x) = φ(n(t) x)` for `t ∈ ℝ` and `b ∈ m Ô`, then the constant term of `φ` at
`x` is the mean of `t ↦ φ(n(t) x)` over `[0, m]`. -/
private theorem constantTerm_eq_intervalAverage
    (hinv : ∀ (q : ℚ) x, φ (ofRat (upperRightHom q) * x) = φ x) {m : ℤ} (hm : 0 < m)
    {x : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (hx : ∀ (t : ℝ) (b : FiniteAdeleRing ℤ ℚ),
      algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ)⁻¹ * b ∈ integralAdeles ℤ ℚ →
        φ (ofReal (upperRightHom t) * ofFinite (upperRightHom b) * x) =
          φ (ofReal (upperRightHom t) * x))
    (hφ : Measurable[_, borel E] fun t : ℝ ↦ φ (ofReal (upperRightHom t) * x)) :
    constantTerm φ x = ⨍ t in (0 : ℝ)..m, φ (ofReal (upperRightHom t) * x) := by
  borelize ↥unipotentRadical
  let e : Multiplicative (AdeleRing ℤ ℚ) ≃ₜ* unipotentRadical := finTwoContinuousMulEquiv
  let μ : Measure (AdeleRing ℤ ℚ) := addHaar
  -- `Multiplicative 𝔸` is `𝔸` with the same topology and measurable sets, and `μ` is read as a
  -- measure on it.
  let μ' : Measure (Multiplicative (AdeleRing ℤ ℚ)) := μ
  have : μ'.IsHaarMeasure := instIsHaarMeasureMultiplicative μ
  have : (μ'.map e).IsHaarMeasure := e.isHaarMeasure_map μ'
  have : SecondCountableTopology unipotentRadical :=
    e.toHomeomorph.symm.isEmbedding.secondCountableTopology
  calc constantTerm φ x
      = ⨍ n in {u : unipotentRadical | (e.symm u).toAdd ∈ ratFundamentalDomain m},
          φ (n * x) ∂(μ'.map e) :=
        Subgroup.constantTerm_eq_setAverage
          (isFundamentalDomain_preimage_ratFundamentalDomain hm _)
          (apply_mul_of_mem_ofRat_range_inf hinv) (measurable_apply_coe_mul hinv hm hx hφ)
    _ = ⨍ a in e ⁻¹' {u : unipotentRadical | (e.symm u).toAdd ∈ ratFundamentalDomain m},
          φ (e a * x) ∂μ' :=
        (setAverage_comp_preimage_of_map_eq_smul (a := 1) (e := e.toHomeomorph.toMeasurableEquiv)
          (one_smul _ _).symm one_ne_zero ENNReal.one_ne_top (fun n ↦ φ (n * x)) _).symm
    _ = ⨍ a in ratFundamentalDomain m, φ (upperRightHom a * x) ∂μ := by
        simp only [Set.preimage_ofPred_eq, ContinuousMulEquiv.symm_apply_apply, e,
          coe_finTwoContinuousMulEquiv_apply]
        -- The two sides differ only in the type tag.
        rfl
    _ = ⨍ a in ratFundamentalDomain m,
          φ (ofReal (upperRightHom (AdeleRing.ratRealComponent a)) * x) ∂μ :=
        setAverage_congr_fun (measurableSet_ratFundamentalDomain m) <| .of_forall fun a ha ↦ by
          rw [upperRightHom_eq_ofReal_mul_ofFinite, hx _ _ (mem_ratFundamentalDomain_iff.1 ha).2]
    _ = _ := setAverage_ratFundamentalDomain hm μ fun t ↦ φ (ofReal (upperRightHom t) * x)

/-- **The constant term as a mean over an interval.** Let `φ` be left invariant under `N(ℚ)` and
right invariant under an open subgroup `K` of `GL₂(𝔸_f)`. For every `u ∈ GL₂(𝔸_f)` there is an
integer `m > 0` such that, for all `g ∈ GL₂(ℝ)`, the function `t ↦ φ(n(t) g u)` on `ℝ` has period
`m` and, if it is Borel measurable, the constant term of `φ` at `g u` is its mean over `[0, m]`. -/
theorem exists_constantTerm_eq_intervalAverage
    (hinv : ∀ (q : ℚ) x, φ (ofRat (upperRightHom q) * x) = φ x)
    {K : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (hK : IsOpen (K : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hφK : ∀ x, ∀ v ∈ K, φ (x * ofFinite v) = φ x) (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    ∃ m : ℤ, 0 < m ∧ ∀ g : GL (Fin 2) ℝ,
      Function.Periodic (fun t : ℝ ↦ φ (ofReal (upperRightHom t * g) * ofFinite u)) m ∧
        (Measurable[_, borel E] (fun t : ℝ ↦ φ (ofReal (upperRightHom t * g) * ofFinite u)) →
          constantTerm φ (ofReal g * ofFinite u) =
            ⨍ t in (0 : ℝ)..m, φ (ofReal (upperRightHom t * g) * ofFinite u)) := by
  -- An integer `m > 0` with `u⁻¹ n(b) u ∈ K` for `b ∈ m Ô`.
  have hcont : Continuous fun b : FiniteAdeleRing ℤ ℚ ↦ u⁻¹ * upperRightHom b * u :=
    (continuous_const.mul continuous_upperRightHom).mul continuous_const
  obtain ⟨r, hr, hrK⟩ := exists_ne_zero_forall_algebraMap_mul_mem (R := ℤ) (K := ℚ)
    ((hK.preimage hcont).mem_nhds (by
      rw [Set.mem_preimage, AddChar.map_zero_eq_one, mul_one, inv_mul_cancel]
      exact one_mem K))
  have hm : 0 < |r| := abs_pos.2 hr
  have hmK (b : FiniteAdeleRing ℤ ℚ)
      (hb : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ((|r| : ℤ) : ℚ)⁻¹ * b ∈ integralAdeles ℤ ℚ) :
      u⁻¹ * upperRightHom b * u ∈ K := by
    have hrb : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (r : ℚ)⁻¹ * b ∈ integralAdeles ℤ ℚ := by
      obtain h | h := abs_choice r
      · rwa [h] at hb
      · simpa [h] using hb
    have hrr : algebraMap ℤ (FiniteAdeleRing ℤ ℚ) r * algebraMap ℚ _ (r : ℚ)⁻¹ = 1 := by
      rw [IsScalarTower.algebraMap_apply ℤ ℚ, ← map_mul]
      simp [hr]
    simpa only [Set.mem_preimage, SetLike.mem_coe, ← mul_assoc, hrr, one_mul] using hrK _ hrb
  -- So a unipotent finite part in `m Ô` can be absorbed on the right.
  have habsorb (a : GL (Fin 2) ℝ) (b : FiniteAdeleRing ℤ ℚ)
      (hb : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ((|r| : ℤ) : ℚ)⁻¹ * b ∈ integralAdeles ℤ ℚ) :
      φ (ofReal a * ofFinite (upperRightHom b * u)) = φ (ofReal a * ofFinite u) := by
    rw [← hφK (ofReal a * ofFinite u) _ (hmK b hb), mul_assoc, ← map_mul]
    simp only [mul_assoc, mul_inv_cancel_left]
  refine ⟨|r|, hm, fun g ↦ ⟨fun t ↦ ?_, fun hφ ↦ ?_⟩⟩
  · -- `n(t + m) g u = n_ℚ(m) · n(t) g · n_f(-m) u`.
    have hmul : ofReal (upperRightHom (t + (|r| : ℤ)) * g) * ofFinite u =
        ofRat (upperRightHom ((|r| : ℤ) : ℚ)) * (ofReal (upperRightHom t * g) *
          ofFinite (upperRightHom (-algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (|r| : ℤ)) * u)) := by
      refine glEquiv.injective ?_
      simp only [map_mul, glEquiv_ofRat, glEquiv_ofReal, glEquiv_ofFinite, Prod.mk_mul_mk, one_mul,
        mul_one, map_upperRightHom, AddChar.map_neg_eq_inv, mul_inv_cancel_left,
        add_comm t, AddChar.map_add_eq_mul, mul_assoc, eq_ratCast, Rat.cast_intCast]
    refine (congrArg φ hmul).trans ((hinv _ _).trans (habsorb _ _ ?_))
    rw [mul_neg, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), map_one]
    exact neg_mem (one_mem _)
  · simp only [map_mul, mul_assoc] at hφ
    have h := constantTerm_eq_intervalAverage hinv hm (x := ofReal g * ofFinite u)
      (fun t b hb ↦ by
        have hcomm : ofReal (upperRightHom t) * ofFinite (upperRightHom b) *
            (ofReal g * ofFinite u) =
              ofReal (upperRightHom t * g) * ofFinite (upperRightHom b * u) :=
          glEquiv.injective (by simp)
        rw [hcomm, habsorb _ _ hb, map_mul, mul_assoc]) hφ
    simpa only [map_mul, mul_assoc] using h

/-! ### Invariance -/

/-- If a Borel measurable function is left invariant under the group `B(ℚ)` of rational upper
triangular matrices, so is its constant term. -/
theorem constantTerm_ofRat_mul
    (hφ : Measurable[borel (GL (Fin 2) (AdeleRing ℤ ℚ)), borel E] φ)
    (hinv : ∀ b : GL (Fin 2) ℚ, b 1 0 = 0 → ∀ x, φ (ofRat b * x) = φ x)
    {b : GL (Fin 2) ℚ} (hb : b 1 0 = 0)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    constantTerm φ (ofRat b * x) = constantTerm φ x := by
  have : SecondCountableTopology unipotentRadical :=
    (finTwoContinuousMulEquiv (R := AdeleRing ℤ ℚ)).toHomeomorph.symm.isEmbedding
      |>.secondCountableTopology
  have hN : ofRat b ∈ Subgroup.normalizer
      (unipotentRadical : Set (GL (Fin 2) (AdeleRing ℤ ℚ))) := by
    refine UpperTriangularGroup.le_normalizer_upperUnitriangularGroup _ _
      (UpperTriangularGroup.mem_iff.2 fun i j hij ↦ ?_)
    obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all
    simp [ofRat_def, hb]
  exact Subgroup.constantTerm_mul_left_of_mem_normalizer _ _ (MonoidHom.mem_range.2 ⟨b, rfl⟩) hN hφ
    (hinv b hb) (apply_mul_of_mem_ofRat_range_inf fun q ↦ hinv _ (by simp)) x

/-- **Vanishing of the constant term on `GL₂⁺(ℝ) × GL₂(𝔸_f)`.** If the constant term of a Borel
measurable left `B(ℚ)`-invariant function vanishes at all `g u` with `g ∈ GL₂⁺(ℝ)` and
`u ∈ GL₂(𝔸_f)`, then it is zero. -/
theorem constantTerm_eq_zero_of_forall_det_pos
    (hφ : Measurable[borel (GL (Fin 2) (AdeleRing ℤ ℚ)), borel E] φ)
    (hinv : ∀ b : GL (Fin 2) ℚ, b 1 0 = 0 → ∀ x, φ (ofRat b * x) = φ x)
    (h : ∀ (g : GL (Fin 2) ℝ) (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)), 0 < g.det.val →
      constantTerm φ (ofReal g * ofFinite u) = 0) : constantTerm φ = 0 := by
  have h' (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (hx : 0 < (glEquiv x).1.det.val) :
      constantTerm φ x = 0 := by
    rw [show x = ofReal (glEquiv x).1 * ofFinite (glEquiv x).2 from glEquiv.injective (by simp)]
    exact h _ _ hx
  funext x
  rcases (glEquiv x).1.det.ne_zero.lt_or_gt with hx | hx
  · -- Multiply by the rational matrix `diag(-1, 1)`.
    rw [← constantTerm_ofRat_mul hφ hinv (b := GeneralLinearGroup.diagonal ![-1, 1]) (by simp)]
    refine h' _ ?_
    rw [map_mul, glEquiv_ofRat, Prod.fst_mul, map_mul, Units.val_mul,
      GeneralLinearGroup.val_det_map]
    simpa [GeneralLinearGroup.val_det_apply] using hx
  · exact h' x hx

end AdelicGL2

end TauCeti
