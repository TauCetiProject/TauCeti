/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Residual
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.Convex.Sequence.Vertex
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.NewtonPolygon.GaussNorm
import TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
import TauCeti.RingTheory.Polynomial.Gauss.Norm

/-!
# Change of uniformizer for ramification polynomials

In a totally ramified extension, replacing a uniformizer multiplies each normalized conjugate
difference by a principal unit of the overfield. Thus the roots of the two ramification
polynomials agree to first order, even if the extension is not Galois. Consequently the
difference of the two polynomials has coefficient valuations strictly above the supporting
line of each Newton face. Ore's residual polynomial on a face of slope `-h/m` therefore
changes by the substitution `X ↦ δ^h X` and by the scalar `δ^(-v_L(ρ_k))`, where `δ` is the
residue of the change unit and `k` is the left abscissa.

## References

* S. Pauli and B. Sinclair, *Enumerating extensions of (π)-adic fields with given invariants*,
  §4, Lemma 4.7 in arXiv:1504.06671v1.
-/

public section

open IsLocalRing ValuativeRel Polynomial
open scoped IntermediateField NNRat

namespace TauCeti

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Field M] [ValuativeRel M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension L M]

/-- The normalized conjugate difference at any embedding changes by a factor of residue one
when the uniformizer of a totally ramified extension is replaced. -/
theorem IsTotallyRamified.exists_residue_one_mul_normalized_conj_sub
    (h : IsTotallyRamified K L) {ξ ξ' : 𝒪[L]} (hξ : Irreducible ξ) (hξ' : Irreducible ξ')
    (σ : L →ₐ[K] M) :
    ∃ z : 𝒪[M], residue 𝒪[M] z = 1 ∧
      (σ (ξ' : L) - algebraMap L M (ξ' : L)) / algebraMap L M (ξ' : L) =
        ((σ (ξ : L) - algebraMap L M (ξ : L)) / algebraMap L M (ξ : L)) * (z : M) := by
  let : Module.Finite K L := finite_of_valuativeExtension K L
  let : ValuativeExtension K M := ValuativeExtension.trans K L M
  let f := σ.integerRingHom
  let g := (IsScalarTower.toAlgHom K L M).integerRingHom
  let u := uniformizerChangeUnit ξ ξ' hξ hξ'
  have hu : ξ * (u : 𝒪[L]) = ξ' := mul_uniformizerChangeUnit ξ ξ' hξ hξ'
  obtain ⟨q, hq⟩ := f.sub_dvd_sub_of_adjoin_singleton_eq_top g
    (h.adjoin_eq_top_of_irreducible hξ) (u : 𝒪[L])
  let z : 𝒪[M] := 1 + f ξ * q * g (↑u⁻¹)
  refine ⟨z, ?_, ?_⟩
  · have hres : residue 𝒪[M] (f ξ) = 0 := by
      have hξres : residue 𝒪[L] ξ = 0 := (residue_eq_zero_iff ξ).mpr hξ.not_isUnit
      rw [← AlgHom.residueFieldHom_residue, hξres, map_zero]
    simp [z, hres]
  · have hfac : f ξ' - g ξ' = (f ξ - g ξ) * (g (u : 𝒪[L]) * z) := by
      have hterm : g (u : 𝒪[L]) * z = g (u : 𝒪[L]) + f ξ * q := by
        dsimp only [z]
        rw [mul_add, mul_one, mul_comm (f ξ * q), ← mul_assoc, ← map_mul, Units.mul_inv, map_one,
          one_mul]
      rw [hterm, ← hu, map_mul, map_mul]
      linear_combination f ξ * hq
    have hfacM := congrArg (algebraMap 𝒪[M] M) hfac
    have hden := congrArg (fun x : 𝒪[L] ↦ algebraMap 𝒪[M] M (g x)) hu
    simp only [map_sub, map_mul, Algebra.algebraMap_ofSubsemiring_apply, f, g,
      AlgHom.coe_integerRingHom_apply, IsScalarTower.coe_toAlgHom'] at hfacM hden
    have huM : algebraMap L M ((u : 𝒪[L]) : L) ≠ 0 :=
      (_root_.map_ne_zero _) |>.mpr (by exact_mod_cast u.ne_zero)
    rw [hfacM, ← hden, ← mul_assoc, mul_right_comm _ _ (z : M), mul_div_mul_right _ _ huM,
      mul_comm _ (z : M), mul_div_assoc, mul_comm]

section Split

variable [TopologicalSpace M] [IsNonarchimedeanLocalField M]

/-- A principal unit has distance at most the inverse residue cardinality from one. -/
private theorem norm_one_sub_le_inv_card_of_residue_one {z : 𝒪[M]} (hz : residue 𝒪[M] z = 1) :
    letI := normalizedNormedField M
    ‖1 - (z : M)‖ ≤ (Nat.card 𝓀[M] : ℝ)⁻¹ := by
  let : NormedField M := normalizedNormedField M
  have hz' : 1 - z ∈ maximalIdeal 𝒪[M] := (residue_eq_zero_iff _).mp (by simp [hz])
  have habs := (normalizedAbsoluteValue_lt_one_iff (K := M) _).mpr
    ((valuation M).mem_maximalIdeal_iff.mp hz')
  have hb := (normalizedAbsoluteValue_lt_iff_le_inv_mul (K := M) one_ne_zero).mp
    (by simpa only [map_one] using habs)
  rw [normalizedNormedField_norm_def, ← NNRat.cast_natCast, ← NNRat.cast_inv, NNRat.cast_le]
  simpa only [map_one, mul_one, AddSubgroupClass.coe_sub, OneMemClass.coe_one] using hb

/-- At every positive radius the Gauss norm of the difference of two monic products whose
paired roots differ by principal-unit factors is strictly smaller than the norm of the first
product. -/
private theorem gaussNorm_sub_prod_lt {ι : Type*} (s : Finset ι) {x y : ι → M}
    (hxy : ∀ i ∈ s, ∃ z : 𝒪[M], residue 𝒪[M] z = 1 ∧ y i = x i * (z : M))
    {c : ℝ} (hc : 0 < c) :
    letI := normalizedNormedField M
    let v := NormedField.toAbsoluteValue M
    ((∏ i ∈ s, (X - C (y i))) - ∏ i ∈ s, (X - C (x i))).gaussNorm v c <
      (∏ i ∈ s, (X - C (x i))).gaussNorm v c := by
  let : NormedField M := normalizedNormedField M
  let : IsUltrametricDist M := normalizedNormedField_isUltrametricDist M
  let v := NormedField.toAbsoluteValue M
  have hv := NormedField.isNonarchimedean_toAbsoluteValue M
  let : IsAbsoluteValue (gaussNorm v c) := gaussNorm_isAbsoluteValue hv hc
  let A : AbsoluteValue M[X] ℝ := IsAbsoluteValue.toAbsoluteValue (gaussNorm v c)
  have hA : IsNonarchimedean A := isNonarchimedean_gaussNorm v hv hc.le
  let : SeminormedCommRing (WithAbs A) :=
    { (inferInstance : NormedRing (WithAbs A)), (inferInstance : CommRing (WithAbs A)) with }
  let : IsUltrametricDist (WithAbs A) := hA.isUltrametricDist_withAbs
  let e := (WithAbs.equiv A).symm
  let f : ι → M[X] := fun i ↦ X - C (y i)
  let g : ι → M[X] := fun i ↦ X - C (x i)
  let δ : ℝ := (Nat.card 𝓀[M] : ℝ)⁻¹
  have hδ : 0 ≤ δ := by positivity
  have hlt : δ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast one_lt_natCard_residueField (K := M))
  have hclose (i : ι) (hi : i ∈ s) : A (f i) = A (g i) ∧ A (f i - g i) ≤ δ * A (g i) := by
    obtain ⟨z, hz, heq⟩ := hxy i hi
    have hzu : IsUnit z := by
      rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, hz]
      exact one_ne_zero
    have hzn : ‖(z : M)‖ = 1 := by
      rw [normalizedNormedField_norm_def, ← hzu.unit_spec, normalizedAbsoluteValue_coe_unit]
      norm_cast
    have hsmall := norm_one_sub_le_inv_card_of_residue_one hz
    have hsub : f i - g i = C (x i * (1 - (z : M))) := by
      simp only [f, g, heq, mul_sub, mul_one, map_sub]
      abel
    have hnorm (a : M) : A (X - C a) = max c ‖a‖ := gaussNorm_X_sub_C (v := v) hc.le a
    constructor
    · dsimp only [f, g]
      rw [hnorm, hnorm, heq, norm_mul, hzn, mul_one]
    · have hC (a : M) : A (C a) = ‖a‖ := gaussNorm_C v c a
      rw [hsub, hC, show A (g i) = max c ‖x i‖ from hnorm _, norm_mul, mul_comm ‖x i‖]
      exact (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ)
  have hprod := norm_prod_sub_prod_le_mul_prod (s := s) (f := e ∘ f) (g := e ∘ g)
    (M := A ∘ g) hδ (fun i hi ↦ (hclose i hi).1.le) (fun _ _ ↦ le_rfl)
    (fun i hi ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← map_sub]
      exact (hclose i hi).2)
  have hpos : 0 < ∏ i ∈ s, A (g i) := Finset.prod_pos (fun i _ ↦ A.pos (X_sub_C_ne_zero (x i)))
  simp only [Function.comp_apply, ← map_prod, ← map_sub, WithAbs.norm_eq_apply_ofAbs] at hprod
  rw [← map_prod] at hpos
  exact hprod.trans_lt (mul_lt_of_lt_one_left hpos hlt)

variable [Algebra.IsSeparable K L]

omit [ValuativeRel M] [ValuativeExtension L M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] in
/-- In a splitting overfield, the ramification polynomial of a monic Eisenstein generator
factors over the normalized conjugate differences, indexed by the base-field embeddings. -/
private theorem map_ramificationPolynomial_eq_prod {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) (hm : φ.Monic) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α)
    (hgen : K⟮α⟯ = ⊤) (hsplit : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits) :
    let : Module.Finite K L := finite_of_valuativeExtension K L
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).map (algebraMap L M) =
      ∏ σ : L →ₐ[K] M, (X - C ((σ α - algebraMap L M α) / algebraMap L M α)) := by
  let : Module.Finite K L := finite_of_valuativeExtension K L
  dsimp only
  obtain ⟨-, -, -, hα, -, -⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  rw [(splits_map_ramificationPolynomial α hsplit).eq_prod_roots_of_monic
      (((hm.map _).ramificationPolynomial hα).map _),
    roots_map_ramificationPolynomial _ hα, ← hφ.map_univ_algHom_eq_roots hroot hgen,
    Multiset.map_map, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

end Split

section Faces

variable [Algebra.IsSeparable K L] {φ φ' : 𝒪[K][X]} {ξ ξ' : 𝒪[L]}
  (hφ : φ.IsEisensteinAt 𝓂[K]) (hm : φ.Monic)
  (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot (ξ : L))
  (hgen : K⟮(ξ : L)⟯ = ⊤)
  (hφ' : φ'.IsEisensteinAt 𝓂[K]) (hm' : φ'.Monic)
  (hroot' : ((φ'.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot (ξ' : L))
  (hgen' : K⟮(ξ' : L)⟯ = ⊤)

local notation "ρ" => ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) (ξ : L)
local notation "ρ'" => ramificationPolynomial (φ'.map (algebraMap 𝒪[K] K)) (ξ' : L)
local notation "vL" => Valuation.normalizedRealAddVal (valuation L)
local notation "vM" => Valuation.normalizedRealAddVal (valuation M)

include hφ hm hroot hgen hφ' hm' hroot' hgen' in
private theorem gaussNorm_map_ramificationPolynomial_sub_lt
    [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    (hsplit : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits)
    (hsplit' : ((φ'.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits)
    {c : ℝ} (hc : 0 < c) :
    letI := normalizedNormedField M
    let v := NormedField.toAbsoluteValue M
    ((ρ' - ρ).map (algebraMap L M)).gaussNorm v c < ((ρ).map (algebraMap L M)).gaussNorm v c := by
  let : Module.Finite K L := finite_of_valuativeExtension K L
  obtain ⟨hξint, hi, hξ, -, -, -⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  obtain ⟨hξ'int, -, hξ', -, -, -⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ' hroot' hgen'
  have htr := isTotallyRamified_of_eisenstein_adjoin_eq_top hφ hi hgen
  dsimp only
  rw [Polynomial.map_sub, map_ramificationPolynomial_eq_prod hφ' hm' hroot' hgen' hsplit',
    map_ramificationPolynomial_eq_prod hφ hm hroot hgen hsplit]
  exact gaussNorm_sub_prod_lt Finset.univ
    (fun σ _ ↦ htr.exists_residue_one_mul_normalized_conj_sub hξ hξ' σ) hc

variable {s : ℝ} {k l : ℕ}

include hφ hm hroot hgen hφ' hm' hroot' hgen' in
private theorem lt_normalizedRealAddVal_coeff_sub_of_splits
    [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    (hsplit : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits)
    (hsplit' : ((φ'.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits)
    (hf : IsFiniteFace ((ρ).newtonPolygon vL) s k (k + l)) (i : ℕ) :
    (((vL ((ρ).coeff k)).untop₀ + s * ((i : ℝ) - k) : ℝ) : WithTop ℝ) <
      vL ((ρ').coeff i - (ρ).coeff i) := by
  let : NormedField M := normalizedNormedField M
  let b : ℝ := Nat.card 𝓀[M]
  have hb : 1 < b := by exact_mod_cast one_lt_natCard_residueField (K := M)
  have hv (x : M) (hx : x ≠ 0) :=
    normalizedNormedField_norm_eq_rpow_neg_normalizedRealAddVal_valuation hx
  let e : ℝ := ramificationIndex L M
  have he : 0 < e := Nat.cast_pos.mpr (ramificationIndex_pos (K := L) (L := M))
  let v := NormedField.toAbsoluteValue M
  let t := e * s
  let c := e * ((vL ((ρ).coeff k)).untop₀ - s * k)
  let p := (ρ).map (algebraMap L M)
  let q := (ρ' - ρ).map (algebraMap L M)
  have hline (j : ℕ) : ((c + t * j : ℝ) : WithTop ℝ) ≤ vM (p.coeff j) := by
    have hj := (isSupportingLine_iff_forall.mp
      (hf.isSupportingLine_untop₀_sub ⟨le_rfl, hf.left_le_right⟩) j).trans
      (((ρ).isLowerConvexEnvelope_newtonPolygon vL).le j)
    rw [((ρ).isLowerConvexEnvelope_newtonPolygon vL).eq_left_of_isFiniteFace hf] at hj
    rw [coeff_map, normalizedRealAddVal_valuation_algebraMap]
    have hj' := (WithTop.map_le_map_iff (e * ·) (fun {_ _} ↦ mul_le_mul_iff_right₀ he)).mpr hj
    simpa only [WithTop.map_coe, c, t, e, mul_add, mul_assoc] using hj'
  obtain ⟨j, hj⟩ := exists_eq_gaussNorm v (b ^ t) p
  have hp : p.gaussNorm v (b ^ t) ≤ b ^ (-c) := by
    rw [hj]
    simpa only [coeff_coe, v, NormedField.toAbsoluteValue_apply] using
      (PowerSeries.norm_coeff_mul_rpow_pow_le_iff (p : PowerSeries M) vM hb hv j t c).mpr
        (by simpa only [coeff_coe] using hline j)
  have hq := (le_gaussNorm v q (Real.rpow_nonneg (zero_lt_one.trans hb).le t) i).trans_lt
    ((gaussNorm_map_ramificationPolynomial_sub_lt hφ hm hroot hgen hφ' hm' hroot' hgen'
      hsplit hsplit' (Real.rpow_pos_of_pos (zero_lt_one.trans hb) t)).trans_le hp)
  by_contra! hn
  have hi : vM (q.coeff i) ≤ ((c + t * i : ℝ) : WithTop ℝ) := by
    rw [coeff_map, coeff_sub, normalizedRealAddVal_valuation_algebraMap]
    have hi' := (WithTop.map_le_map_iff (e * ·) (fun {_ _} ↦ mul_le_mul_iff_right₀ he)).mpr hn
    convert hi' using 1
    simp only [WithTop.map_coe, c, t]
    congr 1
    ring
  have hqi : (q : PowerSeries M).coeff i ≠ 0 := by
    rw [coeff_coe]
    intro hz
    rw [hz, AddValuation.map_zero] at hi
    exact WithTop.not_top_le_coe _ hi
  have hw := PowerSeries.norm_coeff_mul_rpow_pow_eq (q : PowerSeries M) vM hb hv hqi t
  rw [coeff_coe] at hw
  rw [NormedField.toAbsoluteValue_apply, hw, Real.rpow_lt_rpow_left_iff hb] at hq
  have hbound := WithTop.untop₀_le_untop₀ WithTop.coe_ne_top hi
  rw [WithTop.untop₀_coe] at hbound
  linarith

include hφ hm hroot hgen hφ' hm' hroot' hgen' in
/-- The coefficient differences of two monic ramification polynomials for the same extension
lie strictly above every finite face's supporting line. In particular, the coefficients
along that line have the same initial forms before changing the normalizing uniformizer. -/
theorem lt_normalizedRealAddVal_coeff_sub_of_isFiniteFace
    (hf : IsFiniteFace ((ρ).newtonPolygon vL) s k (k + l)) (i : ℕ) :
    (((vL ((ρ).coeff k)).untop₀ + s * ((i : ℝ) - k) : ℝ) : WithTop ℝ) <
      vL ((ρ').coeff i - (ρ).coeff i) := by
  let f := φ.map (algebraMap 𝒪[K] K)
  let f' := φ'.map (algebraMap 𝒪[K] K)
  let g := (f * f').map (algebraMap K L)
  let F := g.SplittingField
  let : ValuativeRel F := algebraicExtensionValuativeRel L F
  let : TopologicalSpace F := algebraicExtensionNormedFieldTopology L F
  let : IsNonarchimedeanLocalField F := finiteExtension_isNonarchimedeanLocalField L F
  let : ValuativeExtension L F := algebraicExtension_valuativeExtension L F
  have hsplit : ((f * f').map (algebraMap K F)).Splits := by
    rw [IsScalarTower.algebraMap_eq K L F, ← Polynomial.map_map]
    exact Polynomial.SplittingField.splits g
  rw [Polynomial.map_mul] at hsplit
  obtain ⟨hsp, hsp'⟩ := (splits_mul ((hm.map _).map _).ne_zero
    ((hm'.map _).map _).ne_zero).mp hsplit
  exact lt_normalizedRealAddVal_coeff_sub_of_splits hφ hm hroot hgen hφ' hm' hroot' hgen'
    hsp hsp' hf i

open scoped WithZero in
include hφ hroot hgen hφ' hroot' hgen' in
private theorem log_normalizedValuationWithZero_coeff_eq_of_isFiniteFace
    (hf : IsFiniteFace ((ρ).newtonPolygon vL) s k (k + l)) :
    WithZero.log (normalizedValuationWithZero L ((ρ').coeff k)) =
      WithZero.log (normalizedValuationWithZero L ((ρ).coeff k)) := by
  have hp := newtonPolygon_ramificationPolynomial_eq hφ hroot hgen hφ' hroot' hgen'
  have hf' : IsFiniteFace ((ρ').newtonPolygon vL) s k (k + l) := hp ▸ hf
  have hval : vL ((ρ').coeff k) = vL ((ρ).coeff k) := by
    rw [← ((ρ').isLowerConvexEnvelope_newtonPolygon vL).eq_left_of_isFiniteFace hf',
      ← ((ρ).isLowerConvexEnvelope_newtonPolygon vL).eq_left_of_isFiniteFace hf, hp]
  simpa only [untop₀_normalizedRealAddVal_valuation, Int.cast_inj] using
    congrArg WithTop.untop₀ hval

open scoped WithZero in
include hφ hm hroot hgen hφ' hm' hroot' hgen' in
/-- If `ξ' = ξ * u`, the coefficient of index `j` in Ore's residual polynomial for the
face of slope `-h/m` and left abscissa `k` is multiplied by the residue of `u` to the
power `j * h - v_L(ρ_k)`. The formula includes coefficients above the face, which reduce
to zero in both normalizations. -/
theorem coeff_residualPolynomial_eq_mul_of_uniformizer_change {h m : ℕ} (hm₀ : 0 < m)
    (hf : IsFiniteFace ((ρ).newtonPolygon vL) (-(h : ℝ) / m) k (k + l))
    (u : 𝒪[L]ˣ) (hu : ξ * (u : 𝒪[L]) = ξ') (j : ℕ) :
    (residualPolynomial (φ'.map (algebraMap 𝒪[K] K)) (ξ' : L) k l h m).coeff j =
      (residue 𝒪[L] (u : 𝒪[L])) ^
          ((j * h : ℤ) - WithZero.log (normalizedValuationWithZero L ((ρ).coeff k))) *
        (residualPolynomial (φ.map (algebraMap 𝒪[K] K)) (ξ : L) k l h m).coeff j := by
  rcases le_or_gt j (l / m) with hj | hj
  · have hlog := log_normalizedValuationWithZero_coeff_eq_of_isFiniteFace hφ hroot hgen
      hφ' hroot' hgen' hf
    obtain ⟨_, _, _, hξ, hξv, _⟩ :=
      irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
    have hmem := mem_integer_mul_zpow_of_isFiniteFace hm₀ hξv hf j
    let i := j * m + k
    let n : ℤ := (j * h : ℤ) - WithZero.log (normalizedValuationWithZero L ((ρ).coeff k))
    have hdiff := lt_normalizedRealAddVal_coeff_sub_of_isFiniteFace hφ hm hroot hgen hφ' hm'
      hroot' hgen' hf i
    have hn : (n : ℝ) =
        -((vL ((ρ).coeff k)).untop₀ + (-(h : ℝ) / m) * ((i : ℝ) - k)) := by
      dsimp only [n, i]
      rw [untop₀_normalizedRealAddVal_valuation]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr hm₀.ne']
      ring
    have hd : 0 < vL (((ρ').coeff i - (ρ).coeff i) * (ξ : L) ^ n) := by
      rw [(vL).map_mul, normalizedRealAddVal_valuation_zpow_of_ne_zero hξ, hξv,
        WithTop.untop₀_one, mul_one]
      convert WithTop.add_lt_add_right (WithTop.coe_ne_top (a := (n : ℝ))) hdiff using 1
      rw [← WithTop.coe_add, hn, add_neg_cancel, WithTop.coe_zero]
    let x : 𝒪[L] := ⟨(ρ).coeff i * (ξ : L) ^ n, hmem⟩
    let d : 𝒪[L] := ⟨((ρ').coeff i - (ρ).coeff i) * (ξ : L) ^ n,
      mem_integer_iff_normalizedRealAddVal_valuation_nonneg.mpr hd.le⟩
    have hdr : residue 𝒪[L] d = 0 := (residue_eq_zero_iff d).mpr
      (mem_maximalIdeal_iff_normalizedRealAddVal_valuation_pos.mpr hd)
    have key : algebraMap 𝒪[L] L ((x + d) * ↑(u ^ n)) = (ρ').coeff i * (ξ' : L) ^ n := by
      have hmul : (ξ : L) * ((u : 𝒪[L]) : L) = (ξ' : L) := by
        simpa only [map_mul, Algebra.algebraMap_ofSubsemiring_apply] using
          congrArg (algebraMap 𝒪[L] L) hu
      simp only [map_mul, map_add, map_units_zpow, Algebra.algebraMap_ofSubsemiring_apply, x, d]
      rw [← add_mul, add_comm ((ρ).coeff i), sub_add_cancel, mul_assoc, ← mul_zpow, hmul]
    have hmem' : (ρ').coeff i * (ξ' : L) ^ n ∈ 𝒪[L] := by
      rw [← key, Algebra.algebraMap_ofSubsemiring_apply]
      exact ((x + d) * ↑(u ^ n) : 𝒪[L]).property
    have hmem'' : (ρ').coeff i * (ξ' : L) ^
        ((j * h : ℤ) - WithZero.log (normalizedValuationWithZero L ((ρ').coeff k))) ∈ 𝒪[L] :=
      hlog.symm ▸ hmem'
    rw [coeff_residualPolynomial_of_mem_integer hj hmem'',
      coeff_residualPolynomial_of_mem_integer hj hmem]
    have heq : (⟨(ρ').coeff i * (ξ' : L) ^
        ((j * h : ℤ) - WithZero.log (normalizedValuationWithZero L ((ρ').coeff k))), hmem''⟩ :
        𝒪[L]) = (x + d) * ↑(u ^ n) := Subtype.ext (by
      simpa only [Subtype.coe_mk, hlog, Algebra.algebraMap_ofSubsemiring_apply] using key.symm)
    rw [heq, map_mul, map_add, hdr, add_zero, map_units_zpow, mul_comm]
  · rw [coeff_residualPolynomial_eq_zero_of_lt _ _ _ _ _ _ hj,
      coeff_residualPolynomial_eq_zero_of_lt _ _ _ _ _ _ hj, mul_zero]

open scoped WithZero in
include hφ hm hroot hgen hφ' hm' hroot' hgen' in
/-- On a finite face of slope `-h/m`, changing the uniformizer by a unit with residue `δ`
substitutes `δ^h X` in Ore's residual polynomial and multiplies it by `δ^(-v_L(ρ_k))`. -/
theorem residualPolynomial_eq_C_mul_comp_of_uniformizer_change {h m : ℕ} (hm₀ : 0 < m)
    (hf : IsFiniteFace ((ρ).newtonPolygon vL) (-(h : ℝ) / m) k (k + l))
    (u : 𝒪[L]ˣ) (hu : ξ * (u : 𝒪[L]) = ξ') :
    let δ := residue 𝒪[L] (u : 𝒪[L])
    residualPolynomial (φ'.map (algebraMap 𝒪[K] K)) (ξ' : L) k l h m =
      C (δ ^ (-WithZero.log (normalizedValuationWithZero L ((ρ).coeff k)))) *
        (residualPolynomial (φ.map (algebraMap 𝒪[K] K)) (ξ : L) k l h m).comp (C (δ ^ h) * X) := by
  let δ := residue 𝒪[L] (u : 𝒪[L])
  have hδ : δ ≠ 0 := (u.isUnit.map (residue 𝒪[L])).ne_zero
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff,
    coeff_residualPolynomial_eq_mul_of_uniformizer_change hφ hm hroot hgen hφ' hm' hroot' hgen'
      hm₀ hf u hu, sub_eq_add_neg, zpow_add₀ hδ, ← Int.natCast_mul, zpow_natCast,
    Nat.mul_comm j h, pow_mul]
  ac_rfl

end Faces

end TauCeti
