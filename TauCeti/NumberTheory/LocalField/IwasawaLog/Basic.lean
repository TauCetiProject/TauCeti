/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.IwasawaLog.Decomposition
public import TauCeti.NumberTheory.LocalField.UnitFiltration.PadicModule
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.LocalField.DeepUnits.Basic
import TauCeti.NumberTheory.LocalField.RingHom.Padic
import TauCeti.NumberTheory.Padics.Complex.IwasawaLog
import TauCeti.NumberTheory.Padics.Module
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# The Iwasawa logarithm of a finite extension of `ℚ_[p]`

The p-adic absolute value on a finite extension of `ℚ_[p]` permits the construction
`TauCeti.localIwasawaLog` on its given topological field. The resulting logarithm uses the
principal-unit series and vanishes at the rational prime `p`. The construction uses a power
that brings an element into the product of the principal units and the integer powers of `p`,
as supplied by `TauCeti.hasIwasawaDecomposition_finitePadicExtension`.

The logarithm on integral units has kernel the roots of unity and the same image as on principal
units. The image is an open `ℤ_[p]`-submodule of the field. For absolute ramification index
one and odd `p`, the logarithm on principal units identifies them with `p 𝒪[K]`.
If the absolute ramification index `e` satisfies `e < (p - 1) * i`, the logarithm is injective
on `unitFiltration K i` and has image `𝓂[K] ^ i` in `K`.

## Main results

* `TauCeti.existsUnique_isIwasawaLog_of_finiteDimensional` gives existence and uniqueness on
  finite normed extensions of `ℚ_[p]`, and
  `TauCeti.isIwasawaLog_localIwasawaLog_of_finiteDimensional` identifies the logarithm as
  `TauCeti.localIwasawaLog`.
* `TauCeti.IsIwasawaLog.map_algHom_of_finiteDimensional` identifies the restriction along
  an embedding of a finite extension with its intrinsic logarithm.
* `TauCeti.localIwasawaLog_norm_eq_trace` carries relative norms to traces, including at zero, and
  `TauCeti.IsIwasawaLog.map_norm_eq_trace` does so for any two normalized logarithms.
* `TauCeti.finiteExtensionIwasawaLog_exp` inverts the exponential for `e < (p - 1) * i`.
* `TauCeti.IsIwasawaLog.map_mem_adjoin_simple` and `TauCeti.IsIwasawaLog.map_mem_intermediateField`
  give preservation of simple algebraic extensions and all algebraic intermediate fields.
* `TauCeti.finiteExtensionIwasawaLog` and `TauCeti.finiteExtensionIwasawaLogHom` are the normalized
  logarithm and its bundled restriction to the multiplicative group.
* `TauCeti.finiteExtensionIwasawaLog_map_of_continuous` compares it across field embeddings.
* `TauCeti.finiteExtensionIwasawaLog_eq_zero_iff` characterizes its kernel on integral units.
* `TauCeti.principalUnitIwasawaLog` is the linear logarithm on principal units, with open range.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Proposition 5.4.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  [arXiv:2412.04241v2](https://arxiv.org/abs/2412.04241v2), §3.1 identifies the Iwasawa branch
  by `log(p) = 0`.
-/

public section

open ValuativeRel NormedSpace Multiplicative

namespace TauCeti

/-- A finite normed extension of the p-adics has a unique normalized Iwasawa logarithm. -/
theorem existsUnique_isIwasawaLog_of_finiteDimensional (p : ℕ) [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∃! L : K → K, IsIwasawaLog p L := by
  have := FiniteDimensional.completeSpace ℚ_[p] K
  exact existsUnique_isIwasawaLog (hasIwasawaDecomposition_finiteDimensional p K)

/-- On a finite normed extension of the p-adics, `localIwasawaLog` is an Iwasawa logarithm. -/
theorem isIwasawaLog_localIwasawaLog_of_finiteDimensional (p : ℕ) [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    IsIwasawaLog p (localIwasawaLog p K) := by
  have := FiniteDimensional.completeSpace ℚ_[p] K
  exact isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_finiteDimensional p K)

/-- An Iwasawa logarithm restricts along any p-adic embedding of a finite extension to
the intrinsic logarithm of that extension. In particular it preserves the embedded field. -/
theorem IsIwasawaLog.map_algHom_of_finiteDimensional {p : ℕ} [Fact p.Prime]
    {K E : Type*} [NormedField K] [NormedField E] [NormedAlgebra ℚ_[p] K]
    [NormedAlgebra ℚ_[p] E] [FiniteDimensional ℚ_[p] K] {L : E → E}
    (hL : IsIwasawaLog p L) (f : K →ₐ[ℚ_[p]] E) (x : K) :
    f (localIwasawaLog p K x) = L (f x) := by
  have := FiniteDimensional.completeSpace ℚ_[p] K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hK := hasIwasawaDecomposition_finiteDimensional p K
  exact (isIwasawaLog_localIwasawaLog hK).map_of_continuous hL hK f
    f.toLinearMap.continuous_of_finiteDimensional x

/-- The normalized logarithm carries the relative norm to the trace of the logarithm
in a tower of finite extensions of the p-adics. This includes the value at zero. -/
theorem localIwasawaLog_norm_eq_trace (p : ℕ) [Fact p.Prime] (F : Type*) {E : Type*}
    [NormedField F] [NormedField E] [NormedAlgebra ℚ_[p] F] [NormedAlgebra ℚ_[p] E]
    [Algebra F E] [FiniteDimensional ℚ_[p] E] (x : E) :
    localIwasawaLog p F (Algebra.norm F x) = Algebra.trace F E (localIwasawaLog p E x) := by
  -- Uniqueness of the map from the p-adics makes the scalar actions compatible.
  have := subsingleton_ringHom_padic_of_isReduced p E
  have : IsScalarTower ℚ_[p] F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have := FiniteDimensional.right ℚ_[p] F E
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have := FiniteDimensional.left ℚ_[p] F E
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  -- Inferring torsion-freeness through the completion exhausts instance search.
  have : Module.IsTorsionFree ℚ_[p] ℂ_[p] := DivisionSemiring.to_moduleIsTorsionFree
  let ι : F →ₐ[ℚ_[p]] ℂ_[p] := IsAlgClosed.lift
  let _ := ι.toRingHom.toAlgebra
  have hL := isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_padicComplex p)
  -- After embedding F in the completed algebraic closure, both sides are sums over
  -- the F-embeddings of E.
  have hmap := hL.map_algHom_of_finiteDimensional (IsScalarTower.toAlgHom ℚ_[p] F ℂ_[p])
  simp only [IsScalarTower.toAlgHom_apply] at hmap
  apply (algebraMap F ℂ_[p]).injective
  rw [hmap, Algebra.norm_eq_prod_embeddings, trace_eq_sum_embeddings,
    hL.map_prod _ (fun σ _ ↦ (map_ne_zero σ).mpr hx)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simpa only [AlgHom.restrictScalars_apply] using
    (hL.map_algHom_of_finiteDimensional (σ.restrictScalars ℚ_[p]) x).symm

/-- Any normalized Iwasawa logarithms of the two fields in a tower of finite extensions of the
p-adics carry the relative norm to the trace. Neither normalization can be dropped: for
`F = E = ℚ_[p]`, a nonzero constant function in place of one of the logarithms fails at `x = 1`. -/
theorem IsIwasawaLog.map_norm_eq_trace {p : ℕ} [Fact p.Prime] {F E : Type*}
    [NormedField F] [NormedField E] [NormedAlgebra ℚ_[p] F] [NormedAlgebra ℚ_[p] E]
    [Algebra F E] [FiniteDimensional ℚ_[p] E] {L_F : F → F} {L_E : E → E}
    (hF : IsIwasawaLog p L_F) (hE : IsIwasawaLog p L_E) (x : E) :
    L_F (Algebra.norm F x) = Algebra.trace F E (L_E x) := by
  have := subsingleton_ringHom_padic_of_isReduced p E
  have : IsScalarTower ℚ_[p] F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have := FiniteDimensional.left ℚ_[p] F E
  -- Restriction along the identity compares each logarithm with the canonical one.
  exact (hF.map_algHom_of_finiteDimensional (.id ℚ_[p] F) _).symm.trans <|
    (localIwasawaLog_norm_eq_trace p F x).trans <|
      congrArg _ (hE.map_algHom_of_finiteDimensional (.id ℚ_[p] E) x)

open IntermediateField in
/-- The logarithm of an algebraic element belongs to the field it generates. -/
theorem IsIwasawaLog.map_mem_adjoin_simple {p : ℕ} [Fact p.Prime]
    {E : Type*} [NormedField E] [NormedAlgebra ℚ_[p] E] {L : E → E}
    (hL : IsIwasawaLog p L) {x : E} (hx : IsAlgebraic ℚ_[p] x) : L x ∈ ℚ_[p]⟮x⟯ := by
  let F := ℚ_[p]⟮x⟯
  have : FiniteDimensional ℚ_[p] F := adjoin.finiteDimensional hx.isIntegral
  let y : F := ⟨x, mem_adjoin_simple_self _ _⟩
  have hy : F.val y = x := rfl
  have he := hL.map_algHom_of_finiteDimensional F.val y
  rw [hy] at he
  rw [← he]
  exact (localIwasawaLog p F y).property

/-- An Iwasawa logarithm preserves every algebraic intermediate field over `ℚ_[p]`. -/
theorem IsIwasawaLog.map_mem_intermediateField {p : ℕ} [Fact p.Prime]
    {E : Type*} [NormedField E] [NormedAlgebra ℚ_[p] E] {L : E → E}
    (hL : IsIwasawaLog p L) {F : IntermediateField ℚ_[p] E} [Algebra.IsAlgebraic ℚ_[p] F]
    {x : E} (hx : x ∈ F) : L x ∈ F := by
  have ha : IsAlgebraic ℚ_[p] x :=
    IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : F))
  exact IntermediateField.adjoin_simple_le_iff.mpr hx (hL.map_mem_adjoin_simple ha)

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

variable (K) in
/-- The Iwasawa logarithm on a finite extension `K` of `ℚ_[p]`, with value zero at `p` and at
zero. Its restriction to the principal units is the logarithm series. -/
noncomputable def finiteExtensionIwasawaLog (x : K) : K :=
  letI := padicNormedField K p
  localIwasawaLog p K x

variable (K) in
/-- On the given field endowed with its spectral norm, the finite-extension logarithm is
the general Iwasawa logarithm. -/
theorem finiteExtensionIwasawaLog_def (x : K) :
    let _ := padicNormedField K p
    finiteExtensionIwasawaLog K p x = localIwasawaLog p K x :=
  (rfl)

variable (K) in
/-- The finite-extension logarithm has the defining properties of the Iwasawa logarithm for
the spectral p-adic norm. -/
theorem isIwasawaLog_finiteExtensionIwasawaLog :
    let _ := padicNormedField K p
    IsIwasawaLog p (finiteExtensionIwasawaLog K p) := by
  let _ := padicNormedField K p
  let _ := padicNormedAlgebra K p
  exact isIwasawaLog_localIwasawaLog (hasIwasawaDecomposition_finitePadicExtension K p)

/-- The finite-extension Iwasawa logarithm commutes with continuous field embeddings into a
normed field equipped with an Iwasawa logarithm. -/
theorem finiteExtensionIwasawaLog_map_of_continuous {E : Type*} [NormedField E] {L : E → E}
    (hL : IsIwasawaLog p L) (f : K →+* E) (hf : Continuous f) (x : K) :
    f (finiteExtensionIwasawaLog K p x) = L (f x) := by
  let _ := padicNormedField K p
  have := FinitePadicExtension.charZero K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).map_of_continuous hL
    (hasIwasawaDecomposition_finitePadicExtension K p) f hf x

variable (K) in
/-- The Iwasawa logarithm of the identity is zero. -/
@[simp] theorem finiteExtensionIwasawaLog_one : finiteExtensionIwasawaLog K p 1 = 0 := by
  let _ := padicNormedField K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).map_one

variable (K) in
/-- The totalized Iwasawa logarithm is zero at zero. -/
@[simp] theorem finiteExtensionIwasawaLog_zero : finiteExtensionIwasawaLog K p 0 = 0 := by
  let _ := padicNormedField K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).map_zero

variable (K) in
/-- The Iwasawa logarithm is normalized to vanish at the rational prime `p`. -/
@[simp] theorem finiteExtensionIwasawaLog_natCast_p : finiteExtensionIwasawaLog K p p = 0 := by
  let _ := padicNormedField K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).map_p

/-- On principal units the Iwasawa logarithm agrees with the logarithm series. -/
theorem finiteExtensionIwasawaLog_eq_log {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    finiteExtensionIwasawaLog K p (u : K) = log (u : K) := by
  let _ := padicNormedField K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).map_of_norm_sub_one_lt_one
    ((mem_unitFiltration_one_iff_padicNormedField_norm_sub_one_lt_one p u).mp hu)

/-- The Iwasawa logarithm inverts the exponential on each power of the maximal ideal
whose depth exceeds the absolute ramification index divided by `p - 1`. -/
theorem finiteExtensionIwasawaLog_exp {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i)
    (x : (𝓂[K] ^ i : Ideal 𝒪[K])) :
    finiteExtensionIwasawaLog K p (exp (x : K)) = x := by
  obtain ⟨u, hu, he⟩ := exists_mem_unitFiltration_eq_exp hi x
  have hu₁ := unitFiltration_antitone (one_le_of_absoluteRamificationIndex_lt_sub_one_mul hi) hu
  simpa only [he, log_exp_of_mem_maximalIdeal_pow hi x] using finiteExtensionIwasawaLog_eq_log p hu₁

variable (K) in
/-- The Iwasawa logarithm on the multiplicative group of a finite extension of `ℚ_[p]`, as a
continuous homomorphism to the additive field. -/
noncomputable def finiteExtensionIwasawaLogHom : Kˣ →ₜ* Multiplicative K := by
  letI := padicNormedField K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).toContinuousMonoidHom

variable (K) in
/-- Evaluation of the bundled Iwasawa logarithm on a nonzero element. -/
@[simp]
theorem finiteExtensionIwasawaLogHom_apply (u : Kˣ) :
    finiteExtensionIwasawaLogHom K p u = ofAdd (finiteExtensionIwasawaLog K p (u : K)) := by
  let _ := padicNormedField K p
  exact (isIwasawaLog_finiteExtensionIwasawaLog K p).toContinuousMonoidHom_apply u

/-- The Iwasawa logarithm is injective on a step of the filtration beyond the ramification
bound, even when it has a kernel on the full group of principal units. -/
theorem finiteExtensionIwasawaLog_unitFiltration_injective {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i) :
    Function.Injective
      (fun u : unitFiltration K i ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) := by
  intro u v huv
  have hi₀ := one_le_of_absoluteRamificationIndex_lt_sub_one_mul hi
  apply log_unitFiltration_injective hi
  exact (finiteExtensionIwasawaLog_eq_log p (unitFiltration_antitone hi₀ u.property)).symm.trans
    (huv.trans (finiteExtensionIwasawaLog_eq_log p (unitFiltration_antitone hi₀ v.property)))

/-- On integral units the zeroes of the Iwasawa logarithm are exactly the roots of unity.
The assertion includes roots of `p`-power order. -/
theorem finiteExtensionIwasawaLog_eq_zero_iff {u : Kˣ} (hu : u ∈ unitFiltration K 0) :
    finiteExtensionIwasawaLog K p (u : K) = 0 ↔ IsOfFinOrder u := by
  let _ := padicNormedField K p
  have := FinitePadicExtension.charZero K p
  have hlog := isIwasawaLog_finiteExtensionIwasawaLog K p
  refine ⟨fun hz ↦ ?_, fun hfin ↦ ?_⟩
  · let i := absoluteRamificationIndex K p + 1
    have hi : absoluteRamificationIndex K p < (p - 1) * i :=
      absoluteRamificationIndex_lt_sub_one_mul_succ K p
    let n := (unitFiltration K i).relIndex (unitFiltration K 0)
    have hn : n ≠ 0 := Subgroup.relIndex_ne_zero
    have hu' : u ^ n ∈ unitFiltration K i := Subgroup.pow_relIndex_mem _ hu
    have hpow : finiteExtensionIwasawaLogHom K p (u ^ n) =
        finiteExtensionIwasawaLogHom K p 1 := by
      rw [map_pow, finiteExtensionIwasawaLogHom_apply, hz, ofAdd_zero, one_pow, map_one]
    have h := finiteExtensionIwasawaLog_unitFiltration_injective p hi
      (a₁ := ⟨u ^ n, hu'⟩) (a₂ := 1)
      (ofAdd.injective (by simpa only [finiteExtensionIwasawaLogHom_apply, Subgroup.coe_one]
        using hpow))
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, congrArg Subtype.val h⟩
  · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact hlog.eq_zero_of_pow_eq_one hn (by simpa using congrArg Units.val h)

/-- For every sufficiently deep step of the unit filtration, the image of the Iwasawa logarithm
is the corresponding power of the maximal ideal inside the field. -/
theorem range_finiteExtensionIwasawaLog_unitFiltration {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i) :
    Set.range (fun u : unitFiltration K i ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) =
      Subtype.val '' ((𝓂[K] ^ i : Ideal 𝒪[K]) : Set 𝒪[K]) := by
  have hi₀ := one_le_of_absoluteRamificationIndex_lt_sub_one_mul hi
  let e := deepUnitExpLogEquiv K hi
  let coeIdeal : (𝓂[K] ^ i : Ideal 𝒪[K]) → K := fun x ↦ ((x : 𝒪[K]) : K)
  calc
    _ = Set.range (coeIdeal ∘ toAdd ∘ e) := by
      congr 1
      funext u
      exact (finiteExtensionIwasawaLog_eq_log p (unitFiltration_antitone hi₀ u.property)).trans
        (coe_deepUnitExpLogEquiv_apply hi u).symm
    _ = Set.range coeIdeal := (toAdd.surjective.comp e.surjective).range_comp coeIdeal
    _ = _ := by
      unfold coeIdeal
      rw [Set.range_comp', Subtype.range_coe]

/-- Removing the Teichmüller factor of an integral unit preserves its Iwasawa logarithm. -/
theorem finiteExtensionIwasawaLog_unitFiltrationZeroEquivProd_snd (u : unitFiltration K 0) :
    finiteExtensionIwasawaLog K p (((unitFiltrationZeroEquivProd K u).2 : Kˣ) : K) =
      finiteExtensionIwasawaLog K p ((u : Kˣ) : K) := by
  let _ := padicNormedField K p
  have := FinitePadicExtension.charZero K p
  have hlog := isIwasawaLog_finiteExtensionIwasawaLog K p
  let a := (unitFiltrationZeroEquivProd K u).1
  have ha : finiteExtensionIwasawaLog K p ((a : Kˣ) : K) = 0 :=
    hlog.eq_zero_of_pow_eq_one (Nat.sub_pos_of_lt Finite.one_lt_card)
      ((mem_rootsOfUnity' _ _).mp a.property)
  rw [coe_unitFiltrationZeroEquivProd_apply_snd, Units.val_mul, Units.val_inv_eq_inv_val,
    ← div_eq_mul_inv, hlog.map_div u.val.ne_zero a.val.ne_zero, ha, sub_zero]

/-- Every logarithm of an integral unit is already the logarithm of a principal unit. -/
theorem range_finiteExtensionIwasawaLog_integralUnits :
    Set.range (fun u : unitFiltration K 0 ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) =
      Set.range (fun u : unitFiltration K 1 ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨(unitFiltrationZeroEquivProd K u).2,
      finiteExtensionIwasawaLog_unitFiltrationZeroEquivProd_snd p u⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨⟨u, unitFiltration_antitone (Nat.zero_le 1) u.property⟩, rfl⟩

variable (K) in
private noncomputable def principalUnitIwasawaLogContinuous :
    letI := charP_residueField K p
    letI := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
    Additive (unitFiltration K 1) →L[ℤ_[p]] K := by
  letI := charP_residueField K p
  letI := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  letI := padicNormedField K p
  letI := padicNormedAlgebra K p
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_compHom ℤ_[p] ℚ_[p] K
  let f : Additive (unitFiltration K 1) →+ K :=
    MonoidHom.toAdditiveLeft
      ((finiteExtensionIwasawaLogHom K p).toMonoidHom.comp (unitFiltration K 1).subtype)
  have hf : Continuous f :=
    continuous_toAdd.comp ((finiteExtensionIwasawaLogHom K p).continuous.comp
      (continuous_subtypeVal.comp continuous_toMul))
  exact f.toPadicIntLinearMap p hf

variable (K) in
/-- The restriction of the Iwasawa logarithm to the principal units is `ℤ_[p]`-linear.
The scalar action on principal units is p-adic exponentiation. The scalar action on the field
is via the inclusion into `ℚ_[p]`. -/
noncomputable def principalUnitIwasawaLog :
    letI := charP_residueField K p
    letI := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
    Additive (unitFiltration K 1) →ₗ[ℤ_[p]] K :=
  letI := charP_residueField K p
  letI := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  (principalUnitIwasawaLogContinuous K p).toLinearMap

variable (K) in
/-- Evaluation of the linear logarithm on a principal unit. -/
@[simp]
theorem principalUnitIwasawaLog_apply (u : Additive (unitFiltration K 1)) :
    principalUnitIwasawaLog K p u = finiteExtensionIwasawaLog K p ((u.toMul : Kˣ) : K) := by
  let _ := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  simp only [principalUnitIwasawaLog, ContinuousLinearMap.coe_coe,
    principalUnitIwasawaLogContinuous, AddMonoidHom.coe_toPadicIntLinearMap,
    MonoidHom.coe_toAdditiveLeft, Function.comp_apply,
    MonoidHom.comp_apply, Subgroup.subtype_apply, ContinuousMonoidHom.coe_toMonoidHom]
  exact congrArg toAdd (finiteExtensionIwasawaLogHom_apply K p u.toMul)

variable (K) in
/-- The linear logarithm on principal units is continuous for the subspace topology. -/
theorem continuous_principalUnitIwasawaLog :
    Continuous (principalUnitIwasawaLog K p) := by
  let _ := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  simpa only [principalUnitIwasawaLog, ContinuousLinearMap.coe_coe] using
    (principalUnitIwasawaLogContinuous K p).continuous

/-- The range of the linear logarithm on the principal units is open in the field. It is also
the range on all integral units, by `range_finiteExtensionIwasawaLog_integralUnits`. -/
theorem isOpen_range_principalUnitIwasawaLog :
    let _ := charP_residueField K p
    let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
    IsOpen ((principalUnitIwasawaLog K p).range : Set K) := by
  have := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  let i := absoluteRamificationIndex K p + 1
  have hi := absoluteRamificationIndex_lt_sub_one_mul_succ K p
  let H := ((𝓂[K] ^ i : Ideal 𝒪[K]).toAddSubgroup.map (Subring.subtype 𝒪[K]).toAddMonoidHom)
  have hH : (H : Set K) = Subtype.val '' ((𝓂[K] ^ i : Ideal 𝒪[K]) : Set 𝒪[K]) := by
    simp only [H, AddSubgroup.coe_map, Submodule.coe_toAddSubgroup,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Subring.coe_subtype]
  refine AddSubgroup.isOpen_mono (H₁ := H)
    (H₂ := (principalUnitIwasawaLog K p).range.toAddSubgroup) ?_
    (hH ▸ isOpen_image_maximalIdeal_pow K i)
  intro x hx
  have hx' : x ∈ (H : Set K) := hx
  rw [hH, ← range_finiteExtensionIwasawaLog_unitFiltration p hi] at hx'
  obtain ⟨u, hu⟩ := hx'
  let v : unitFiltration K 1 := ⟨u, unitFiltration_antitone (Nat.succ_pos _) u.property⟩
  exact ⟨Additive.ofMul v, by simpa [v] using hu⟩

/-- If the absolute ramification index is one and `p > 2`, the logarithms of the principal units
fill exactly `p 𝒪[K]` inside the local field. -/
theorem range_finiteExtensionIwasawaLog_principalUnits_of_unramified_of_two_lt
    (he : absoluteRamificationIndex K p = 1) (hp₂ : 2 < p) :
    Set.range (fun u : unitFiltration K 1 ↦ finiteExtensionIwasawaLog K p ((u : Kˣ) : K)) =
      Subtype.val '' ((Ideal.span {(p : 𝒪[K])} : Ideal 𝒪[K]) : Set 𝒪[K]) := by
  have hp : absoluteRamificationIndex K p < (p - 1) * 1 := by omega
  rw [range_finiteExtensionIwasawaLog_unitFiltration p hp, pow_one]
  congr 1
  have := FinitePadicExtension.charZero K p
  have hp₀ : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [span_natCast_eq_maximalIdeal_pow K p hp₀, ← absoluteRamificationIndex_eq_natCastValuation,
    he, pow_one]

end TauCeti
