/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.NumberTheory.Padics.Complex.KummerChart.Basic

import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.NumberTheory.LocalField.Teichmuller
import TauCeti.NumberTheory.Padics.AlgebraicClosure.IntermediateField
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Chart.Existence
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.RingTheory.PowerSeries.RingHom

/-!
# Existence of Kummer charts

Let `G_p = Gal(PadicAlgCl p / ℚ_[p])`, let `j : Γ →* G_p` be a homomorphism with open image, and
let `ε` be a compatible system of primitive `p ^ n`-th roots of unity. Then `(Γ, j)` has a Kummer
chart whose subgroup `Γ′` is all of `Γ`.

The image of `j` is `G_K` for the finite extension `K` of `ℚ_[p]` fixed by it. Let `π` be a
uniformizer of `𝒪[K]`, let `e` and `f` be the ramification index and the residue degree of
`K / ℚ_[p]`, and let `Λ = W(𝔽_{p^f})`. Choose `u ∈ 𝓞_ℂ_[p]♭` with `u♯ = π` and evaluate power
series over `Λ` at `[u]`. Composed with `θ`, this carries `Λ⟦X⟧` onto `𝒪[K]`: modulo `π`, every
element of `𝒪[K]` is a Teichmüller representative, and these are values of `θ` on `Λ`; the
remainders are expanded in the same way. The unit `v = -p / π ^ e` of `𝒪[K]` is therefore the value
of a power series, which is a unit since its value is one. This is the unit series `A` of a chart
with `z = [u]` and `E = z ^ e A(z) + p`.

## Main results

* `TauCeti.PadicComplexInt.exists_fontaineTheta_eq_algebraMap`: `θ` carries `Λ⟦X⟧`, embedded in
  `A_inf` with `θ(X)` a uniformizer of `𝒪[K]`, onto `𝒪[K]`.
* `TauCeti.PadicComplexInt.exists_chart_fontaineTheta_z_eq`: every uniformizer of `𝒪[K]` is
  `θ(z)` for a chart with the residue degree and the ramification index of `K`.
* `TauCeti.PadicComplexInt.KummerChart.exists_of_range_eq_embeddingSubgroup`: the Kummer chart of
  `(Γ, j)` when the image of `j` is `G_K`.
* `TauCeti.PadicComplexInt.KummerChart.exists_of_isOpen_range`: the Kummer chart of `(Γ, j)` when
  the image of `j` is open.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic Geometry and Number
  Theory*, Progr. Math. 253, Birkhäuser, 2006.
* The statement of `KummerChart.exists_of_isOpen_range` follows `New.Lift.KummerChart.IsChartFor`
  and `New.Lift.exists_kummerChart` in `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicHodge/Kisin/KummerChartExistence.lean`.
-/

public section

open Ideal IsLocalRing PowerSeries ValuativeRel _root_.WittVector

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

variable (p K) in
/-- An embedding of `K` into `PadicAlgCl p` maps `𝒪[K]` into `𝓞_ℂ_[p]`, and uniformizers of `𝒪[K]`
into its maximal ideal. -/
private theorem exists_integer_ringHom : ∃ ι : 𝒪[K] →+* 𝓞_ℂ_[p],
    (∀ x : 𝒪[K], (ι x : ℂ_[p]) = ((algebraMap K (PadicAlgCl p) x : PadicAlgCl p) : ℂ_[p])) ∧
      ∀ π : 𝒪[K], Irreducible π → ‖(ι π : ℂ_[p])‖ < 1 := by
  have := finite_of_valuativeExtension ℚ_[p] K
  have hle (x y : K) := PadicAlgCl.norm_algebraMap_le_norm_algebraMap_iff (p := p) x y
  refine ⟨((algebraMap (PadicAlgCl p) ℂ_[p]).comp ((algebraMap K (PadicAlgCl p)).comp
    (𝒪[K]).subtype)).codRestrict 𝓞_ℂ_[p] fun x ↦ PadicComplexInt.mem_iff_norm_le_one.2 ?_,
    fun x ↦ rfl, fun π hπ ↦ ?_⟩
  · have hx : valuation K (x : K) ≤ valuation K 1 := by
      rw [map_one]
      exact x.property
    simpa [← PadicComplex.coe_eq] using (hle x 1).2 hx
  · have hπ' : valuation K (π : K) < valuation K 1 := by
      rw [map_one, valuation_lt_one_iff_mem_image_maximalIdeal]
      exact ⟨π, hπ.not_isUnit, rfl⟩
    simpa [← PadicComplex.coe_eq] using lt_iff_lt_of_le_iff_le (hle 1 π) |>.2 hπ'

/-- **`θ` carries `Λ⟦X⟧` onto the integers of `K`.** Let `K / ℚ_[p]` be a finite extension inside
`PadicAlgCl p` with residue degree `f`, and let `ev` be a ring homomorphism from `Λ⟦X⟧`,
`Λ = W(𝔽_{p^f})`, to `A_inf` which is the inclusion on `Λ` and for which `θ(ev X)` is a uniformizer
of `𝒪[K]`. Then every element of `𝒪[K]` is `θ(ev g)` for some `g`. -/
theorem exists_fontaineTheta_eq_algebraMap
    {ev : (WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p
      (inertiaDegree ℚ_[p] K)))⟦X⟧ →+* WittVector p (PreTilt 𝓞_ℂ_[p] p)}
    (hC : ev.comp C = WittVector.map (frobeniusFixedSubring _ p _).subtype)
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hX : ((fontaineTheta 𝓞_ℂ_[p] p (ev X) : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) π : PadicAlgCl p) : ℂ_[p])) (x : 𝒪[K]) :
    ∃ g, ((fontaineTheta 𝓞_ℂ_[p] p (ev g) : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) x : PadicAlgCl p) : ℂ_[p]) := by
  obtain ⟨ι, hι, hιπ⟩ := exists_integer_ringHom p K
  let ψ := (fontaineTheta 𝓞_ℂ_[p] p).comp ev
  have hψX : ψ X = ι π := Subtype.ext (hX.trans (hι π).symm)
  have : IsHausdorff (span {ψ X}) 𝓞_ℂ_[p] := by
    rw [hψX]
    exact ((PadicComplexInt.integers_normedFieldValuation p).isAdicComplete_span_singleton
      (hιπ π hπ)).toIsHausdorff
  obtain ⟨g, hg⟩ := subset_range_of_forall_exists_eq_add_mul ψ (s := Set.range ι) (by
    rintro _ ⟨x, rfl⟩
    -- Subtract from `x` its Teichmüller representative `t`, the untilt of some `a ∈ 𝔽_{p^f}`.
    set t := teichmullerLift K (residue 𝒪[K] x)
    have ht : t ^ p ^ inertiaDegree ℚ_[p] K = t := by
      rw [← natCard_residueField_eq_pow_inertiaDegree p K]
      exact teichmullerLift_pow_natCard K _
    obtain ⟨a, ha, hat⟩ := PreTilt.exists_pow_eq_self_and_untilt_eq (p := p) (t := ι t)
      (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' (by rw [← map_pow, ht])
    replace ha := mem_frobeniusFixedSubring.2 ha
    obtain ⟨y, hy⟩ : π ∣ x - t := by
      rw [← mem_span_singleton, ← hπ.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub,
        residue_teichmullerLift, sub_self]
    refine ⟨WittVector.teichmuller p ⟨a, ha⟩, ι y, ⟨y, rfl⟩, ?_⟩
    have hr : ψ (C (WittVector.teichmuller p ⟨a, ha⟩)) = ι t := by
      rw [RingHom.comp_apply, ← RingHom.comp_apply ev, hC, WittVector.map_teichmuller,
        fontaineTheta_teichmuller]
      exact hat
    rw [hr, hψX, ← map_mul, ← hy, ← map_add, add_sub_cancel]) ⟨x, rfl⟩
  exact ⟨g, (congrArg Subtype.val hg).trans (hι x)⟩

/-- **The chart of a uniformizer.** Let `K / ℚ_[p]` be a finite extension inside `PadicAlgCl p`.
Every uniformizer `π` of `𝒪[K]` is `θ(z)` for a chart with the residue degree and the ramification
index of `K / ℚ_[p]`. -/
theorem exists_chart_fontaineTheta_z_eq {π : 𝒪[K]} (hπ : Irreducible π) :
    ∃ c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K),
      c.e = ramificationIndex ℚ_[p] K ∧
      ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
        ((algebraMap K (PadicAlgCl p) π : PadicAlgCl p) : ℂ_[p]) := by
  obtain ⟨ι, hι, hιπ⟩ := exists_integer_ringHom p K
  obtain ⟨w, hw⟩ : ∃ w : 𝒪[K]ˣ, π ^ ramificationIndex ℚ_[p] K * w = -(p : 𝒪[K]) := by
    have h := map_maximalIdeal_eq_maximalIdeal_pow ℚ_[p] K
    rw [(Padic.irreducible_natCast_self p).maximalIdeal_eq, hπ.maximalIdeal_eq, map_span,
      Set.image_singleton, map_natCast, span_singleton_pow, span_singleton_eq_span_singleton] at h
    obtain ⟨w, hw⟩ := h
    exact ⟨-w⁻¹, by simp [← hw]⟩
  have hw' : ι π ^ ramificationIndex ℚ_[p] K * (Units.map (ι : 𝒪[K] →* 𝓞_ℂ_[p]) w : (𝓞_ℂ_[p])ˣ) =
      -(p : 𝓞_ℂ_[p]) := by
    simpa using congrArg ι hw
  obtain ⟨ev, hC, hX, hev⟩ := TauCeti.Perfectoid.Chart.exists_of_pow_mul_eq_neg
    (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' (PreTilt.untilt_surjective
      (fun y : 𝓞_ℂ_[p] ↦ TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq y hp.out.pos)
      (ι π)) hw'
  obtain ⟨g, hg⟩ := exists_fontaineTheta_eq_algebraMap hC hπ (by rw [hX, hι]) w
  replace hg : fontaineTheta 𝓞_ℂ_[p] p (ev g) = ι w := Subtype.ext (hg.trans (hι w).symm)
  -- `g` is a unit because its value `ι w` is one.
  let ψ := (fontaineTheta 𝓞_ℂ_[p] p).comp ev
  have hlocal : IsLocalHom (ψ.comp C) := by
    have hf := (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
    let _ := (isField_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p hf).toField
    have := perfectRing_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p _ hf
    refine ⟨fun a ha ↦ by_contra fun h ↦ (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p])) ?_⟩
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, (WittVector.irreducible p).maximalIdeal_eq,
      mem_span_singleton] at h
    exact isUnit_of_dvd_unit (by simpa using map_dvd (ψ.comp C) h) ha
  have hψ : IsLocalHom ψ := isLocalHom_of_comp_C ψ <| by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, RingHom.comp_apply, hX]
    exact PadicComplexInt.mem_maximalIdeal_iff_norm_lt_one.2 (hιπ π hπ)
  have hgu : IsUnit g := isUnit_of_map_unit ψ g (by
    rw [RingHom.comp_apply, hg]
    exact w.isUnit.map ι)
  obtain ⟨c, -, hc, he, -⟩ := hev hgu.unit hg
  exact ⟨c, he, by rw [c.fontaineTheta_z, hc, hι]⟩

/-- **The Kummer chart of a finite extension of `ℚ_[p]`.** Let `K / ℚ_[p]` be a finite extension
inside `PadicAlgCl p`, and let `j : Γ →* G_p` have image `G_K`, for instance the inclusion of
`Γ = G_K` (`TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup`). Then `(Γ, j)` has a Kummer
chart with `Γ′ = Γ` and with the residue degree and the ramification index of `K`; it is unramified
if `K / ℚ_[p]` is. -/
theorem KummerChart.exists_of_range_eq_embeddingSubgroup {Γ : Type*} [Group Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.IsPrimitiveRootSystem) (hj : j.range = embeddingSubgroup ℚ_[p] K (PadicAlgCl p)) :
    ∃ k : KummerChart j ε, k.subgroup = ⊤ ∧ k.f = inertiaDegree ℚ_[p] K ∧
      k.chart.e = ramificationIndex ℚ_[p] K ∧ (TauCeti.IsUnramified ℚ_[p] K → k.IsUnramified) := by
  by_cases hK : TauCeti.IsUnramified ℚ_[p] K
  · obtain ⟨c, π, hπ, he, hE, -, hθ⟩ := exists_unramified_chart_of_isUnramified (p := p) (K := K)
    refine ⟨ofLocalField c hπ hθ hε hj, by simp, by simp, ?_, fun _ ↦
      (isUnramified_iff _).mpr ⟨by simpa using hE, by simpa using he⟩⟩
    rw [ofLocalField_chart_e, he, (isUnramified_iff_ramificationIndex_eq_one ℚ_[p] K).1 hK]
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    obtain ⟨c, he, hθ⟩ := exists_chart_fontaineTheta_z_eq (p := p) hπ
    exact ⟨ofLocalField c hπ hθ hε hj, by simp, by simp, by simpa using he, fun h ↦ absurd h hK⟩

end LocalField

/-- **Existence of Kummer charts.** Let `j : Γ →* G_p = Gal(PadicAlgCl p / ℚ_[p])` have open image
and let `ε` be a compatible system of primitive `p ^ n`-th roots of unity. Then `(Γ, j)` has a
Kummer chart, with residue degree `f` and ramification index `e`, such that

* `Γ′ = Γ`, that is, every `j g` fixes `Λ = W(𝔽_{p^f})` and `θ(z)`
  (`TauCeti.PadicComplexInt.KummerChart.mem_subgroup_iff`);
* `e * f` is the index of `j(Γ)` in `G_p`;
* the chart is unramified if `j(Γ)` contains the inertia group;
* `j(Γ)` contains a Frobenius element for `p ^ f`. -/
theorem KummerChart.exists_of_isOpen_range {Γ : Type*} [Group Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    (hj : IsOpen (j.range : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)))
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) :
    ∃ k : KummerChart j ε, k.subgroup = ⊤ ∧ k.chart.e * k.f = j.range.index ∧
      ((PadicAlgCl.integerValuationSubring p).inertiaGroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ≤
        j.range → k.IsUnramified) ∧
      ∃ g, (PadicAlgCl.integerValuationSubring p).IsFrob (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
        (p ^ k.f) (j g) := by
  let K := IntermediateField.fixedField j.range
  have : FiniteDimensional ℚ_[p] K := IntermediateField.finiteDimensional_fixedField_of_isOpen hj
  let _ := algebraicExtensionValuativeRel ℚ_[p] K
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] K
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have := algebraicExtension_valuativeExtension ℚ_[p] K
  have hrange : j.range = embeddingSubgroup ℚ_[p] K (PadicAlgCl p) := by
    rw [embeddingSubgroup_intermediateField,
      IntermediateField.fixingSubgroup_fixedField_of_isOpen hj]
  obtain ⟨k, hk, hf, he, hunr⟩ := exists_of_range_eq_embeddingSubgroup (K := K) hε hrange
  refine ⟨k, hk, ?_, fun hI ↦ hunr ?_, ?_⟩
  · rw [he, hf, ramificationIndex_mul_inertiaDegree,
      IntermediateField.finrank_fixedField_of_isOpen hj]
  · -- The fixer of the maximal unramified extension lies in the inertia group, hence in `j(Γ)`.
    rw [← K.le_maximalUnramifiedExtension_iff,
      IntermediateField.fixedField_le_iff_fixingSubgroup_le_of_isOpen hj]
    refine fun σ hσ ↦ hI
      (PadicAlgCl.mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one ?_)
    rwa [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
  · obtain ⟨g, hg⟩ : ((maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal
        (PadicAlgCl p)).restrictScalars ℚ_[p] ∈ j.range := by
      rw [hrange, ← range_restrictScalarsHom_eq_embeddingSubgroup]
      exact ⟨(maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p), rfl⟩
    refine ⟨g, ?_⟩
    rw [hg, hf]
    exact PadicAlgCl.isFrob_liftNormal_maximalUnramifiedFrobenius.restrictScalars

end TauCeti.PadicComplexInt
