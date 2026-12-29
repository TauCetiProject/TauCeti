/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.KummerChart.Basic
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois

import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.NumberTheory.LocalField.Unramified.Padic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Inertia
import TauCeti.RingTheory.Perfectoid.Chart.Constants
import TauCeti.RingTheory.Perfectoid.Chart.Eisenstein
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.RingTheory.WittVector.Eisenstein
import TauCeti.RingTheory.WittVector.FiniteField
import TauCeti.RingTheory.WittVector.KisinMap
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Existence of Kummer charts

For every finite local-field extension `K / ℚ_[p]` embedded in `PadicAlgCl p`, restricting
Fontaine's map `θ` to the constant Witt ring `Λ = W(𝔽_{p^f})`, `f = f(K / ℚ_[p])`, factors through
a local homomorphism `Λ →+* 𝒪[K]` surjecting onto the residue field `𝓀[K]`. The minimal polynomial
over `Λ` of any uniformizer `π` of `𝒪[K]` is therefore monic Eisenstein of degree
`e = e(K / ℚ_[p])` (`TauCeti.WittVector.exists_minpoly_eq_X_pow_add_C_natCast_mul`), yielding a
Breuil–Kisin chart `c : Chart p 𝓞_ℂ_[p] f` with `c.e = e` and `θ(c.z) = π` via
`TauCeti.Perfectoid.Chart.exists_of_isEisensteinAt`
(`TauCeti.PadicComplexInt.exists_chart_of_localField`), chosen unramified (`c.E = c.z + p`,
`c.e = 1`) when `K / ℚ_[p]` is unramified.

Passing to `KummerChart.ofLocalField` and transporting along an equality of ranges
(`KummerChart.ofRangeEq`), every group `(Γ, j)` over `G_p = Gal(PadicAlgCl p / ℚ_[p])` whose
image `j.range` is open admits a Kummer chart `k` with `k.subgroup = ⊤`,
`k.chart.e * k.f = j.range.index`, unramified whenever `j.range` contains the inertia group, and
with `j.range` containing an arithmetic Frobenius element for `p ^ k.f`
(`TauCeti.PadicComplexInt.KummerChart.exists_of_isOpen_range`).

## Main definitions

* `TauCeti.PadicComplexInt.KummerChart.ofRangeEq`: transport a Kummer chart with `subgroup = ⊤`
  to any group homomorphism into `G_p` having the same range.

## Main results

* `TauCeti.PadicComplexInt.exists_chart_of_localField`: existence of a chart
  `c : Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)` with `c.e = ramificationIndex ℚ_[p] K` and
  `θ(c.z) = π` a uniformizer of `𝒪[K]`, unramified when `K / ℚ_[p]` is unramified.
* `TauCeti.PadicComplexInt.KummerChart.exists_of_localField`: existence of a Kummer chart of `G_K`
  with `subgroup = ⊤`, `f = f(K / ℚ_[p])`, and `chart.e = e(K / ℚ_[p])`.
* `TauCeti.PadicComplexInt.KummerChart.exists_of_isOpen_range`: existence of a Kummer chart for
  every `(Γ, j)` over `G_p` with `j.range` open, satisfying `k.subgroup = ⊤`,
  `k.chart.e * k.f = j.range.index`, unramified if `I_p ≤ j.range`, and admitting a `p ^ k.f`
  Frobenius in `j.range`.

## Provenance

Adapted from `New.Lift.exists_kummerChart` in `src/Lib/PadicHodge/Kisin/KummerChartExistence.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), closing
`ShortGRH/CrystallineRepresentationsAndKisinModules` §2.4 (b).

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic Geometry and Number
  Theory*, Progr. Math. 253, Birkhäuser, 2006, §§1–2.
-/

public section

open Ideal IsLocalRing Polynomial Topology ValuativeRel _root_.WittVector
open scoped IntermediateField _root_.NormedField

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

namespace KummerChart

/-- Transport a Kummer chart with `subgroup = ⊤` along an equality of ranges `j₁.range = j₂.range`
inside `Gal(PadicAlgCl p / ℚ_[p])`. -/
def ofRangeEq {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    {j₁ : Γ₁ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    {j₂ : Γ₂ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    (h : j₁.range = j₂.range) {ε : PreTilt 𝓞_ℂ_[p] p}
    (k : KummerChart j₁ ε) (hk : k.subgroup = ⊤) : KummerChart j₂ ε where
  isPrimitiveRootSystem := k.isPrimitiveRootSystem
  f := k.f
  chart := k.chart
  subgroup := ⊤
  index_coprime := by simp [Subgroup.index_top]
  fixes g _ := by
    have hmem : j₂ g ∈ j₁.range := h.symm ▸ MonoidHom.mem_range.mpr ⟨g, rfl⟩
    obtain ⟨g₁, hg₁⟩ := MonoidHom.mem_range.mp hmem
    rw [← hg₁]
    exact k.fixes g₁ (hk ▸ Subgroup.mem_top g₁)
  exists_eq_of_fixes σ hσ := by
    obtain ⟨g₁, -, hg₁⟩ := k.exists_eq_of_fixes σ hσ
    have hmem : σ ∈ j₂.range := h ▸ MonoidHom.mem_range.mpr ⟨g₁, hg₁⟩
    obtain ⟨g₂, hg₂⟩ := MonoidHom.mem_range.mp hmem
    exact ⟨g₂, Subgroup.mem_top g₂, hg₂⟩
  eventually_mem := Filter.Eventually.of_forall Subgroup.mem_top
  exists_map_z l := by
    obtain ⟨g₁, -, hg₁⟩ := k.exists_map_z l
    have hmem : j₁ g₁ ∈ j₂.range := h ▸ MonoidHom.mem_range.mpr ⟨g₁, rfl⟩
    obtain ⟨g₂, hg₂⟩ := MonoidHom.mem_range.mp hmem
    exact ⟨g₂, Subgroup.mem_top g₂, hg₂.symm ▸ hg₁⟩

section ofRangeEq

variable {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
  {j₁ : Γ₁ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {j₂ : Γ₂ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  (h : j₁.range = j₂.range) {ε : PreTilt 𝓞_ℂ_[p] p}
  (k : KummerChart j₁ ε) (hk : k.subgroup = ⊤)

/-- Transport along `ofRangeEq` preserves the residue degree `f`. -/
@[simp]
theorem ofRangeEq_f : (ofRangeEq h k hk).f = k.f := (rfl)

/-- The subgroup attached to `ofRangeEq` is `⊤`. -/
@[simp]
theorem ofRangeEq_subgroup : (ofRangeEq h k hk).subgroup = ⊤ := (rfl)

/-- Transport along `ofRangeEq` preserves `chart.z`. -/
@[simp]
theorem ofRangeEq_chart_z : (ofRangeEq h k hk).chart.z = k.chart.z := (rfl)

/-- Transport along `ofRangeEq` preserves the ramification index `chart.e`. -/
@[simp]
theorem ofRangeEq_chart_e : (ofRangeEq h k hk).chart.e = k.chart.e := (rfl)

/-- Transport along `ofRangeEq` preserves `chart.E`. -/
@[simp]
theorem ofRangeEq_chart_E : (ofRangeEq h k hk).chart.E = k.chart.E := (rfl)

/-- Transport along `ofRangeEq` preserves `IsUnramified`. -/
@[simp]
theorem ofRangeEq_isUnramified_iff : (ofRangeEq h k hk).IsUnramified ↔ k.IsUnramified := by
  rw [isUnramified_iff, isUnramified_iff, ofRangeEq_chart_E, ofRangeEq_chart_z, ofRangeEq_chart_e]

end ofRangeEq

end KummerChart

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- Witness that `θ|_Λ : W(𝔽_{p^f}) → 𝓞_ℂ_[p]` lifts into `PadicAlgCl p` for `f ≠ 0`. -/
private theorem exists_thetaConst_lift_padicAlgCl {f : ℕ} (hf : f ≠ 0)
    (c : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)) :
    ∃ y : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] y =
      (𝓞_ℂ_[p]).subtype (TauCeti.Perfectoid.Chart.thetaConst p 𝓞_ℂ_[p] f c) := by
  refine TauCeti.Perfectoid.Chart.exists_thetaConst_lift hf
    (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓞_ℂ_[p]).subtype (algebraMap ℤ_[p] (PadicAlgCl p)) ?_ c
  ext x
  simp only [RingHom.comp_apply, TauCeti.Perfectoid.Chart.thetaConst_apply,
    TauCeti.WittVector.map_padicIntHom,
    _root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap]
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
    ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  exact (PadicComplex.integralCoefficientMap_coe p x).symm

/-- Every `y ∈ K` whose image in `PadicAlgCl p` equals `thetaConstLift c` for
`c ∈ W(𝔽_{p^f})` is integral over `𝒪[ℚ_[p]]`, hence lies in `𝒪[K]`. -/
private theorem exists_integer_of_eq_thetaConstLift {f : ℕ} (hf : f ≠ 0)
    (c : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f))
    {y : K}
    (hy : algebraMap K (PadicAlgCl p) y =
      TauCeti.Perfectoid.Chart.thetaConstLift (algebraMap (PadicAlgCl p) ℂ_[p])
        (𝓞_ℂ_[p]).subtype (exists_thetaConst_lift_padicAlgCl (p := p) hf) c) :
    ∃ z : 𝒪[K], (z : K) = y := by
  let 𝔽 := frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f
  have hlift := exists_thetaConst_lift_padicAlgCl (p := p) hf
  set ψ := TauCeti.Perfectoid.Chart.thetaConstLift (algebraMap (PadicAlgCl p) ℂ_[p])
    (𝓞_ℂ_[p]).subtype hlift
  have : Finite 𝔽 := TauCeti.finite_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f hf
  let _ : Algebra ℤ_[p] (WittVector p 𝔽) := (TauCeti.WittVector.padicIntHom p 𝔽).toAlgebra
  have : Module.Finite ℤ_[p] (WittVector p 𝔽) := TauCeti.WittVector.instFinitePadicInt p 𝔽
  obtain ⟨P, hP_monic, hP_eval⟩ := IsIntegral.of_finite ℤ_[p] (c : WittVector p 𝔽)
  have hcomp : (algebraMap K (PadicAlgCl p)).comp
      ((algebraMap ℚ_[p] K).comp (𝒪[ℚ_[p]]).subtype) =
      ψ.comp ((TauCeti.WittVector.padicIntHom p 𝔽).comp
        (_root_.Padic.integerRingEquiv p).toRingHom) := by
    ext x
    apply (algebraMap (PadicAlgCl p) ℂ_[p]).injective
    have h1 := TauCeti.Perfectoid.Chart.thetaConstLift_comp_apply
      (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓞_ℂ_[p]).subtype hlift
      (TauCeti.WittVector.padicIntHom p 𝔽 (_root_.Padic.integerRingEquiv p x))
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ψ] at h1 ⊢
    rw [h1, TauCeti.Perfectoid.Chart.thetaConst_apply, TauCeti.WittVector.map_padicIntHom,
      _root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap,
      Subring.coe_subtype, ← IsScalarTower.algebraMap_apply ℚ_[p] K (PadicAlgCl p),
      ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
      ← _root_.Padic.coe_integerRingEquiv_apply p x]
    exact (PadicComplex.integralCoefficientMap_coe p _).symm
  have hint_OK : IsIntegral 𝒪[K] y := by
    set Q := P.map
      ((algebraMap 𝒪[ℚ_[p]] 𝒪[K]).comp (_root_.Padic.integerRingEquiv p).symm.toRingHom)
    refine ⟨Q, hP_monic.map _, ?_⟩
    apply (algebraMap K (PadicAlgCl p)).injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hmap : ((algebraMap K (PadicAlgCl p)).comp (algebraMap 𝒪[K] K)).comp
        ((algebraMap 𝒪[ℚ_[p]] 𝒪[K]).comp (_root_.Padic.integerRingEquiv p).symm.toRingHom) =
        ψ.comp (TauCeti.WittVector.padicIntHom p 𝔽) := by
      ext x
      have hx := RingHom.congr_fun hcomp ((_root_.Padic.integerRingEquiv p).symm x)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply] at hx ⊢
      rwa [← IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] 𝒪[K] K,
        IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] ℚ_[p] K]
    rw [Polynomial.eval₂_map, hmap, hy, ← Polynomial.hom_eval₂]
    have hP_eval' : Polynomial.eval₂ (TauCeti.WittVector.padicIntHom p 𝔽) c P = 0 := hP_eval
    exact (congrArg ψ hP_eval').trans (map_zero ψ)
  exact IsIntegrallyClosed.isIntegral_iff.mp hint_OK

/-- For `K / ℚ_[p]` finite inside `PadicAlgCl p` with `f = f(K / ℚ_[p])`, every value
`thetaConstLift c` for `c ∈ W(𝔽_{p^f})` lies in the image of `K`. -/
private theorem mem_fieldRange_thetaConstLift
    (c : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p (inertiaDegree ℚ_[p] K))) :
    TauCeti.Perfectoid.Chart.thetaConstLift (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓞_ℂ_[p]).subtype
      (exists_thetaConst_lift_padicAlgCl (p := p)
        (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne') c ∈
      (IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)).fieldRange := by
  let f := inertiaDegree ℚ_[p] K
  have hf : f ≠ 0 := (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
  have hlift := exists_thetaConst_lift_padicAlgCl (p := p) hf
  let ιK : K →ₐ[ℚ_[p]] PadicAlgCl p := IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)
  let K₀ : IntermediateField ℚ_[p] K := unramifiedExtension ℚ_[p] K f
  let _ := finiteIntermediateFieldValuativeRel ℚ_[p] K K₀
  let _ := finiteIntermediateFieldTopology ℚ_[p] K K₀
  have : ValuativeExtension ℚ_[p] K₀ := finiteIntermediateField_valuativeExtension ℚ_[p] K K₀
  have : IsNonarchimedeanLocalField K₀ :=
    finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] K K₀
  have hK₀_eq : (ιK.comp K₀.val).fieldRange = unramifiedExtension ℚ_[p] (PadicAlgCl p) f := by
    have : IsUnramified ℚ_[p] K₀ := isUnramified_unramifiedExtension_inertiaDegree ℚ_[p] K
    have h1 := AlgHom.fieldRange_eq_unramifiedExtension (K := ℚ_[p]) (F := K₀)
      (Ω := PadicAlgCl p) (ιK.comp K₀.val)
    rwa [IsUnramified.inertiaDegree_eq_finrank (K := ℚ_[p]) (L := K₀),
      finrank_unramifiedExtension_inertiaDegree] at h1
  have : IsGalois ℚ_[p] (PadicAlgCl p) := ⟨⟩
  rw [← IntermediateField.fixedField_fixingSubgroup ιK.fieldRange]
  intro ⟨g, hg⟩
  have hroots : ∀ ζ : PadicAlgCl p, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ := fun ζ hζ ↦ by
    have hm : ζ ∈ unramifiedExtension ℚ_[p] (PadicAlgCl p) f := by
      rw [unramifiedExtension_eq_adjoin_setOf_pow_eq_one hf, _root_.Padic.natCard_residueField]
      exact IntermediateField.subset_adjoin _ _ hζ
    obtain ⟨x₀, rfl⟩ := hK₀_eq ▸ hm
    exact hg ⟨ιK x₀, ⟨x₀, rfl⟩⟩
  exact (TauCeti.Perfectoid.Chart.map_map_subtype_eq_iff_map_thetaConstLift_eq
    (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓞_ℂ_[p]).subtype hlift hf
    (by simp [hp.out.ne_zero]) g.toRingHom
    (MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] g)
    (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])
    (fun x ↦ UniformSpace.Completion.algEquiv_smul_coe g x)
    (fun a ↦ (galoisEquiv_apply_coe g a).symm) c).mp
    ((fixes_roots_iff_map_map_subtype_eq hf g).mp hroots c)

/-- For `K / ℚ_[p]` finite inside `PadicAlgCl p` with `f = f(K / ℚ_[p])`, the lifted constant map
`W(𝔽_{p^f}) → PadicAlgCl p` lands in `𝒪[K]`. -/
private theorem exists_thetaConst_lift_localField :
    ∃ φ : WittVector p
        (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p (inertiaDegree ℚ_[p] K)) →+* 𝒪[K],
      ∀ c, ((algebraMap K (PadicAlgCl p) (φ c : K) : PadicAlgCl p) : ℂ_[p]) =
        (TauCeti.Perfectoid.Chart.thetaConst p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K) c : ℂ_[p]) := by
  set f := inertiaDegree ℚ_[p] K
  have hf : f ≠ 0 := (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
  set 𝔽 := frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f
  have hlift := exists_thetaConst_lift_padicAlgCl (p := p) hf
  set ψ := TauCeti.Perfectoid.Chart.thetaConstLift (algebraMap (PadicAlgCl p) ℂ_[p])
    (𝓞_ℂ_[p]).subtype hlift
  have hmem (c : WittVector p 𝔽) : ∃ z : 𝒪[K], algebraMap K (PadicAlgCl p) (z : K) = ψ c := by
    obtain ⟨y, hy⟩ := mem_fieldRange_thetaConstLift (p := p) (K := K) c
    obtain ⟨z, rfl⟩ := exists_integer_of_eq_thetaConstLift (p := p) (K := K) hf c hy
    exact ⟨z, hy⟩
  have hι_inj : Function.Injective fun z : 𝒪[K] ↦ algebraMap K (PadicAlgCl p) (z : K) :=
    (algebraMap K (PadicAlgCl p)).injective.comp Subtype.val_injective
  let φ : WittVector p 𝔽 →+* 𝒪[K] :=
    { toFun c := (hmem c).choose
      map_one' := hι_inj (by dsimp only; rw [(hmem 1).choose_spec, map_one]; simp)
      map_mul' a b := hι_inj (by
        dsimp only
        rw [(hmem (a * b)).choose_spec, map_mul, Subring.coe_mul, map_mul,
          (hmem a).choose_spec, (hmem b).choose_spec])
      map_zero' := hι_inj (by dsimp only; rw [(hmem 0).choose_spec, map_zero]; simp)
      map_add' a b := hι_inj (by
        dsimp only
        rw [(hmem (a + b)).choose_spec, map_add, Subring.coe_add, map_add,
          (hmem a).choose_spec, (hmem b).choose_spec]) }
  refine ⟨φ, fun c ↦ ?_⟩
  have h1 : algebraMap K (PadicAlgCl p) (φ c : K) = ψ c := (hmem c).choose_spec
  have h2 := TauCeti.Perfectoid.Chart.thetaConstLift_comp_apply
    (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓞_ℂ_[p]).subtype hlift c
  rw [PadicComplex.coe_eq]
  exact (congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) h1).trans h2

/-- The image of any element of `𝒪[K]` in `ℂ_[p]` lies in `𝓞_ℂ_[p]`. -/
private theorem coe_mem_padicComplexInt (z : 𝒪[K]) :
    ((algebraMap K (PadicAlgCl p) (z : K) : PadicAlgCl p) : ℂ_[p]) ∈ 𝓞_ℂ_[p] := by
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := IsIntegral.of_finite 𝒪[ℚ_[p]] z
  have hQ_C : IsIntegral 𝓞_ℂ_[p]
      ((algebraMap K (PadicAlgCl p) (z : K) : PadicAlgCl p) : ℂ_[p]) := by
    refine ⟨Q.map ((PadicComplex.integralCoefficientMap p).comp
      (_root_.Padic.integerRingEquiv p).toRingHom), hQ_monic.map _, ?_⟩
    set emb : 𝒪[K] →+* ℂ_[p] :=
      (algebraMap (PadicAlgCl p) ℂ_[p]).comp ((algebraMap K (PadicAlgCl p)).comp (𝒪[K]).subtype)
    have h1 := congrArg emb hQ_eval
    rw [map_zero, Polynomial.hom_eval₂] at h1
    have hmap : (algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp
        ((PadicComplex.integralCoefficientMap p).comp
          (_root_.Padic.integerRingEquiv p).toRingHom) =
        emb.comp (algebraMap 𝒪[ℚ_[p]] 𝒪[K]) := by
      ext x
      change ((PadicComplex.integralCoefficientMap p (_root_.Padic.integerRingEquiv p x) :
          𝓞_ℂ_[p]) : ℂ_[p]) =
        (algebraMap (PadicAlgCl p) ℂ_[p])
          ((algebraMap K (PadicAlgCl p)) ((algebraMap 𝒪[ℚ_[p]] 𝒪[K] x : 𝒪[K]) : K))
      rw [PadicComplex.integralCoefficientMap_coe, _root_.Padic.coe_integerRingEquiv_apply,
        IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
        IsScalarTower.algebraMap_apply ℚ_[p] K (PadicAlgCl p)]
      congr 2
    rw [Polynomial.eval₂_map, hmap]
    exact h1
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hQ_C
  exact hw ▸ w.property

omit [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] in
/-- Any ring homomorphism `W(k) →+* 𝒪[K]` from the Witt vectors of a field `k` of cardinality
`p ^ f(K / ℚ_[p])` is local and induces a surjection on residue fields. -/
private theorem isLocalHom_and_surjective_residueField {k : Type*} [Field k] [CharP k p]
    [PerfectRing k p] (hk : Nat.card k = p ^ inertiaDegree ℚ_[p] K)
    (φ : WittVector p k →+* 𝒪[K]) :
    let _ : Algebra (WittVector p k) 𝒪[K] := φ.toAlgebra
    IsLocalHom φ ∧
      Function.Surjective (algebraMap
        (IsLocalRing.ResidueField (WittVector p k)) (IsLocalRing.ResidueField 𝒪[K])) := by
  set f := inertiaDegree ℚ_[p] K
  let _ : Algebra (WittVector p k) 𝒪[K] := φ.toAlgebra
  have hlocal : IsLocalHom φ := by
    refine ⟨fun x hx ↦ ?_⟩
    by_contra hnu
    have hmem : x ∈ maximalIdeal (WittVector p k) := (mem_maximalIdeal _).mpr hnu
    rw [(WittVector.irreducible p).maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    obtain ⟨q, rfl⟩ := hmem
    have hp_nu : ¬IsUnit (p : 𝒪[K]) := by
      have h1 := (TauCeti.Padic.irreducible_natCast_self p).not_isUnit
      intro hu
      exact h1 ((isUnit_map_iff (algebraMap 𝒪[ℚ_[p]] 𝒪[K]) (p : 𝒪[ℚ_[p]])).mp (by simpa using hu))
    exact hp_nu (isUnit_of_mul_isUnit_left (by simpa [map_mul, map_natCast] using hx))
  have hres : Function.Surjective
      (algebraMap (IsLocalRing.ResidueField (WittVector p k)) (IsLocalRing.ResidueField 𝒪[K])) := by
    have hcard₁ : Nat.card (IsLocalRing.ResidueField (WittVector p k)) = p ^ f := by
      rw [_root_.WittVector.natCard_residueField p k, hk]
    have hcard₂ : Nat.card (IsLocalRing.ResidueField 𝒪[K]) = p ^ f := by
      rw [TauCeti.natCard_residueField ℚ_[p] K, _root_.Padic.natCard_residueField]
    have _ : Finite (IsLocalRing.ResidueField (WittVector p k)) :=
      Nat.finite_of_card_ne_zero (hcard₁ ▸ pow_ne_zero f hp.out.ne_zero)
    have _ : Finite (IsLocalRing.ResidueField 𝒪[K]) :=
      Nat.finite_of_card_ne_zero (hcard₂ ▸ pow_ne_zero f hp.out.ne_zero)
    let _ := Fintype.ofFinite (IsLocalRing.ResidueField (WittVector p k))
    let _ := Fintype.ofFinite (IsLocalRing.ResidueField 𝒪[K])
    have hcard : Fintype.card (IsLocalRing.ResidueField (WittVector p k)) =
        Fintype.card (IsLocalRing.ResidueField 𝒪[K]) := by
      simpa [Nat.card_eq_fintype_card] using hcard₁.trans hcard₂.symm
    exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp
      (RingHom.injective _)
  exact ⟨hlocal, hres⟩

/-- A polynomial `E = X ^ e + C p * θp` over `W(k)` (`k` a perfect field of characteristic `p`)
with `0 < e`, `θp.degree < e`, and `IsUnit (θp.coeff 0)` is monic of degree `e` and Eisenstein
at `(p)`. -/
private theorem monic_natDegree_isEisensteinAt_of_eq {k : Type*} [Field k] [CharP k p]
    [PerfectRing k p] {E θp : (WittVector p k)[X]} {e : ℕ} (he_pos : 0 < e)
    (hE_eq : E = X ^ e + C (p : WittVector p k) * θp) (hθ_deg : θp.degree < e)
    (hθ0 : IsUnit (θp.coeff 0)) :
    E.Monic ∧ E.natDegree = e ∧ E.IsEisensteinAt (span {(p : WittVector p k)}) := by
  have hlt : (C (p : WittVector p k) * θp).degree < (X ^ e : (WittVector p k)[X]).degree := by
    calc (C (p : WittVector p k) * θp).degree
        ≤ (C (p : WittVector p k)).degree + θp.degree := degree_mul_le _ _
      _ ≤ 0 + θp.degree := add_le_add_left degree_C_le _
      _ = θp.degree := zero_add _
      _ < e := hθ_deg
      _ = (X ^ e : (WittVector p k)[X]).degree := (degree_X_pow e).symm
  have hE_monic : E.Monic := hE_eq ▸ (monic_X_pow e).add_of_left hlt
  have hE_deg : E.natDegree = e := by
    rw [hE_eq, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hprime : Prime (p : WittVector p k) := (WittVector.irreducible p).prime
  refine ⟨hE_monic, hE_deg, ?_, fun {n} hn ↦ ?_, ?_⟩
  · rw [hE_monic.leadingCoeff, Ideal.mem_span_singleton]
    exact fun hdvd ↦ hprime.not_isUnit (isUnit_of_dvd_one hdvd)
  · rw [hE_eq, coeff_add, coeff_X_pow, ite_eq_right (hE_deg ▸ hn.ne), zero_add, coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [hE_eq, coeff_add, coeff_X_pow, ite_eq_right he_pos.ne, zero_add, coeff_C_mul,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    have hdvd : (p : WittVector p k) ∣ θp.coeff 0 :=
      ⟨r, mul_left_cancel₀ hprime.ne_zero (by rw [hr, sq, mul_assoc])⟩
    exact hprime.not_isUnit (isUnit_of_dvd_unit hdvd hθ0)

omit [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] in
/-- For a local homomorphism `W(k) →+* 𝒪[K]`, the ramification index of `𝓂[K]` over `W(k)` equals
`ramificationIndex ℚ_[p] K`. -/
private theorem ramificationIdx_witt_eq {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    [Algebra (WittVector p k) 𝒪[K]] [IsLocalHom (algebraMap (WittVector p k) 𝒪[K])] :
    (maximalIdeal 𝒪[K]).ramificationIdx (WittVector p k) = ramificationIndex ℚ_[p] K := by
  rw [ramificationIndex_eq_ramificationIdx ℚ_[p] K]
  have hcomap₁ : Ideal.comap (algebraMap (WittVector p k) 𝒪[K]) 𝓂[K] =
      maximalIdeal (WittVector p k) :=
    Ideal.ext fun x ↦ by simp [mem_maximalIdeal, mem_nonunits_iff]
  have hcomap₂ : Ideal.comap (algebraMap 𝒪[ℚ_[p]] 𝒪[K]) 𝓂[K] = 𝓂[ℚ_[p]] :=
    Ideal.ext fun x ↦ by simp [mem_maximalIdeal, mem_nonunits_iff]
  have hideal :
      Ideal.map (algebraMap (WittVector p k) (Localization.AtPrime 𝓂[K]))
        (Ideal.comap (algebraMap (WittVector p k) 𝒪[K]) 𝓂[K]) =
      Ideal.map (algebraMap 𝒪[ℚ_[p]] (Localization.AtPrime 𝓂[K]))
        (Ideal.comap (algebraMap 𝒪[ℚ_[p]] 𝒪[K]) 𝓂[K]) := by
    rw [hcomap₁, hcomap₂, (WittVector.irreducible p).maximalIdeal_eq,
      (TauCeti.Padic.irreducible_natCast_self p).maximalIdeal_eq,
      Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      map_natCast, map_natCast]
  simp only [Ideal.ramificationIdx, Ideal.under_def,
    dite_eq_left (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).isPrime]
  exact congrArg (fun I : Ideal (Localization.AtPrime 𝓂[K]) ↦
    (Module.length (Localization.AtPrime 𝓂[K]) (Localization.AtPrime 𝓂[K] ⧸ I)).toNat) hideal

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
  [ValuativeExtension ℚ_[p] K] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] in
/-- Evaluating `θ ∘ kisinMap` at a polynomial `E ∈ W(𝔽_{p^f})[X]` vanishing at `π ∈ 𝒪[K]` gives
`0` when `u.untilt = π` and `φ : W(𝔽_{p^f}) →+* 𝒪[K]` lifts `thetaConst`. -/
private theorem fontaineTheta_kisinMap_eq_zero {f : ℕ}
    {φ : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f) →+* 𝒪[K]}
    (hφ : ∀ c, ((algebraMap K (PadicAlgCl p) (φ c : K) : PadicAlgCl p) : ℂ_[p]) =
      (TauCeti.Perfectoid.Chart.thetaConst p 𝓞_ℂ_[p] f c : ℂ_[p]))
    {π : 𝒪[K]} {u : PreTilt 𝓞_ℂ_[p] p} [IsAdicComplete (Ideal.span {u}) (PreTilt 𝓞_ℂ_[p] p)]
    (hu : ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]))
    {E : (WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f))[X]}
    (hE : Polynomial.eval₂ φ π E = 0) :
    fontaineTheta 𝓞_ℂ_[p] p
      (TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype u
        (E : PowerSeries (WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)))) = 0 := by
  let 𝔽 := frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f
  let emb : 𝒪[K] →+* ℂ_[p] :=
    (algebraMap (PadicAlgCl p) ℂ_[p]).comp ((algebraMap K (PadicAlgCl p)).comp (𝒪[K]).subtype)
  rw [TauCeti.WittVector.kisinMap_coe, Polynomial.hom_eval₂]
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  change (𝓞_ℂ_[p]).subtype (Polynomial.eval₂ ((fontaineTheta 𝓞_ℂ_[p] p).comp
    (WittVector.map 𝔽.subtype)) (fontaineTheta 𝓞_ℂ_[p] p (WittVector.teichmuller p u)) E) = 0
  rw [fontaineTheta_teichmuller, Polynomial.hom_eval₂]
  have hmap : (𝓞_ℂ_[p]).subtype.comp
      ((fontaineTheta 𝓞_ℂ_[p] p).comp (WittVector.map 𝔽.subtype)) = emb.comp φ := by
    ext c
    simp only [RingHom.comp_apply, Subring.subtype_apply, emb, ← PadicComplex.coe_eq]
    rw [← TauCeti.Perfectoid.Chart.thetaConst_apply]
    exact (hφ c).symm
  have hu' : (𝓞_ℂ_[p]).subtype u.untilt = emb π := by
    change ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) =
      (algebraMap (PadicAlgCl p) ℂ_[p]) ((algebraMap K (PadicAlgCl p)) (π : K))
    simpa only [PadicComplex.coe_eq] using hu
  rw [hmap, hu', ← Polynomial.hom_eval₂, hE, map_zero]

/-- From a uniformizer `π` of `𝒪[K]`, construct a Breuil–Kisin chart
`c : Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)` with `c.e = ramificationIndex ℚ_[p] K` and
`θ(c.z) = π`. -/
private theorem exists_chart_of_uniformizer {π : 𝒪[K]} (hπ : Irreducible π) :
    ∃ c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K),
      c.e = ramificationIndex ℚ_[p] K ∧
      ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
        ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]) := by
  set f := inertiaDegree ℚ_[p] K
  have hf : f ≠ 0 := (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
  set 𝔽 := frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f
  let _ : Field 𝔽 := (TauCeti.isField_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p hf).toField
  have _ : Finite 𝔽 := TauCeti.finite_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f hf
  have _ : PerfectRing 𝔽 p := TauCeti.perfectRing_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f hf
  obtain ⟨φ, hφ⟩ := exists_thetaConst_lift_localField (p := p) (K := K)
  let _ : Algebra (WittVector p 𝔽) 𝒪[K] := φ.toAlgebra
  have hcard𝔽 : Nat.card 𝔽 = p ^ f :=
    TauCeti.IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring
      (A := PreTilt 𝓞_ℂ_[p] p) p hf
  obtain ⟨_, hres⟩ := isLocalHom_and_surjective_residueField (p := p) (K := K) hcard𝔽 φ
  have hp_ne : (p : 𝒪[K]) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    intro h
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : K) ≠ 0)
      (by simpa using congrArg Subtype.val h)
  obtain ⟨θp, hE_eq, hθ_deg, hθ0, -, hπ_pow⟩ :=
    TauCeti.WittVector.exists_minpoly_eq_X_pow_add_C_natCast_mul hp_ne hres hπ
  set E : (WittVector p 𝔽)[X] := minpoly (WittVector p 𝔽) π
  have he_eq := ramificationIdx_witt_eq (p := p) (K := K) (k := 𝔽)
  obtain ⟨hE_monic, hE_deg, hE_eis⟩ := monic_natDegree_isEisensteinAt_of_eq
    (he_eq ▸ ramificationIndex_pos (K := ℚ_[p]) (L := K)) hE_eq hθ_deg hθ0
  let πC : 𝓞_ℂ_[p] := ⟨_, coe_mem_padicComplexInt (p := p) (K := K) π⟩
  obtain ⟨u, hu⟩ := PreTilt.untilt_surjective
    (fun y : 𝓞_ℂ_[p] ↦ TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq y hp.out.pos) πC
  have hdvd_p :
      (p : 𝓞_ℂ_[p]) ∣ u.untilt ^ (maximalIdeal 𝒪[K]).ramificationIdx (WittVector p 𝔽) := by
    refine ⟨-⟨_, coe_mem_padicComplexInt (p := p) (K := K) (aeval π θp)⟩, Subtype.ext ?_⟩
    set emb : 𝒪[K] →+* ℂ_[p] :=
      (algebraMap (PadicAlgCl p) ℂ_[p]).comp ((algebraMap K (PadicAlgCl p)).comp (𝒪[K]).subtype)
    have hpow := congrArg emb hπ_pow
    simp only [map_pow, map_neg, map_mul, map_natCast] at hpow
    rw [Subring.coe_pow, hu, Subring.coe_mul, Subring.coe_neg, Subring.coe_natCast, mul_neg]
    exact hpow
  have _ : IsAdicComplete (Ideal.span {u}) (PreTilt 𝓞_ℂ_[p] p) :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow hdvd_p
  have hroot := fontaineTheta_kisinMap_eq_zero (p := p) (K := K) hφ
    (by rw [hu]) (minpoly.aeval (WittVector p 𝔽) π)
  obtain ⟨c, -, -, hcu, hce, -, -⟩ :=
    TauCeti.Perfectoid.Chart.exists_of_isEisensteinAt hf hE_eis hE_monic hroot
  refine ⟨c, hce.trans (hE_deg.trans he_eq), ?_⟩
  rw [c.fontaineTheta_z, hcu, hu]

/-- **Existence of a Breuil–Kisin chart for a finite `p`-adic field.** Every finite local-field
extension `K / ℚ_[p]` embedded in `PadicAlgCl p` admits a uniformizer `π` of `𝒪[K]` and a chart
`c : Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)` with `c.e = ramificationIndex ℚ_[p] K` and
`θ(c.z) = π`, chosen unramified (`c.E = c.z + p`, `c.e = 1`) whenever `K / ℚ_[p]` is unramified. -/
theorem exists_chart_of_localField :
    ∃ (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)) (π : 𝒪[K]),
      Irreducible π ∧ c.e = ramificationIndex ℚ_[p] K ∧
      ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
        ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]) ∧
      (IsUnramified ℚ_[p] K →
        c.E = c.z + (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ∧ c.e = 1) := by
  by_cases hunr : IsUnramified ℚ_[p] K
  · obtain ⟨c, π, hπ, he, hE, -, hθ⟩ := exists_unramified_chart_of_isUnramified (p := p) (K := K)
    exact ⟨c, π, hπ, he.trans ((isUnramified_iff_ramificationIndex_eq_one ℚ_[p] K).mp hunr).symm,
      hθ, fun _ ↦ ⟨hE, he⟩⟩
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    obtain ⟨c, he, hθ⟩ := exists_chart_of_uniformizer (p := p) (K := K) hπ
    exact ⟨c, π, hπ, he, hθ, fun h ↦ absurd h hunr⟩

end LocalField

namespace KummerChart

/-- **Existence of a Kummer chart for `G_K`.** Every finite local-field extension `K / ℚ_[p]`
embedded in `PadicAlgCl p` admits a Kummer chart of `G_K` with `subgroup = ⊤`, residue degree
`f(K / ℚ_[p])`, ramification index `e(K / ℚ_[p])`, and unramified whenever `K / ℚ_[p]` is
unramified. -/
theorem exists_of_localField {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) :
    ∃ k : KummerChart (AlgEquiv.restrictScalarsHom (S := K) ℚ_[p] :
        (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ε,
      k.subgroup = ⊤ ∧ k.f = inertiaDegree ℚ_[p] K ∧ k.chart.e = ramificationIndex ℚ_[p] K ∧
      (TauCeti.IsUnramified ℚ_[p] K → k.IsUnramified) := by
  obtain ⟨c, π, hπ, he, hθ, hunr⟩ := exists_chart_of_localField (p := p) (K := K)
  refine ⟨ofLocalField c hπ hθ hε, ofLocalField_subgroup .., ofLocalField_f ..,
    (ofLocalField_chart_e ..).trans he, fun h ↦ ?_⟩
  rw [isUnramified_iff, ofLocalField_chart_E, ofLocalField_chart_z, ofLocalField_chart_e]
  exact hunr h

/-- A finite intermediate field `K / ℚ_[p]` inside `PadicAlgCl p` whose fixing subgroup contains
the inertia group of `PadicAlgCl p` is unramified over `ℚ_[p]`. -/
private theorem isUnramified_of_inertiaGroup_le_fixingSubgroup
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeExtension ℚ_[p] K]
    (hI : (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ≤ K.fixingSubgroup) :
    TauCeti.IsUnramified ℚ_[p] K := by
  have : IsGalois ℚ_[p] (PadicAlgCl p) := ⟨⟩
  refine K.le_maximalUnramifiedExtension_iff.mp ?_
  intro x hx
  rw [← IntermediateField.fixedField_fixingSubgroup
    (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p))]
  intro ⟨g, hg⟩
  have hmem : g ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
    refine PadicAlgCl.mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one ?_
    ext ⟨y, hy⟩
    rw [AlgEquiv.restrictNormalHom_apply]
    exact hg ⟨y, hy⟩
  exact hI hmem ⟨x, hx⟩

/-- **Existence of Kummer charts for any group over `G_p` with open image.** Let `Γ` be a group
and `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])` a homomorphism with open range. For any compatible system
`ε ∈ 𝓞_ℂ_[p]♭` of primitive `p ^ n`-th roots of unity, there exists a Kummer chart `k` of `(Γ, j)`
relative to `ε` such that:
* `k.subgroup = ⊤` (every `j g` fixes the chart);
* `k.chart.e * k.f = j.range.index`;
* `k.IsUnramified` whenever `j.range` contains the inertia group of `PadicAlgCl p`;
* `j.range` contains a Frobenius element for `p ^ k.f` on `𝒪[PadicAlgCl p]`. -/
theorem exists_of_isOpen_range {Γ : Type*} [Group Γ]
    (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hj : IsOpen (j.range : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)))
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) :
    ∃ k : KummerChart j ε,
      k.subgroup = ⊤ ∧
      k.chart.e * k.f = j.range.index ∧
      ((PadicAlgCl.integerValuationSubring p).inertiaGroup
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ≤ j.range → k.IsUnramified) ∧
      ∃ σ ∈ j.range, (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k.f) σ := by
  have : IsGalois ℚ_[p] (PadicAlgCl p) := ⟨⟩
  set K : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.fixedField j.range
  have hfix : K.fixingSubgroup = j.range :=
    IntermediateField.fixingSubgroup_fixedField_of_isOpen hj
  have hfin : FiniteDimensional ℚ_[p] K :=
    IntermediateField.finiteDimensional_fixedField_of_isOpen hj
  let _ := algebraicExtensionValuativeRel ℚ_[p] K
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have _ := algebraicExtension_valuativeExtension ℚ_[p] K
  obtain ⟨kK, hkK_top, hkK_f, hkK_e, hkK_unr⟩ := exists_of_localField (p := p) (K := K) hε
  have hrange : (AlgEquiv.restrictScalarsHom (S := K) ℚ_[p] :
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)).range =
      j.range := by
    rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup,
      TauCeti.embeddingSubgroup_intermediateField, hfix]
  refine ⟨ofRangeEq hrange kK hkK_top, rfl, ?_, fun hI ↦ ?_, ?_⟩
  · rw [ofRangeEq_chart_e, ofRangeEq_f, hkK_e, hkK_f,
      TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] K,
      IntermediateField.finrank_eq_fixingSubgroup_index, hfix]
  · rw [ofRangeEq_isUnramified_iff]
    exact hkK_unr (isUnramified_of_inertiaGroup_le_fixingSubgroup K (hfix.symm ▸ hI))
  · set φK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
      (maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)
    refine ⟨φK.restrictScalars ℚ_[p], hfix ▸ fun ⟨x, hx⟩ ↦ φK.commutes ⟨x, hx⟩, ?_⟩
    rw [ofRangeEq_f, hkK_f]
    exact PadicAlgCl.isFrob_liftNormal_maximalUnramifiedFrobenius.restrictScalars

end KummerChart

end TauCeti.PadicComplexInt
