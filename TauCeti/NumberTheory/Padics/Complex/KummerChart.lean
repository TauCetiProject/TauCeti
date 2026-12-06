/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.LocalField.Unramified.Factorization
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Chart.Constants
import TauCeti.RingTheory.Perfectoid.Chart.Existence
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.PreTilt.TransitiveAction
import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Kummer chart properties of the Breuil–Kisin embedding for finite `p`-adic fields

Let `K` be a finite extension of `ℚ_p` embedded in `PadicAlgCl p`, with ramification index
`e = ramificationIndex ℚ_[p] K`, residue degree `f = inertiaDegree ℚ_[p] K`, and Galois group
`G_K = Gal(PadicAlgCl p / K) ⊆ G_p = Gal(PadicAlgCl p / ℚ_[p])`. For a uniformizer `π` of `𝒪[K]`
and a chart `c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f` with `θ(c.z) = π` (such as the
Breuil–Kisin chart constructed from an Eisenstein polynomial of `π` via
`TauCeti.Perfectoid.Chart.exists_of_isEisensteinAt`):

* An element `g ∈ G_p` fixes both the constant ring `Λ = W(𝔽_{p^f})` pointwise and `θ(c.z)` in
  `𝓞_ℂ_[p]` (`FixesConstAndThetaZ c g`) if and only if `g` fixes `K` pointwise
  (`fixesConstAndThetaZ_iff_forall_apply_eq`), equivalently
  `g ∈ embeddingSubgroup ℚ_[p] K (PadicAlgCl p)` (`fixesConstAndThetaZ_iff_mem_embeddingSubgroup`).
* Combined with `e * f = [G_p : G_K]` (`TauCeti.ramificationIndex_mul_inertiaDegree` and
  `TauCeti.index_embeddingSubgroup`) and `TauCeti.PadicAlgCl.exists_isFrob_inertiaDegree`
  (existence of a Frobenius for `p ^ f` in `G_K`), compactness descent from
  `TauCeti.exists_algEquiv_apply_eq_of_pow_eq_uniformizer` gives Kummer transitivity:
  for every `ε ∈ 𝒪_ℂ_[p]♭` with `ε♯ = 1` and every `l : ℕ`, some `g ∈ G_K` satisfies
  `g(c.z) = [ε]^l * c.z` (`exists_algEquiv_map_z_eq_teichmuller_pow_mul`).
* When `K / ℚ_[p]` is unramified, taking `π = -p` yields an unramified chart (`c.e = 1`,
  `c.E = c.z + p`, `θ(c.z) = -p`) matching the uniformizer `-p` of `𝒪[K]`
  (`exists_unramified_chart_of_isUnramified`).

## Main definitions

* `TauCeti.PadicComplexInt.FixesConstAndThetaZ` (with `fixesConstAndThetaZ_iff`): predicate that
  `g ∈ Gal(PadicAlgCl p / ℚ_[p])` fixes the constant ring `W(𝔽_{p^f})` pointwise and fixes
  `θ(c.z)` in `𝓞_ℂ_[p]`.

## Main results

* `TauCeti.PadicComplexInt.fixes_roots_iff_fixes_wittFrobeniusFixed`: `g ∈ G_p` fixes all
  `(p ^ f - 1)`-th roots of unity in `PadicAlgCl p` iff `g` fixes `W(𝔽_{p^f})` pointwise.
* `TauCeti.PadicComplexInt.fixesConstAndThetaZ_iff_forall_apply_eq`: `FixesConstAndThetaZ c g`
  iff `g` fixes `K` pointwise.
* `TauCeti.PadicComplexInt.fixesConstAndThetaZ_iff_mem_embeddingSubgroup`:
  `FixesConstAndThetaZ c g` iff `g ∈ TauCeti.embeddingSubgroup ℚ_[p] K (PadicAlgCl p)`.
* `TauCeti.PadicComplexInt.exists_algEquiv_map_z_eq_teichmuller_pow_mul`: Kummer transitivity
  `∃ g ∈ G_K, g(c.z) = [ε]^l * c.z`.
* `TauCeti.PadicComplexInt.exists_unramified_chart_of_isUnramified`: unramified chart with
  `c.e = 1`, `c.E = c.z + p`, `θ(c.z) = -p`, and uniformizer `π = -p` of `𝒪[K]` when
  `K / ℚ_[p]` is unramified.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §§1–2.
* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994), §2.
-/

public section

open Ideal IsLocalRing Polynomial ValuativeRel _root_.WittVector
open scoped IntermediateField _root_.NormedField Valued

namespace TauCeti.PadicComplexInt

section PadicComplexHelpers

variable {p : ℕ} [hp : Fact p.Prime]

/-- Predicate that `g ∈ Gal(PadicAlgCl p / ℚ_[p])` fixes the constant ring `Λ = W(𝔽_{p^f})`
pointwise and fixes `θ(c.z)` in `𝓞_ℂ_[p]` (note that `g` need not fix `c.z` itself). -/
def FixesConstAndThetaZ {f : ℕ} (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : Prop :=
  (∀ a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f),
      WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a) =
      WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a) ∧
    galoisEquiv g (fontaineTheta 𝓞_ℂ_[p] p c.z) = fontaineTheta 𝓞_ℂ_[p] p c.z

/-- Unfolding lemma for `FixesConstAndThetaZ`. -/
theorem fixesConstAndThetaZ_iff {f : ℕ} (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    FixesConstAndThetaZ c g ↔
      (∀ a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f),
        WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
          (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a) =
        WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a) ∧
      galoisEquiv g (fontaineTheta 𝓞_ℂ_[p] p c.z) = fontaineTheta 𝓞_ℂ_[p] p c.z :=
  Iff.rfl

/-- An automorphism `g ∈ Gal(PadicAlgCl p / ℚ_[p])` fixes all `(p ^ f - 1)`-th roots of unity in
`PadicAlgCl p` if and only if `g` fixes the Witt constant ring `W(𝔽_{p^f}) ⊆ W(𝓞_ℂ_[p]♭)`
pointwise. -/
theorem fixes_roots_iff_fixes_wittFrobeniusFixed {f : ℕ} (hf : f ≠ 0)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    (∀ ζ : PadicAlgCl p, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ) ↔
      ∀ a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f),
        WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
          (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a) =
        WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a := by
  have hlift : ∀ a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f),
      ∃ y : PadicAlgCl p, (algebraMap (PadicAlgCl p) ℂ_[p]) y =
        (𝓞_ℂ_[p]).subtype (TauCeti.Perfectoid.Chart.thetaConst p 𝓞_ℂ_[p] f a) := by
    refine TauCeti.Perfectoid.Chart.exists_thetaConst_lift hf
      (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓞_ℂ_[p]).subtype
      (algebraMap ℤ_[p] (PadicAlgCl p)) ?_
    ext x
    simp only [RingHom.comp_apply, TauCeti.Perfectoid.Chart.thetaConst_apply,
      TauCeti.WittVector.map_padicIntHom,
      _root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap]
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
      ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
    exact (PadicComplex.integralCoefficientMap_coe p x).symm
  have hp_nil : ¬IsNilpotent (p : PadicAlgCl p) := fun hnil ↦
    hp.out.ne_zero (Nat.cast_eq_zero.mp (IsNilpotent.eq_zero hnil))
  exact TauCeti.Perfectoid.Chart.fixes_roots_iff_map_map_subtype_eq_of_lift
    (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓞_ℂ_[p]).subtype hlift hf hp_nil
    (TauCeti.IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring p hf)
    g.toRingHom (MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] g)
    (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])
    (fun x ↦ UniformSpace.Completion.algEquiv_smul_coe g x)
    (fun a ↦ (galoisEquiv_apply_coe g a).symm)

end PadicComplexHelpers

section LocalField

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- **Galois characterization of fixing `W(𝔽_{p^f})` and `θ(c.z)`.** For a finite `p`-adic field
`K` inside `PadicAlgCl p`, a uniformizer `π` of `𝒪[K]`, and a chart
`c : Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)` with `θ(c.z) = π`, an automorphism
`g ∈ Gal(PadicAlgCl p / ℚ_[p])` fixes `W(𝔽_{p^f})` pointwise and fixes `θ(c.z)` if and only if
`g` fixes `K` pointwise. -/
theorem fixesConstAndThetaZ_iff_forall_apply_eq
    (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K))
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]))
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    FixesConstAndThetaZ c g ↔
      ∀ x : K, g (algebraMap K (PadicAlgCl p) x) = algebraMap K (PadicAlgCl p) x := by
  have hθ_iff :
      galoisEquiv g (fontaineTheta 𝓞_ℂ_[p] p c.z) = fontaineTheta 𝓞_ℂ_[p] p c.z ↔
        g (algebraMap K (PadicAlgCl p) (π : K)) = algebraMap K (PadicAlgCl p) (π : K) :=
    ⟨fun hg ↦ UniformSpace.Completion.coe_inj.mp (by
      have h1 : g • ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
          ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) := by
        simpa only [← galoisEquiv_apply_coe] using congrArg Subtype.val hg
      rwa [hθ, UniformSpace.Completion.algEquiv_smul_coe] at h1),
     fun hg ↦ Subtype.ext (by
      rw [galoisEquiv_apply_coe, hθ, UniformSpace.Completion.algEquiv_smul_coe, hg])⟩
  rw [fixesConstAndThetaZ_iff, ← fixes_roots_iff_fixes_wittFrobeniusFixed c.f_ne_zero g, hθ_iff]
  set f := inertiaDegree ℚ_[p] K
  set ιK : K →ₐ[ℚ_[p]] PadicAlgCl p := IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)
  set K₀ : IntermediateField ℚ_[p] K := unramifiedExtension ℚ_[p] K f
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
  refine ⟨fun ⟨hζ, hπg⟩ x ↦ ?_, fun hg ↦ ⟨fun ζ hζ ↦ ?_, hg π⟩⟩
  · have htr : IsTotallyRamified K₀ K := isTotallyRamified_unramifiedExtension_inertiaDegree ℚ_[p] K
    let S_int : Subalgebra 𝒪[K₀] 𝒪[K] :=
      { carrier := {y : 𝒪[K] | g (ιK y) = ιK y}
        mul_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [Subring.coe_mul, map_mul, map_mul, ha, hb]
        one_mem' := by simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, map_one]
        add_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [Subring.coe_add, map_add, map_add, ha, hb]
        zero_mem' := by simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, map_zero]
        algebraMap_mem' := fun y ↦
          TauCeti.fixes_unramifiedExtension_of_fixes_roots (K := ℚ_[p]) c.f_ne_zero
            (fun ζ hζ' ↦ hζ ζ (by simpa only [Padic.natCard_residueField] using hζ'))
            (hK₀_eq ▸ ⟨⟨(y : K₀), y.val.property⟩, rfl⟩) }
    have hS_int : ∀ y : 𝒪[K], g (ιK y) = ιK y := fun y ↦
      (Algebra.adjoin_le_iff (S := S_int).mpr (by rintro _ rfl; exact hπg))
        (htr.adjoin_eq_top_of_irreducible hπ ▸ Algebra.mem_top)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝒪[K]) x
    rw [map_div₀, map_div₀]; exact congrArg₂ (· / ·) (hS_int a) (hS_int b)
  · have hmem : ζ ∈ unramifiedExtension ℚ_[p] (PadicAlgCl p) f := by
      rw [unramifiedExtension_eq_adjoin_setOf_pow_eq_one c.f_ne_zero, Padic.natCard_residueField]
      exact IntermediateField.subset_adjoin _ _ hζ
    obtain ⟨y, rfl⟩ := hK₀_eq ▸ hmem; exact hg y

/-- Equivalent subgroup-membership form of `fixesConstAndThetaZ_iff_forall_apply_eq`:
`g ∈ G_p` fixes `W(𝔽_{p^f})` pointwise and fixes `θ(c.z)` if and only if
`g ∈ TauCeti.embeddingSubgroup ℚ_[p] K (PadicAlgCl p)`. -/
theorem fixesConstAndThetaZ_iff_mem_embeddingSubgroup
    (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K))
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]))
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    FixesConstAndThetaZ c g ↔ g ∈ TauCeti.embeddingSubgroup ℚ_[p] K (PadicAlgCl p) := by
  rw [fixesConstAndThetaZ_iff_forall_apply_eq c hπ hθ g, TauCeti.mem_embeddingSubgroup_iff]

end LocalField

section Unramified

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)]

/-- **Unramified Breuil–Kisin chart.** When `K / ℚ_[p]` is unramified, taking the uniformizer
`π = -p` of `𝒪[K]` gives an unramified chart `c : Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)` with
`c.e = 1`, `c.E = c.z + p`, and `θ(c.z) = -p = π` in `ℂ_[p]`, to which
`fixesConstAndThetaZ_iff_mem_embeddingSubgroup` and `exists_algEquiv_map_z_eq_teichmuller_pow_mul`
directly apply. -/
theorem exists_unramified_chart_of_isUnramified [IsUnramified ℚ_[p] K] :
    ∃ (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)) (π : 𝒪[K]),
      Irreducible π ∧ c.e = 1 ∧ c.E = c.z + (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ∧
      fontaineTheta 𝓞_ℂ_[p] p c.z = -(p : 𝓞_ℂ_[p]) ∧
      ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
        ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]) := by
  obtain ⟨u, hu⟩ := PreTilt.untilt_surjective (PadicComplexInt.pow_surjective p hp.out.ne_zero)
    (-(p : 𝓞_ℂ_[p]))
  have hpow : u.untilt ^ 1 * (1 : (𝓞_ℂ_[p])ˣ) = -(p : 𝓞_ℂ_[p]) := by
    simpa only [pow_one, Units.val_one, mul_one] using hu
  have hcomplete : IsAdicComplete (Ideal.span {u}) (PreTilt 𝓞_ℂ_[p] p) :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := 1) (by
      rw [pow_one, hu]; exact dvd_neg.mpr dvd_rfl)
  let c := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg
    (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' hpow 1 (by simp)
  have hθ_int : fontaineTheta 𝓞_ℂ_[p] p c.z = -(p : 𝓞_ℂ_[p]) := by
    rw [c.fontaineTheta_z, TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_uniformizer]; exact hu
  have hπ : Irreducible (-(p : 𝒪[K])) := by
    have hpK : Irreducible (p : 𝒪[K]) := by
      simpa only [map_natCast] using
        IsUnramified.irreducible_algebraMap (K := ℚ_[p]) (L := K) (Padic.irreducible_natCast_self p)
    exact Associated.irreducible ⟨-1, by simp⟩ hpK
  have hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) ((-(p : 𝒪[K]) : 𝒪[K]) : K) : PadicAlgCl p) : ℂ_[p]) := by
    rw [hθ_int]
    simp only [NegMemClass.coe_neg, Subring.coe_natCast, map_neg, map_natCast,
      UniformSpace.Completion.coe_neg]
    exact congrArg (-·) (map_natCast (algebraMap (PadicAlgCl p) ℂ_[p]) p).symm
  exact ⟨c, -(p : 𝒪[K]), hπ, TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_e _ _ _ _,
    by simp [c, TauCeti.Perfectoid.Chart.E_def], hθ_int, hθ⟩

end Unramified

section Transitivity

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K]
  [IsDiscreteValuationRing 𝒪[K]] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- **Kummer transitivity on `[π♭]`.** For a uniformizer `π` of `𝒪[K]`, a chart `c` with
`θ(c.z) = π`, any `ε ∈ 𝒪_ℂ_[p]♭` with `ε♯ = 1`, and any `l : ℕ`, there exists `g ∈ G_K` such that
`g(c.z) = [ε]^l * c.z`. -/
theorem exists_algEquiv_map_z_eq_teichmuller_pow_mul {f : ℕ}
    (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f) {π : 𝒪[K]} (hπ : Irreducible π)
    (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]))
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.untilt = 1) (l : ℕ) :
    ∃ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
      WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) c.z =
        WittVector.teichmuller p ε ^ l * c.z := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  have : IsGalois K (PadicAlgCl p) := IsGalois.mk
  have : CompactSpace (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :=
    (InfiniteGalois.continuousMulEquivToLimit K (PadicAlgCl p)).toHomeomorph.symm.compactSpace
  have hlift : ∀ (n : ℕ) (y : ℂ_[p]),
      y ^ (p ^ n * 1) = ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]) →
      ∃ x : PadicAlgCl p, x ^ (p ^ n * 1) = algebraMap K (PadicAlgCl p) (π : K) ∧
        ((x : PadicAlgCl p) : ℂ_[p]) = y := fun n y hy ↦ by
    simpa only [mul_one] using PadicComplex.exists_pow_eq_of_coe_eq (pow_ne_zero n hp.out.ne_zero)
      (by simpa only [mul_one] using hy)
  obtain ⟨g, -, hg⟩ :=
    TauCeti.WittVector.exists_mem_map_teichmuller_eq_pow_mul_of_untilt_eq_one
      isCompact_univ (𝓞_ℂ_[p]).subtype Subtype.val_injective
      (fun a : PadicAlgCl p ↦ (a : ℂ_[p]))
      (fun g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p ↦ (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
      (fun g ↦ g)
      (fun g _ a b hab ↦ (UniformSpace.Completion.algEquiv_smul_coe g a).symm.trans
        ((congrArg (g • ·) hab).trans (galoisEquiv_apply_coe g b).symm))
      (by rw [pow_one, ← c.fontaineTheta_z]; exact hθ) hlift
      (fun n {_ _} hx hy ↦
        let ⟨g, hg⟩ := TauCeti.exists_algEquiv_apply_eq_of_pow_eq_uniformizer hπ
          (pow_ne_zero n hp.out.ne_zero)
          (by rw [mul_one] at hx; exact hx) (by rw [mul_one] at hx hy; exact hy.trans hx)
        ⟨g, Set.mem_univ g, hg⟩)
      (fun a y ↦ by
        rw [Set.univ_inter]
        have hset : {g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p | ((g a : PadicAlgCl p) : ℂ_[p]) = y} =
            {g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p | g • ((a : PadicAlgCl p) : ℂ_[p]) = y} := by
          ext g; simp only [Set.mem_ofPred_eq, UniformSpace.Completion.algEquiv_smul_coe]
        exact hset ▸ isClosed_eq (continuous_smul.comp (continuous_id.prodMk continuous_const))
          continuous_const)
      hε l
  exact ⟨g, by simpa only [c.z_def] using hg⟩

end Transitivity

end TauCeti.PadicComplexInt
