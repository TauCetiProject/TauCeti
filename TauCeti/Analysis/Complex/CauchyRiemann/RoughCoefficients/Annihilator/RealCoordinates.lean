/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.EquivRealProd

/-!
# Weak solutions of real Cauchy–Riemann equations in the real coordinates `(s, t)`

Strips, cylinders, planes and their ends are parametrized by real coordinates
`z = (s, t) ∈ ℝ × ℝ`, and the Sobolev spaces of sections over them give weak derivatives on open
subsets of `ℝ × ℝ`. The regularity theorem for weak solutions of a real Cauchy–Riemann equation
`∂_s u + J ∂_t u + S u = 0` with rough solutions,
`TauCeti.exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_cauchyRiemann`, is stated on open subsets of
`ℂ`. This file states it in the real coordinates
(`TauCeti.exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_of_ae_add_eq_zero`), reading `u` through the
identification `ℂ ≃ ℝ × ℝ`, `s + i t ↦ (s, t)` (`Complex.equivRealProdCLM`), which preserves
Lebesgue measure.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Weak solutions of a real Cauchy–Riemann equation in real coordinates are regular.** Let
`Ω ⊆ ℝ × ℝ` be open, `ℓ ≤ ∞`, `J` a `C^{ℓ+1}` field of complex structures on `V` and `S` a `C^ℓ`
field of endomorphisms over `Ω`. If a locally `L^q` map `u` (`q > 1`) with weak derivative `Du`
satisfies `Du z (1, 0) + J z (Du z (0, 1)) + S z (u z) = 0` almost everywhere on `Ω`, then `u`
agrees almost everywhere on `Ω` with a map that is `C^ℓ` on `Ω`. This is
`TauCeti.exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_cauchyRiemann` read through
`Complex.equivRealProdCLM`. -/
theorem exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_of_ae_add_eq_zero {Ω : Opens (ℝ × ℝ)}
    {J S : ℝ × ℝ → V →L[ℝ] V} {ℓ : ℕ∞} (hJ : ContDiffOn ℝ ((ℓ + 1 : ℕ∞) : WithTop ℕ∞) J Ω)
    (hS : ContDiffOn ℝ (ℓ : WithTop ℕ∞) S Ω) (hJ2 : ∀ z ∈ Ω, J z * J z = -1)
    {u : ℝ × ℝ → V} {Du : ℝ × ℝ → ℝ × ℝ →L[ℝ] V} {q : ℝ≥0∞} (hq : 1 < q) (hu : MemLpLoc q Ω u)
    (hDu : HasWeakFDerivOn volume Ω u Du)
    (h : ∀ᵐ z ∂volume.restrict (Ω : Set (ℝ × ℝ)),
      Du z (1, 0) + J z (Du z (0, 1)) + S z (u z) = 0) :
    ∃ g : ℝ × ℝ → V, ContDiffOn ℝ (ℓ : WithTop ℕ∞) g Ω ∧
      u =ᵐ[volume.restrict (Ω : Set (ℝ × ℝ))] g := by
  -- Instance search does not see `volume` on `ℝ × ℝ` as a product measure.
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  -- Read everything in the complex coordinate `z = s + i t`, through `e : ℂ ≃ ℝ × ℝ`.
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set Ω' : Opens ℂ := ⟨e ⁻¹' Ω, Ω.isOpen.preimage e.continuous⟩
  have hmaps : MapsTo e Ω' Ω := fun _ hz ↦ hz
  obtain ⟨g, hg, hug⟩ := exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_cauchyRiemann (Ω := Ω')
    (J := fun z ↦ J (e z)) (S := fun z ↦ S (e z)) (hJ.comp e.contDiff.contDiffOn hmaps)
    (hS.comp e.contDiff.contDiffOn hmaps) (fun z hz ↦ hJ2 (e z) hz) hq
    ((e.memLpLoc_comp_right_iff volume volume).2 hu)
    (hDu.comp_continuousLinearEquiv_of_isAddHaarMeasure e hmaps) (by
      filter_upwards [Complex.ae_restrict_preimage_equivRealProdCLM Ω.isOpen.measurableSet h]
        with z hz
      simpa [e] using hz)
  refine ⟨g ∘ e.symm, hg.comp e.symm.contDiff.contDiffOn fun z hz ↦ by simpa [Ω'] using hz, ?_⟩
  -- `u ∘ e = g` almost everywhere on `e⁻¹ Ω`, read on `ℝ × ℝ` through `e⁻¹`.
  have hae : ∀ᵐ w ∂volume, w ∈ Ω' → u (e w) = g w :=
    (ae_restrict_iff' Ω'.isOpen.measurableSet).1 hug
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
  filter_upwards [Complex.measurePreserving_equivRealProdCLM_symm.quasiMeasurePreserving.ae hae]
    with z hz hzΩ
  rw [e.apply_symm_apply] at hz
  exact hz (by simpa [Ω', e] using hzΩ)

end TauCeti
