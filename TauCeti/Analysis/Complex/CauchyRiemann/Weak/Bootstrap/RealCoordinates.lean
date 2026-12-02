/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Interior elliptic bootstrapping in the real coordinates `(s, t)`

Strips, cylinders and their ends are parametrized by real coordinates `z = (s, t) ∈ ℝ × ℝ`, and the
Sobolev spaces of sections over them (`TauCeti.StripSobolev`, `TauCeti.CylinderSobolev`) give
weak derivatives on open subsets of `ℝ × ℝ`. Interior elliptic bootstrapping
(`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`) is stated for weak solutions on open subsets of
`ℂ`. This file states it in the real coordinates.

Let `V` be a finite-dimensional real normed space, `Ω ⊆ ℝ × ℝ` open, `2 < p` and `ℓ ≥ 1`, and let
`A : ℝ × ℝ → V → End V` and `G : ℝ × ℝ → V → V` be of class `C^ℓ` jointly in `(z, x)` over `Ω`.
A map `u`, continuous on `Ω`, with a weak derivative `Du` on `Ω` that is locally `Lᵖ` on `Ω`, such
that `A(z, u z)² = -1` and

`Du z (1, 0) + A(z, u z) (Du z (0, 1)) + G(z, u z) = 0`

almost everywhere on `Ω`, is of class `C^ℓ` on `Ω`
(`TauCeti.contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero`). Read through the identification
`ℂ ≃ ℝ × ℝ`, `s + i t ↦ (s, t)` (`Complex.equivRealProdCLM`), which preserves Lebesgue measure,
`u` is a weak solution of `∂s u + J(z, u) ∂t u = η(z, u)` with `J = A` and `η = -G`, in the sense
of `TauCeti.IsWeakCauchyRiemannOn`. This covers the quasilinear equations
`∂s u + A(z, u) ∂t u + G(z, u) = 0` of strips and cylinders, such as the Floer equation.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.4
  (elliptic bootstrapping).
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Interior elliptic bootstrapping in real coordinates.** Let `2 < p` and `1 ≤ ℓ ≤ ∞`, let
`Ω ⊆ ℝ × ℝ` be open, and let `A` and `G` be of class `C^ℓ` jointly in `(z, x)` on `Ω × V`. If `u`
is continuous on `Ω` and has a weak derivative `Du` on `Ω`, locally `Lᵖ` on `Ω`, with
`A(z, u z)² = -1` and `Du z (1, 0) + A(z, u z) (Du z (0, 1)) + G(z, u z) = 0` almost everywhere on
`Ω`, then `u` is of class `C^ℓ` on `Ω`. -/
theorem contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero {p : ENNReal} (hp : 2 < p) {ℓ : ℕ∞}
    {Ω : Opens (ℝ × ℝ)} {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
    (hA : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ A y.1 y.2) ((Ω : Set (ℝ × ℝ)) ×ˢ univ))
    (hG : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ G y.1 y.2) ((Ω : Set (ℝ × ℝ)) ×ˢ univ))
    {u : ℝ × ℝ → V} (hu : ContinuousOn u Ω) {Du : ℝ × ℝ → ℝ × ℝ →L[ℝ] V}
    (hDu : HasWeakFDerivOn volume Ω u Du) (hDuloc : MemLpLoc p Ω Du)
    (hA2 : ∀ᵐ z ∂volume.restrict (Ω : Set (ℝ × ℝ)), A z (u z) * A z (u z) = -1)
    (h : ∀ᵐ z ∂volume.restrict (Ω : Set (ℝ × ℝ)),
      Du z (1, 0) + A z (u z) (Du z (0, 1)) + G z (u z) = 0) :
    ContDiffOn ℝ ℓ u Ω := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  -- Read everything in the complex coordinate `z = s + i t`, through `e : ℂ ≃ ℝ × ℝ`.
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set Ω' : Opens ℂ := ⟨e ⁻¹' Ω, Ω.isOpen.preimage e.continuous⟩
  have hpres := (Complex.coe_measurableEquivRealProd_eq_equivRealProdCLM ▸
    Complex.volume_preserving_equiv_real_prod).quasiMeasurePreserving
  -- An almost-everywhere statement on `Ω` holds almost everywhere on `Ω'` along `e`.
  have hae {P : ℝ × ℝ → Prop} (hP : ∀ᵐ z ∂volume.restrict (Ω : Set (ℝ × ℝ)), P z) :
      ∀ᵐ z ∂volume.restrict (Ω' : Set ℂ), P (e z) :=
    (ae_restrict_iff' (Ω'.isOpen.measurableSet)).2
      (hpres.ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hP))
  have hweak : IsWeakCauchyRiemannOn p (Ω' : Set ℂ) (fun z ↦ A (e z))
      (fun z v ↦ -G (e z) v) (u ∘ e) := by
    refine isWeakCauchyRiemannOn_iff_of_isOpen.2 ⟨hu.comp e.continuous.continuousOn
      fun _ hz ↦ hz, (hu.comp e.continuous.continuousOn fun _ hz ↦ hz).memLpLoc,
      fun z ↦ (Du (e z)).comp (e : ℂ →L[ℝ] ℝ × ℝ),
      hDu.comp_continuousLinearEquiv_of_isAddHaarMeasure e fun _ hz ↦ hz, ?_, ?_⟩
    · have hloc := ((e.memLpLoc_comp_right_iff volume volume).2 hDuloc).clm_comp
        ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) V).flip (e : ℂ →L[ℝ] ℝ × ℝ))
      exact hloc
    · filter_upwards [hae h] with z hz
      rw [← sub_eq_zero, sub_neg_eq_add, ← hz]
      simp [e]
  -- The sets on which `A` and `G` are of class `C^ℓ`, read in the complex coordinate.
  have hm : ContDiff ℝ ℓ fun y : ℂ × V ↦ (e y.1, y.2) :=
    (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo (fun y : ℂ × V ↦ (e y.1, y.2)) ((Ω' : Set ℂ) ×ˢ univ)
      ((Ω : Set (ℝ × ℝ)) ×ˢ univ) := fun _ hy ↦ hy
  have hreg := contDiffOn_of_isWeakCauchyRiemannOn hp
    ((Ω'.isOpen.prod isOpen_univ) : IsOpen ((Ω' : Set ℂ) ×ˢ (univ : Set V)))
    (hA.comp hm.contDiffOn hmaps) ((hG.comp hm.contDiffOn hmaps).neg)
    (fun _ hz ↦ ⟨hz, mem_univ _⟩) (hae hA2) hweak
  have h' := hreg.comp e.symm.contDiff.contDiffOn (s := Ω) fun z hz ↦ by simpa [Ω'] using hz
  simpa [Function.comp_def] using h'

end TauCeti
