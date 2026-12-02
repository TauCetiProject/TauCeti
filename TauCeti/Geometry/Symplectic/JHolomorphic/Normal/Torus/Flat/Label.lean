/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Flat.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# The label of a torus with a flat normal line of irrational holonomy

Let `C = ℂ ⧸ Λ` be a torus whose normal line `N` carries a flat unitary connection, so that its
normal Cauchy–Riemann operator is, in a periodic unitary frame, the complex-linear operator
`∂bar + c` with a constant `c ∈ ℂ`. Taubes chooses the holonomy of `N` of infinite order:
`Im (c conj ω₀) / π` is irrational for some period `ω₀`. The power `N ^ j` of the line has the
coefficient `j c`, and a finite cover of `C` is the torus of a lattice of finite index.

This file reads Taubes's label `(σ, i)` off the determinant signs of such a torus
(`TauCeti.torusTwistSign`). Twisting `∂bar + j c` by a sign character `χ` of `Λ` adds, in the
phase frame of a lift of `χ`, a constant whose holonomy is rational
(`TauCeti.exists_im_mul_conj_eq_ratCast_mul_pi_of_signTwisted`), so every twisted operator is
invertible with determinant sign `1`
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_irrational`). Hence:

* on every finite cover and for every power `j ≠ 0`, all four twisted determinant signs are `+`
  (`TauCeti.torusTwistSign_eq_one_of_irrational`);
* the label is `(+, 0)`, with local series `f_(+,0) = 1 / (1 - t)`
  (`TauCeti.torusWeightSeries_torusTwistSign_of_irrational`), so such a torus contributes the
  weight `1` with every multiplicity (`TauCeti.torusWeight_torusTwistSign_of_irrational`);
* the signs that the splitting of a finite cover prescribes (`TauCeti.coverTwistSign`) are the
  determinant signs of the cover itself
  (`TauCeti.coverTwistSign_torusTwistSign_of_irrational`). For a general torus this
  identification is the analytic statement left open in
  `TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover`; here both sides are `+`.

## Main results

* `TauCeti.torusTwistSign_eq_one_of_irrational`: every twisted determinant sign of the flat
  operator `∂bar + j c` of irrational holonomy is `1`.
* `TauCeti.torusWeightSeries_torusTwistSign_of_irrational`: its label is `(+, 0)`.
* `TauCeti.torusWeight_torusTwistSign_of_irrational`: its local weight is `1` in every
  multiplicity.
* `TauCeti.coverTwistSign_torusTwistSign_of_irrational`: the cover signs of a finite cover are its
  determinant signs.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (square-zero tori, their twisted normal operators and labels).
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. **51** (1999), 203–334 (the flat normal model of a square-zero torus).
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate Module PowerSeries
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {L : AddSubgroup ℂ} {c ω₀ : ℂ} {j : ℤ}

/-- **The twisted signs of a flat torus of irrational holonomy are positive.** Let
`Im (c conj ω₀) / π` be irrational for a period `ω₀` of a subgroup `L ⊆ ℂ`, and let the full
lattice `Λ` have finite index in `L`. For every integer `j ≠ 0` and every sign character `χ` of
`Λ`, the determinant sign of the flat operator `∂bar + j c` on `ℂ ⧸ Λ` twisted by `χ` is `1`,
`1 < p < ∞`. -/
theorem torusTwistSign_eq_one_of_irrational (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / π)) (hidx : Λ.relIndex L ≠ 0) (hj : j ≠ 0)
    (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2) :
    torusTwistSign A (ν := fun _ ↦ j * c) (μ := fun _ ↦ 0) contMDiff_const contMDiff_const hp
      hp_top χ = 1 := by
  rw [torusTwistSign_def,
    detLineSign_torusCanonicalDetLineOrientation_congr contMDiff_const contMDiff_const rfl
      (funext fun _ ↦ zero_mul _) hp hp_top]
  -- In the phase frame of the lift of `χ` the coefficient is `j c + κ` with rational holonomy.
  exact detLineSign_torusCanonicalDetLineOrientation_of_irrational A hω₀L hω₀ hidx hj
    (fun _ hγ ↦ exists_im_mul_conj_eq_ratCast_mul_pi_of_signTwisted _
      (cexp_signCharacterLift χ) hγ) hp hp_top

/-- **The label of a flat torus of irrational holonomy is `(+, 0)`.** Under the hypotheses of
`TauCeti.torusTwistSign_eq_one_of_irrational`, the local series of the torus `ℂ ⧸ Λ` with normal
operator `∂bar + j c`, read off its twisted determinant signs, is `f_(+,0) = 1 / (1 - t)`. -/
theorem torusWeightSeries_torusTwistSign_of_irrational [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (h : finrank ℤ Λ = 2) (hω₀L : ω₀ ∈ L) (hω₀ : Irrational ((c * conj ω₀).im / π))
    (hidx : Λ.relIndex L ≠ 0) (hj : j ≠ 0) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusWeightSeries
        (decide (torusTwistSign A (ν := fun _ ↦ j * c) (μ := fun _ ↦ 0) contMDiff_const
          contMDiff_const hp hp_top 0 = 1))
        (twistLabel h (torusTwistSign A (ν := fun _ ↦ j * c) (μ := fun _ ↦ 0) contMDiff_const
          contMDiff_const hp hp_top)) =
      torusWeightSeries true 0 := by
  have hlabel : twistLabel h (torusTwistSign A (ν := fun _ ↦ j * c) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const hp hp_top) = 0 :=
    Fin.ext <| by
      rw [val_twistLabel, twistIndex_torusTwistSign_eq_zero A _ _ (fun _ ↦ rfl) hp hp_top,
        Fin.val_zero]
  simp [hlabel, torusTwistSign_eq_one_of_irrational A hω₀L hω₀ hidx hj hp hp_top]

/-- **A flat torus of irrational holonomy has weight `1` in every multiplicity.** Under the
hypotheses of `TauCeti.torusTwistSign_eq_one_of_irrational`, the local weight of the torus
`ℂ ⧸ Λ` with normal operator `∂bar + j c` in multiplicity `m` is `1`. -/
theorem torusWeight_torusTwistSign_of_irrational [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (h : finrank ℤ Λ = 2) (hω₀L : ω₀ ∈ L) (hω₀ : Irrational ((c * conj ω₀).im / π))
    (hidx : Λ.relIndex L ≠ 0) (hj : j ≠ 0) (hp : 1 < p) (hp_top : p ≠ ⊤) (m : ℕ) :
    torusWeight
        (decide (torusTwistSign A (ν := fun _ ↦ j * c) (μ := fun _ ↦ 0) contMDiff_const
          contMDiff_const hp hp_top 0 = 1))
        (twistLabel h (torusTwistSign A (ν := fun _ ↦ j * c) (μ := fun _ ↦ 0) contMDiff_const
          contMDiff_const hp hp_top)) m = 1 := by
  rw [torusWeight_def, torusWeightSeries_torusTwistSign_of_irrational A h hω₀L hω₀ hidx hj hp
    hp_top, torusWeightSeries_true_zero, coeff_mk, Pi.one_apply]

/-- **The cover signs of a flat torus of irrational holonomy are its determinant signs.** Let
`Λ' ⊆ Λ` be a full lattice, so that `ℂ ⧸ Λ'` is a finite cover of `ℂ ⧸ Λ`, and let the
hypotheses of `TauCeti.torusTwistSign_eq_one_of_irrational` hold for `Λ`. For every sign
character `φ` of `Λ'`, the sign that the splitting of the cover prescribes, the product of the
twisted signs of `ℂ ⧸ Λ` over the sign characters restricting to `φ` (`TauCeti.coverTwistSign`),
is the determinant sign of the flat operator `∂bar + j c` on `ℂ ⧸ Λ'` twisted by `φ`. Both are
`1`. -/
theorem coverTwistSign_torusTwistSign_of_irrational {Λ' : AddSubgroup ℂ} [DiscreteTopology Λ']
    [IsZLattice ℝ Λ'.toIntSubmodule] (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
    (hle : Λ' ≤ Λ) (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / π)) (hidx : Λ.relIndex L ≠ 0) (hj : j ≠ 0)
    (hp : 1 < p) (hp_top : p ≠ ⊤) (φ : Λ' →+ ZMod 2) :
    coverTwistSign (Λ'.addSubgroupOf Λ)
        (torusTwistSign A (ν := fun _ ↦ j * c) (μ := fun _ ↦ 0) contMDiff_const contMDiff_const
          hp hp_top)
        (φ.comp (AddSubgroup.addSubgroupOfEquivOfLe hle).toAddMonoidHom) =
      torusTwistSign A' (ν := fun _ ↦ j * c) (μ := fun _ ↦ 0) contMDiff_const contMDiff_const hp
        hp_top φ := by
  -- A full lattice in a full lattice has finite index: the index is the ratio of covolumes.
  have hidx' : Λ'.relIndex Λ ≠ 0 := by
    have : DiscreteTopology Λ.toIntSubmodule := inferInstanceAs (DiscreteTopology Λ)
    have : DiscreteTopology Λ'.toIntSubmodule := inferInstanceAs (DiscreteTopology Λ')
    have h := ZLattice.covolume_div_covolume_eq_relIndex' _ _
      (AddSubgroup.toIntSubmodule.monotone hle)
    simp only [AddSubgroup.toIntSubmodule_toAddSubgroup] at h
    rw [← Nat.cast_ne_zero (R := ℝ), ← h]
    exact div_ne_zero (ZLattice.covolume_ne_zero _ MeasureTheory.volume)
      (ZLattice.covolume_ne_zero _ MeasureTheory.volume)
  rw [torusTwistSign_eq_one_of_irrational A' hω₀L hω₀
    (AddSubgroup.relIndex_ne_zero_trans hidx' hidx) hj hp hp_top, coverTwistSign_def]
  exact finprod_mem_of_eqOn_one fun χ _ ↦
    torusTwistSign_eq_one_of_irrational A hω₀L hω₀ hidx hj hp hp_top χ

end TauCeti
