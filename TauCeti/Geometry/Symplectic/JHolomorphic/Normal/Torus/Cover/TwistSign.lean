/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwoPowerCover
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.OddDegree
import TauCeti.GroupTheory.Index.DvdPow

/-!
# The twisted determinant signs of the covers of a torus of every finite degree

Let `C = ℂ ⧸ Λ` be a torus and `D = ∂bar + ν + μ conj` the normal Cauchy–Riemann operator of an
embedded pseudoholomorphic torus in a `Λ`-periodic unitary frame of its normal line. In Taubes's
count of pseudoholomorphic curves a square-zero torus `C` carries the determinant signs
`s χ = TauCeti.torusTwistSign` of `D` twisted by its sign characters `χ : Λ → ℤ/2`, and a torus
covering `C` with multiplicity carries those of the pulled-back operator on the cover. A sublattice
`Λ' ≤ Λ` defines the cover `C' = ℂ ⧸ Λ'`, of degree `[Λ : Λ']`, with signs `s' φ` for the sign
characters `φ : Λ' → ℤ/2`. The splitting of the flat bundle of `φ` along the cover prescribes the
signs (`TauCeti.coverTwistSign`)

`s' φ = ∏ s χ`, over the sign characters `χ` of `Λ` restricting to `φ`.

This file proves this law for covers of every finite degree, at every sign character `φ` at which
the twisted operator of the cover is nondegenerate (`TauCeti.torusTwistSign_eq_coverTwistSign`).
It combines the two cases already treated:

* covers of degree a power of two
  (`TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`);
* covers of odd degree, on which restriction of sign characters is a bijection and
  `s'(χ|Λ') = s(χ)` (`TauCeti.torusTwistSign_comp_inclusion_of_odd_relIndex`).

**The argument.** Write `[Λ : Λ'] = 2 ^ k * m` with `m` odd. The vectors `v ∈ Λ` with `m • v ∈ Λ'`
form a lattice `Λ''` between `Λ'` and `Λ` with `[Λ'' : Λ'] = m` and `[Λ : Λ''] = 2 ^ k`
(`AddSubgroup.exists_relIndex_eq_and_relIndex_eq_of_coprime`), so the cover factors as
`ℂ ⧸ Λ' → ℂ ⧸ Λ'' → ℂ ⧸ Λ`, of odd degree followed by degree a power of two. The sign character `φ`
of `Λ'` is the restriction of a unique sign character `ψ` of `Λ''`, and `s' φ = s'' ψ` by the odd
case. Then `s'' ψ ≠ 0`, and the power-of-two case writes `s'' ψ` as the product of the signs `s χ`
over the `χ` restricting to `ψ`. These are exactly the `χ` restricting to `φ`, since restriction
from `Λ''` to `Λ'` is injective.

The nondegeneracy of the twisted operator of the cover is a hypothesis, as in the power-of-two
case: a summand of the splitting that commutes with a complex structure contributes `+` only when
it is bijective, and `0` otherwise.

## Main results

* `TauCeti.torusTwistSign_eq_coverTwistSign`: on a cover of a torus of any finite degree, the
  twisted determinant signs are the cover signs at every nondegenerate twist.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

include hν hμ in
/-- **The determinant signs of a cover of a torus of any finite degree.** Let `Λ` be a full
lattice and `Λ' ≤ Λ` a sublattice, so that `ℂ ⧸ Λ'` is a finite cover of the torus `ℂ ⧸ Λ`, and
let the coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`, as for the
normal operator of a torus covered by `ℂ ⧸ Λ'`. For `1 < p < ∞` and a sign character `φ` of `Λ'`
at which the twisted operator of the cover is nondegenerate, its twisted determinant sign
(`TauCeti.torusTwistSign`) is the sign `TauCeti.coverTwistSign` prescribes from the twisted signs
of `ℂ ⧸ Λ`,

`s' φ = ∏ s χ`, over the sign characters `χ` of `Λ` restricting to `φ`,

with the sign characters of `Λ'` read as those of the subgroup `Λ'.addSubgroupOf Λ` of `Λ`. This
extends `TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow` from covers of degree
a power of two to all finite covers. The hypothesis `s' φ ≠ 0` is used as there. -/
theorem torusTwistSign_eq_coverTwistSign [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) (hν'_eq : ∀ z : ℂ, ν' z = ν z)
    (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤) {φ : Λ' →+ ZMod 2}
    (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      coverTwistSign (Λ'.addSubgroupOf Λ) (torusTwistSign A hν hμ hp hp_top)
        (φ.comp (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom) := by
  -- The intermediate lattice `Λ''`, of odd index `m` over `Λ'` and of index `2 ^ k` in `Λ`.
  have h0 : Λ'.relIndex Λ ≠ 0 :=
    IsZLattice.relIndex_ne_zero_of_le ℝ (L₁ := Λ'.toIntSubmodule) (L₂ := Λ.toIntSubmodule) hΛ
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd h0
  obtain ⟨Λ'', hΛ', hΛ'', hm', hk⟩ := AddSubgroup.exists_relIndex_eq_and_relIndex_eq_of_coprime hΛ
    hkm ((Nat.coprime_two_left.2 hm).pow_left k)
  have : DiscreteTopology Λ'' := .of_subset ‹DiscreteTopology Λ› hΛ''
  have : IsZLattice ℝ Λ''.toIntSubmodule := IsZLattice.of_le (L₁ := Λ'.toIntSubmodule) hΛ'
  -- The coefficients pulled back to `ℂ ⧸ Λ''`, for any atlas of `ℂ ⧸ Λ''`.
  let A'' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ'') ℂ (Trivial (ℂ ⧸ Λ'') ℂ) :=
    Classical.choice FiniteBundleAtlas.nonempty
  have hq := (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ'' hΛ'' (I := 𝓘(ℝ, ℂ))
    (n := ∞)).contMDiff
  have hν''_eq (z : ℂ) : (ν ∘ AddSubgroup.quotientMapOfLE hΛ'') z = ν z := by
    rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk]
  have hμ''_eq (z : ℂ) : (μ ∘ AddSubgroup.quotientMapOfLE hΛ'') z = μ z := by
    rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk]
  -- `φ` is the restriction of a unique sign character `ψ` of `Λ''`, and `s' φ = s'' ψ`.
  have hbij := AddMonoidHom.comp_inclusion_zmod_bijective_of_coprime hΛ'
    (Nat.coprime_two_right.2 (hm' ▸ hm))
  obtain ⟨ψ, rfl⟩ := hbij.2 φ
  have hodd := torusTwistSign_comp_inclusion_of_odd_relIndex A'' A' (hν.comp hq) (hμ.comp hq) hν'
    hμ' hΛ' (hm' ▸ hm) (fun z ↦ (hν'_eq z).trans (hν''_eq z).symm)
    (fun z ↦ (hμ'_eq z).trans (hμ''_eq z).symm) hp hp_top hφ
  -- The power-of-two case on `ℂ ⧸ Λ'' → ℂ ⧸ Λ`.
  have htwo := torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow A A'' hν hμ (hν.comp hq)
    (hμ.comp hq) hΛ'' hk hν''_eq hμ''_eq hp hp_top (hodd ▸ hφ)
  rw [hodd, htwo, coverTwistSign_addSubgroupOf, coverTwistSign_addSubgroupOf]
  -- The sign characters of `Λ` restricting to `ψ` are those restricting to its restriction, since
  -- restriction from `Λ` to `Λ'` factors through `Λ''`.
  congr! 3 with χ
  have hres : χ.comp (AddSubgroup.inclusion hΛ) =
      (χ.comp (AddSubgroup.inclusion hΛ'')).comp (AddSubgroup.inclusion hΛ') :=
    AddMonoidHom.ext fun x ↦ congrArg χ (Subtype.ext (by simp))
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hres, hbij.1.eq_iff]

end TauCeti
