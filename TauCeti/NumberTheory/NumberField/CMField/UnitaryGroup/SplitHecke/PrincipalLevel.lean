/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Support

/-!
# The spherical subgroup at a split place and principal levels

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group and `w` a split finite
place, `conj w ≠ w`. The spherical subgroup `K_w = ι_w(GL_n(𝒪_w))`
(`TauCeti.finiteAdelicUnitaryGroup.sphericalSubgroup`) consists of the elements of `K₀` supported
on `{w, conj w}`, so it lies in the principal level `K(𝔑)` (`TauCeti.principalUnitaryLevel`) of
every ideal `𝔑` of `𝓞 E` contained in neither `w` nor `conj w`.

## Main results

* `TauCeti.sphericalSubgroup_le_principalUnitaryLevel`: `K_w ≤ K(𝔑)` when `𝔑 ⊄ w` and
  `𝔑 ⊄ conj w`.

## Attribution

Adapted from `New.Variety.SafePlace.mem_levelSpace_conjAtSplit` in
`src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti

open finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **The spherical subgroup at a split place lies in the principal level** of every ideal `𝔑`
contained in neither `w` nor `conj w`. -/
theorem sphericalSubgroup_le_principalUnitaryLevel {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) :
    sphericalSubgroup E ι w hw ≤ principalUnitaryLevel E ι 𝔑 := by
  classical
  rw [sphericalSubgroup_eq]
  have h := inf_supportedOn_le_principalUnitaryLevel (ι := ι) (S := {w, w.conjPlace}) (𝔑 := 𝔑)
    fun v hv ↦ by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact h𝔑
      · rwa [Finset.mem_singleton.1 hv]
  rwa [Finset.coe_insert, Finset.coe_singleton] at h

end TauCeti
