/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.SplitPlace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Similitude

/-!
# The principal level of the unitary similitudes at a split place

Let `E` be a CM field, `K(𝔑)` the principal level of the group of unitary similitudes, `w` a split
finite place and `j_w : GL_n(E_w) → GL_n(𝔸_f)` the embedding into the finite adelic unitary group
that is retracted by `κ ↦ (κ_wᵀ)⁻¹`. If `𝔑` is not contained in `conj w`, then `K(𝔑)` contains
the local part `j_w((κ_wᵀ)⁻¹)` of each of its elements `κ`. The remaining factor of `κ` is trivial
at `w`, so it commutes with the image of `j_w`.

## Main results

* `TauCeti.dualOfSplitPlace_inverseTranspose_map_proj_mem_similitudePrincipalLevel`: the local part
  at `w` of an element of `K(𝔑)` lies in `K(𝔑)`.
* `TauCeti.commute_inv_mul_dualOfSplitPlace`: the remaining factor commutes with the image of `j_w`.

## Provenance

Adapted from `New.Variety.conjAtSplit_dualComponent` in `src/Lib/Shimura/HeckeTower/Model.lean` of
the community repository `https://github.com/leanprover-community/riemann-hypothesis` at commit
`bc0e48a9c6` (Apache 2.0), which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026
Anthropic, PBC. The source takes a principal ideal `𝔑`; here `𝔑` is any ideal.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Matrix
  NumberField TauCeti.finiteAdelicUnitaryGroup
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {w : HeightOneSpectrum (𝓞 E)} {𝔑 : Ideal (𝓞 E)} {κ : GL n 𝔸ᶠ[E]}

/-- **The local part at `w` of an element of `K(𝔑)` lies in `K(𝔑)`**, if `𝔑` is not contained in
`conj w`. -/
theorem dualOfSplitPlace_inverseTranspose_map_proj_mem_similitudePrincipalLevel
    (hw : w.conjPlace ≠ w) (h𝔑 : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    (hκ : κ ∈ similitudePrincipalLevel E n 𝔑) :
    (dualOfSplitPlace E n w hw (GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
      (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E) κ)) : GL n 𝔸ᶠ[E]) ∈
        similitudePrincipalLevel E n 𝔑 := by
  have h_int := inverseTranspose_map_proj_mem_range_of_mem_similitudePrincipalLevel hκ (w := w)
  set h := GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
    (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E) κ) with h_def
  suffices hK : dualOfSplitPlace E n w hw h ∈ principalUnitaryLevel E n 𝔑 by
    rwa [principalUnitaryLevel_eq_subgroupOf, Subgroup.mem_subgroupOf] at hK
  refine mem_principalUnitaryLevel_iff_forall_valued_le.2 ⟨?_, fun v k hk hle i j ↦ ?_⟩
  · rw [dualOfSplitPlace_apply]
    exact (ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hw).2
      ((GeneralLinearGroup.inverseTranspose_mem_range_map_subtype_iff
        (w.adicCompletionIntegers E).toSubring).2 h_int)
  · by_cases hv : v = w
    · subst hv
      -- at `w` the component is that of `κ`
      obtain ⟨-, hκi, -, h_mod⟩ := mem_similitudePrincipalLevel_iff_forall.1 hκ
      have h_le := mem_completedIdeal_iff_forall_valued_le.1 (h_mod i j) v k hk hle
      rw [proj_dualOfSplitPlace_self, h_def, GeneralLinearGroup.inverseTranspose_inverseTranspose]
      convert h_le using 2
      simp only [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, Matrix.one_apply,
        GeneralLinearGroup.map_apply]
      split <;> simp
    · by_cases hv' : v = w.conjPlace
      · subst hv'
        exact absurd (hle.trans (Ideal.pow_le_self hk.ne')) h𝔑
      · rw [proj_dualOfSplitPlace_of_ne hw hv hv', Units.val_one, sub_self, map_zero]
        exact zero_le

/-- The factor of `κ ∈ GU` that remains after its local part at `w` is removed commutes with the
image of `j_w`. -/
theorem commute_inv_mul_dualOfSplitPlace (hw : w.conjPlace ≠ w) (hκ : κ ∈ unitarySimilitudes E n)
    (h : GL n (w.adicCompletion E)) :
    Commute ((dualOfSplitPlace E n w hw (GeneralLinearGroup.inverseTranspose
      (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E) κ)) :
        GL n 𝔸ᶠ[E])⁻¹ * κ) (dualOfSplitPlace E n w hw h : GL n 𝔸ᶠ[E]) := by
  refine (commute_dualOfSplitPlace_of_mem_ker_inf hw (Subgroup.mem_inf.2 ⟨?_, mul_mem
    (inv_mem (finiteAdelicUnitaryGroup_le_unitarySimilitudes (SetLike.coe_mem _))) hκ⟩) h).symm
  rw [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, inverseTranspose_map_proj_dualOfSplitPlace, inv_mul_cancel]

end TauCeti
