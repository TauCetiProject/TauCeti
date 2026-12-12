/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# The real Weil action of a pair of archimedean unitary groups

Let `E` be a CM field and `s`, `s′` sign vectors on `n`, `n′`. A pair `(g, h)` of the archimedean
adelic unitary groups `G_∞(s) × G_∞(s′)` (`TauCeti.infiniteAdelicUnitaryGroup`) acts on the Fock
space of the signs `(w, i, j) ↦ s′_i s_j` over the infinite places `w` of `E` by
`∏_w det(h_w)^{γ_w} det(g_w)^{-γ′_w}` times the Weil operator of `z ↦ h z g⁻¹`.

It is `TauCeti.Fock.piPairWeil` over the finite type of infinite places, read through the
components `TauCeti.infiniteAdelicUnitaryGroup.proj` of `G_∞(s)` in the complex unitary groups
`U(diag s)` (those of `TauCeti.infiniteAdelicUnitaryGroup.placeEquiv`), which are the groups
`TauCeti.Fock.unitaryGroup s` of the Fock model by `TauCeti.Fock.signMatrix_eq_diagonal`.

The order `(g, h) ∈ G_∞(s) × G_∞(s′)` and the signs `pairSigns s′ s` follow
`TauCeti.adelicUnitaryGroup.onHom`, so `h` acts on the rows and `g` on the columns of an
`n′ × n` matrix. In terms of `TauCeti.Fock.piPairWeil` the action of `(g, h)` is the one of the
components of `(h, g)` with weights `(γ, -γ′)`.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.fockProj`: the components of `g ∈ G_∞(s)` at the places,
  in the unitary groups `TauCeti.Fock.unitaryGroup s` of the Fock model.
* `TauCeti.realPairWeil`: the real Weil action of `G_∞(s) × G_∞(s′)`.

## Main results

* `TauCeti.continuous_realPairWeil`: the action is jointly continuous.
* `TauCeti.realPairWeil_piTensor`: it acts on external products place by place.

## Attribution

Adapted from `New.realPairWeil` and `New.continuous_realPairWeil` in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
commit 72fead102f663d5c7a407964a13dc0cf9d977207, file `grh/src/Lib/Weil/DualPair/WeilAction.lean`:
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/WeilAction.lean
The source takes `G_∞(s)` to be the product over the places; here it is a subgroup of
`GL_n(E_∞)`, mapped to that product by its components at the places.
The order and the weights are those of the source.
-/

public noncomputable section

open NumberField Matrix TauCeti.Fock

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (s : n → ℤˣ) (s' : n' → ℤˣ) (γ γ' : InfinitePlace E → ℤ)

variable {s} in
/-- The components of `g ∈ G_∞(s)` at the infinite places
(`TauCeti.infiniteAdelicUnitaryGroup.proj`), as elements of the unitary group
`TauCeti.Fock.unitaryGroup s` of the Fock model, which is `U(diag s)` by
`TauCeti.Fock.signMatrix_eq_diagonal`. -/
def infiniteAdelicUnitaryGroup.fockProj :
    infiniteAdelicUnitaryGroup E s →* (InfinitePlace E → unitaryGroup s) :=
  MonoidHom.pi fun w ↦ (MulEquiv.subgroupCongr
    (congrArg unitaryGroupOf (signMatrix_eq_diagonal s).symm)).toMonoidHom.comp
    (infiniteAdelicUnitaryGroup.proj s w)

/-- The component at `w` of `fockProj g` has the matrix of the component of `g` at `w`. -/
@[simp]
theorem infiniteAdelicUnitaryGroup.coe_fockProj_apply (g : infiniteAdelicUnitaryGroup E s)
    (w : InfinitePlace E) :
    (infiniteAdelicUnitaryGroup.fockProj g w : GL n ℂ) = infiniteAdelicUnitaryGroup.proj s w g :=
  (rfl)

/-- The components at the infinite places depend continuously on `g ∈ G_∞(s)`. -/
@[fun_prop]
theorem infiniteAdelicUnitaryGroup.continuous_fockProj :
    Continuous (infiniteAdelicUnitaryGroup.fockProj (E := E) (s := s)) :=
  continuous_pi fun w ↦ (continuous_subtypeVal.comp
    (infiniteAdelicUnitaryGroup.continuous_proj w)).subtype_mk _

open infiniteAdelicUnitaryGroup

variable [DecidableEq (InfinitePlace E)]

/-- The real Weil action of `G_∞(s) × G_∞(s′)` with weights `γ`, `γ′`: the pair `(g, h)` acts by
`∏_w det(h_w)^{γ_w} det(g_w)^{-γ′_w}` times the Weil operator of `z ↦ h z g⁻¹`. -/
def realPairWeil : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s' →*
    FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ]
      FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) :=
  (piPairWeil s' s (InfinitePlace E) γ (-γ')).comp
    ((fockProj.comp (MonoidHom.snd _ _)).prod (fockProj.comp (MonoidHom.fst _ _)))

/-- The real Weil action of `(g, h)` is the action `TauCeti.Fock.piPairWeil` of the families of
components of `(h, g)`, with weights `(γ, -γ′)`. -/
theorem realPairWeil_apply (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    realPairWeil s s' γ γ' p =
      piPairWeil s' s (InfinitePlace E) γ (-γ') (fockProj p.2, fockProj p.1) :=
  (rfl)

/-- The real Weil action is jointly continuous in the pair and the Fock vector. -/
@[fun_prop]
theorem continuous_realPairWeil :
    Continuous fun q : (infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') ×
        FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) ↦
      realPairWeil s s' γ γ' q.1 q.2 :=
  (continuous_piPairWeil s' s (InfinitePlace E) γ (-γ')).comp <|
    (((continuous_fockProj (s := s')).comp (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_fockProj (s := s)).comp (continuous_fst.comp continuous_fst))).prodMk
        continuous_snd

/-- On an external product of Fock vectors at the infinite places, the real Weil action of
`(g, h)` is the external product of the actions `TauCeti.Fock.pairWeil` of the components
`(h_w, g_w)` with weights `(γ_w, -γ′_w)`. -/
theorem realPairWeil_piTensor
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s')
    (v : InfinitePlace E → FockSpace (pairSigns s' s)) :
    realPairWeil s s' γ γ' p (piTensor _ _ v) = piTensor _ _ fun w ↦
      pairWeil s' s (γ w) (-γ' w) (fockProj p.2 w, fockProj p.1 w) (v w) :=
  piPairWeil_piTensor _ _ _ _ _ _ v

end TauCeti
