/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier

/-!
# The real Weil action of a pair of archimedean unitary groups

Let `E` be a CM field with a CM type `Φ` and `s`, `s′` sign vectors on `n`, `n′`. A pair `(g, h)`
of the archimedean adelic unitary groups `G_∞(s) × G_∞(s′)` (`TauCeti.infiniteAdelicUnitaryGroup`)
acts on the Fock space of the signs `(w, i, j) ↦ s′_i s_j` over the infinite places `w` of `E` by
`∏_w det(h_w)^{γ_w} det(g_w)^{-γ′_w}` times the Weil operator of `z ↦ h z g⁻¹`.

It is `TauCeti.Fock.piPairWeil` over the finite type of infinite places, read through the
components of `G_∞(s)` at the places `w` taken through the embeddings `Φ_w`
(`TauCeti.CMType.unitaryAt`), as elements of the unitary groups `TauCeti.Fock.unitaryGroup s` of
the Fock model (`TauCeti.fockUnitaryAt`), as for the adelic multiplier
`TauCeti.WeilData.weilMultiplier`.

The order `(g, h) ∈ G_∞(s) × G_∞(s′)` and the signs `pairSigns s′ s` follow
`TauCeti.adelicUnitaryGroup.onHom`, so `h` acts on the rows and `g` on the columns of an
`n′ × n` matrix. In terms of `TauCeti.Fock.piPairWeil` the action of `(g, h)` is the one of the
components of `(h, g)` with weights `(γ, -γ′)`.

## Main definitions

* `TauCeti.realPairWeil`: the real Weil action of `G_∞(s) × G_∞(s′)`.

## Main results

* `TauCeti.continuous_realPairWeil`: the action is jointly continuous.
* `TauCeti.realPairWeil_piTensor`: it acts on external products place by place.

## Attribution

Adapted from `New.realPairWeil` and `New.continuous_realPairWeil` in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
commit 72fead102f663d5c7a407964a13dc0cf9d977207, file `grh/src/Lib/Weil/DualPair/WeilAction.lean`:
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/WeilAction.lean
The source takes `G_∞(s)` to be the product over the places of complex unitary groups, the
complex embedding at each place being fixed by a CM type; here it is a subgroup of `GL_n(E_∞)`,
whose components are read in `ℂ` through the embeddings `Φ_w` of the CM type `Φ`.
The order and the weights are those of the source.
-/

public noncomputable section

open NumberField Matrix TauCeti.Fock

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (Φ : CMType E) (s : n → ℤˣ) (s' : n' → ℤˣ) (γ γ' : InfinitePlace E → ℤ)

/-- The real Weil action of `G_∞(s) × G_∞(s′)` with weights `γ`, `γ′`, the components being read
through the CM type `Φ`: the pair `(g, h)` acts by `∏_w det(h_w)^{γ_w} det(g_w)^{-γ′_w}` times
the Weil operator of `z ↦ h z g⁻¹`. -/
def realPairWeil : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s' →*
    FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ]
      FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) :=
  (piPairWeil s' s (InfinitePlace E) γ (-γ')).comp
    (((MonoidHom.pi fun w ↦ fockUnitaryAt Φ w s').comp (MonoidHom.snd _ _)).prod
      ((MonoidHom.pi fun w ↦ fockUnitaryAt Φ w s).comp (MonoidHom.fst _ _)))

/-- The real Weil action of `(g, h)` is the action `TauCeti.Fock.piPairWeil` of the families of
components of `(h, g)` read through `Φ`, with weights `(γ, -γ′)`. -/
theorem realPairWeil_apply (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    realPairWeil Φ s s' γ γ' p = piPairWeil s' s (InfinitePlace E) γ (-γ')
      (fun w ↦ fockUnitaryAt Φ w s' p.2, fun w ↦ fockUnitaryAt Φ w s p.1) :=
  (rfl)

/-- The real Weil action is jointly continuous in the pair and the Fock vector. -/
@[fun_prop]
theorem continuous_realPairWeil :
    Continuous fun q : (infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') ×
        FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) ↦
      realPairWeil Φ s s' γ γ' q.1 q.2 :=
  (continuous_piPairWeil s' s (InfinitePlace E) γ (-γ')).comp <|
    ((continuous_pi fun w ↦ (continuous_fockUnitaryAt Φ w s').comp
      (continuous_snd.comp continuous_fst)).prodMk
        (continuous_pi fun w ↦ (continuous_fockUnitaryAt Φ w s).comp
          (continuous_fst.comp continuous_fst))).prodMk continuous_snd

/-- On an external product of Fock vectors at the infinite places, the real Weil action of
`(g, h)` is the external product of the actions `TauCeti.Fock.pairWeil` of the components
`(h_w, g_w)` read through `Φ_w`, with weights `(γ_w, -γ′_w)`. -/
theorem realPairWeil_piTensor
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s')
    (v : InfinitePlace E → FockSpace (pairSigns s' s)) :
    realPairWeil Φ s s' γ γ' p (piTensor _ _ v) = piTensor _ _ fun w ↦
      pairWeil s' s (γ w) (-γ' w) (fockUnitaryAt Φ w s' p.2, fockUnitaryAt Φ w s p.1) (v w) :=
  piPairWeil_piTensor _ _ _ _ _ _ v

end TauCeti
