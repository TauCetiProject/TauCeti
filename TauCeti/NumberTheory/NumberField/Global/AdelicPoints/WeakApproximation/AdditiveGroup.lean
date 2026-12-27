/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Topology
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.Topology.DenseRange

/-!
# Weak approximation for `𝔾ₐ`

The additive group over a number field `K` has weak approximation with respect to every finite set
of places. Its points over the product `K_S` of the completions at the places of `S` are the
elements of `K_S`, and this is the Artin–Whaples density of `K` in `K_S`
(`TauCeti.GlobalNumberFields.weakApproximation_denseRange`).

## Main results

* `TauCeti.AdelicPoints.hasWeakApproximation_additiveGroup`: weak approximation for `𝔾ₐ`.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  §7.1.
-/

public section

open IsDedekindDomain NumberField WithConv

namespace TauCeti.AdelicPoints

/-- **Weak approximation for `𝔾ₐ`** over a number field, with respect to every finite set of
places. -/
theorem hasWeakApproximation_additiveGroup (K : Type*) [Field K] [NumberField K]
    (Sinf : Finset (InfinitePlace K)) (Sf : Finset (HeightOneSpectrum (𝓞 K))) :
    HasWeakApproximation (𝓞 K) K (SymmetricAlgebra K K) Sinf Sf := by
  let e := AdditiveGroup.gaPointsContinuousMulEquiv K (CompletionsProd (𝓞 K) K Sinf Sf)
  -- The diagonal `K → K_S` is the diagonal of `weakApproximation_denseRange`, with the infinite
  -- factors first.
  have hd : ⇑(algebraMap K (CompletionsProd (𝓞 K) K Sinf Sf)) = Homeomorph.prodComm _ _ ∘
      fun x : K ↦ ((fun v : Sf ↦ algebraMap K (v.val.adicCompletion K) x),
        fun w : Sinf ↦ algebraMap K w.val.Completion x) := by
    funext x
    simp only [Prod.algebraMap_apply, Pi.algebraMap_def, Function.comp_apply,
      Homeomorph.coe_prodComm, Prod.swap_prod_mk]
  have hK : DenseRange (algebraMap K (CompletionsProd (𝓞 K) K Sinf Sf)) := by
    rw [hd, HomeomorphClass.comp_denseRange_iff]
    exact GlobalNumberFields.weakApproximation_denseRange Sf Sinf
  -- Under `𝔾ₐ(K_S) ≃ K_S`, the rational point corresponding to `a ∈ K` goes to the diagonal image
  -- of `a`.
  have he : (⇑e ∘ completionsProdDiagonal (𝓞 K) K (SymmetricAlgebra K K) Sinf Sf) ∘
      (AdditiveGroup.gaPointsMulEquiv.symm ∘ Multiplicative.ofAdd) =
        Homeomorph.ofAdd ∘ algebraMap K (CompletionsProd (𝓞 K) K Sinf Sf) := by
    funext a
    -- `AlgHom.mapValue_apply` would unfold the naturality statement before it applies.
    simp [e, completionsProdDiagonal_def, AdditiveGroup.mapValue_gaPointsMulEquiv_symm_apply,
      -AlgHom.mapValue_apply]
  -- Transfer along `e`, drop the bijection `K ≃ 𝔾ₐ(K)`, and rewrite by `he`.
  rw [hasWeakApproximation_def, ← HomeomorphClass.comp_denseRange_iff e,
    ← (AdditiveGroup.gaPointsMulEquiv.symm.surjective.comp
      Multiplicative.ofAdd.surjective).denseRange_comp_iff, he,
    HomeomorphClass.comp_denseRange_iff]
  exact hK

end TauCeti.AdelicPoints
