/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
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
  rw [hasWeakApproximation_def, completionsProdDiagonal_def]
  exact AlgHom.denseRange_mapValue_of_algEquiv_mvPolynomial
    (SymmetricAlgebra.equivMvPolynomial (Module.Basis.singleton Unit K)) hK

end TauCeti.AdelicPoints
