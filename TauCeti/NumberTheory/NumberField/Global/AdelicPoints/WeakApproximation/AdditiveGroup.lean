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
  let e := AdditiveGroup.gaPointsContinuousMulEquiv K (SemilocalRing (𝓞 K) K Sinf Sf)
  -- The diagonal `K → K_S` is the diagonal of `weakApproximation_denseRange`, with the infinite
  -- factors first.
  have hd : ⇑(algebraMap K (SemilocalRing (𝓞 K) K Sinf Sf)) = Homeomorph.prodComm _ _ ∘
      fun x : K ↦ ((fun v : Sf ↦ algebraMap K (v.val.adicCompletion K) x),
        fun w : Sinf ↦ algebraMap K w.val.Completion x) := by
    funext x
    simp only [Prod.algebraMap_apply, Pi.algebraMap_def, Function.comp_apply,
      Homeomorph.coe_prodComm, Prod.swap_prod_mk]
  have hK : DenseRange (algebraMap K (SemilocalRing (𝓞 K) K Sinf Sf)) := by
    rw [hd]
    exact (Homeomorph.prodComm _ _).surjective.denseRange.comp
      (GlobalNumberFields.weakApproximation_denseRange Sf Sinf) (Homeomorph.prodComm _ _).continuous
  -- Under `𝔾ₐ(K_S) ≃ K_S`, the rational point `a` is the diagonal image of `a`.
  rw [hasWeakApproximation_def]
  refine (e.symm.surjective.denseRange.comp (Multiplicative.ofAdd.surjective.denseRange.comp
    hK continuous_ofAdd) e.symm.continuous).mono ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨AdditiveGroup.gaPointsMulEquiv.symm (.ofAdd a), ?_⟩
  -- `AlgHom.mapValue_apply` would unfold the naturality statement before it applies.
  simp [e, semilocalDiagonal_def, AdditiveGroup.mapValue_gaPointsMulEquiv_symm_apply,
    -AlgHom.mapValue_apply]

end TauCeti.AdelicPoints
