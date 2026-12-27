/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteNorm
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport

/-!
# Invariance of the finite adelic norm under field isomorphisms

An isomorphism `e : K ≃+* L` of number fields transports the finite adeles of `K` to those of `L`
(`TauCeti.GlobalNumberFields.finiteAdeleEquiv`), and this preserves the norm `‖x‖ = ∏_v ‖x_v‖`.
The transport sends the component at a place `v` of `K` to the component at its image `w` of `L`
by the isomorphism of completions `K_v ≃+* L_w` extending `e`
(`TauCeti.GlobalNumberFields.finiteAdeleEquiv_apply_eq_adicCompletionCongr`). That isomorphism
preserves the valuation, and the residue fields at `v` and `w` have the same cardinality, so it
preserves the local norm (`IsDedekindDomain.HeightOneSpectrum.norm_adicCompletionCongr`);
reindexing the product along the bijection of places gives the result.
In particular the action of `Aut(L/K)` on the finite adeles of `L` preserves the norm.

## Main results

* `TauCeti.GlobalNumberFields.norm_finiteAdeleEquiv`: `‖e x‖ = ‖x‖` for the transport along an
  isomorphism `e : K ≃+* L` of number fields.
* `TauCeti.GlobalNumberFields.norm_finiteAdeleGaloisAction`: the same for the action of
  `σ ∈ Aut(L/K)`.
-/

public section

open IsDedekindDomain NumberField
open scoped AdeleRing

namespace TauCeti.GlobalNumberFields

/-- Transport of finite adeles along an isomorphism of number fields preserves the norm. -/
@[simp]
theorem norm_finiteAdeleEquiv {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (x : 𝔸ᶠ[K]) : ‖finiteAdeleEquiv K L e x‖ = ‖x‖ := by
  rw [FiniteAdeleRing.norm_def, FiniteAdeleRing.norm_def,
    ← (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).tprod_eq]
  exact tprod_congr fun v ↦ by
    rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr e (e.valuation_equivOfRingEquiv v),
      HeightOneSpectrum.norm_adicCompletionCongr]

/-- The action of `σ ∈ Aut(L/K)` on the finite adeles of `L` preserves the norm. -/
@[simp]
theorem norm_finiteAdeleGaloisAction {K L : Type*} [Field K] [Field L] [NumberField L]
    [Algebra K L] (σ : L ≃ₐ[K] L) (x : 𝔸ᶠ[L]) : ‖finiteAdeleGaloisAction K L σ x‖ = ‖x‖ := by
  rw [finiteAdeleGaloisAction_apply, norm_finiteAdeleEquiv]

end TauCeti.GlobalNumberFields
