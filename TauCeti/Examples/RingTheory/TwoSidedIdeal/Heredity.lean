/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Local
import TauCeti.FieldTheory.PurelyInseparable.BaseChange

/-!
# A heredity chain lost under purely inseparable scalar extension

In characteristic `p > 0`, take `L = F(X)` over `k = F(Xᵖ)`. The field `L` is a
semisimple `k`-algebra, but extending scalars to `L` produces a nonreduced local ring.
The local criterion for heredity chains rules out every full chain after base change.

The degree and pure inseparability come from `TauCeti.RatFunc.finrank_adjoin_X_pow` and
`TauCeti.RatFunc.isPurelyInseparable_adjoin_X_pow`. The obstruction is
`TauCeti.IsPurelyInseparable.not_isReduced_tensorProduct`.
-/

public section

open scoped IntermediateField TensorProduct

namespace TauCeti

/-- Over `F(Xᵖ)` the field `F(X)` has degree `p` and admits a heredity chain.
Its tensor square is local, fails to be semisimple and admits no heredity chain.
Taking `F = 𝔽_p` gives an example in every positive characteristic. -/
theorem RatFunc.heredityChain_counterexample (F : Type*) [Field F] {p : ℕ}
    [ExpChar F p] (hp : 1 < p) :
    let L := RatFunc F
    let k := F⟮(RatFunc.X : L) ^ p⟯
    Module.finrank k L = p ∧ IsPurelyInseparable k L ∧ IsSemisimpleRing L ∧
      HasHeredityChain L ∧ IsLocalRing (L ⊗[k] L) ∧ ¬ IsSemisimpleRing (L ⊗[k] L) ∧
      ¬ HasHeredityChain (L ⊗[k] L) := by
  intro L k
  have hdeg : Module.finrank k L = p := RatFunc.finrank_adjoin_X_pow F p
  have hgt : 1 < Module.finrank k L := hdeg.symm ▸ hp
  have : FiniteDimensional k L := Module.finite_of_finrank_pos (by omega)
  have : Nonempty (L →ₐ[k] L) := ⟨AlgHom.id k L⟩
  have hnr := IsPurelyInseparable.not_isReduced_tensorProduct k L L hgt
  refine ⟨hdeg, inferInstance, inferInstance,
    (hasHeredityChain_iff_isField_of_isLocalRing L).mpr (Field.toIsField L),
    inferInstance, fun _ ↦ hnr inferInstance, ?_⟩
  intro h
  have := ((hasHeredityChain_iff_isField_of_isLocalRing _).mp h).isDomain
  exact hnr inferInstance

end TauCeti
