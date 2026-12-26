/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LevelDeformation.Basic
public import TauCeti.Algebra.Lie.Current.NormalOrder.LieHom

/-!
# Normally ordered products in the deformation in the level

Let `A_ℏ` be the deformation in the level (`TauCeti.CurrentAlgebra.LevelDeformation`) of the
completed enveloping algebra of the residue central extension `ĝ` of an invariant symmetric form on
a Lie algebra `L` over a commutative ring. This file proves that the normally ordered products
`:x y:_n` of the currents, formed for the canonical morphism `ĝ → A_ℏ`, converge. So the modes
`TauCeti.CurrentAlgebra.lieHomNormalOrderedMode` and their commutator formula are available in
`A_ℏ`, where the central element of `ĝ` acts by `a + ℏ`.

## Main results

* `TauCeti.CurrentAlgebra.summable_lieHomNormalOrderedSummand_toLevelDeformation`: the summands of
  `:x y:_n` are summable in `A_ℏ`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §8.1.4.
-/

public section

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

/-- **The normally ordered products of the currents converge in the deformation in the level**: all
but finitely many summands of `:x y:_n` lie in each of the left ideals `J_N + ℏᴺ U(ĝ)`. -/
theorem summable_lieHomNormalOrderedSummand_toLevelDeformation (n : ℤ) (x y : L) :
    Summable fun m ↦ lieHomNormalOrderedSummand ((toLevelDeformation Φ hΦ hΦs a).toLieHom.comp
      (UniversalEnvelopingAlgebra.ι R)) 0 n m x y := by
  refine (ModuleTower.summable_iff_forall_eventually_limπ_eq_zero _ _).2 fun N ↦
    Filter.eventually_cofinite.2 <|
      (Finset.Ico (min (n + 1 - N) 0) (max (N : ℤ) 0)).finite_toSet.subset fun m hm ↦ ?_
  by_contra h
  apply hm
  rw [← map_lieHomNormalOrderedSummand]
  exact limπ_toLevelDeformation_eq_zero_of_mem (lieHomNormalOrderedSummand_mem _
    (fun u hu ↦ ι_ofProd_mem_extensionOrderLeftIdeal hu) h x y)

end TauCeti.CurrentAlgebra
