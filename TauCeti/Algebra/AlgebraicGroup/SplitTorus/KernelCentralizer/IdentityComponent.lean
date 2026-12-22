/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# The identity component of the centralizer of a character kernel

Let `T` be a split maximal torus of an affine group `G` of finite type over a field and `α` a
character of `T`. The identity component of the centralizer of the scheme-theoretic kernel of `α`
(`TauCeti.SplitMaximalTorus.centralizerKerHopfIdeal`) contains `T`. If `α` is a root, that is, a
nontrivial weight of `T` on the Lie algebra of `G`, then this identity component is not a torus.

## Main results

* `TauCeti.SplitMaximalTorus.identityComponent_centralizerKerHopfIdeal_le_definingIdeal`: the
  identity component contains `T`.
* `TauCeti.SplitMaximalTorus.not_torus_quotient_identityComponent_centralizerKerHopfIdeal`: for a
  root, the identity component is not a torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
-/

public section

open CategoryTheory Multiplicative

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  (T : SplitMaximalTorus k H.obj r) (α : ULift.{u} (Fin r) →₀ ℤ)

/-- The identity component of the centralizer of the kernel of a character contains the torus. -/
theorem identityComponent_centralizerKerHopfIdeal_le_definingIdeal :
    (T.centralizerKerHopfIdeal α).identityComponent ≤ T.definingIdeal :=
  HopfIdeal.identityComponent_le_of_le (T.centralizerKerHopfIdeal_le_definingIdeal α)
    (splitTorusCommHopfAlgProperty.torus k _ T.splitTorus_quotient).geometricallyConnected

variable {α} in
/-- **The identity component of `Z_G(ker α)` is not a torus when `α` is a root**: its Lie algebra
contains the root space of `α`, on which the maximal torus `T` acts nontrivially. -/
theorem not_torus_quotient_identityComponent_centralizerKerHopfIdeal
    (hα : ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ¬ torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H
      (T.centralizerKerHopfIdeal α).identityComponent) := by
  intro htorus
  have hT : HopfIdeal.IsMaximalTorus k H.obj T.definingIdeal :=
    HopfIdeal.isMaximalTorus_of_baseChange _ _ (Iso.refl _)
      (splitTorusCommHopfAlgProperty.torus k _ T.splitTorus_quotient) (HopfIdeal.map_id _)
      (T.isMaximalTorus_geometricFiber (AlgebraicClosure k))
  -- By maximality the identity component would be `T`, which centralizes `T`.
  have hle : BialgHom.centralizerHopfIdeal T.coordinateMap.hom ≤
      (T.centralizerKerHopfIdeal α).identityComponent := by
    refine le_trans ?_ (((HopfIdeal.isMaximalTorus_iff _ _ _).mp hT).2 _ htorus
      (T.identityComponent_centralizerKerHopfIdeal_le_definingIdeal α))
    rw [T.definingIdeal_def]
    exact BialgHom.centralizerHopfIdeal_le_kerOfSurjective _ T.surjective
  obtain ⟨hα1, hne⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxLie := (T.cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerHopfIdeal_iff α x).mpr
    (Submodule.mem_iSup_of_mem 1 (by rwa [one_smul]))
  rw [← HopfIdeal.lieSubalgebra_identityComponent] at hxLie
  have hx1 := (BialgHom.cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_iff _ x).mp
    (HopfIdeal.lieSubalgebra_antitone hle hxLie)
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let : DecidableEq (SplitTorus.characterGroup (ULift.{u} (Fin r))) := Classical.decEq _
  exact hx0 (Submodule.disjoint_def.mp
    ((Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSupIndep
      |>.pairwiseDisjoint hα1) x hx hx1)

end TauCeti.SplitMaximalTorus
