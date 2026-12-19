/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Basic
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.HighestWeight.Reflection
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.LinearAlgebra.RootSystem.Height
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Extremal weights

Let `M` be an irreducible module over a split semisimple Lie algebra, with a highest weight vector
of dominant integral weight `lam` for the base `b`. The **extremal weights** of `M` are the Weyl
translates `w lam`. A vector of weight `w lam` is a highest weight vector for the conjugate base
`w b`: the positive roots of `w b` are the `w β` for `β` a positive root of `b`, and
`w lam + w β = w (lam + β)` is not a weight of `M`, because `lam + β` is not. So the weight space of
`w lam` is a line, like that of `lam`.

The field only has to split the Cartan subalgebra; it need not be algebraically closed.

## Main results

* `TauCeti.IsHighestWeightVector.isHighestWeightVector_map_weylGroup_smul`: a nonzero vector of
  weight `w lam` is a highest weight vector for the base `w b`.
* `TauCeti.IsHighestWeightVector.finrank_weightSpace_weylGroup_smul_eq_one`: the weight space of
  `w lam` is one-dimensional.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §21.2.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v w

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {lam : Dual K H}
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [LieModule.IsIrreducible K L M] {v : M}

namespace IsHighestWeightVector

/-- **A vector of extremal weight is a highest weight vector for the conjugate base.** Let `M` be
irreducible with a highest weight vector of dominant integral weight `lam` for the base `b`. Then
every nonzero vector of weight `w lam` is a highest weight vector for the base `w b`. -/
theorem isHighestWeightVector_map_weylGroup_smul (hv : IsHighestWeightVector b lam v)
    (hlam : IsDominantIntegral b lam) (w : (IsKilling.rootSystem H).weylGroup) {u : M}
    (hu₀ : u ≠ 0) (hu : ∀ h : H, ⁅(h : L), u⁆ = (w • lam) h • u) :
    IsHighestWeightVector (b.map (w : (IsKilling.rootSystem H).Aut)) (w • lam) u := by
  let P := IsKilling.rootSystem H
  refine isHighestWeightVector_of_forall_rootSpace hu₀ hu fun α hα x hx ↦ ?_
  obtain ⟨β, rfl⟩ := (P.weylGroupToPerm w).surjective α
  have hβ : β ∈ posRoots P b := by
    rw [mem_posRoots, RootPairing.weylGroupToPerm_apply] at hα
    exact (mem_posRoots P b β).mpr ((b.isPos_map_iff _ β).mp hα)
  -- `w β + w lam = w (β + lam)` is not a weight of `M`, because `β + lam` is not one.
  have hbot : genWeightSpace M ⇑(P.root (P.weylGroupToPerm w β) + w • lam) = ⊥ := by
    by_contra hne
    have h := sub_weylGroup_smul_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector
      hv hlam w⁻¹ hne
    rw [← P.weylGroup_apply_root, ← smul_add, inv_smul_smul, sub_add_cancel_right] at h
    exact root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone P b hβ h (add_neg_cancel _)
  have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace hx
    (weightSpace_le_genWeightSpace M (w • lam) ((mem_weightSpace _ _).mpr hu))
  exact (LieSubmodule.mem_bot _).mp (hbot ▸ hmem)

/-- **Extremal weights have multiplicity one.** If `M` is irreducible with a highest weight vector
of dominant integral weight `lam`, then the weight space of every Weyl translate `w lam` is
one-dimensional. -/
theorem finrank_weightSpace_weylGroup_smul_eq_one (hv : IsHighestWeightVector b lam v)
    (hlam : IsDominantIntegral b lam) (w : (IsKilling.rootSystem H).weylGroup) :
    finrank K (weightSpace M ⇑(w • lam)) = 1 := by
  have := finiteDimensional_of_isHighestWeightVector_of_isDominantIntegral hv hlam
  obtain ⟨u, hu₀, hu⟩ := exists_forall_lie_eq_smul K H M
    ⟨⇑(w • lam), genWeightSpace_weylGroup_smul_ne_bot hv hlam w hv.genWeightSpace_ne_bot⟩
  have hspan := genWeightSpace_eq_span_singleton_of_isHighestWeightVector_of_lieSpan_eq_top
    (hv.isHighestWeightVector_map_weylGroup_smul hlam w hu₀ hu)
    (lieSpan_singleton_eq_top_of_ne_zero hu₀)
  have hline : (weightSpace M ⇑(w • lam)).toSubmodule = Submodule.span K {u} :=
    le_antisymm (fun m hm ↦ hspan.le (weightSpace_le_genWeightSpace M _ hm)) <|
      (Submodule.span_singleton_le_iff_mem _ _).mpr ((mem_weightSpace _ _).mpr hu)
  rw [← LieSubmodule.finrank_toSubmodule, hline, finrank_span_singleton hu₀]

end IsHighestWeightVector

end TauCeti
