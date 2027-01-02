/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import Mathlib.Algebra.Module.NatInt
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Character separation and vanishing

Regular functions on a group of multiplicative type are detected by a subgroup of
rational points when each nonidentity character over a splitting extension takes a value
different from one on the subgroup.
-/

public section

open scoped TensorProduct

namespace TauCeti.MultiplicativeType

/-- Let the group over the field `k` split over the domain extension `L`. If every
nonidentity character over `L` takes a value other than one on the subgroup `S` of `k`-points,
a regular function vanishing on `S` is zero. -/
theorem eq_zero_of_forall_apply_eq_zero_of_character_separation
    {k L H : Type*} [Field k] [CommRing L] [IsDomain L] [Algebra k L]
    [CommSemiring H] [HopfAlgebra k H]
    (hsplit : SplitsOver k L H) (S : Subgroup (WithConv (H →ₐ[k] k)))
    (hsep : ∀ χ : CharacterGroup k L H, χ ≠ 1 → ∃ b : S,
      χ.characterValue L (AlgHom.pointsBaseChange L b.val) ≠ 1)
    {f : H} (hf : ∀ b : S, b.val.ofConv f = 0) : f = 0 := by
  let e := (AlgHom.pointsBaseChange (k := k) (A := H) L).comp S.subtype
  let ρ (χ : CharacterGroup k L H) : S →* L :=
    (Units.coeHom L).comp ((χ.characterValue L).comp e)
  have hρ : Function.Injective ρ := by
    intro χ ψ h
    by_contra hn
    obtain ⟨b, hb⟩ := hsep (χ / ψ) (div_ne_one.mpr hn)
    have hv : χ.characterValue L (e b) = ψ.characterValue L (e b) :=
      Units.ext (DFunLike.congr_fun h b)
    apply hb
    -- Unfold evaluation through the subgroup inclusion.
    change (χ / ψ).characterValue L (e b) = 1
    simp [div_eq_mul_inv, hv]
  let E : L ⊗[k] H →ₗ[L] (S → L) := LinearMap.pi fun b ↦ (e b).ofConv.toLinearMap
  have he : E ∘ GroupLike.val = fun χ : CharacterGroup k L H ↦ (ρ χ : S → L) := by
    funext χ b
    exact (GroupLike.val_characterValue χ (e b)).symm
  have hlin : LinearIndependent L (E ∘ GroupLike.val (R := L) (A := L ⊗[k] H)) := by
    rw [he]
    exact (linearIndependent_monoidHom S L).comp ρ hρ
  let F := Finsupp.linearCombination L (GroupLike.val (R := L) (A := L ⊗[k] H))
  have hF : Function.Surjective F := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact hsplit
  obtain ⟨a, ha⟩ := hF (1 ⊗ₜ[k] f)
  have hz : E (F a) = 0 := by
    rw [ha]
    funext b
    simp [E, e, hf b]
  have haz : a = 0 := hlin.eq_zero_of_finsuppLinearCombination <| by
    simpa [Finsupp.linearCombination_linear_comp, F] using hz
  have ht : (1 ⊗ₜ[k] f : L ⊗[k] H) = 0 := by
    simpa [haz] using ha.symm
  -- Over the field k, the semimodule H has an additive group structure and is flat.
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  exact Algebra.TensorProduct.includeRight_injective
    (R := k) (A := L) (B := H) (algebraMap k L).injective <| by
    simpa only [map_zero, Algebra.TensorProduct.includeRight_apply] using ht

end TauCeti.MultiplicativeType
