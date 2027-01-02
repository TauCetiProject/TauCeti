/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import Mathlib.Algebra.Module.NatInt
import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing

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
  let P : CharacterGroup k L H →* S →* L :=
    { toFun := fun χ ↦ (Units.coeHom L).comp ((χ.characterValue L).comp e)
      map_one' := by ext b; simp
      map_mul' := fun χ ψ ↦ by ext b; simp }
  have hP : Function.Injective P := (MonoidHom.ker_eq_bot_iff P).mp <| bot_unique fun χ hχ ↦ by
    refine Subgroup.mem_bot.mpr ?_
    by_contra hn
    obtain ⟨b, hb⟩ := hsep χ hn
    apply hb
    exact Units.ext (by simpa [P, e] using DFunLike.congr_fun (MonoidHom.mem_ker.mp hχ) b)
  obtain ⟨a, ha⟩ := (GroupLike.liftGroupLikeBialgHom_surjective_iff_span_eq_top
    L (L ⊗[k] H)).2 hsplit (1 ⊗ₜ[k] f)
  have ha0 : a = 0 := by
    refine MonoidAlgebra.eq_of_forall_lift_mul_flip_eq (P := P) (r := 1)
      (fun _ ↦ one_ne_zero) hP.injOn fun b ↦ ?_
    have hlift : MonoidAlgebra.lift L L (CharacterGroup k L H) (P.flip b) =
        (e b).ofConv.comp MonoidAlgebra.liftGroupLikeBialgHom.toAlgHom := by
      apply MonoidAlgebra.algHom_ext
      · intro χ
        simp [P, MonoidHom.flip_apply]
      · exact Subsingleton.elim _ _
    rw [one_mul, map_zero, hlift, AlgHom.comp_apply]
    simp [ha, e, hf b]
  have ht : (1 ⊗ₜ[k] f : L ⊗[k] H) = 0 := by
    simpa [ha0] using ha.symm
  -- Over the field k, the semimodule H has an additive group structure and is flat.
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  exact Algebra.TensorProduct.includeRight_injective
    (R := k) (A := L) (B := H) (algebraMap k L).injective <| by
    simpa only [map_zero, Algebra.TensorProduct.includeRight_apply] using ht

end TauCeti.MultiplicativeType
