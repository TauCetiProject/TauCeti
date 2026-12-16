/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Finite
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import TauCeti.Algebra.Lie.HighestWeight.ChevalleyRestriction

/-!
# Opposition fixes the characteristic of an sl₂ triple

The simple-root values of a dominant neutral element are constant on the orbits of the
opposition involution. Thus its weighted Dynkin diagram is fixed by opposition. This is a
necessary condition on a diagram that can be the characteristic of a triple; in type E₆ it
identifies the labels at the two pairs of nodes exchanged by opposition.

The statement about root values includes the zero triple and holds for every root, not only
the simple ones. The argument uses that the Weyl automorphism of the triple conjugates its
neutral element to its negative, and that an inner orbit has only one dominant representative.

## References

* W. A. de Graaf, *Computing with nilpotent orbits in simple Lie algebras of exceptional type*,
  LMS Journal of Computation and Mathematics 11 (2008), §2.
-/

public section

open LieAlgebra LieAlgebra.IsKilling LieModule
open TauCeti TauCeti.SymmetricAlgebra

namespace TauCeti.IsSl2TripleOrZero

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra]

/-- The root values of a dominant neutral element, including zero, are fixed by opposition. -/
theorem root_opposition_apply {h : H} {e f : L} (t : IsSl2TripleOrZero (h : L) e f)
    (b : (rootSystem H).Base)
    (hh : ∀ i ∈ b.support, ∃ n : ℕ, (i : Weight K H L) h = n) (i : H.root) :
    ((opposition (rootSystem H) b i : H.root) : Weight K H L) h = (i : Weight K H L) h := by
  let := TauCeti.ratLieAlgebra K L
  by_cases h0 : (h : L) = 0
  · have : h = 0 := Subtype.ext h0
    simp [this]
  have t' := t.isSl2Triple h0
  let w := longestElement (rootSystem H) b
  let h' := -((w : (rootSystem H).Aut).coweightEquiv h)
  have hroot (j : H.root) :
      (j : Weight K H L) h' = ((opposition (rootSystem H) b j : H.root) : Weight K H L) h := by
    have hr := congrArg (fun a : Module.Dual K H ↦ a h) (root_opposition (rootSystem H) b j)
    have ht := (w : (rootSystem H).Aut).toLinearMap_weightEquiv ((rootSystem H).root j) h
    simp only [rootSystem_toLinearMap_apply, rootSystem_root_apply, Weight.toLinear_apply] at ht
    -- The Weyl subgroup acts on weights through its underlying root-pairing automorphism.
    have haction (x : Module.Dual K H) :
        longestElement (rootSystem H) b • x =
          (w : (rootSystem H).Aut).weightEquiv x := rfl
    rw [haction] at hr
    simp only [rootSystem_root_apply, LinearMap.neg_apply, Weight.toLinear_apply] at hr
    calc
      (j : Weight K H L) h' = -((j : Weight K H L)
          ((w : (rootSystem H).Aut).coweightEquiv h)) := map_neg _ _
      _ = -(((w : (rootSystem H).Aut).weightEquiv ((rootSystem H).root j)) h) :=
        congrArg Neg.neg ht.symm
      _ = ((opposition (rootSystem H) b j : H.root) : Weight K H L) h := hr.symm
  have hh' : ∀ j ∈ b.support, ∃ n : ℕ, (j : Weight K H L) h' = n := by
    intro j hj
    rw [hroot]
    exact hh _ (opposition_mem_support (rootSystem H) b hj)
  have he := t'.isNilpotent_toEnd_e (K := K) (M := L)
  have hf := t'.isNilpotent_toEnd_f (K := K) (M := L)
  let s := LinearMap.GeneralLinearGroup.ofLinearEquiv
    (weylAut t' he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero).toLinearEquiv
  have hs : s ∈ intLieAlgebra K L := t'.ofLinearEquiv_weylAut_mem_intLieAlgebra he hf
  have hsh : s • (h : L) = -(h : L) := by
    simpa [s] using weylAut_apply_h he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero t'
  obtain ⟨g, hg, hgh⟩ := exists_mem_intLieAlgebra_forall_smul_eq_coweightEquiv w
  have hconj : (g * s) • (h : L) = (h' : L) := by
    simp [mul_smul, hsh, hgh, h']
  have heq : h = h' := b.eq_of_forall_mem_lieInvariants_lift_eval_eq_of_dominant hh hh'
    fun _ hp ↦ hconj ▸ (lift_eval_smul_of_mem_intLieAlgebra (mul_mem hg hs) hp (h : L)).symm
  rw [← hroot, ← heq]

end TauCeti.IsSl2TripleOrZero

namespace RootPairing.Base

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra]

/-- A weighted Dynkin diagram of a dominant neutral element is fixed by opposition. -/
@[simp]
theorem weightedDynkinDiagram_oppositionPerm (b : (rootSystem H).Base)
    (h : b.dominantNeutralElements) (i : b.support) :
    b.weightedDynkinDiagram h (oppositionPerm (rootSystem H) b i) =
      b.weightedDynkinDiagram h i := by
  rw [weightedDynkinDiagram_apply_eq_iff, natCast_weightedDynkinDiagram_apply,
    coe_oppositionPerm]
  obtain ⟨⟨e, f, t⟩, hh⟩ := (b.mem_dominantNeutralElements_iff h).mp h.property
  exact t.isSl2TripleOrZero.root_opposition_apply b hh i

end RootPairing.Base
