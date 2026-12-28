/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic
public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Opposition
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.NonSimplyLaced
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.SimplyLaced

/-!
# The opposition involution of a Bourbaki-numbered Dynkin diagram

For the pinned simply connected root datum of a valid `TauCeti.DynkinType`, the opposition
involution `i ↦ i*` of the base, with `w₀ αᵢ = -α_{i*}` for the longest element `w₀` of the Weyl
group (`TauCeti.oppositionPerm`), is read here as a permutation of the Bourbaki nodes
`Fin t.rank`. It is a symmetry of the numbered Cartan matrix, so it lies in
`TauCeti.DynkinType.diagramSymmetry`.

For the exceptional types this pins it down completely. The diagrams of `G₂`, `F₄`, `E₇` and `E₈`
have no nontrivial symmetry, so there `-w₀` fixes every node. The diagram of `E₆` has exactly one
nontrivial symmetry, and `-w₀` is that symmetry, exchanging the nodes `1 ↔ 6` and `3 ↔ 5`. This is
not visible from the diagram: it holds because the weight lattice modulo the root lattice of `E₆`
is cyclic of order three, while a trivial opposition involution would make it `2`-torsion
(`TauCeti.two_smul_mem_rootSpan_of_forall_opposition_eq`). The fundamental weight `ω₁` witnesses
this, since `2ω₁` is not in the root lattice.

## Main definitions

* `TauCeti.DynkinType.opposition`: the opposition involution of the Bourbaki nodes.

## Main results

* `TauCeti.DynkinType.simpleIndex_opposition` and
  `TauCeti.DynkinType.longestElement_smul_root_simpleIndex`: the involution is the opposition
  involution of the pinned base, so `w₀ αᵢ = -α_{i*}`.
* `TauCeti.DynkinType.opposition_mem_diagramSymmetry`: it is a symmetry of the Cartan matrix.
* `TauCeti.DynkinType.opposition_apply_of_cartanMatrix_eq`: it is the opposition involution of
  every base of type `t`, numbered compatibly with the Cartan matrix.
* `TauCeti.DynkinType.opposition_G2`, `TauCeti.DynkinType.opposition_F4`,
  `TauCeti.DynkinType.opposition_E7` and `TauCeti.DynkinType.opposition_E8`: it is trivial in
  these types.
* `TauCeti.DynkinType.opposition_E6`: in type `E₆` it is `TauCeti.graphPermE6`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1, no. 6, Corollary 3 of
  Proposition 17, and Plates V--IX.
-/

public noncomputable section

open Matrix

namespace TauCeti.DynkinType

variable (t : DynkinType) (ht : t.Valid)

/-- **The opposition involution `i ↦ i*` of the Bourbaki nodes**, characterised by
`w₀ αᵢ = -α_{i*}` (`TauCeti.DynkinType.longestElement_smul_root_simpleIndex`): the opposition
involution `TauCeti.oppositionPerm` of the pinned base, read through the Bourbaki numbering of its
simple roots. -/
def opposition : Equiv.Perm (Fin t.rank) :=
  letI := t.isReduced_simplyConnectedRootDatum ht
  (t.simpleSupportEquivSimplyConnectedBase ht).symm.permCongr
    (oppositionPerm (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht))

/-- The simple root at the opposite node is the opposite of the simple root at the node. -/
theorem simpleIndex_opposition [(t.simplyConnectedRootDatum ht).IsReduced] (i : Fin t.rank) :
    t.simpleIndex ht (t.opposition ht i) =
      TauCeti.opposition (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht)
        (t.simpleIndex ht i) := by
  simp [opposition, Equiv.permCongr_apply]

/-- **`w₀ αᵢ = -α_{i*}`**: the longest element of the Weyl group sends the simple root at a node to
the negative of the simple root at the opposite node. -/
theorem longestElement_smul_root_simpleIndex [(t.simplyConnectedRootDatum ht).IsReduced]
    (i : Fin t.rank) :
    longestElement (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) •
        (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) =
      -(t.simplyConnectedRootDatum ht).root (t.simpleIndex ht (t.opposition ht i)) := by
  rw [simpleIndex_opposition, root_opposition, neg_neg]

/-- The opposition involution is an involution. -/
@[simp]
theorem opposition_opposition (i : Fin t.rank) :
    t.opposition ht (t.opposition ht i) = i := by
  have := t.isReduced_simplyConnectedRootDatum ht
  apply t.simpleIndex_injective ht
  simp only [simpleIndex_opposition, TauCeti.opposition_opposition]

/-- The opposition involution is its own inverse. -/
@[simp]
theorem opposition_symm : (t.opposition ht).symm = t.opposition ht :=
  Function.Involutive.symm_eq_self_of_involutive _ (t.opposition_opposition ht)

/-- **The opposition involution is a symmetry of the Bourbaki-numbered Cartan matrix.** -/
@[simp]
theorem opposition_mem_diagramSymmetry : t.opposition ht ∈ t.diagramSymmetry := by
  have := t.isReduced_simplyConnectedRootDatum ht
  have he (i j : (t.simplyConnectedBase ht).support) :
      (t.simplyConnectedBase ht).cartanMatrix i j =
        t.cartanMatrix ((t.simpleSupportEquivSimplyConnectedBase ht).symm i)
          ((t.simpleSupportEquivSimplyConnectedBase ht).symm j) := by
    rw [← t.cartanMatrix_simplyConnectedBase_apply ht, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  exact mem_diagramSymmetry_of_mem_matrixSymmetryGroup he
    (RootPairing.oppositionPerm_mem_matrixSymmetryGroup _ _)

/-- The opposition involution preserves the Cartan matrix entrywise. -/
@[simp]
theorem cartanMatrix_opposition (i j : Fin t.rank) :
    t.cartanMatrix (t.opposition ht i) (t.opposition ht j) = t.cartanMatrix i j :=
  mem_diagramSymmetry_iff.mp (t.opposition_mem_diagramSymmetry ht) i j

/-- **The opposition involution of any base of type `t`.** Let `σ` number the simple roots of a
base `b` of a finite reduced crystallographic root pairing, over any characteristic-zero domain,
so that its Cartan matrix is the Bourbaki-numbered one of `t`. Then `σ` carries the opposition
involution of `b` to that of the Bourbaki nodes. -/
theorem opposition_apply_of_cartanMatrix_eq {ι R M N : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (σ : b.support ≃ Fin t.rank) (hσ : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (σ i) (σ j))
    (i : b.support) :
    t.opposition ht (σ i) = σ (oppositionPerm P b i) := by
  have := t.isReduced_simplyConnectedRootDatum ht
  set S := t.simpleSupportEquivSimplyConnectedBase ht
  have hτ (i j : b.support) :
      (t.simplyConnectedBase ht).cartanMatrix ((σ.trans S) i) ((σ.trans S) j) =
        b.cartanMatrix i j := by
    rw [hσ]
    exact t.cartanMatrix_simplyConnectedBase_apply ht (σ i) (σ j)
  have h := b.oppositionPerm_apply_of_cartanMatrix_eq _ (σ.trans S) hτ i
  simp only [Equiv.trans_apply] at h
  simp only [opposition, Equiv.permCongr_apply, Equiv.symm_symm]
  exact (congrArg S.symm h).trans (S.symm_apply_apply _)

/-- On a diagram without nontrivial symmetries, the opposition involution is trivial. -/
theorem opposition_eq_one_of_diagramSymmetry_eq_bot (h : t.diagramSymmetry = ⊥) :
    t.opposition ht = 1 :=
  (Subgroup.mem_bot.mp (h ▸ t.opposition_mem_diagramSymmetry ht))

/-- **In type `G₂` the opposition involution is trivial.** -/
@[simp]
theorem opposition_G2 (ht : G2.Valid) : G2.opposition ht = 1 :=
  G2.opposition_eq_one_of_diagramSymmetry_eq_bot ht diagramSymmetry_G2_eq_bot

/-- **In type `F₄` the opposition involution is trivial.** -/
@[simp]
theorem opposition_F4 (ht : F4.Valid) : F4.opposition ht = 1 :=
  F4.opposition_eq_one_of_diagramSymmetry_eq_bot ht diagramSymmetry_F4_eq_bot

/-- **In type `E₇` the opposition involution is trivial.** -/
@[simp]
theorem opposition_E7 (ht : E7.Valid) : E7.opposition ht = 1 :=
  E7.opposition_eq_one_of_diagramSymmetry_eq_bot ht diagramSymmetry_E7_eq_bot

/-- **In type `E₈` the opposition involution is trivial.** -/
@[simp]
theorem opposition_E8 (ht : E8.Valid) : E8.opposition ht = 1 :=
  E8.opposition_eq_one_of_diagramSymmetry_eq_bot ht diagramSymmetry_E8_eq_bot

/-- If the opposition involution of a diagram is trivial, twice every weight of the pinned datum
lies in its root lattice. -/
theorem two_smul_mem_rootSpan_of_opposition_eq_one (h : t.opposition ht = 1)
    (x : Fin t.rank → ℤ) : (2 : ℤ) • x ∈ (t.simplyConnectedRootDatum ht).rootSpan ℤ := by
  have := t.isReduced_simplyConnectedRootDatum ht
  refine two_smul_mem_rootSpan_of_forall_opposition_eq (b := t.simplyConnectedBase ht)
    (t.span_coroot_simplyConnectedRootDatum ht) (fun k hk ↦ ?_) x
  obtain ⟨i, rfl⟩ : ∃ i, t.simpleIndex ht i = k :=
    ⟨(t.simpleSupportEquivSimplyConnectedBase ht).symm ⟨k, hk⟩, by simp⟩
  rw [← simpleIndex_opposition, h, Equiv.Perm.one_apply]

/-- The vector `(4, 3, 5, 6, 4, 2)` of coordinates of `3ω₁` on the simple roots of `E₆` pairs every
root to a multiple of `3`. -/
private theorem three_dvd_dotProduct_of_mem_rootSpan_E6 {x : Fin 6 → ℤ}
    (hx : x ∈ e6SimplyConnectedRootDatum.rootSpan ℤ) :
    (3 : ℤ) ∣ x ⬝ᵥ ![4, 3, 5, 6, 4, 2] := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    -- The root is the Cartan matrix applied to its coroot, and `(4, 3, 5, 6, 4, 2)` times the
    -- Cartan matrix is `(3, 0, 0, 0, 0, 0)`.
    have hmul : ![4, 3, 5, 6, 4, 2] ᵥ* CartanMatrix.E 6 = ![3, 0, 0, 0, 0, 0] := by decide
    rw [e6SimplyConnectedRootDatum_root, e6Root_eq_mulVec, dotProduct_comm, dotProduct_mulVec,
      hmul]
    exact ⟨e6Coroot k 0, by simp [dotProduct, Fin.sum_univ_succ]⟩
  | zero => rw [zero_dotProduct]; exact dvd_zero 3
  | add y z _ _ hy hz => rw [add_dotProduct]; exact dvd_add hy hz
  | smul c y _ hy => rw [smul_dotProduct, smul_eq_mul]; exact dvd_mul_of_dvd_right hy c

/-- **In type `E₆` the opposition involution is the diagram symmetry `1 ↔ 6`, `3 ↔ 5`.** -/
@[simp]
theorem opposition_E6 (ht : E6.Valid) : E6.opposition ht = graphPermE6 := by
  refine (mem_diagramSymmetry_E6_iff.mp (E6.opposition_mem_diagramSymmetry ht)).resolve_left
    fun h ↦ ?_
  -- A trivial involution would put `2ω₁` in the root lattice, but `2ω₁` pairs to `8` with
  -- `(4, 3, 5, 6, 4, 2)`, which is not a multiple of `3`.
  have h2 := E6.two_smul_mem_rootSpan_of_opposition_eq_one ht h (Pi.single (0 : Fin 6) 1)
  rw [simplyConnectedRootDatum_E6] at h2
  have h3 := three_dvd_dotProduct_of_mem_rootSpan_E6 h2
  revert h3
  decide

end TauCeti.DynkinType
