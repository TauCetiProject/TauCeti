/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.PathBranching
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.PathIdeal
public import TauCeti.RingTheory.Idempotents.BalancedExtension
public import TauCeti.RingTheory.Idempotents.Module
public import TauCeti.Combinatorics.Young.StandardTableau.Order
import TauCeti.Combinatorics.Young.StandardTableau.Separation

/-!
# Induction of seminormal path ideals

Inducing the simple left ideal `H_n e_t` along the last-strand inclusion gives
`H_(n+1) strandIncl(e_t)`. The branching identity for path idempotents splits this
ideal as the product of the simple ideals `H_(n+1) e_u` whose first `n` joint additive
contents agree with those of `t`. The tensor product is the balanced extension of
scalars, so the equivalence is an equivalence of modules over the larger Hecke algebra.

The forward map on pure tensors is `b ⊗ x ↦ (b strandIncl(x) e_u)_u`.
The inverse adds the ideal components and tensors their sum with the generator `e_t`.
Each summand has the existing standard-tableau basis of its endpoint shape, and distinct
successors have distinct endpoint shapes. The induction equivalence assumes the
quantum-integer criterion at the larger level, including the group-algebra fibre
`q² = 1`; it does not extend to singular fibres by division.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3, for one-box induction.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3, for the path idempotents.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}

/-- A successor path has the same joint additive contents at every old strand.
Under the quantum-integer criterion these contents distinguish the initial path. -/
def IsSeminormalPathExtension
    (q : Kˣ) (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) : Prop :=
  ∀ i : Fin n,
    additiveContent ((q : K) ^ 2) (labelContent t.2.toTableau
      (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
    additiveContent ((q : K) ^ 2) (labelContent u.2.toTableau
      (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc))

/-- The defining joint-content test for a path extension. -/
theorem isSeminormalPathExtension_iff
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    IsSeminormalPathExtension q t u ↔ ∀ i : Fin n,
      additiveContent ((q : K) ^ 2) (labelContent t.2.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
      additiveContent ((q : K) ^ 2) (labelContent u.2.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc)) :=
  Iff.rfl

/-- A successor path puts each old label in the same cell as the original path. -/
theorem IsSeminormalPathExtension.cell_eq
    {t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    {u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    (h : IsSeminormalPathExtension q t u)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (i : Fin n) :
    (rowIndex t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i),
      colIndex t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
    (rowIndex u.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc),
      colIndex u.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc)) := by
  exact StandardYoungTableau.cell_eq_of_comp_labelContent_eq_prefix
    (additiveContent ((q : K) ^ 2))
    (fun κ hκ ↦ κ.injOn_additiveContent_cellContent_of_forall_ne_zero
      (pow_ne_zero 2 q.ne_zero) (fun d hd hdκ ↦ hn d hd (by omega)))
    t.2 u.2 (by simp) (by simp) h i

/-- Deleting the largest label of a successor path recovers the original shape. -/
theorem IsSeminormalPathExtension.initialDiagram_eq
    {t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    {u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    (h : IsSeminormalPathExtension q t u)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) :
    u.2.initialDiagram
        (Fin.cast (YoungDiagram.card_ofPartition u.1).symm (Fin.last n)) =
      YoungDiagram.ofPartition t.1 := by
  apply SetLike.ext
  rintro ⟨a, b⟩
  rw [StandardYoungTableau.mem_initialDiagram]
  constructor
  · rintro ⟨j, hj, hcell⟩
    let i : Fin n := ⟨j.val, Fin.lt_def.mp hj⟩
    have hi := h.cell_eq hn i
    have heq : Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc = j := Fin.ext rfl
    rw [heq, hcell] at hi
    rw [← hi]
    exact rowIndex_colIndex_mem t.2.toTableau _
  · intro hc
    obtain ⟨i, hi, hj⟩ := exists_rowIndex_colIndex t.2.toTableau hc
    let k := Fin.cast (YoungDiagram.card_ofPartition t.1) i
    refine ⟨Fin.cast (YoungDiagram.card_ofPartition u.1).symm k.castSucc, k.isLt, ?_⟩
    exact (h.cell_eq hn k).symm.trans (by
      simpa only [k, Fin.cast_cast, Fin.cast_refl, id_eq] using Prod.ext hi hj)

/-- The endpoint shape of a successor is obtained by adding exactly one addable cell. -/
theorem IsSeminormalPathExtension.exists_isAddable_addCell_eq
    {t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    {u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)}
    (h : IsSeminormalPathExtension q t u)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) :
    ∃ c, YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c ∧
      YoungDiagram.addCell (YoungDiagram.ofPartition t.1) c = YoungDiagram.ofPartition u.1 := by
  let i := Fin.cast (YoungDiagram.card_ofPartition u.1).symm (Fin.last n)
  let c := (rowIndex u.2.toTableau i, colIndex u.2.toTableau i)
  have hc : YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c := by
    rw [← h.initialDiagram_eq hn]
    exact u.2.isAddable_initialDiagram i
  refine ⟨c, hc, ?_⟩
  apply YoungDiagram.ext
  apply Finset.eq_of_subset_of_card_le
  · intro d hd
    rcases hc.mem_addCell_iff.mp hd with hd | rfl
    · rw [← h.initialDiagram_eq hn] at hd
      obtain ⟨j, -, rfl⟩ := StandardYoungTableau.mem_initialDiagram.mp hd
      exact rowIndex_colIndex_mem u.2.toTableau j
    · exact rowIndex_colIndex_mem u.2.toTableau i
  · simpa only [hc.card_addCell, YoungDiagram.card_ofPartition] using (le_refl (n + 1))

/-- Successor paths of a fixed path have distinct endpoint shapes. Thus the path-ideal
induction decomposition has multiplicity one at every shape. -/
theorem isSeminormalPathExtension_shape_injective
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Function.Injective (fun u : {u // IsSeminormalPathExtension q t u} ↦ u.val.1) := by
  rintro ⟨⟨μ, U⟩, hU⟩ ⟨⟨ν, V⟩, hV⟩ hshape
  dsimp only at hshape
  subst ν
  suffices huv : U = V by cases huv; rfl
  apply StandardYoungTableau.toTableau_injective
  apply Equiv.symm_bijective.injective
  let e := finCongr (YoungDiagram.card_ofPartition μ).symm
  have hold (i : Fin n) : U.toTableau.symm (e i.castSucc) =
      V.toTableau.symm (e i.castSucc) := by
    apply Subtype.ext
    simpa only [rowIndex_def, colIndex_def, Prod.mk.eta, e, finCongr_apply] using
      (hU.cell_eq hn i).symm.trans (hV.cell_eq hn i)
  have hlast : U.toTableau.symm (e (Fin.last n)) = V.toTableau.symm (e (Fin.last n)) := by
    obtain ⟨j, hj⟩ := (e.trans V.toTableau.symm).surjective (U.toTableau.symm (e (Fin.last n)))
    obtain ⟨i, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    · have heq := U.toTableau.symm.injective ((hold i).trans hj)
      exact False.elim (Fin.castSucc_ne_last i (e.injective heq))
    · exact hj.symm
  apply Equiv.ext
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
  · exact hold i
  · exact hlast

variable (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0)
  (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))

/-- One-box induction of a simple path ideal is the product of the successor simple
path ideals. The equivalence is linear over the larger Hecke algebra. -/
noncomputable def seminormalPathIdealInductionEquiv :
    BalancedExtension (strandIncl K q n).toRingHom
        (Ideal.span
          {seminormalPathIdempotent (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n))) t} :
            Ideal (TypeAHeckeAlgebra K q n)) ≃ₗ[TypeAHeckeAlgebra K q (n + 1)]
      ∀ u : {u // IsSeminormalPathExtension q t u},
        (Ideal.span {seminormalPathIdempotent hn u.val} :
          Ideal (TypeAHeckeAlgebra K q (n + 1))) := by
  classical
  let he := (completeOrthogonalIdempotents_seminormalPathIdempotent
    (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n)))).idem t
  let e := he.balancedExtensionSpanSingletonEquiv (strandIncl K q n).toRingHom
  let ho :=
    (completeOrthogonalIdempotents_seminormalPathIdempotent hn).toOrthogonalIdempotents.embedding
      (⟨Subtype.val, Subtype.val_injective⟩ : {u // IsSeminormalPathExtension q t u} ↪ _)
  have hsum : strandIncl K q n
      (seminormalPathIdempotent (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n))) t) =
      ∑ u : {u // IsSeminormalPathExtension q t u}, seminormalPathIdempotent hn u.val := by
    rw [strandIncl_seminormalPathIdempotent _ hn]
    simp only [← isSeminormalPathExtension_iff]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  exact e.trans <| (LinearEquiv.ofEq _ _
    (congrArg (fun x ↦ (Ideal.span {x} : Ideal (TypeAHeckeAlgebra K q (n + 1)))) hsum)).trans
      ho.spanSingletonSumEquivPi

-- The evaluation rules simplify before simp normalizes their dependent ideal carriers.
/-- On pure tensors the successor component is obtained by multiplying by its path
idempotent on the right. -/
@[simp↓]
theorem coe_seminormalPathIdealInductionEquiv_tmul
    (b : TypeAHeckeAlgebra K q (n + 1))
    (x : (Ideal.span
      {seminormalPathIdempotent (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n))) t} :
        Ideal (TypeAHeckeAlgebra K q n)))
    (u : {u // IsSeminormalPathExtension q t u}) :
    (seminormalPathIdealInductionEquiv hn t
      (BalancedExtension.tmul (strandIncl K q n).toRingHom b x) u :
        TypeAHeckeAlgebra K q (n + 1)) =
      b * strandIncl K q n x.val * seminormalPathIdempotent hn u.val := by
  classical
  dsimp only [seminormalPathIdealInductionEquiv]
  simp only [LinearEquiv.trans_apply,
    OrthogonalIdempotents.coe_spanSingletonSumEquivPi_apply, LinearEquiv.coe_ofEq_apply,
    IsIdempotentElem.coe_balancedExtensionSpanSingletonEquiv_tmul]
  rfl

open Classical in
/-- The inverse induction equivalence adds the successor components and tensors with
the generator of the original path ideal. -/
@[simp↓]
theorem seminormalPathIdealInductionEquiv_symm_apply
    (y : ∀ u : {u // IsSeminormalPathExtension q t u},
      (Ideal.span {seminormalPathIdempotent hn u.val} :
        Ideal (TypeAHeckeAlgebra K q (n + 1)))) :
    (seminormalPathIdealInductionEquiv hn t).symm y =
      (∑ u, (y u).val) • BalancedExtension.tmul (strandIncl K q n).toRingHom 1
        (spanSingletonGenerator
          (seminormalPathIdempotent (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n))) t)) := by
  classical
  dsimp only [seminormalPathIdealInductionEquiv]
  simp only [LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    IsIdempotentElem.balancedExtensionSpanSingletonEquiv_symm_apply,
    LinearEquiv.coe_ofEq_apply, OrthogonalIdempotents.coe_spanSingletonSumEquivPi_symm_apply]

end TauCeti.TypeAHeckeAlgebra
