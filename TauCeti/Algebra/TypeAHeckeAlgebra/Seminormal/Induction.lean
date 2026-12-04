/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.PathBranching
public import TauCeti.RingTheory.Idempotents.BalancedExtension
public import TauCeti.RingTheory.Idempotents.Module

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

variable (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0)
  (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))

open Classical in
private theorem strandIncl_path_eq_sum_subtype :
    strandIncl K q n
      (seminormalPathIdempotent (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n))) t) =
      ∑ u : {u // HasSameAdditiveContentPrefix q t u}, seminormalPathIdempotent hn u.val := by
  rw [strandIncl_seminormalPathIdempotent _ hn, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

open Classical in
/-- One-box induction of a simple path ideal is the product of the successor simple
path ideals. The equivalence is linear over the larger Hecke algebra. -/
noncomputable def seminormalPathIdealInductionEquiv :
    BalancedExtension (strandIncl K q n).toRingHom
        (Ideal.span
          {seminormalPathIdempotent (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n))) t} :
            Ideal (TypeAHeckeAlgebra K q n)) ≃ₗ[TypeAHeckeAlgebra K q (n + 1)]
      ∀ u : {u // HasSameAdditiveContentPrefix q t u},
        (Ideal.span {seminormalPathIdempotent hn u.val} :
          Ideal (TypeAHeckeAlgebra K q (n + 1))) :=
  ((completeOrthogonalIdempotents_seminormalPathIdempotent
    (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n)))).idem t
      |>.balancedExtensionSpanSingletonEquiv (strandIncl K q n).toRingHom).trans
    ((LinearEquiv.ofEq _ _
      (congrArg (fun x ↦ (Ideal.span {x} : Ideal (TypeAHeckeAlgebra K q (n + 1))))
        (strandIncl_path_eq_sum_subtype hn t))).trans
      (OrthogonalIdempotents.spanSingletonSumEquivPi
        (OrthogonalIdempotents.embedding
          (completeOrthogonalIdempotents_seminormalPathIdempotent hn).toOrthogonalIdempotents
          (⟨Subtype.val, Subtype.val_injective⟩ : {u // HasSameAdditiveContentPrefix q t u} ↪ _))))

-- The evaluation rules simplify before simp normalizes their dependent ideal carriers.
/-- On pure tensors the successor component is obtained by multiplying by its path
idempotent on the right. -/
@[simp↓]
theorem coe_seminormalPathIdealInductionEquiv_tmul
    (b : TypeAHeckeAlgebra K q (n + 1))
    (x : (Ideal.span
      {seminormalPathIdempotent (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n))) t} :
        Ideal (TypeAHeckeAlgebra K q n)))
    (u : {u // HasSameAdditiveContentPrefix q t u}) :
    (seminormalPathIdealInductionEquiv hn t
      (BalancedExtension.tmul (strandIncl K q n).toRingHom b x) u :
        TypeAHeckeAlgebra K q (n + 1)) =
      b * strandIncl K q n x.val * seminormalPathIdempotent hn u.val := by
  classical
  simp only [seminormalPathIdealInductionEquiv, LinearEquiv.trans_apply,
    OrthogonalIdempotents.coe_spanSingletonSumEquivPi_apply, LinearEquiv.coe_ofEq_apply,
    IsIdempotentElem.coe_balancedExtensionSpanSingletonEquiv_tmul]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

open Classical in
/-- The inverse induction equivalence adds the successor components and tensors with
the generator of the original path ideal. -/
@[simp↓]
theorem seminormalPathIdealInductionEquiv_symm_apply
    (y : ∀ u : {u // HasSameAdditiveContentPrefix q t u},
      (Ideal.span {seminormalPathIdempotent hn u.val} :
        Ideal (TypeAHeckeAlgebra K q (n + 1)))) :
    (seminormalPathIdealInductionEquiv hn t).symm y =
      (∑ u, (y u).val) • BalancedExtension.tmul (strandIncl K q n).toRingHom 1
        (spanSingletonGenerator
          (seminormalPathIdempotent (fun d hd hdn ↦ hn d hd (hdn.trans (Nat.le_succ n))) t)) := by
  classical
  simp only [seminormalPathIdealInductionEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.ofEq_symm,
    IsIdempotentElem.balancedExtensionSpanSingletonEquiv_symm_apply,
    LinearEquiv.coe_ofEq_apply, OrthogonalIdempotents.coe_spanSingletonSumEquivPi_symm_apply]

end TauCeti.TypeAHeckeAlgebra
