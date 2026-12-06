/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Seminormal
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Polytabloid
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Seminormal
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Transpose
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Murphy's Specht modules at `q = 1` and `q = -1`

Let `K` be a field and `p` a partition of `n`. The Specht module `S^p` of the type-`A` Hecke
algebra `H_n(q)` is the cell module of Murphy's cellular basis
(`TauCeti.TypeAHeckeAlgebra.murphyCellularBasis`), free on the standard `p`-tableaux. When
`q = q⁻¹`, that is at `q = 1` and at `q = -1`, the Hecke algebra is the group algebra of the
symmetric group, `T_i ↦ s_i` (`TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`), so `S^p` becomes a
representation of `Sₙ`. This file identifies that representation with a Specht module of the
symmetric group, the span of the polytabloids (`TauCeti.spechtModule`), when `n!` is nonzero in
`K`, in particular over every field of characteristic zero:

* at `q = 1`, `S^p` is the Specht module `S^p` of `Sₙ`;
* at `q = -1`, where the index character `T_i ↦ q` of the Hecke algebra is the sign character of
  `Sₙ`, `S^p` is the Specht module `S^(p′)` of the conjugate partition, the sign twist of `S^p`
  (`TauCeti.spechtModuleTensorSignIso`).

The route is through the polytabloid Specht modules of the Hecke algebra
(`TauCeti.TypeAHeckeAlgebra.youngPolytabloidSubmodule`). Under the split-semisimplicity
criterion `[d]_Q ≠ 0` for `0 < d ≤ n`, `Q = q²`, Murphy's Specht module and the polytabloid
Specht module of `p` are both isomorphic to the seminormal module of `p`, so they are isomorphic
to each other at every such `q`. At `q = 1` the polytabloid Specht module is the classical one
(`TauCeti.TypeAHeckeAlgebra.youngPolytabloidSubmoduleEquiv`). At `q = -1` the seminormal module
of `p` is carried to the seminormal module of the transposed diagram at `q = 1` by the
transposition map of the seminormal tableau bases
(`TauCeti.TypeAHeckeAlgebra.seminormalTransposeMap`). At `Q = 1` the criterion says that `n!` is
nonzero in `K`.

The isomorphisms are not canonical: the comparison of Murphy's Specht modules with the seminormal
modules goes through the classification of the simple modules, so the results are stated as
existence of an equivariant linear equivalence.

## Main results

* `exists_linearEquiv_cellModule_murphyCellularBasis_youngPolytabloidSubmodule`:
  under the split-semisimplicity criterion, Murphy's Specht module `S^p` is isomorphic to the
  polytabloid Specht module of the diagram of `p`.
* `exists_linearEquiv_cellModule_murphyCellularBasis_spechtModule`:
  at `q = 1`, with `n!` nonzero, `S^p` is carried by `groupAlgebraEquiv` to the Specht module
  `S^p` of the symmetric group.
* `exists_linearEquiv_cellModule_murphyCellularBasis_neg_one_spechtModule_conjugate`:
  at `q = -1`, with `n!` nonzero, `S^p` is carried by `groupAlgebraEquiv` to the Specht module
  `S^(p′)` of the symmetric group.

## References

* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121.
* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Math. 682,
  Springer (1978), Chapter 4, for the Specht modules of the symmetric group.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungDiagram (ofPartition card_ofPartition)
open OrderDual (ofDual)
open scoped TauCeti.PartitionLex

variable {K : Type*} [Field K] {n : ℕ}

/-- **Murphy's Specht modules are the polytabloid Specht modules.** Over a field, when the
`Q`-integers `[d]_Q`, `0 < d ≤ n`, are nonzero with `Q = q²`, the Specht module `S^p` of a partition
`p` of `n`, the cell module of Murphy's cellular basis, is isomorphic to the polytabloid Specht
module of the diagram of `p`: there is a linear equivalence intertwining the action of `H_n(q)`
on `S^p` with its action on the polytabloid module, the Hecke algebra on the cells of the diagram
being identified with `H_n(q)` along `YoungDiagram.card_ofPartition`. -/
theorem exists_linearEquiv_cellModule_murphyCellularBasis_youngPolytabloidSubmodule {q : Kˣ}
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (p : (n.Partition)ᵒᵈ) :
    ∃ e : (murphyCellularBasis q n).CellModule p ≃ₗ[K]
        youngPolytabloidSubmodule q (ofPartition (ofDual p)),
      ∀ (a : TypeAHeckeAlgebra K q n) x,
        e (a • x) = AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q)
          (card_ofPartition (ofDual p)).symm a • e x := by
  obtain ⟨e, he⟩ := exists_linearEquiv_cellModule_murphyCellularBasis_seminormal hn p
  have hμ : ∀ d : ℕ, 0 < d → d ≤ (ofPartition (ofDual p)).card →
      additiveContent ((q : K) ^ 2) d ≠ 0 := fun d hd hdn ↦
    hn d hd (hdn.trans_eq (card_ofPartition _))
  set E := youngPolytabloidSeminormalEquiv (q := q) hμ
  refine ⟨e.trans E.symm, fun a x ↦ E.injective ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, he,
    seminormalBlockRep_apply_eq_seminormalRep, youngPolytabloidSeminormalEquiv_smul,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- At `Q = q² = 1` the split-semisimplicity criterion `[d]_Q ≠ 0`, `0 < d ≤ n`, is the condition
that `n!` is nonzero. -/
private theorem additiveContent_ne_zero_of_factorial_ne_zero {q : Kˣ} (hq : (q : K) ^ 2 = 1)
    (hn : (n.factorial : K) ≠ 0) :
    ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0 := by
  intro d hd hdn h
  rw [hq, additiveContent_one, Int.cast_natCast] at h
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hd hdn
  exact hn (by rw [hc, Nat.cast_mul, h, zero_mul])

/-- **Murphy's Specht modules at `q = 1`.** Over a field in which `n!` is nonzero, at `q = 1` the
Specht module `S^p` of a partition `p` of `n`, the cell module of Murphy's cellular basis, is
carried by `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`, `T_i ↦ s_i`, to the Specht module `S^p`
of the symmetric group: there is a linear equivalence intertwining the action of `H_n(1)` on
`S^p` with the action of the group algebra on `TauCeti.spechtModule p`. -/
theorem exists_linearEquiv_cellModule_murphyCellularBasis_spechtModule
    (hn : (n.factorial : K) ≠ 0) (p : (n.Partition)ᵒᵈ) :
    ∃ e : (murphyCellularBasis (1 : Kˣ) n).CellModule p ≃ₗ[K] spechtModule (R := K) (ofDual p),
      ∀ (a : TypeAHeckeAlgebra K (1 : Kˣ) n) x,
        e (a • x) = _root_.Representation.asAlgebraHom (spechtModule (R := K) (ofDual p)).ρ
          (groupAlgebraEquiv (permCoxeterSystem n) inv_one.symm a) (e x) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_cellModule_murphyCellularBasis_youngPolytabloidSubmodule
    (additiveContent_ne_zero_of_factorial_ne_zero (q := (1 : Kˣ)) (by simp) hn) p
  let f : (murphyCellularBasis (1 : Kˣ) n).CellModule p ≃ₗ[K] spechtModule (R := K) (ofDual p) :=
    e.trans (youngPolytabloidSubmoduleEquiv (R := K) (ofPartition (ofDual p)))
  refine ⟨f, map_smul_eq_asAlgebraHom_groupAlgebraEquiv _ _ _ f.toLinearMap fun i x ↦ ?_⟩
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, he, cast_T,
    youngPolytabloidSubmoduleEquiv_T_smul, permCoxeterSystem_simple, spechtModule_ρ_apply,
    BraidGroup.permCongr_finCongr_transposition]
  rfl

/-- **Murphy's Specht modules at `q = -1`.** Over a field in which `n!` is nonzero, at `q = -1`
the Specht module `S^p` of a partition `p` of `n`, the cell module of Murphy's cellular basis, is
carried by `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`, `T_i ↦ s_i`, to the Specht module
`S^(p′)` of the symmetric group for the conjugate partition `p′`: there is a linear equivalence
intertwining the action of `H_n(-1)` on `S^p` with the action of the group algebra on
`TauCeti.spechtModule p.conjugate`. -/
theorem exists_linearEquiv_cellModule_murphyCellularBasis_neg_one_spechtModule_conjugate
    (hn : (n.factorial : K) ≠ 0) (p : (n.Partition)ᵒᵈ) :
    ∃ e : (murphyCellularBasis (-1 : Kˣ) n).CellModule p ≃ₗ[K]
        spechtModule (R := K) (ofDual p).conjugate,
      ∀ (a : TypeAHeckeAlgebra K (-1 : Kˣ) n) x,
        e (a • x) = _root_.Representation.asAlgebraHom
          (spechtModule (R := K) (ofDual p).conjugate).ρ
          (groupAlgebraEquiv (permCoxeterSystem n) (by simp) a) (e x) := by
  set μ := ofPartition (ofDual p)
  have hμ : μ.card = n := card_ofPartition _
  have hν : μ.transpose.card = n := (YoungDiagram.card_transpose μ).trans hμ
  have hm := additiveContent_ne_zero_of_factorial_ne_zero (q := (-1 : Kˣ)) (by simp) hn
  have h1 := additiveContent_ne_zero_of_factorial_ne_zero (q := (1 : Kˣ)) (by simp) hn
  have hmμ (d : ℕ) (hd : 0 < d) (hdn : d ≤ μ.card) := hm d hd (hdn.trans_eq hμ)
  have h1ν (d : ℕ) (hd : 0 < d) (hdn : d ≤ μ.transpose.card) := h1 d hd (hdn.trans_eq hν)
  -- `S^p` is the seminormal module of `μ` at `-1`; transposing the tableaux maps it to the
  -- seminormal module of `μᵗ`, which is the polytabloid Specht module of `μᵗ` at `1`, that is the
  -- classical Specht module of `μᵗ = p′`.
  obtain ⟨e, he⟩ := exists_linearEquiv_cellModule_murphyCellularBasis_seminormal hm p
  let τ := LinearEquiv.ofBijective _ (seminormalTransposeMap_bijective
    (seminormalTransposeWeight_ne_zero (Q := ((-1 : Kˣ) : K) ^ 2) (by simp) hmμ))
  let C := spechtSubrepresentationCongr (R := K)
    (YoungDiagram.ofPartition_conjugate (ofDual p)).symm hν.symm (card_ofPartition _).symm
  let f := e ≪≫ₗ τ ≪≫ₗ (youngPolytabloidSeminormalEquiv h1ν).symm ≪≫ₗ
    youngPolytabloidSubmoduleEquiv (R := K) μ.transpose ≪≫ₗ C.toLinearEquiv
  refine ⟨f, map_smul_eq_asAlgebraHom_groupAlgebraEquiv _ _ _ f.toLinearMap fun i x ↦ ?_⟩
  set j : Fin (μ.card - 1) := Fin.cast (by rw [hμ]) i
  -- Transposition turns `T_i` at `-1` on `μ` into `T_i` at `1` on `μᵗ`.
  have hτ : τ (seminormalRep (-1 : Kˣ) μ (fun d hd hdn ↦ hmμ d hd hdn.le) (T (-1 : Kˣ) j)
      (e x)) = seminormalRep (1 : Kˣ) μ.transpose (fun d hd hdn ↦ h1ν d hd hdn.le)
        (T 1 (Fin.cast (by rw [YoungDiagram.card_transpose]) j)) (τ (e x)) :=
    LinearMap.congr_fun (seminormalTransposeMap_comp_seminormalRep_T_of_inv_eq_of_eq_neg
      (q := (-1 : Kˣ)) (by simp) (by simp) _ _ j) (e x)
  simp only [f, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  rw [he, seminormalBlockRep_apply_eq_seminormalRep, cast_T, hτ,
    youngPolytabloidSeminormalEquiv_symm_seminormalRep, youngPolytabloidSubmoduleEquiv_T_smul,
    permCoxeterSystem_simple, spechtModule_ρ_apply]
  -- `C` intertwines the two transported actions of `Sₙ`; the two casts of `i` agree by
  -- definition.
  have hC := C.toIntertwiningMap.isIntertwining _ _ (BraidGroup.transposition i)
    ((youngPolytabloidSubmoduleEquiv μ.transpose) ((youngPolytabloidSeminormalEquiv h1ν).symm
      (τ (e x))))
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
    BraidGroup.permCongr_finCongr_transposition] at hC
  rw [BraidGroup.permCongr_finCongr_transposition]
  exact hC

end TauCeti.TypeAHeckeAlgebra
