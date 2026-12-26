/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Cellular
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Order.WellFounded.Injective
import TauCeti.RepresentationTheory.Symmetric.TableauSubgroupConjugacy

/-!
# Murphy's Specht modules are the seminormal modules

Let `K` be a field, `q : Kˣ` and `Q = q²`, and suppose that the `Q`-integers `[d]_Q`, `0 < d ≤ n`,
are nonzero, the split-semisimplicity criterion of `H_n(q)`. For a partition `p` of `n` there are
two `H_n(q)`-modules of dimension `f^p` attached to `p`:

* the Specht module `S^p`, the cell module of Murphy's cellular basis
  (`TauCeti.TypeAHeckeAlgebra.murphyCellularBasis`), free on the standard `p`-tableaux and defined
  over every commutative ring and at every parameter;
* the seminormal module `V^p`, the functions on the standard `p`-tableaux with Hoefsmit's
  seminormal action (`TauCeti.TypeAHeckeAlgebra.seminormalBlockRep`), on which the Jucys–Murphy
  elements act diagonally.

This file proves that they are isomorphic, for every `p`
(`TauCeti.TypeAHeckeAlgebra.exists_linearEquiv_cellModule_murphyCellularBasis_seminormal`). In
matrix form, the cell representation of `S^p` in its tableau basis is conjugate to the seminormal
matrices (`TauCeti.TypeAHeckeAlgebra.exists_isUnit_mul_cellRep_murphyCellularBasis_eq`). This
file does not itself state the Wedderburn decomposition, branching or Jucys–Murphy eigenvalues for
`S^p`; the corresponding results for `V^p` can be transported to `S^p` along this isomorphism.

The argument compares the two classifications of the simple modules. Both families consist of
simple modules, and every simple module is isomorphic to exactly one `S^μ`, so `V^p ≅ S^(σ p)` for
a map `σ` on the partitions of `n`. It is injective, because the central idempotent of the
seminormal block of `p` acts as the identity on `V^p` and by zero on `V^p'` for `p' ≠ p`. The
generators of the Young subgroup of `p` act on the vector of the row-reading tableau of `V^p` by
`q`, so the Young symmetrizer `x_p` acts on it by `∏_i [p_i]_Q! ≠ 0`
(`TauCeti.TypeAHeckeAlgebra.seminormalBlockRep_youngRowSymmetrizer_single_rowSuperstandard`).
Since `x_p` is Murphy's basis vector at the row-reading tableau of shape `p`, it acts by zero on
`S^μ` unless the cell of `μ` lies below that of `p`, that is, unless `μ` is lexicographically at
least `p`. Hence `σ p ≥ p` for every `p`, and an injective map of a finite linear order moving no
point down is the identity.

## Main results

* `TauCeti.TypeAHeckeAlgebra.seminormalBlockRep_T_single_rowSuperstandard`: the generators of the
  Young subgroup of `p` act on the seminormal vector of the row-reading tableau by `q`.
* `TauCeti.TypeAHeckeAlgebra.seminormalBlockRep_indiscrete_eq_indexCharacter`: the seminormal module
  of the one-row partition affords the index character.
* `TauCeti.TypeAHeckeAlgebra.seminormalBlockRep_youngRowSymmetrizer_single_rowSuperstandard`: the
  Young symmetrizer `x_p` acts on it by `∏_i [p_i]_Q!`.
* `TauCeti.TypeAHeckeAlgebra.exists_linearEquiv_cellModule_murphyCellularBasis_seminormal`: the
  Specht module `S^p` is isomorphic to the seminormal module `V^p`.
* `TauCeti.TypeAHeckeAlgebra.exists_isUnit_mul_cellRep_murphyCellularBasis_eq`: the cell
  representation of `S^p` is conjugate to the seminormal representation of `p`.

## References

* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*, J. Reine Angew. Math.
  619 (2008), 141–173.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungDiagram (ofPartition card_ofPartition)
open StandardYoungTableau (rowSuperstandard)
open OrderDual (toDual ofDual)
open scoped TauCeti.PartitionLex

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}

/-- The block of a label for two partitions with the same parts, read through an equality of
their sizes. -/
private theorem val_youngBlock_cast {m n : ℕ} (h : m = n) {p : m.Partition} {p' : n.Partition}
    (hp : p.parts = p'.parts) (k : Fin m) :
    (youngBlock p' (Fin.cast h k) : ℕ) = youngBlock p k := by
  subst h
  obtain rfl := Nat.Partition.ext hp
  rfl

/-- **The row-reading vector.** In the seminormal module of a partition `p`, every generator of
the Young parabolic subgroup of `p` acts on the vector of the row-reading tableau by `q`: the two
labels it exchanges lie next to each other in a row, at axial distance `1`. -/
theorem seminormalBlockRep_T_single_rowSuperstandard
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (p : n.Partition)
    {i : Fin (n - 1)} (hi : i ∈ youngParabolicSet p) :
    seminormalBlockRep hn p (T q i) (Pi.single (rowSuperstandard (ofPartition p)) 1) =
      (q : K) • Pi.single (rowSuperstandard (ofPartition p)) 1 := by
  have hcard : (ofPartition p).card = n := card_ofPartition p
  have hk : (i : ℕ) + 1 < (ofPartition p).card := by
    have := i.isLt
    omega
  -- The labels `i` and `i + 1` lie in one row of the row-reading tableau.
  have hrow : YoungTableau.rowIndex (rowSuperstandard (ofPartition p)).toTableau ⟨i + 1, hk⟩ =
      YoungTableau.rowIndex (rowSuperstandard (ofPartition p)).toTableau ⟨i, by omega⟩ := by
    have h1 : Fin.cast hcard ⟨i + 1, hk⟩ = BraidGroup.strandSucc i := Fin.ext (by simp)
    have h2 : Fin.cast hcard ⟨i, by omega⟩ = BraidGroup.strand i := Fin.ext (by simp)
    rw [YoungTableau.rowIndex_rowSuperstandard, YoungTableau.rowIndex_rowSuperstandard,
      ← val_youngBlock_cast hcard (shapePartition_ofPartition_parts p),
      ← val_youngBlock_cast hcard (shapePartition_ofPartition_parts p), h1, h2]
    exact congrArg Fin.val ((mem_youngParabolicSet_iff p i).mp hi).symm
  have hax := (StandardYoungTableau.axialDistance_eq_one_iff _ (i : ℕ) hk).mpr hrow
  rw [seminormalBlockRep_apply_eq_seminormalRep, cast_T,
    seminormalRep_T_single_of_abs_eq_one _ _ (by simp only [Fin.val_cast, hax, abs_one])]
  simp only [Fin.val_cast, hax, seminormalDiag_one, Units.val_inv_eq_inv_val]
  rw [inv_mul_eq_div, pow_two, mul_div_cancel_left₀ _ q.ne_zero]

/-- The one-row seminormal block affords the index character. -/
theorem seminormalBlockRep_indiscrete_eq_indexCharacter {K : Type*} [Field K] (q : Kˣ)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) :
    seminormalBlockRep hn (Nat.Partition.indiscrete n) =
      (Algebra.ofId K _).comp ((InfiniteTypeAHeckeAlgebra.indexCharacter K q).comp
        (toInfinite K q n)) := by
  classical
  let p := Nat.Partition.indiscrete n
  let t := StandardYoungTableau.rowSuperstandard (ofPartition p)
  let : Subsingleton (StandardYoungTableau (ofPartition p)) :=
    StandardYoungTableau.subsingleton_of_colLen_le_one
      (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)
  apply hom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, toInfinite_T,
    InfiniteTypeAHeckeAlgebra.indexCharacter_T, Algebra.ofId_apply,
    Module.algebraMap_end_eq_smul_id]
  apply LinearMap.ext
  intro f
  have hf : f = f t • Pi.single t 1 := by
    funext u
    rw [Subsingleton.elim u t]
    simp
  rw [hf, map_smul, map_smul, seminormalBlockRep_T_single_rowSuperstandard hn p
    (by simp [p]), LinearMap.smul_apply, LinearMap.id_apply]

open scoped Classical in
/-- The index character is `1` on the central Young idempotent of the one-row partition and
vanishes on the others. -/
@[simp]
theorem indexCharacter_toInfinite_seminormalCentralIdempotent {K : Type*} [Field K] (q : Kˣ)
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (Λ : n.Partition) :
    InfiniteTypeAHeckeAlgebra.indexCharacter K q
        (toInfinite K q n (seminormalCentralIdempotent hn Λ)) =
      if Λ = Nat.Partition.indiscrete n then 1 else 0 := by
  have h := DFunLike.congr_fun (seminormalBlockRep_indiscrete_eq_indexCharacter q hn)
    (seminormalCentralIdempotent hn Λ)
  rw [seminormalBlockRep_seminormalCentralIdempotent] at h
  have h' := congrFun (LinearMap.congr_fun h (fun _ => 1))
    (StandardYoungTableau.rowSuperstandard _)
  by_cases hΛ : Λ = Nat.Partition.indiscrete n <;>
    simpa [AlgHom.comp_apply, Module.algebraMap_end_eq_smul_id, hΛ] using h'.symm

/-- **The Young symmetrizer on the row-reading vector.** In the seminormal module of a partition
`p`, the Young `q`-symmetrizer `x_p` acts on the vector of the row-reading tableau by
`∏_i [p_i]_Q!`, the product over the parts of `p` of their quantum factorials at `Q = q²`. -/
theorem seminormalBlockRep_youngRowSymmetrizer_single_rowSuperstandard
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (p : n.Partition) :
    seminormalBlockRep hn p (youngRowSymmetrizer q p)
        (Pi.single (rowSuperstandard (ofPartition p)) 1) =
      (p.parts.map fun r ↦ ∏ d ∈ Finset.Icc 1 r, ∑ j ∈ Finset.range d, (q : K) ^ (2 * j)).prod •
        Pi.single (rowSuperstandard (ofPartition p)) 1 := by
  let := Fintype.ofFinite ((permCoxeterSystem n).parabolic (youngParabolicSet p))
  rw [youngRowSymmetrizer_def, parabolicEigenSum_apply_of_forall_T_apply_eq _ _ _
    fun i hi ↦ seminormalBlockRep_T_single_rowSuperstandard hn p hi]
  congr 1
  simpa only [pow_mul] using sum_pow_length_parabolic_youngParabolicSet ((q : K) ^ 2) p

/-- Under the criterion, the product of the quantum factorials of the parts of a partition of `n`
is nonzero. -/
private theorem prod_qFactorial_parts_ne_zero
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (p : n.Partition) :
    (p.parts.map fun r ↦ ∏ d ∈ Finset.Icc 1 r, ∑ j ∈ Finset.range d, (q : K) ^ (2 * j)).prod ≠
      0 := by
  refine Multiset.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp h0
  obtain ⟨d, hd, hd0⟩ := Finset.prod_eq_zero_iff.mp hr0
  obtain ⟨hd1, hdr⟩ := Finset.mem_Icc.mp hd
  apply hn d hd1 (hdr.trans (Nat.Partition.le_of_mem_parts hr))
  simpa only [additiveContent_natCast, pow_mul] using hd0

/-- A Specht module `S^μ` isomorphic to the seminormal module of `p` has its cell below that of
`p`: the Young symmetrizer `x_p` does not act by zero on it. -/
private theorem toDual_le_of_map_smul
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) {p μ : n.Partition}
    (e : (murphyCellularBasis q n).CellModule (toDual μ) ≃ₗ[K]
      (StandardYoungTableau (ofPartition p) → K))
    (he : ∀ (a : TypeAHeckeAlgebra K q n) x, e (a • x) = seminormalBlockRep hn p a (e x)) :
    toDual μ ≤ toDual p := by
  by_contra h
  have hx := (murphyCellularBasis q n).basis_smul_eq_zero_of_not_le h
    (rowSuperstandard (ofPartition p)) (rowSuperstandard (ofPartition p))
    (e.symm (Pi.single (rowSuperstandard (ofPartition p)) 1))
  have hxp : (murphyCellularBasis q n).basis ⟨toDual p, rowSuperstandard (ofPartition p),
      rowSuperstandard (ofPartition p)⟩ = youngRowSymmetrizer q p :=
    murphyCellularBasis_basis_rowSuperstandard q n (toDual p)
  rw [hxp] at hx
  have h0 := congrArg e hx
  rw [he, e.apply_symm_apply, seminormalBlockRep_youngRowSymmetrizer_single_rowSuperstandard,
    map_zero] at h0
  exact smul_ne_zero (prod_qFactorial_parts_ne_zero hn p)
    (Pi.single_ne_zero_iff.mpr one_ne_zero) h0

/-- Two seminormal modules isomorphic to the same Specht module belong to the same partition: the
central idempotent of the seminormal block of `p` acts as the identity on the seminormal module of
`p` and by zero on that of any other partition. -/
private theorem eq_of_map_smul
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    {p p' μ μ' : n.Partition} (hμ : μ = μ')
    (e : (murphyCellularBasis q n).CellModule (toDual μ) ≃ₗ[K]
      (StandardYoungTableau (ofPartition p) → K))
    (he : ∀ (a : TypeAHeckeAlgebra K q n) x, e (a • x) = seminormalBlockRep hn p a (e x))
    (e' : (murphyCellularBasis q n).CellModule (toDual μ') ≃ₗ[K]
      (StandardYoungTableau (ofPartition p') → K))
    (he' : ∀ (a : TypeAHeckeAlgebra K q n) x, e' (a • x) = seminormalBlockRep hn p' a (e' x)) :
    p = p' := by
  subst hμ
  by_contra hne
  set z := seminormalCentralIdempotent hn p
  set w := (murphyCellularBasis q n).cellBasis (toDual μ) (rowSuperstandard (ofPartition μ))
  have h1 : z • w = w := e.injective <| by
    rw [he, seminormalBlockRep_apply, seminormalPiEquiv_seminormalCentralIdempotent,
      Pi.single_eq_same, Matrix.one_mulVec]
  have h2 : z • w = 0 := e'.injective <| by
    rw [he', seminormalBlockRep_apply, seminormalPiEquiv_seminormalCentralIdempotent,
      Pi.single_eq_of_ne' hne, Matrix.zero_mulVec, map_zero]
  exact ((murphyCellularBasis q n).cellBasis (toDual μ)).ne_zero _ (h1.symm.trans h2)

/-- The seminormal module of every partition `p` is isomorphic to some Specht module. -/
private theorem exists_map_smul
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (p : n.Partition) :
    ∃ μ : n.Partition, ∃ e : (murphyCellularBasis q n).CellModule (toDual μ) ≃ₗ[K]
      (StandardYoungTableau (ofPartition p) → K),
      ∀ (a : TypeAHeckeAlgebra K q n) x, e (a • x) = seminormalBlockRep hn p a (e x) := by
  let := Module.compHom (StandardYoungTableau (ofPartition p) → K)
    (seminormalBlockRep hn p).toRingHom
  have := isSimpleModule_seminormalBlockRep hn p
  have := isSemisimpleRing_of_additiveContent_ne_zero hn
  obtain ⟨μ, ⟨-, ⟨e⟩⟩, -⟩ :=
    (murphyCellularBasis q n).existsUnique_nonempty_and_nonempty_linearEquiv_of_isSemisimpleRing
      (StandardYoungTableau (ofPartition p) → K)
  -- Through `Module.compHom`, `a • v` is `seminormalBlockRep hn p a v` by definition, so `K` acts
  -- compatibly through the unit of `H_n(q)`, and `e` intertwines the two actions.
  have : IsScalarTower K (TypeAHeckeAlgebra K q n) (StandardYoungTableau (ofPartition p) → K) :=
    ⟨fun k a v ↦ (congrArg (· v) (map_smul (seminormalBlockRep hn p) k a) :)⟩
  exact ⟨ofDual μ, e.restrictScalars K, fun a x ↦ e.map_smul a x⟩

/-- **Murphy's Specht modules are the seminormal modules.** Over a field, when the `Q`-integers
`[d]_Q`, `0 < d ≤ n`, are nonzero with `Q = q²`, the Specht module `S^p` of a partition `p` of `n`,
the cell module of Murphy's cellular basis, is isomorphic as an `H_n(q)`-module to the seminormal
module of `p`: there is a linear equivalence intertwining the action of `H_n(q)` on `S^p` with
the seminormal action `seminormalBlockRep`. -/
theorem exists_linearEquiv_cellModule_murphyCellularBasis_seminormal
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (p : (n.Partition)ᵒᵈ) :
    ∃ e : (murphyCellularBasis q n).CellModule p ≃ₗ[K]
      (StandardYoungTableau (ofPartition (ofDual p)) → K),
      ∀ (a : TypeAHeckeAlgebra K q n) x, e (a • x) = seminormalBlockRep hn (ofDual p) a (e x) := by
  choose σ e he using exists_map_smul (q := q) hn
  -- The seminormal module of `p` is the Specht module of `σ p`; `σ` is injective and moves no
  -- cell up, so it is the identity.
  have hinj : Function.Injective fun μ : (n.Partition)ᵒᵈ ↦ toDual (σ (ofDual μ)) :=
    fun μ ν h ↦ eq_of_map_smul hn h (e (ofDual μ)) (he _) (e (ofDual ν)) (he _)
  have hid := hinj.eq_id_of_le_id fun μ ↦ toDual_le_of_map_smul hn (e (ofDual μ)) (he _)
  obtain ⟨μ, f, hf, hμ⟩ : ∃ μ, ∃ f : (murphyCellularBasis q n).CellModule (toDual μ) ≃ₗ[K]
      (StandardYoungTableau (ofPartition (ofDual p)) → K),
      (∀ (a : TypeAHeckeAlgebra K q n) x, f (a • x) = seminormalBlockRep hn (ofDual p) a (f x)) ∧
        μ = ofDual p :=
    ⟨σ (ofDual p), e (ofDual p), he (ofDual p), congrFun hid p⟩
  subst hμ
  exact ⟨f, hf⟩

/-- **The cell representation is the seminormal representation.** Over a field, when the
`Q`-integers `[d]_Q`, `0 < d ≤ n`, are nonzero with `Q = q²`, the matrices by which `H_n(q)` acts
on the tableau basis of the Specht module `S^p` are simultaneously conjugate, by one invertible
matrix, to the seminormal matrices of `p`. -/
theorem exists_isUnit_mul_cellRep_murphyCellularBasis_eq
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (p : (n.Partition)ᵒᵈ) :
    ∃ P : Matrix (StandardYoungTableau (ofPartition (ofDual p)))
        (StandardYoungTableau (ofPartition (ofDual p))) K,
      IsUnit P ∧ ∀ a : TypeAHeckeAlgebra K q n,
        P * (murphyCellularBasis q n).cellRep p a = seminormalPiEquiv hn a (ofDual p) * P := by
  obtain ⟨e, he⟩ := exists_linearEquiv_cellModule_murphyCellularBasis_seminormal hn p
  let f := ((murphyCellularBasis q n).cellModuleEquiv p).symm.trans e
  refine ⟨LinearMap.toMatrix' f, LinearMap.isUnit_toMatrix'_iff.mpr
    ((Module.End.isUnit_iff _).mpr f.bijective),
    fun a ↦ Matrix.mulVec_injective (funext fun v ↦ ?_)⟩
  -- In coordinates, `f` carries the action on `S^p` to the seminormal action.
  have hv : ((murphyCellularBasis q n).cellModuleEquiv p).symm
      (((murphyCellularBasis q n).cellRep p a).mulVec v) =
      a • ((murphyCellularBasis q n).cellModuleEquiv p).symm v := by
    apply ((murphyCellularBasis q n).cellModuleEquiv p).injective
    rw [CellularBasis.cellModuleEquiv_smul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap,
    f, LinearEquiv.trans_apply, hv, he, seminormalBlockRep_apply]

end TauCeti.TypeAHeckeAlgebra
