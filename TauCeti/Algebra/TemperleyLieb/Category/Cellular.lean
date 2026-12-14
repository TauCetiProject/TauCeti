/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.CellModule
public import TauCeti.Algebra.TemperleyLieb.Category.Algebra
public import TauCeti.Algebra.TemperleyLieb.Category.Dagger
public import TauCeti.Combinatorics.PlanarMatching.Factorization

/-!
# The cellular basis of the Temperley–Lieb diagram algebras

Cutting a planar matching of `n + n` points along its through strands splits it into a bottom
and a top half-diagram on `n` points with the same number `k` of defects
(`TauCeti.PlanarMatching.sigmaHalfDiagramsEquiv`). Read in the diagram algebra
`TauCeti.TLAlg R δ n`, this makes the diagram basis a **cellular basis** in the sense of Graham and
Lehrer (`TauCeti.TLAlg.cellularBasis`):

* the cells are the through-strand counts `k : Fin (n + 1)`, ordered as numbers, and the cell `k`
  is indexed by the half-diagrams `HalfDiagram n k`;
* for half-diagrams `s` and `t` with `k` defects, the basis vector `C_k(s, t)` is the diagram
  with bottom half `t` and top half `s`, that is `t ≫ s†`, where a half-diagram is read as the
  string-surjective diagram `n → k` it bounds and `s† : k → n` is the vertical reflection of `s`
  (`TauCeti.TLAlg.cellularBasis_basis_eq_comp`);
* the anti-involution is the star of the diagram algebra, turning diagrams upside down, which
  exchanges the two halves.

The cellular axiom is the observation that stacking a diagram `a` on top of `C_k(s, t)` only
changes the top half: by the through-strand factorization, the diagram `s† ≫ a : k → n` either
keeps all `k` through strands, and is then `δ ^ e` times the reflection of a single half-diagram
`u` (`TauCeti.TLCat.diagBasis_glue_comp_linearize_map`), or it has fewer through strands, and then
so does the whole stack (`TauCeti.TLCat.diagBasis_glue_comp_linearize_map_mem_span`). Since
Mathlib's product on endomorphisms reverses composition, `a * C_k(s, t) = C_k(s, t) ≫ a` is
`a` stacked on top.

The Gram matrix of the cell `k` is the cell form of half-diagrams: its entry at `t` and `u` is
`δ ^ e` when the closure `u† ≫ t : k → k` keeps all `k` through strands and closes `e` circles,
and `0` otherwise (`TauCeti.TLAlg.gramMatrix_cellularBasis`). Its determinants are the
Temperley–Lieb Gram determinants, which control the semisimplicity of the algebras.

On the cell module of `k`, the free module on the half-diagrams with `k` defects, a diagram `a`
acts on a half-diagram `s`, read as a string-surjective diagram `n → k`, by precomposition with
the reflection `a†`, discarding the result when it loses through strands
(`TauCeti.TLAlg.linearize_map_smul_cellBasis_of_comp_eq`).

## Main definitions

* `TauCeti.TLAlg.cellularBasis R δ n`: the cellular basis of the diagram algebra on `n` strands.

## Main results

* `TauCeti.TLAlg.cellularBasis_basis`, `TauCeti.TLAlg.cellularBasis_basis_eq_comp`: the basis
  vector `C_k(s, t)` is the diagram glued from `t` below and `s` above, the composite `t ≫ s†`.
* `TauCeti.TLAlg.lowerSpan_cellularBasis`: the cells below `k` span the diagrams with fewer than
  `k` through strands.
* `TauCeti.TLAlg.linearize_map_mul_cellularBasis_basis_of_comp_eq`,
  `TauCeti.TLAlg.linearize_map_mul_cellularBasis_basis_mem_lowerSpan`: the cellular axiom for a
  single diagram, with explicit coefficients.
* `TauCeti.TLAlg.linearize_map_smul_cellBasis_of_comp_eq`,
  `TauCeti.TLAlg.linearize_map_smul_cellBasis_of_through_lt`: the action of a diagram on the cell
  module, whose standard basis is indexed by half-diagrams.
* `TauCeti.TLAlg.finrank_cellModule_cellularBasis`: the cell module of `k` has rank
  `halfCount n k`.
* `TauCeti.TLAlg.gramMatrix_cellularBasis`: the Gram matrix is the cell form of half-diagrams.

## References

* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. 123 (1996), 1–34,
  Example 1.4.
* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, §3.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R} {n m p k : ℕ}

/-- The basis morphism of a diagram glued from half-diagrams, stacked under a diagram `D`, is the
linearized composite of the two diagrams. -/
private theorem diagBasis_glue_comp_linearize_map_eq (t : HalfDiagram n k) (s : HalfDiagram m k)
    (D : TLDiagram m p) :
    diagBasis (of n) (of m) (t.glue s) ≫
        (linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of m ⟶ .of p) =
      (linearize R δ).map
        (TLDiagCat.Hom.mk ((⟨t.glue s, 0⟩ : TLDiagram n m).comp D) : TLDiagCat.of n ⟶ .of p) := by
  rw [diagBasis_eq_linearize_map, ← Functor.map_comp]
  exact congrArg _ (TLDiagCat.hom_ext (TLDiagCat.diagram_comp _ _))

/-- **Stacking on a glued diagram keeps its bottom half.** Let `t` and `s` be half-diagrams with
`k` defects. If the reflection `s† : k → m` of `s` followed by the diagram `D : m → p` is
`δ ^ e` times the reflection of a half-diagram `u`, then the diagram glued from `t` below and `s`
above, followed by `D`, is `δ ^ e` times the diagram glued from `t` below and `u` above. -/
theorem diagBasis_glue_comp_linearize_map (t : HalfDiagram n k) (s : HalfDiagram m k)
    {D : TLDiagram m p} {u : HalfDiagram p k} {e : ℕ}
    (h : (⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k m).comp D =
      ⟨(HalfDiagram.id k).glue u, e⟩) :
    diagBasis (of n) (of m) (t.glue s) ≫
        (linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of m ⟶ .of p) =
      δ ^ e • diagBasis (of n) (of p) (t.glue u) := by
  rw [diagBasis_glue_comp_linearize_map_eq, ← TLDiagram.mk_glue_id_comp_mk_id_glue_zero t s,
    TLDiagram.comp_assoc, h, TLDiagram.mk_glue_id_comp_mk_id_glue, zero_add, linearize_map_mk]

/-- **Stacking on a glued diagram lowers the through strands.** Let `t` and `s` be half-diagrams
with `k` defects. If the reflection `s† : k → m` of `s` followed by the diagram `D : m → p` has
fewer than `k` through strands, then the diagram glued from `t` below and `s` above, followed by
`D`, lies in the span of the diagrams with fewer than `k` through strands. -/
theorem diagBasis_glue_comp_linearize_map_mem_span (t : HalfDiagram n k) (s : HalfDiagram m k)
    {D : TLDiagram m p}
    (h : ((⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k m).comp D).through < k) :
    diagBasis (of n) (of m) (t.glue s) ≫
        (linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of m ⟶ .of p) ∈
      Submodule.span R (diagBasis (of n) (of p) '' {x | (TLDiagram.mk x 0).through < k}) := by
  rw [diagBasis_glue_comp_linearize_map_eq, linearize_map]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  -- The stack has at most as many through strands as its upper part `s† ≫ D`.
  have hle := TLDiagram.through_comp_le_right (⟨t.glue (HalfDiagram.id k), 0⟩ : TLDiagram n k)
    ((⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k m).comp D)
  rw [← TLDiagram.comp_assoc, TLDiagram.mk_glue_id_comp_mk_id_glue_zero] at hle
  rw [Set.mem_ofPred_eq]
  -- Stored circles do not affect the through strands.
  refine (TLDiagram.through_eq_of_matching_eq ?_).trans_lt (hle.trans_lt h)
  rfl

/-- The basis morphism glued from half-diagrams `B` below and `T` above is the string-surjective
basis morphism with bottom half `B` followed by the string-injective one with top half `T`. -/
theorem diagBasis_glue_id_comp_diagBasis_id_glue (B : HalfDiagram n k) (T : HalfDiagram m k) :
    diagBasis (of n : TLCat R δ) (of k) (B.glue (HalfDiagram.id k)) ≫
        diagBasis (of k) (of m) ((HalfDiagram.id k).glue T) =
      diagBasis (of n) (of m) (B.glue T) := by
  rw [diagBasis_eq_linearize_map (X := of k), diagBasis_glue_comp_linearize_map_eq,
    TLDiagram.mk_glue_id_comp_mk_id_glue_zero, ← diagBasis_eq_linearize_map]

/-- Turning the diagram glued from half-diagrams `t` below and `s` above upside down gives the
diagram glued from `s` below and `t` above. -/
theorem dagger_diagBasis_glue (t : HalfDiagram n k) (s : HalfDiagram m k) :
    dagger (diagBasis (of n : TLCat R δ) (of m) (t.glue s)) =
      diagBasis (of m) (of n) (s.glue t) := by
  rw [dagger_eq_verticalReflectHom, diagBasis_eq_linearize_map, verticalReflectHom_linearize_map,
    TLDiagram.verticalReflect_mk_glue, ← diagBasis_eq_linearize_map]

end TLCat

namespace TLAlg

variable (R : Type u) [CommRing R] (δ : R) (n : ℕ)

/-- The cell indices `⟨k, s, t⟩` correspond to the planar matchings of `n + n` points, by gluing
`t` below and `s` above. -/
private def cellIndexEquiv :
    (Σ k : Fin (n + 1), HalfDiagram n k × HalfDiagram n k) ≃ PlanarMatching (n + n) :=
  (Equiv.sigmaCongrRight fun _ => Equiv.prodComm _ _).trans
    (PlanarMatching.sigmaHalfDiagramsEquiv n n)

private theorem cellIndexEquiv_apply (k : Fin (n + 1)) (s t : HalfDiagram n k) :
    cellIndexEquiv n ⟨k, s, t⟩ = t.glue s := by
  simp [cellIndexEquiv]

private theorem val_cellIndexEquiv_symm_fst (x : PlanarMatching (n + n)) :
    (((cellIndexEquiv n).symm x).1 : ℕ) = (TLDiagram.mk x 0).through := by
  simp [cellIndexEquiv]

/-- The diagram basis of `TLAlg R δ n`, reindexed by the cell indices. -/
private noncomputable def diagCellBasis :
    Module.Basis (Σ k : Fin (n + 1), HalfDiagram n k × HalfDiagram n k) R (TLAlg R δ n) :=
  ((TLCat.diagBasis (TLCat.of n) (TLCat.of n)).map End.linearEquiv.symm).reindex
    (cellIndexEquiv n).symm

private theorem diagCellBasis_apply (i : Σ k : Fin (n + 1), HalfDiagram n k × HalfDiagram n k) :
    diagCellBasis R δ n i =
      End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) (cellIndexEquiv n i)) := by
  rw [diagCellBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply]
  -- `End.linearEquiv` reads off the underlying morphism, so its inverse is `End.of`.
  exact End.ext ((End.linearEquiv (R := R)).apply_symm_apply _)

/-- The basis vectors of the cells below `k` are the diagrams with fewer than `k` through
strands. -/
private theorem image_diagCellBasis (k : Fin (n + 1)) :
    diagCellBasis R δ n '' {i | i.1 < k} =
      (fun x => End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x)) ''
        {x | (TLDiagram.mk x 0).through < k} := by
  ext y
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨cellIndexEquiv n i, ?_, (diagCellBasis_apply R δ n i).symm⟩
    have h := val_cellIndexEquiv_symm_fst n (cellIndexEquiv n i)
    rw [Equiv.symm_apply_apply] at h
    rw [Set.mem_ofPred_eq, ← h]
    exact Fin.lt_def.mp hi
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(cellIndexEquiv n).symm x, ?_, ?_⟩
    · exact Fin.lt_def.mpr ((val_cellIndexEquiv_symm_fst n x).symm ▸ hx)
    · rw [diagCellBasis_apply, Equiv.apply_symm_apply]

/-- The span of the diagrams with fewer than `k` through strands, read in the diagram algebra. -/
private theorem mem_span_image_of_mem_span {k : ℕ} {f : (TLCat.of n : TLCat R δ) ⟶ TLCat.of n}
    (hf : f ∈ Submodule.span R
      (TLCat.diagBasis (TLCat.of n) (TLCat.of n) '' {x | (TLDiagram.mk x 0).through < k})) :
    End.of f ∈ Submodule.span R ((fun x => End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x)) ''
      {x | (TLDiagram.mk x 0).through < k}) := by
  have h := Submodule.mem_map_of_mem (f := (End.linearEquiv (R := R)).symm.toLinearMap) hf
  rw [← Submodule.span_image, Set.image_image] at h
  exact h

/-- The cellular axiom on a single diagram `x`: stacking it on `C_k(s, t)` gives a multiple of
some `C_k(u, t)`, with `u` and the scalar independent of `t`, modulo the lower cells. -/
private theorem exists_diagBasis_mul_diagCellBasis (x : PlanarMatching (n + n)) (k : Fin (n + 1))
    (s : HalfDiagram n k) :
    ∃ r : HalfDiagram n k → R, ∀ t : HalfDiagram n k,
      End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x) * diagCellBasis R δ n ⟨k, s, t⟩ -
          ∑ u, r u • diagCellBasis R δ n ⟨k, u, t⟩ ∈
        Submodule.span R (diagCellBasis R δ n '' {i | i.1 < k}) := by
  classical
  -- The product is the glued diagram `C_k(s, t)` followed by `x`.
  have hmul (t : HalfDiagram n k) :
      End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x) * diagCellBasis R δ n ⟨k, s, t⟩ =
        End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) (t.glue s) ≫
          (TLCat.linearize R δ).map (TLDiagCat.Hom.mk ⟨x, 0⟩ : TLDiagCat.of n ⟶ .of n)) := by
    rw [diagCellBasis_apply, cellIndexEquiv_apply, ← End.of_comp,
      ← TLCat.diagBasis_eq_linearize_map]
  set E := (⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k n).comp ⟨x, 0⟩
  by_cases h : E.through = k
  · -- All `k` through strands survive: the top half `s` is replaced by the top half `u` of `E`.
    obtain ⟨u, hu⟩ := TLDiagram.exists_eq_mk_id_glue_of_through_eq h
    refine ⟨Pi.single u (δ ^ E.circles), fun t => ?_⟩
    rw [hmul, TLCat.diagBasis_glue_comp_linearize_map t s hu, End.of_smul,
      Finset.sum_eq_single u (fun v _ hv => by rw [Pi.single_eq_of_ne hv, zero_smul])
        (fun hu' => absurd (Finset.mem_univ u) hu'),
      Pi.single_eq_same, diagCellBasis_apply, cellIndexEquiv_apply, sub_self]
    exact Submodule.zero_mem _
  · -- Fewer through strands survive: the product lies in the lower cells.
    have hlt : E.through < k := (Ne.lt_of_le h (TLDiagram.through_le_bottom E))
    refine ⟨0, fun t => ?_⟩
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
    rw [hmul, image_diagCellBasis]
    exact mem_span_image_of_mem_span R δ n
      (TLCat.diagBasis_glue_comp_linearize_map_mem_span t s hlt)

variable {R δ n} in
/-- The star of the diagram glued from half-diagrams `t` below and `s` above is the diagram glued
from `s` below and `t` above. -/
@[simp]
theorem star_of_diagBasis_glue {k : ℕ} (t s : HalfDiagram n k) :
    star (End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) (t.glue s)) : TLAlg R δ n) =
      End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) (s.glue t)) := by
  rw [← End.of_dagger, TLCat.dagger_diagBasis_glue]

/-- Turning diagrams upside down, as an algebra isomorphism with the opposite algebra. -/
private noncomputable def starOpAlgEquiv : TLAlg R δ n ≃ₐ[R] (TLAlg R δ n)ᵐᵒᵖ :=
  AlgEquiv.ofCommutes starRingEquiv fun r => by
    rw [starRingEquiv_apply, Algebra.algebraMap_eq_smul_one, TLCat.star_smul_end, star_one,
      MulOpposite.op_smul, MulOpposite.op_one, ← Algebra.algebraMap_eq_smul_one]

/-- **The cellular basis of the Temperley–Lieb diagram algebra.** The cells are the
through-strand counts `k ≤ n`, and the basis vector at a cell `k` and half-diagrams `s` and `t`
with `k` defects is the diagram with bottom half `t` and top half `s`. The anti-involution turns
diagrams upside down. -/
noncomputable def cellularBasis :
    CellularBasis R (TLAlg R δ n) fun k : Fin (n + 1) => HalfDiagram n k where
  basis := diagCellBasis R δ n
  antiInvolution := starOpAlgEquiv R δ n
  unop_antiInvolution_basis k s t := by
    simp only [starOpAlgEquiv, AlgEquiv.ofCommutes_apply, starRingEquiv_apply, MulOpposite.unop_op,
      diagCellBasis_apply, cellIndexEquiv_apply]
    exact star_of_diagBasis_glue t s
  exists_mul_basis a k s := by
    obtain ⟨a⟩ := a
    induction a using TLCat.hom_induction with
    | zero => exact ⟨0, fun t => by simp⟩
    | add f g hf hg =>
      obtain ⟨r, hr⟩ := hf
      obtain ⟨r', hr'⟩ := hg
      refine ⟨r + r', fun t => ?_⟩
      convert Submodule.add_mem _ (hr t) (hr' t) using 1
      simp only [End.of_add, add_mul, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel
    | smul c f hf =>
      obtain ⟨r, hr⟩ := hf
      refine ⟨c • r, fun t => ?_⟩
      convert Submodule.smul_mem _ c (hr t) using 1
      simp only [End.of_smul, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub,
        Finset.smul_sum]
    | basis x => exact exists_diagBasis_mul_diagCellBasis R δ n x k s

variable {R δ n}

/-- The basis vector `C_k(s, t)` of the cellular basis is the diagram glued from the half-diagram
`t` below and `s` above. -/
@[simp]
theorem cellularBasis_basis (k : Fin (n + 1)) (s t : HalfDiagram n k) :
    (cellularBasis R δ n).basis ⟨k, s, t⟩ =
      End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) (t.glue s)) := by
  rw [cellularBasis, diagCellBasis_apply, cellIndexEquiv_apply]

/-- The basis vector `C_k(s, t)` of the cellular basis is `t ≫ s†`: the string-surjective diagram
`n → k` with bottom half `t`, followed by the upside-down string-surjective diagram with bottom
half `s`. -/
theorem cellularBasis_basis_eq_comp (k : Fin (n + 1)) (s t : HalfDiagram n k) :
    (cellularBasis R δ n).basis ⟨k, s, t⟩ =
      End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of k) (t.glue (HalfDiagram.id k)) ≫
        dagger (TLCat.diagBasis (TLCat.of n) (TLCat.of k) (s.glue (HalfDiagram.id k)))) := by
  rw [cellularBasis_basis, TLCat.dagger_diagBasis_glue,
    TLCat.diagBasis_glue_id_comp_diagBasis_id_glue]

/-- The anti-involution of the cellular basis is the star of the diagram algebra, turning
diagrams upside down. -/
@[simp]
theorem cellularBasis_antiInvolution_apply (x : TLAlg R δ n) :
    (cellularBasis R δ n).antiInvolution x = MulOpposite.op (star x) :=
  (rfl)

/-- The basis vectors of the cells below `k` span the diagrams with fewer than `k` through
strands. -/
theorem lowerSpan_cellularBasis (k : Fin (n + 1)) :
    (cellularBasis R δ n).lowerSpan k =
      Submodule.span R ((fun x => End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x)) ''
        {x | (TLDiagram.mk x 0).through < k}) := by
  rw [CellularBasis.lowerSpan_def, ← image_diagCellBasis]
  -- The basis of `cellularBasis R δ n` is `diagCellBasis R δ n` by definition.
  rfl

/-- Multiplying `C_k(s, t)` on the left by a linearized diagram `D` stacks `D` on top of it. -/
private theorem linearize_map_mul_cellularBasis_basis (D : TLDiagram n n) (k : Fin (n + 1))
    (s t : HalfDiagram n k) :
    (End.of ((TLCat.linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of n ⟶ .of n)) :
        TLAlg R δ n) *
        (cellularBasis R δ n).basis ⟨k, s, t⟩ =
      End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) (t.glue s) ≫
        (TLCat.linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of n ⟶ .of n)) := by
  rw [cellularBasis_basis, ← End.of_comp]

/-- **The cellular axiom for a diagram keeping the through strands.** If the reflection `s†` of
the half-diagram `s` followed by the diagram `D` is `δ ^ e` times the reflection of the
half-diagram `u`, then `D * C_k(s, t) = δ ^ e • C_k(u, t)` for every `t`. -/
theorem linearize_map_mul_cellularBasis_basis_of_comp_eq {k : Fin (n + 1)}
    {s u : HalfDiagram n k} {D : TLDiagram n n} {e : ℕ}
    (h : (⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k n).comp D =
      ⟨(HalfDiagram.id k).glue u, e⟩) (t : HalfDiagram n k) :
    (End.of ((TLCat.linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of n ⟶ .of n)) :
        TLAlg R δ n) *
        (cellularBasis R δ n).basis ⟨k, s, t⟩ =
      δ ^ e • (cellularBasis R δ n).basis ⟨k, u, t⟩ := by
  rw [linearize_map_mul_cellularBasis_basis, TLCat.diagBasis_glue_comp_linearize_map t s h,
    End.of_smul, cellularBasis_basis]

/-- **The cellular axiom for a diagram cutting through strands.** If the reflection `s†` of the
half-diagram `s` followed by the diagram `D` has fewer than `k` through strands, then
`D * C_k(s, t)` lies in the span of the cells below `k`, for every `t`. -/
theorem linearize_map_mul_cellularBasis_basis_mem_lowerSpan {k : Fin (n + 1)}
    {s : HalfDiagram n k} {D : TLDiagram n n}
    (h : ((⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k n).comp D).through < k)
    (t : HalfDiagram n k) :
    (End.of ((TLCat.linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of n ⟶ .of n)) :
        TLAlg R δ n) *
        (cellularBasis R δ n).basis ⟨k, s, t⟩ ∈ (cellularBasis R δ n).lowerSpan k := by
  rw [linearize_map_mul_cellularBasis_basis, lowerSpan_cellularBasis]
  exact mem_span_image_of_mem_span R δ n (TLCat.diagBasis_glue_comp_linearize_map_mem_span t s h)

/-- The cell representation of a diagram `D` keeping the through strands: if `s†` followed by `D`
is `δ ^ e` times `u†`, then the column of `s` has the single entry `δ ^ e`, in the row of `u`. -/
theorem cellRep_cellularBasis_of_comp_eq {k : Fin (n + 1)} {s u : HalfDiagram n k}
    {D : TLDiagram n n} {e : ℕ}
    (h : (⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k n).comp D =
      ⟨(HalfDiagram.id k).glue u, e⟩) (v : HalfDiagram n k) :
    (cellularBasis R δ n).cellRep k
        (End.of ((TLCat.linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of n ⟶ .of n)) :
          TLAlg R δ n) v s =
      if v = u then δ ^ e else 0 := by
  rw [CellularBasis.cellRep_apply, linearize_map_mul_cellularBasis_basis_of_comp_eq h, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases hv : v = u
  · simp [hv]
  · simp [hv, Ne.symm hv]

/-- The cell representation of a diagram `D` cutting through strands: if `s†` followed by `D` has
fewer than `k` through strands, then the column of `s` vanishes. -/
theorem cellRep_cellularBasis_of_through_lt {k : Fin (n + 1)} {s : HalfDiagram n k}
    {D : TLDiagram n n}
    (h : ((⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k n).comp D).through < k)
    (v : HalfDiagram n k) :
    (cellularBasis R δ n).cellRep k
        (End.of ((TLCat.linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of n ⟶ .of n)) :
          TLAlg R δ n) v s =
      0 := by
  rw [CellularBasis.cellRep_apply]
  exact (cellularBasis R δ n).mem_lowerSpan_iff.1
    (linearize_map_mul_cellularBasis_basis_mem_lowerSpan h s) _ (lt_irrefl k)

/-- **The action on the cell module, keeping the through strands.** On the cell module of `k`,
whose standard basis is indexed by the half-diagrams with `k` defects, a diagram `D` sends the
half-diagram `s` to `δ ^ e` times `u` when `s†` followed by `D` is `δ ^ e` times `u†`. Read on
half-diagrams as string-surjective diagrams `n → k`, this is `u = D† ≫ s` up to the circles: the
algebra acts through precomposition with the vertical reflection. -/
theorem linearize_map_smul_cellBasis_of_comp_eq {k : Fin (n + 1)} {s u : HalfDiagram n k}
    {D : TLDiagram n n} {e : ℕ}
    (h : (⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k n).comp D =
      ⟨(HalfDiagram.id k).glue u, e⟩) :
    (End.of ((TLCat.linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of n ⟶ .of n)) :
        TLAlg R δ n) •
        (cellularBasis R δ n).cellBasis k s =
      δ ^ e • (cellularBasis R δ n).cellBasis k u := by
  apply ((cellularBasis R δ n).cellModuleEquiv k).injective
  ext v
  rw [CellularBasis.cellModuleEquiv_smul, CellularBasis.cellModuleEquiv_cellBasis,
    Matrix.mulVec_single_one, map_smul, CellularBasis.cellModuleEquiv_cellBasis]
  simp [cellRep_cellularBasis_of_comp_eq h, Pi.single_apply]

/-- **The action on the cell module, cutting through strands.** A diagram `D` kills the standard
basis vector of the half-diagram `s` in the cell module of `k` when `s†` followed by `D` has fewer
than `k` through strands. -/
theorem linearize_map_smul_cellBasis_of_through_lt {k : Fin (n + 1)} {s : HalfDiagram n k}
    {D : TLDiagram n n}
    (h : ((⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k n).comp D).through < k) :
    (End.of ((TLCat.linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of n ⟶ .of n)) :
        TLAlg R δ n) •
        (cellularBasis R δ n).cellBasis k s = 0 := by
  apply ((cellularBasis R δ n).cellModuleEquiv k).injective
  ext v
  rw [CellularBasis.cellModuleEquiv_smul, CellularBasis.cellModuleEquiv_cellBasis,
    Matrix.mulVec_single_one, map_zero, Matrix.col_apply,
    cellRep_cellularBasis_of_through_lt h, Pi.zero_apply]

variable (R δ n) in
/-- The cell module of the cell `k` of the Temperley–Lieb diagram algebra is free of rank the
number `halfCount n k` of half-diagrams on `n` points with `k` defects. -/
theorem finrank_cellModule_cellularBasis [StrongRankCondition R] (k : Fin (n + 1)) :
    Module.finrank R ((cellularBasis R δ n).CellModule k) = halfCount n k :=
  ((cellularBasis R δ n).finrank_cellModule k).trans (card_halfDiagram n k)

/-- **The cell form of half-diagrams.** The entry of the Gram matrix of the cell `k` at the
half-diagrams `t` and `u` is `δ ^ e` when the closure `u† ≫ t : k → k`, the reflection of `u`
followed by `t`, keeps all `k` through strands and closes `e` circles, and `0` when it has fewer
through strands. -/
theorem gramMatrix_cellularBasis (k : Fin (n + 1)) (t u : HalfDiagram n k) :
    (cellularBasis R δ n).gramMatrix k t u =
      if ((⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp
          ⟨t.glue (HalfDiagram.id k), 0⟩).through = k then
        δ ^ ((⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp
          ⟨t.glue (HalfDiagram.id k), 0⟩).circles
      else 0 := by
  set M := (⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp ⟨t.glue (HalfDiagram.id k), 0⟩
  -- `C_k(t, t) * C_k(u, u) ≡ φ(t, u) • C_k(t, u)` modulo the lower cells.
  have hgram := (cellularBasis R δ n).basis_mul_basis_sub_mem k t t u u
  rw [cellularBasis_basis k t t, TLCat.diagBasis_eq_linearize_map] at hgram
  -- The reflection of `u` followed by the glued diagram of `t` factors through the closure `M`.
  have hfac : (⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp ⟨t.glue t, 0⟩ =
      M.comp ⟨(HalfDiagram.id k).glue t, 0⟩ := by
    rw [← TLDiagram.mk_glue_id_comp_mk_id_glue_zero t t, TLDiagram.comp_assoc]
  split_ifs with h
  · -- All through strands survive: `M` is `δ ^ e` times the identity.
    have hM : M = ⟨(HalfDiagram.id k).glue (HalfDiagram.id k), M.circles⟩ := by
      rw [HalfDiagram.id_glue_id]
      exact TLDiagram.eq_mk_nested_of_through_eq h
    have hcomp : (⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp ⟨t.glue t, 0⟩ =
        ⟨(HalfDiagram.id k).glue t, M.circles⟩ := by
      rw [hfac, hM, TLDiagram.mk_glue_id_comp_mk_id_glue, add_zero]
    rw [linearize_map_mul_cellularBasis_basis_of_comp_eq hcomp, ← sub_smul] at hgram
    have hrepr := (cellularBasis R δ n).mem_lowerSpan_iff.1 hgram ⟨k, t, u⟩ (lt_irrefl k)
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_eq_same,
      sub_eq_zero] at hrepr
    exact hrepr.symm
  · -- Fewer through strands survive: the product lies in the lower cells.
    have hlt : ((⟨(HalfDiagram.id k).glue u, 0⟩ : TLDiagram k n).comp ⟨t.glue t, 0⟩).through <
        k := by
      rw [hfac]
      exact (TLDiagram.through_comp_le_left _ _).trans_lt
        (Ne.lt_of_le h (TLDiagram.through_le_bottom M))
    have hsmul := Submodule.sub_mem _ (linearize_map_mul_cellularBasis_basis_mem_lowerSpan hlt u)
      hgram
    rw [sub_sub_cancel] at hsmul
    have hrepr := (cellularBasis R δ n).mem_lowerSpan_iff.1 hsmul ⟨k, t, u⟩ (lt_irrefl k)
    rwa [map_smul, Module.Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_eq_same]
      at hrepr

end TLAlg

end TauCeti
