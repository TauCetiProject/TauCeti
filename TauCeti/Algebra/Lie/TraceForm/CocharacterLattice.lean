/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Normalizer
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.TraceForm
import TauCeti.Algebra.Lie.Faithful
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.Algebra.Lie.Subalgebra.Cartan.Basic
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.LinearAlgebra.Eigenspace.IntCast
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer
import TauCeti.LinearAlgebra.Trace.Exchange

/-!
# The cocharacter lattice of a split reductive Lie algebra and its trace forms

Let `T` be a maximal torus of a connected reductive group over an algebraically closed field `k` of
characteristic zero, and let `L` be the Lie algebra of the group. The derivatives at `1` of the
cocharacters of `T` form a lattice in `L`, whose elements have integer eigenvalues on every
representation of the group. This file abstracts the properties of this lattice in the structure
`TauCeti.IsCocharacterLattice` and studies the trace form `B x y = tr (x y)` of a
finite-dimensional faithful representation `V` of `L` on which the lattice acts with integer
eigenvalues. Here an endomorphism *has integer eigenvalues* if it is diagonalizable and all its
eigenvalues are integers, that is, if its eigenspaces at the integers span the space.

* `B` is positive definite on the lattice, because `B x x` is a sum of squares of integers. It
  follows that `B` is nondegenerate on the span of the lattice, and on `L`.
* Let `U` be a subalgebra of `L` which is normalized by the lattice and satisfies `U = N(U)^⊥`, such
  as the subalgebras of
  `LinearMap.BilinForm.Nondegenerate.exists_le_mem_iff_forall_mem_normalizer`. A positive multiple
  of the character `x ↦ tr (ad x | U)` of the normalizer `N(U)` is represented by an element `x₀` of
  the lattice, that is, `B x₀ x = N tr (ad x | U)`. For a parabolic subalgebra `N(U)` this is the
  sum of the positive roots which do not belong to its Levi subalgebra.
* The eigenvalues of `ad x₀` on `U` are positive. Let `e ∈ U` be a root vector, with `sl₂` triple
  `(h, e, f)`. Then `f ∉ U`, and `sl₂` theory shows that `tr (ad h | U)` is a positive integer. So
  `B x₀ h > 0`, and this has the sign of the eigenvalue of `ad x₀` on `e`.
* The construction of `x₀` is canonical up to elements of `U`: an automorphism `φ` of `L` which
  preserves `U` and is implemented by an automorphism `g` of `V` satisfies `φ x₀ - x₀ ∈ U`. As `U`
  has positive degree for `ad x₀`, it follows that `g` preserves the filtration of `V` by the
  eigenvalues of `x₀`.

In terms of the group, the last statement says that all elements normalizing `U` lie in one
parabolic subgroup, the one attached to the cocharacter `x₀`, whose unipotent radical contains `U`.

## Main definitions

* `TauCeti.IsCocharacterLattice`: the abstract properties of the lattice of cocharacters.

## Main results

* `TauCeti.IsCocharacterLattice.map`: transport along an isomorphism of Lie algebras.
* `TauCeti.eq_zero_of_mem_span_range_of_forall_traceForm_eq_zero`: the trace form is nondegenerate
  on the span of the lattice.
* `Function.Injective.free_and_finite_of_iSup_eigenspace_toEnd_eq_top`: a group embedded in `L`
  which acts on `V` with integer eigenvalues is free of finite rank.
* `Function.Injective.exists_forall_traceForm_eq_natCast_mul`: every integral character of such a
  group has a positive multiple represented by an element of the group.
* `TauCeti.IsCocharacterLattice.nondegenerate_traceForm`: the trace form is nondegenerate on `L`.
* `TauCeti.IsCocharacterLattice.exists_le_iSup_eigenspace_forall_mem`: the grading element of a
  nilpotently acting subalgebra.

## References

* A. Borel, J. Tits, *Éléments unipotents et sous-groupes paraboliques de groupes réductifs. I*,
  Invent. Math. 12 (1971), 95–104, for the parabolic subgroup attached to a unipotent subgroup. The
  argument here, through the trace form, is specific to characteristic zero.
* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VIII, §§3, 10.
-/

public section

open LieAlgebra LieModule Module

namespace TauCeti

/-- An additive map `d : Y → L` from an abelian group to a Lie algebra over a field `k` is a
*cocharacter lattice* of `L` if it has the properties of the map that sends a cocharacter of a split
maximal torus of a reductive group to its derivative at `1`:

* it is injective, the elements `d y` commute, and `ad (d y)` is diagonalizable with integer
  eigenvalues, that is, its eigenspaces at the integers span `L`;
* an element of `L` commuting with all `d y` lies in the `k`-span of the image of `d`, so that this
  span is a Cartan subalgebra;
* each nonzero joint eigenvector `e` of the operators `ad (d y)`, not killed by all of them, belongs
  to an `sl₂` triple `(h, e, f)` with `h` in the span of the image of `d`. -/
structure IsCocharacterLattice (k : Type*) {L Y : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup Y] (d : Y →+ L) : Prop where
  /-- The map `d` is injective. -/
  injective : Function.Injective d
  /-- The elements in the image of `d` commute. -/
  lie_eq_zero (y y' : Y) : ⁅d y, d y'⁆ = 0
  /-- The adjoint action of `d y` is diagonalizable with integer eigenvalues. -/
  iSup_eigenspace_ad (y : Y) : ⨆ n : ℤ, (ad k L (d y)).eigenspace (n : k) = ⊤
  /-- The span of the image of `d` is its own centralizer. -/
  mem_span_range {x : L} (hx : ∀ y, ⁅d y, x⁆ = 0) : x ∈ Submodule.span k (Set.range d)
  /-- Each root vector is the raising element of an `sl₂` triple with neutral element in the span
  of the image of `d`. -/
  exists_isSl2Triple {c : Y → k} {e : L} (he : e ≠ 0) (hc : ∀ y, ⁅d y, e⁆ = c y • e)
    (hc₀ : ∃ y, c y ≠ 0) : ∃ h ∈ Submodule.span k (Set.range d), ∃ f, IsSl2Triple h e f

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsCocharacterLattice

variable {k L V Y : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]
  [LieRingModule L V] [LieModule k L V] [AddCommGroup Y] {d : Y →+ L}

/-- An isomorphism of Lie algebras maps a cocharacter lattice to a cocharacter lattice. -/
theorem map (hd : IsCocharacterLattice k d) {L' : Type*} [LieRing L'] [LieAlgebra k L']
    (e : L ≃ₗ⁅k⁆ L') : IsCocharacterLattice k ((e : L →+ L').comp d) where
  injective := e.injective.comp hd.injective
  lie_eq_zero y y' := by simp [← LieEquiv.map_lie, hd.lie_eq_zero]
  iSup_eigenspace_ad y := by
    refine top_le_iff.mp fun x _ ↦ ?_
    refine (iSup_le fun n z hz ↦ ?_ : (⨆ n : ℤ, (ad k L (d y)).eigenspace (n : k)) ≤
      (⨆ n : ℤ, (ad k L' (e (d y))).eigenspace (n : k)).comap (e : L →ₗ[k] L'))
        (hd.iSup_eigenspace_ad y ▸ Submodule.mem_top : e.symm x ∈ _) |> fun h ↦ by simpa using h
    refine Submodule.mem_iSup_of_mem n (End.mem_eigenspace_iff.mpr ?_)
    rw [End.mem_eigenspace_iff, ad_apply] at hz
    simp [← LieEquiv.map_lie, hz]
  mem_span_range {x} hx := by
    have h := hd.mem_span_range (x := e.symm x) fun y ↦ e.injective (by simpa using hx y)
    have h' := Submodule.mem_map_of_mem (f := (e : L →ₗ[k] L')) h
    rw [Submodule.map_span, ← Set.range_comp] at h'
    simpa using h'
  exists_isSl2Triple {c x} hx hc hc₀ := by
    obtain ⟨h, hh, f, t⟩ := hd.exists_isSl2Triple (c := c) (e := e.symm x) (by simpa using hx)
      (fun y ↦ e.injective (by simpa using hc y)) hc₀
    have h' := Submodule.mem_map_of_mem (f := (e : L →ₗ[k] L')) hh
    rw [Submodule.map_span, ← Set.range_comp] at h'
    refine ⟨e h, h', e f, ?_⟩
    simpa using t.map (e : L →ₗ⁅k⁆ L') (by simpa using t.h_ne_zero)

/-- A subspace of `L` stable under a cocharacter lattice is spanned by joint eigenvectors. -/
private theorem le_span_setOf_forall_lie_eq_smul [FiniteDimensional k L]
    (hd : IsCocharacterLattice k d) {W : Submodule k L} (hW : ∀ y, ∀ w ∈ W, ⁅d y, w⁆ ∈ W) :
    W ≤ Submodule.span k {w | w ∈ W ∧ ∃ c : Y → k, ∀ y, ⁅d y, w⁆ = c y • w} := by
  have htop := iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top (fun y ↦ ad k L (d y))
    (fun y y' _ ↦ commute_iff_lie_eq.mpr (by rw [← LieHom.map_lie, hd.lie_eq_zero, map_zero]))
    fun y ↦ top_le_iff.mp (hd.iSup_eigenspace_ad y ▸ iSup_le fun n : ℤ ↦
      le_iSup (ad k L (d y)).eigenspace (n : k))
  have h := W.inf_iSup_iInf_eigenspace (f := fun y ↦ ad k L (d y)) hW fun χ : Y → k ↦ χ
  rw [htop, inf_top_eq] at h
  exact h.le.trans (iSup_le fun χ w hw ↦ Submodule.subset_span ⟨hw.1, χ, fun y ↦
    End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw.2 y)⟩)

variable [FiniteDimensional k V]

/-- If `d y` is diagonalizable with integer eigenvalues on a finite-dimensional faithful
representation, then `B (d y) (d y)` is a natural number, and it vanishes only if `d y = 0`. -/
private theorem exists_natCast_eq_traceForm_self [CharZero k] [IsFaithful k L V]
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) (y : Y) :
    ∃ m : ℕ, (m : k) = traceForm k L V (d y) (d y) ∧ (m = 0 → d y = 0) := by
  by_cases hy : toEnd k L V (d y) = 0
  · rw [toEnd_eq_zero_iff] at hy
    exact ⟨0, by simp [hy], fun _ ↦ hy⟩
  · obtain ⟨m, hm, h⟩ := End.exists_natCast_eq_trace_mul_self (hV y) hy
    exact ⟨m, h.trans (traceForm_apply_apply ..).symm, fun h ↦ absurd (h ▸ Nat.cast_zero) hm⟩

private theorem eq_zero_of_traceForm_self_eq_zero [CharZero k] [IsFaithful k L V]
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) {y : Y}
    (hy : traceForm k L V (d y) (d y) = 0) : d y = 0 := by
  obtain ⟨m, hm, h⟩ := exists_natCast_eq_traceForm_self hV y
  exact h (Nat.cast_eq_zero.mp (hm.trans hy))

/-- The numbers `2 B (d y) (d y')` are integers, by polarization. -/
private theorem exists_intCast_eq_two_mul_traceForm [CharZero k] [IsFaithful k L V]
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) (y y' : Y) :
    ∃ m : ℤ, (m : k) = 2 * traceForm k L V (d y) (d y') := by
  obtain ⟨a, ha, -⟩ := exists_natCast_eq_traceForm_self hV (y + y')
  obtain ⟨b, hb, -⟩ := exists_natCast_eq_traceForm_self hV y
  obtain ⟨c, hc, -⟩ := exists_natCast_eq_traceForm_self hV y'
  refine ⟨a - b - c, ?_⟩
  push_cast
  rw [ha, hb, hc]
  simp only [map_add, LinearMap.add_apply]
  rw [traceForm_comm k L V (d y') (d y)]
  ring

/-- **Finite freeness of a lattice.** Let `V` be a finite-dimensional faithful representation of `L`
in characteristic zero. An abelian group `Y` which embeds in `L`, and whose elements act on `V`
diagonalizably with integer eigenvalues, is free of finite rank. -/
theorem _root_.Function.Injective.free_and_finite_of_iSup_eigenspace_toEnd_eq_top [CharZero k]
    [IsFaithful k L V] (hd : Function.Injective d)
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) :
    Module.Free ℤ Y ∧ Module.Finite ℤ Y := by
  -- The map `y ↦ 2 B (d y) (d yᵢ)` embeds `Y` in a group `ℤ ^ r`, if the elements `d yᵢ` span the
  -- same subspace as the image of `d`.
  have : FiniteDimensional k L := finite_of_isFaithful k L V
  obtain ⟨b, hbd, hbs, hb⟩ := exists_linearIndependent k (Set.range d)
  have : Finite b := hb.finite
  choose y hy using fun i : b ↦ hbd i.property
  choose F hF using exists_intCast_eq_two_mul_traceForm (V := V) hV
  let f : Y →ₗ[ℤ] (b → ℤ) := AddMonoidHom.toIntLinearMap <|
    AddMonoidHom.mk' (fun z i ↦ F z (y i)) fun z z' ↦ funext fun i ↦ by
      apply Int.cast_injective (α := k)
      simp only [Pi.add_apply, Int.cast_add, hF, map_add, LinearMap.add_apply, mul_add]
  have hfF (z : Y) (i : b) : f z i = F z (y i) := by
    rw [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply]
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun z hz ↦ by
    refine hd ((eq_zero_of_traceForm_self_eq_zero hV ?_).trans (map_zero d).symm)
    have hle : Submodule.span k b ≤ LinearMap.ker (traceForm k L V (d z)) := by
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      have h := hF z (y ⟨x, hx⟩)
      rw [← hfF, hz, Pi.zero_apply, Int.cast_zero, hy, eq_comm] at h
      exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    exact hle (hbs ▸ Submodule.subset_span ⟨z, rfl⟩)
  exact ⟨.of_equiv (LinearEquiv.ofInjective f hf).symm, .of_injective f hf⟩

/-- **The Gram matrix of the trace form on the lattice.** Its entries `2 B (d bᵢ) (d bⱼ)` are
integers, and it is nondegenerate, since `B (d y) (d y) ≠ 0` for `y ≠ 0`. -/
private theorem exists_gram [CharZero k] [IsFaithful k L V] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (hd : Function.Injective d)
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) :
    ∃ M : Matrix (Free.ChooseBasisIndex ℤ Y) (Free.ChooseBasisIndex ℤ Y) ℤ, M.det ≠ 0 ∧
      ∀ i j, (M i j : k) = 2 * traceForm k L V (d (Free.chooseBasis ℤ Y i))
        (d (Free.chooseBasis ℤ Y j)) := by
  classical
  let b := Free.chooseBasis ℤ Y
  choose M hM using fun i j ↦ exists_intCast_eq_two_mul_traceForm (V := V) hV (b i) (b j)
  refine ⟨M, fun hdet ↦ ?_, hM⟩
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hy : ∑ i, v i • b i = 0 := by
    refine hd ((eq_zero_of_traceForm_self_eq_zero (V := V) hV ?_).trans (map_zero d).symm)
    have h2 : 2 * traceForm k L V (d (∑ i, v i • b i)) (d (∑ i, v i • b i)) =
        ((∑ j, (Matrix.vecMul v M) j * v j : ℤ) : k) := by
      simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.vecMul,
        dotProduct, Int.cast_sum, Int.cast_mul, hM, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [traceForm_comm k L V (d (b j))]; ring
    rw [hvM] at h2
    simpa using h2
  exact hv (funext fun i ↦ Fintype.linearIndependent_iff.mp b.linearIndependent v hy i)

private theorem eq_zero_of_mem_span_range_of_injective [CharZero k] [IsFaithful k L V]
    (hd : Function.Injective d)
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) {z : L}
    (hz : z ∈ Submodule.span k (Set.range d)) (h : ∀ y, traceForm k L V z (d y) = 0) : z = 0 := by
  classical
  obtain ⟨_, _⟩ := hd.free_and_finite_of_iSup_eigenspace_toEnd_eq_top (V := V) hV
  obtain ⟨M, hM, hMB⟩ := exists_gram (V := V) hd hV
  let b := Free.chooseBasis ℤ Y
  have hz' : z ∈ Submodule.span k (Set.range fun i ↦ d (b i)) := by
    refine Submodule.span_le.mpr ?_ hz
    rintro _ ⟨y, rfl⟩
    rw [← b.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hz'
  have hc : c = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero (M := M.map (Int.cast : ℤ → k)) ?_ (funext fun j ↦ ?_)
    · exact (Int.cast_det M).symm.trans_ne (Int.cast_ne_zero.mpr hM)
    · have := h (b j)
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hMB, Pi.zero_apply]
      rw [← mul_zero (2 : k), ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp [hc]

/-- **The trace form of a finite-dimensional faithful representation is nondegenerate on the span of
the lattice**, in characteristic zero, if the lattice acts diagonalizably with integer eigenvalues.
Only the image of the additive map `d` matters, which need not be injective. -/
theorem _root_.TauCeti.eq_zero_of_mem_span_range_of_forall_traceForm_eq_zero [CharZero k]
    [IsFaithful k L V] (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) {z : L}
    (hz : z ∈ Submodule.span k (Set.range d)) (h : ∀ y, traceForm k L V z (d y) = 0) : z = 0 := by
  -- The statement depends only on the image of the lattice in `L`.
  refine eq_zero_of_mem_span_range_of_injective (V := V) (d := d.range.subtype)
    d.range.subtype_injective ?_
    (by rwa [AddSubgroup.coe_subtype, Subtype.range_coe, AddMonoidHom.coe_range]) ?_
  · rintro ⟨_, y, rfl⟩
    exact hV y
  · rintro ⟨_, y, rfl⟩
    exact h y

/-- **Integral characters are represented by the lattice up to a multiple.** Let `V` be a
finite-dimensional faithful representation of `L`, and let `d` embed an abelian group `Y` in `L`
such that every `d y` is diagonalizable on `V` with integer eigenvalues. Then for every `χ : Y → ℤ`
some positive multiple of `χ` has the form `y ↦ B (d y₀) (d y)`. -/
theorem _root_.Function.Injective.exists_forall_traceForm_eq_natCast_mul [IsFaithful k L V]
    (hd : Function.Injective d)
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) (χ : Y →+ ℤ) :
    ∃ (y₀ : Y) (N : ℕ), 0 < N ∧ ∀ y, traceForm k L V (d y₀) (d y) = N * χ y := by
  classical
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k; swap
  · -- In characteristic `p` the group `Y` is killed by `p`, so `χ = 0`.
    refine ⟨0, 1, one_pos, fun y ↦ ?_⟩
    have hpy : p • y = 0 := hd (by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul, map_zero])
    have hχ : p • χ y = 0 := by rw [← map_nsmul, hpy, map_zero]
    rw [(smul_eq_zero.mp hχ).resolve_left hp.out.ne_zero]
    simp
  obtain ⟨_, _⟩ := hd.free_and_finite_of_iSup_eigenspace_toEnd_eq_top (V := V) hV
  obtain ⟨M, hM, hMB⟩ := exists_gram (V := V) hd hV
  let b := Free.chooseBasis ℤ Y
  let v := Matrix.vecMul (fun i ↦ χ (b i)) (M.det • M.adjugate)
  have hv : Matrix.vecMul v M = fun i ↦ M.det * M.det * χ (b i) := by
    simp only [v]
    rw [Matrix.vecMul_vecMul, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, Matrix.vecMul_smul,
      Matrix.vecMul_one]
    ext i
    rw [Pi.smul_apply, smul_eq_mul]
  refine ⟨∑ i, (2 * v i) • b i, (M.det * M.det).natAbs, by simpa using hM, fun y ↦ ?_⟩
  have hb (j) : traceForm k L V (d (∑ i, (2 * v i) • b i)) (d (b j)) =
      ((M.det * M.det).natAbs : k) * χ (b j) := by
    have := congrArg (Int.cast : ℤ → k) (congrFun hv j)
    rw [← Int.cast_natCast (R := k), Int.natAbs_of_nonneg (mul_self_nonneg _), ← Int.cast_mul,
      ← this]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_zsmul, LinearMap.sum_apply,
      LinearMap.smul_apply, Int.cast_sum, Int.cast_mul, hMB, zsmul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  generalize ∑ i, (2 * v i) • b i = y₀ at hb ⊢
  rw [← b.sum_repr y]
  simp only [map_sum, map_zsmul, hb, Int.cast_sum, Finset.mul_sum, zsmul_eq_mul, smul_eq_mul,
    Int.cast_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Nondegeneracy of the trace form.** Let `L` be a Lie algebra with a cocharacter lattice, and
let `V` be a finite-dimensional faithful representation in characteristic zero, on which the lattice
acts diagonalizably with integer eigenvalues. Then the trace form of `V` is nondegenerate. -/
theorem nondegenerate_traceForm [CharZero k] [IsFaithful k L V] (hd : IsCocharacterLattice k d)
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) :
    (traceForm k L V).Nondegenerate := by
  -- The radical `I` is an ideal. If `I` contains a root vector `e`, with `sl₂` triple `(h, e, f)`,
  -- then it contains the element `h = ⁅e, f⁆` of the span of the lattice, on which the form is
  -- nondegenerate. So `I` is contained in this span, and hence it is zero.
  suffices H : LinearMap.ker (traceForm k L V) = ⊥ by
    have H' (x) (hx : ∀ y, traceForm k L V x y = 0) : x = 0 :=
      LinearMap.ker_eq_bot'.mp H x (LinearMap.ext hx)
    exact ⟨H', fun x hx ↦ H' x fun y ↦ by rw [traceForm_comm]; exact hx y⟩
  have : FiniteDimensional k L := finite_of_isFaithful k L V
  have hzero {x : L} (hx : x ∈ LinearMap.ker (traceForm k L V))
      (hxd : x ∈ Submodule.span k (Set.range d)) : x = 0 :=
    eq_zero_of_mem_span_range_of_forall_traceForm_eq_zero hV hxd fun y ↦ by
      rw [LinearMap.mem_ker.mp hx, LinearMap.zero_apply]
  have hlie {x : L} (hx : x ∈ LinearMap.ker (traceForm k L V)) (y : L) :
      ⁅x, y⁆ ∈ LinearMap.ker (traceForm k L V) :=
    LinearMap.mem_ker.mpr (LinearMap.ext fun z ↦ by
      rw [traceForm_apply_lie_apply, LinearMap.mem_ker.mp hx, LinearMap.zero_apply,
        LinearMap.zero_apply])
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  refine (Submodule.span_le (p := ⊥)).mpr ?_ (hd.le_span_setOf_forall_lie_eq_smul
    (fun y w hw ↦ lie_skew (d y) w ▸ neg_mem (hlie hw (d y))) hx)
  rintro e ⟨he, c, hc⟩
  by_contra he₀
  by_cases hc₀ : ∀ y, c y = 0
  · exact he₀ (hzero he (hd.mem_span_range fun y ↦ by rw [hc, hc₀, zero_smul]))
  · obtain ⟨h, hh, f, t⟩ := hd.exists_isSl2Triple he₀ hc (not_forall.mp hc₀)
    exact t.h_ne_zero (hzero (t.lie_e_f ▸ hlie he f) hh)

/-! ### The grading element of a nilpotently acting subalgebra -/

variable [IsFaithful k L V]

/-- Let `U` be a subalgebra normalized by the lattice. Some positive multiple of the character
`x ↦ tr (ad x | U)` of the normalizer of `U` is represented by an element `d y₀` for the trace
form. -/
private theorem exists_forall_mem_normalizer_traceForm_eq [CharZero k]
    (hd : IsCocharacterLattice k d)
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) {U : LieSubalgebra k L}
    (hUN : ∀ y, d y ∈ U.normalizer) :
    ∃ (y₀ : Y) (N : ℕ), 0 < N ∧ ∀ (x : L) (hx : x ∈ U.normalizer),
      traceForm k L V (d y₀) x = N * LinearMap.trace k U.toSubmodule
        ((toEnd k L L x).restrict fun _ hu ↦ LieSubalgebra.ideal_in_normalizer hx hu) := by
  have : FiniteDimensional k L := finite_of_isFaithful k L V
  let W : LieSubmodule k U.normalizer L :=
    { U.toSubmodule with
      lie_mem := fun {x _} hm ↦ LieSubalgebra.ideal_in_normalizer x.property hm }
  let τ : U.normalizer →ₗ[k] k := LinearMap.trace k W ∘ₗ (toEnd k U.normalizer W : _ →ₗ[k] End k W)
  have hτ (x : U.normalizer) : τ x = LinearMap.trace k U.toSubmodule ((toEnd k L L x).restrict
      fun _ hu ↦ LieSubalgebra.ideal_in_normalizer x.property hu) := by
    -- `W` has the underlying submodule `U.toSubmodule` by construction, so the two traces are taken
    -- on the same space and it suffices to compare the endomorphisms.
    refine congrArg (LinearMap.trace k W) (LinearMap.ext fun u ↦ Subtype.ext ?_)
    rw [LieHom.coe_toLinearMap, toEnd_apply_apply, LieSubmodule.coe_bracket,
      LieSubalgebra.coe_bracket_of_module]
    exact (LinearMap.coe_restrict_apply (f := toEnd k L L x) _ u).symm
  have hτ_lie (x y : U.normalizer) : τ ⁅x, y⁆ = 0 := by
    rw [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie, LinearMap.trace_lie]
  -- On the lattice this trace is an integral character.
  have hint (y : Y) : ∃ m : ℤ, m = τ ⟨d y, hUN y⟩ := by
    rw [hτ]
    exact End.exists_intCast_eq_trace (End.iSup_eigenspace_restrict_eq_top
      (hd.iSup_eigenspace_ad y) fun _ hu ↦ LieSubalgebra.ideal_in_normalizer (hUN y) hu)
  choose χ hχ using hint
  let χ' : Y →+ ℤ := AddMonoidHom.mk' χ fun y y' ↦ by
    apply Int.cast_injective (α := k)
    rw [Int.cast_add, hχ, hχ, hχ, ← map_add]
    exact congrArg τ (Subtype.ext (map_add d y y'))
  obtain ⟨y₀, N, hN, hy₀⟩ := hd.injective.exists_forall_traceForm_eq_natCast_mul (V := V) hV χ'
  refine ⟨y₀, N, hN, fun x hx ↦ ?_⟩
  let F : U.normalizer →ₗ[k] k :=
    (traceForm k L V (d y₀)) ∘ₗ (U.normalizer.incl : U.normalizer →ₗ[k] L) - (N : k) • τ
  have hF (x : U.normalizer) : F x = traceForm k L V (d y₀) x - N * τ x := by
    simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      LieSubalgebra.coe_incl, LinearMap.smul_apply, smul_eq_mul]
  -- It suffices to compare the two sides on joint eigenvectors of the lattice.
  suffices h : U.normalizer.toSubmodule ≤ (LinearMap.ker F).map U.normalizer.toSubmodule.subtype by
    obtain ⟨x', hx', rfl⟩ := h hx
    exact (sub_eq_zero.mp ((hF x').symm.trans hx')).trans (by
      simp only [hτ, Submodule.subtype_apply])
  refine (hd.le_span_setOf_forall_lie_eq_smul fun y w hw ↦
    U.normalizer.lie_mem (hUN y) hw).trans (Submodule.span_le.mpr ?_)
  rintro w ⟨hw, c, hc⟩
  by_cases hc₀ : ∀ y, c y = 0
  · refine Submodule.span_le.mpr ?_ (hd.mem_span_range fun y ↦ by rw [hc, hc₀, zero_smul])
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨d y, hUN y⟩, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hF, ← hχ, sub_eq_zero]; exact hy₀ y, rfl⟩
  · push Not at hc₀
    obtain ⟨y, hy⟩ := hc₀
    refine ⟨⟨w, hw⟩, (smul_eq_zero.mp (?_ : c y • F ⟨w, hw⟩ = 0)).resolve_left hy, rfl⟩
    have h₁ : c y • (⟨w, hw⟩ : U.normalizer) = ⁅(⟨d y, hUN y⟩ : U.normalizer), ⟨w, hw⟩⁆ :=
      Subtype.ext (hc y).symm
    rw [← map_smul, h₁, hF, hτ_lie, LieSubalgebra.coe_bracket, ← traceForm_apply_lie_apply,
      hd.lie_eq_zero, map_zero, LinearMap.zero_apply, mul_zero, sub_zero]

/-- Let `U` be a subalgebra which is normalized by the lattice and orthogonal to it, and suppose
that `d y₀` represents a positive multiple of the character `x ↦ tr (ad x | U)` of the normalizer of
`U`. Then `U` has positive degree for `ad (d y₀)`. -/
private theorem toSubmodule_le_iSup_eigenspace_ad [CharZero k] (hd : IsCocharacterLattice k d)
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) {U : LieSubalgebra k L}
    (hUN : ∀ y, d y ∈ U.normalizer) (hU : ∀ y, ∀ u ∈ U, traceForm k L V u (d y) = 0) {y₀ : Y}
    {N : ℕ} (hN : 0 < N) (hy₀ : ∀ (x : L) (hx : x ∈ U.normalizer),
      traceForm k L V (d y₀) x = N * LinearMap.trace k U.toSubmodule
        ((toEnd k L L x).restrict fun _ hu ↦ LieSubalgebra.ideal_in_normalizer hx hu)) :
    U.toSubmodule ≤ ⨆ (n : ℤ) (_ : 0 < n), (ad k L (d y₀)).eigenspace (n : k) := by
  have : FiniteDimensional k L := finite_of_isFaithful k L V
  refine (hd.le_span_setOf_forall_lie_eq_smul fun y u hu ↦
    LieSubalgebra.ideal_in_normalizer (hUN y) hu).trans (Submodule.span_le.mpr ?_)
  rintro e ⟨heU, c, hc⟩
  rcases eq_or_ne e 0 with rfl | he
  · exact zero_mem _
  have hUT {x : L} (hxU : x ∈ U) (hx : x ∈ Submodule.span k (Set.range d)) : x = 0 :=
    eq_zero_of_mem_span_range_of_forall_traceForm_eq_zero (V := V) hV hx
      fun y ↦ hU y x hxU
  have hc₀ : ∃ y, c y ≠ 0 := by
    by_contra! h
    exact he (hUT heU (hd.mem_span_range fun y ↦ by rw [hc, h, zero_smul]))
  obtain ⟨h, hh, f, t⟩ := hd.exists_isSl2Triple he hc hc₀
  have hhN : h ∈ U.normalizer :=
    (Submodule.span_le (p := U.normalizer.toSubmodule)).mpr (Set.range_subset_iff.mpr hUN) hh
  -- `h` lies in the span of the lattice, so it is not in `U`; hence neither is `f`.
  have hfU : f ∉ U := fun hf ↦ t.h_ne_zero (hUT (t.lie_e_f ▸ U.lie_mem heU hf) hh)
  -- By positivity of the trace of `h` on `U`, the number `B (d y₀) h` is a positive integer.
  obtain ⟨m, hm₀, hτh⟩ := t.isSl2TripleOrZero.exists_natCast_eq_trace_toEnd_h_restrict (K := k)
    (W := U.toSubmodule) (fun u hu ↦ LieSubalgebra.ideal_in_normalizer hhN hu)
    (fun u hu ↦ U.lie_mem heU hu) (j := 2) (v := f)
    (by rw [End.mem_eigenspace_iff, toEnd_apply_apply, t.lie_h_f_nsmul, neg_smul,
      Nat.cast_smul_eq_nsmul]) hfU (by
      rw [pow_two, mul_apply_eq_comp, toEnd_apply_apply, toEnd_apply_apply, t.lie_e_f,
        ← lie_skew, t.lie_h_e_nsmul]
      exact neg_mem (nsmul_mem heU 2))
  have hm : 0 < m := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hm₀)
  -- So is `B h h`.
  obtain ⟨m', -, hBh⟩ := End.exists_natCast_eq_trace_mul_self
    (iSup_eigenspace_toEnd_intCast_eq_top (K := k) (M := V) t)
    ((toEnd_eq_zero_iff k L V).not.mpr t.h_ne_zero)
  replace hBh : traceForm k L V h h = m' := (traceForm_apply_apply ..).trans hBh.symm
  -- The weight `c y₀` of `e` is an integer `n`, and `n * B h h = 2 * B (d y₀) h`.
  have h₁ : traceForm k L V (d y₀) h = N * m := (hy₀ h hhN).trans (by rw [← hτh])
  have h₂ : traceForm k L V (d y₀) h = c y₀ * traceForm k L V e f := by
    rw [← t.lie_e_f, ← traceForm_apply_lie_apply, hc, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h₃ : traceForm k L V h h = 2 * traceForm k L V e f := by
    nth_rw 2 [← t.lie_e_f]
    rw [← traceForm_apply_lie_apply, t.lie_h_e_nsmul, map_nsmul, LinearMap.smul_apply,
      nsmul_eq_mul, Nat.cast_ofNat]
  have hee : e ∈ (ad k L (d y₀)).eigenspace (c y₀) := End.mem_eigenspace_iff.mpr (hc y₀)
  obtain ⟨n, -, hn⟩ := End.exists_ne_bot_and_eq_of_iSup_eq_top (hd.iSup_eigenspace_ad y₀)
    (fun _ ↦ le_rfl) he (hc y₀)
  have h₄ : n * m' = 2 * (N * m) := by
    apply Int.cast_injective (α := k)
    push_cast
    rw [hn, ← h₁, h₂, ← hBh, h₃]
    ring
  have hn₀ : 0 < n := pos_of_mul_pos_left (h₄ ▸ by positivity) (Nat.cast_nonneg m')
  exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn₀ (hn ▸ hee))

/-- **The grading element of a nilpotently acting subalgebra.** Let `L` have a cocharacter lattice
`d : Y → L`, and let `V` be a finite-dimensional faithful representation with trace form `B`, on
which the lattice acts diagonalizably with integer eigenvalues. Let `U` be a subalgebra normalized
by the lattice such that `U = N(U)^⊥`.
Then there is `y₀` in the lattice such that

* `U` is contained in the sum of the eigenspaces of `ad (d y₀)` at the positive integers;
* every automorphism `g` of `V` which implements an automorphism `φ` of `L` with `φ U ⊆ U`
  preserves the filtration of `V` by the sums of the eigenspaces of `d y₀` at the integers
  `m ≥ n`. -/
theorem exists_le_iSup_eigenspace_forall_mem (hd : IsCocharacterLattice k d)
    (hV : ∀ y, ⨆ n : ℤ, (toEnd k L V (d y)).eigenspace (n : k) = ⊤) {U : LieSubalgebra k L}
    (hUN : ∀ y, d y ∈ U.normalizer)
    (hU : ∀ x, x ∈ U ↔ ∀ y ∈ U.normalizer, traceForm k L V x y = 0) :
    ∃ y₀ : Y, U.toSubmodule ≤ ⨆ (n : ℤ) (_ : 0 < n), (ad k L (d y₀)).eigenspace (n : k) ∧
      ∀ (φ : L ≃ₗ⁅k⁆ L) (g : V ≃ₗ[k] V), (∀ x v, ⁅φ x, g v⁆ = g ⁅x, v⁆) → (∀ u ∈ U, φ u ∈ U) →
        ∀ (n : ℤ), ∀ v ∈ ⨆ (m : ℤ) (_ : n ≤ m), (toEnd k L V (d y₀)).eigenspace (m : k),
          g v ∈ ⨆ (m : ℤ) (_ : n ≤ m), (toEnd k L V (d y₀)).eigenspace (m : k) := by
  obtain _ | ⟨p, _, _⟩ := CharP.exists' k; swap
  · simp only [End.iSup_eigenspace_intCast_ge_eq p, hV, Submodule.mem_top, implies_true, and_true]
    refine ⟨0, le_top.trans ((hd.iSup_eigenspace_ad 0).ge.trans ?_)⟩
    simp only [Int.lt_iff_add_one_le, End.iSup_eigenspace_intCast_ge_eq p, le_refl]
  have : FiniteDimensional k L := finite_of_isFaithful k L V
  obtain ⟨y₀, N, hN, hy₀⟩ := hd.exists_forall_mem_normalizer_traceForm_eq hV hUN
  have hpos := hd.toSubmodule_le_iSup_eigenspace_ad hV hUN
    (fun y u hu ↦ (hU u).mp hu _ (hUN y)) hN hy₀
  refine ⟨y₀, hpos, fun φ g hg hφ n ↦ ?_⟩
  have hmap := φ.toLinearEquiv.map_eq_self_of_map_le (S := U.toSubmodule)
    (Submodule.map_le_iff_le_comap.mpr hφ)
  have hNmap := LieSubalgebra.map_normalizer_eq_self_of_forall_mem hφ
  -- The form is invariant under `φ`, and so is the character represented by `d y₀`.
  have hBφ := g.traceForm_apply_apply_of_forall_lie_eq hg
  have hτφ {x : L} (hx : x ∈ U.normalizer) :
      traceForm k L V (d y₀) (φ x) = traceForm k L V (d y₀) x := by
    rw [hy₀ _ (hNmap ▸ (LieSubalgebra.mem_map ..).mpr ⟨x, hx, rfl⟩), hy₀ x hx]
    exact congrArg _ (LinearMap.trace_restrict_eq_of_linearEquiv φ.toLinearEquiv hmap
      (fun u ↦ φ.map_lie x u) _ _)
  -- Hence `φ (d y₀) - d y₀` is orthogonal to the normalizer of `U`, so it lies in `U`.
  have hmem : φ (d y₀) - d y₀ ∈ U := (hU _).mpr fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := (LieSubalgebra.mem_map ..).mp (hNmap.ge hy)
    exact (map_sub (traceForm k L V) _ _ ▸ sub_eq_zero.mpr ((hBφ _ _).trans (hτφ hx).symm))
  refine fun v hv ↦ (iSup₂_le fun m hm w hw ↦ ?_ :
    (⨆ (m : ℤ) (_ : n ≤ m), (toEnd k L V (d y₀)).eigenspace (m : k)) ≤
      (⨆ (m : ℤ) (_ : n ≤ m), (toEnd k L V (d y₀)).eigenspace (m : k)).comap
        (g : V →ₗ[k] V)) hv
  have hgw : ⁅d y₀ + (φ (d y₀) - d y₀), g w⁆ = (m : k) • g w := by
    rw [add_sub_cancel, hg, ← map_smul, ← End.mem_eigenspace_iff.mp hw, toEnd_apply_apply]
  exact (iSup₂_le fun j hj ↦ le_iSup₂_of_le
    (f := fun (m : ℤ) (_ : n ≤ m) ↦ (toEnd k L V (d y₀)).eigenspace (m : k)) j (hm.trans hj) le_rfl)
      (mem_iSup_eigenspace_of_lie_add_eq_smul (hV y₀) (hpos hmem) hgw)

end IsCocharacterLattice

end TauCeti
