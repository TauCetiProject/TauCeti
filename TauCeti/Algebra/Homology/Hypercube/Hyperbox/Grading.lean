/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.Grading
public import TauCeti.Algebra.Homology.Hypercube.Hyperbox

/-!
# Gradings of hyperboxes of chain complexes and of their compression

A hypercube of chain complexes is graded, in the sense of `TauCeti.ChainHypercube.IsGraded`, when
its arrow `D_{S,T}` has degree `(|T| - |S| - 1) • e` for a fixed step `e` in an additive group `Γ`
of degrees: the vertex differentials have degree `-e`, the edge maps preserve the grading, and each
further direction an arrow spans raises its degree by `e`. This file transports that convention to
the hyperboxes of chain complexes of Manolescu and Ozsváth (`TauCeti.ChainHyperbox`) and proves
that compression preserves it, so that the hypercube a hyperbox is compressed into is graded and
the graded transfer of `TauCeti.ChainHypercube.IsGraded.transfer` applies to it.

Write `|v| = ∑ j, v j` for a lattice point `v : ι → ℕ`. A hyperbox `H` with gradings `Cg v` of its
vertex modules is **graded** with step `e` (`TauCeti.ChainHyperbox.IsGraded`) when every arrow
`D_{v,w}` has degree `(|w| - |v| - 1) • e`. The arrows of a hyperbox only join vertices of a common
unit cube, and on the unit cube above `v` the vertex `v + 1_S` has `|v + 1_S| = |v| + |S|`
(`TauCeti.ChainHyperbox.sum_cubeVertex`), so a hyperbox is graded exactly when each of its unit
cubes is a graded hypercube (`TauCeti.ChainHyperbox.isGraded_iff_forall_isGraded_cube`).

**Composites across layers.** A composite of `k + 1` arrows, each crossing one layer in a direction
`i`, from `v` to `w` has degree `(|w| - |v| - (k + 1)) • e`
(`TauCeti.ChainHyperbox.IsGraded.isHomogeneous_compositeArrow`): the degrees `|u'| - |u| - 1` of
the steps add up along the chain, and each of the `k + 1` steps contributes one `-1`.

**Compression.** The compression of `H` along `i`, for `m = d i > 0`, places at its vertex `v` the
vertex of `H` with `i`-th coordinate `v i * m`; give it the grading of that vertex. Within a layer
the compressed arrows are those of `H`, up to the sign `(-1)^(m - 1)`, and join vertices whose
coordinate sums differ by the same amount in the box and in its compression. An arrow from the
layer `0` to the layer `1` of the compression is a composite across the `m` layers of `H`; its
endpoints are `m` apart in direction `i` in the box but only `1` apart in the compression, and the
`m` steps of the composite contribute `-m` to its degree where a single arrow contributes `-1`. The
two discrepancies cancel, so the compression is graded
(`TauCeti.ChainHyperbox.IsGraded.compress`). Iterating, compression along a list of directions
preserves gradings (`TauCeti.ChainHyperbox.IsGraded.compressList`), and the compression of a graded
hyperbox into a hypercube is a graded hypercube (`TauCeti.ChainHyperbox.IsGraded.compression`).
The sign `(-1)^(m - 1)` does not affect homogeneity, but the vertex gradings must then be closed
under negation, which is why the compression results assume a ring of coefficients.

## Main definitions

* `TauCeti.ChainHyperbox.IsGraded`: the arrows `D_{v,w}` of a hyperbox have degree
  `(|w| - |v| - 1) • e`.

## Main results

* `TauCeti.ChainHyperbox.isGraded_iff_forall_isGraded_cube`: a hyperbox is graded exactly when
  its unit cubes are graded hypercubes.
* `TauCeti.ChainHyperbox.IsGraded.isHomogeneous_compositeArrow`: the composites across `k + 1`
  layers have degree `(|w| - |v| - (k + 1)) • e`.
* `TauCeti.ChainHyperbox.IsGraded.compress`, `TauCeti.ChainHyperbox.IsGraded.compressList`: the
  compression of a graded hyperbox along one direction, or along a list of directions, is graded.
* `TauCeti.ChainHyperbox.IsGraded.compression`: the compression of a graded hyperbox into a
  hypercube is a graded hypercube.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317, Section 3 (hyperboxes of chain complexes and their compression) and Section 5
  (the degrees of the arrows of hypercubes of chain complexes).
-/

public section

open Finset

namespace TauCeti.ChainHyperbox

variable {ι R Γ : Type*} [DecidableEq ι] [AddCommGroup Γ]

/-! ### Graded hyperboxes -/

section Semiring

variable [Fintype ι] [Semiring R] {C : (ι → ℕ) → Type*} [∀ v, AddCommMonoid (C v)]
  [∀ v, Module R (C v)] {Cg : ∀ v, Γ → Submodule R (C v)} {e : Γ} {d : ι → ℕ}

variable (Cg e) in
/-- A hyperbox `H` is **graded** by the gradings `Cg v` of its vertex modules, with step `e`, when
every arrow `D_{v,w}` has degree `(|w| - |v| - 1) • e`, where `|v| = ∑ j, v j`. On each unit cube
this is the grading condition `TauCeti.ChainHypercube.IsGraded` of hypercubes
(`TauCeti.ChainHyperbox.isGraded_iff_forall_isGraded_cube`); the arrows between vertices of no
common unit cube vanish and have every degree. -/
def IsGraded (H : ChainHyperbox R C d) : Prop :=
  ∀ v w, (H.arrow v w).IsHomogeneous (Cg v) (Cg w)
    ((((∑ j, w j : ℕ) : ℤ) - (∑ j, v j : ℕ) - 1) • e)

theorem isGraded_iff {H : ChainHyperbox R C d} :
    H.IsGraded Cg e ↔ ∀ v w, (H.arrow v w).IsHomogeneous (Cg v) (Cg w)
      ((((∑ j, w j : ℕ) : ℤ) - (∑ j, v j : ℕ) - 1) • e) :=
  Iff.rfl

/-- **A hyperbox is graded exactly when its unit cubes are graded hypercubes**, the unit cube above
`v` carrying the gradings of the vertices `v + 1_S`. -/
theorem isGraded_iff_forall_isGraded_cube {H : ChainHyperbox R C d} :
    H.IsGraded Cg e ↔ ∀ v, (H.cube v).IsGraded (fun S ↦ Cg (cubeVertex v S)) e := by
  refine ⟨fun hH v ↦ ChainHypercube.isGraded_iff.2 fun S T ↦ ?_, fun hH v w ↦ ?_⟩
  · rw [arrow_cube]
    have h := hH (cubeVertex v S) (cubeVertex v T)
    rwa [sum_cubeVertex, sum_cubeVertex,
      show ((∑ j, v j + #T : ℕ) : ℤ) - (∑ j, v j + #S : ℕ) - 1 = (#T : ℤ) - #S - 1 by
        push_cast; ring] at h
  · by_cases hvw : v ≤ w ∧ w ≤ v + 1
    · obtain ⟨S, rfl⟩ := exists_cubeVertex_eq hvw.1 hvw.2
      have h := ChainHypercube.isGraded_iff.1 (hH v) ∅ S
      rw [arrow_cube, cubeVertex_empty, card_empty] at h
      rwa [sum_cubeVertex,
        show ((∑ j, v j + #S : ℕ) : ℤ) - (∑ j, v j : ℕ) - 1 = (#S : ℤ) - (0 : ℕ) - 1 by
          push_cast; ring]
    · rw [H.arrow_eq_zero fun h ↦ hvw ⟨h.1, h.2.1⟩]
      exact LinearMap.isHomogeneous_zero _ _ _

namespace IsGraded

variable {H : ChainHyperbox R C d}

/-- The unit cube of a graded hyperbox above a vertex `v` is a graded hypercube. -/
theorem cube (hH : H.IsGraded Cg e) (v : ι → ℕ) :
    (H.cube v).IsGraded (fun S ↦ Cg (cubeVertex v S)) e :=
  isGraded_iff_forall_isGraded_cube.1 hH v

/-- The vertex differentials of a graded hyperbox have degree `-e`. -/
theorem isHomogeneous_arrow_self (hH : H.IsGraded Cg e) (v : ι → ℕ) :
    (H.arrow v v).IsHomogeneous (Cg v) (Cg v) (-e) := by
  simpa using hH v v

/-- The arrows of a graded hyperbox crossing one layer in a direction `i` have the degree
`(|w| - |v| - 1) • e` of the arrows. -/
theorem isHomogeneous_crossingArrow (hH : H.IsGraded Cg e) (i : ι) (v w : ι → ℕ) :
    (H.crossingArrow i v w).IsHomogeneous (Cg v) (Cg w)
      ((((∑ j, w j : ℕ) : ℤ) - (∑ j, v j : ℕ) - 1) • e) := by
  by_cases h : w i = v i + 1
  · rw [H.crossingArrow_eq_arrow h]
    exact hH v w
  · rw [H.crossingArrow_eq_zero_of_ne h]
    exact LinearMap.isHomogeneous_zero _ _ _

/-- **The composites across `k + 1` layers of a graded hyperbox have degree
`(|w| - |v| - (k + 1)) • e`**: each of the `k + 1` arrows of a composite lowers the degree by `e`
more than the coordinate sum it adds. -/
theorem isHomogeneous_compositeArrow (hH : H.IsGraded Cg e) (i : ι) (k : ℕ) (v w : ι → ℕ) :
    (H.compositeArrow i k v w).IsHomogeneous (Cg v) (Cg w)
      ((((∑ j, w j : ℕ) : ℤ) - (∑ j, v j : ℕ) - (k + 1)) • e) := by
  induction k generalizing w with
  | zero => simpa using hH.isHomogeneous_crossingArrow i v w
  | succ k ih =>
    refine LinearMap.isHomogeneous_def.2 fun p x hx ↦ ?_
    rw [compositeArrow_succ, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun u _ ↦ ?_
    have h := ((hH.isHomogeneous_crossingArrow i u w).comp (ih u)).map_mem hx
    rwa [← add_smul, show ((∑ j, u j : ℕ) : ℤ) - (∑ j, v j : ℕ) - (k + 1) +
      (((∑ j, w j : ℕ) : ℤ) - (∑ j, u j : ℕ) - 1) =
        ((∑ j, w j : ℕ) : ℤ) - (∑ j, v j : ℕ) - ((k + 1 : ℕ) + 1) by push_cast; ring] at h

end IsGraded

end Semiring

/-! ### Compression of graded hyperboxes -/

section Ring

variable [Fintype ι] [Ring R] {C : (ι → ℕ) → Type*} [∀ v, AddCommGroup (C v)]
  [∀ v, Module R (C v)] {Cg : ∀ v, Γ → Submodule R (C v)} {e : Γ} {d : ι → ℕ}
  {H : ChainHyperbox R C d}

namespace IsGraded

/-- **The compression of a graded hyperbox along a direction `i` is graded**, its vertex `v`
carrying the grading of the vertex of `H` with `i`-th coordinate `v i * d i`. -/
theorem compress (hH : H.IsGraded Cg e) {i : ι} (hi : 0 < d i) :
    (H.compress i hi).IsGraded (fun v ↦ Cg (Function.update v i (v i * d i))) e := by
  refine isGraded_iff.2 fun v w ↦ ?_
  by_cases hstep : v ≤ w ∧ w ≤ v + 1 ∧ w ≤ Function.update d i 1
  · have hvw : v i ≤ w i := hstep.1 i
    have hw₁ : w i ≤ 1 := by simpa using hstep.2.2 i
    -- Replacing the coordinate `u i` of a lattice point by `a` changes its coordinate sum by
    -- `a - u i`.
    have key (u : ι → ℕ) (a : ℕ) : ∑ j, Function.update u i a j + u i = ∑ j, u j + a := by
      rw [sum_update_of_mem (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
        sdiff_singleton_eq_erase]
      omega
    have hv := key v (v i * d i)
    have hw := key w (w i * d i)
    rcases (show w i = 0 ∨ v i = 1 ∨ (v i = 0 ∧ w i = 1) by omega) with h | h | ⟨h₀, h₁⟩
    · -- Within the layer `0`, the arrows are those of `H`.
      rw [H.arrow_compress_of_eq_zero hi h]
      have hv₀ : v i * d i = 0 := by simp [show v i = 0 by omega]
      have hw₀ : w i * d i = 0 := by simp [h]
      convert hH _ _ using 3
      omega
    · -- Within the layer `1`, the arrows are those of `H` with a sign.
      rw [H.arrow_compress_of_eq_one hi h]
      have hv₁ : v i * d i = d i := by simp [h]
      have hw₁ : w i * d i = d i := by simp [show w i = 1 by omega]
      refine LinearMap.isHomogeneous_def.2 fun p x hx ↦ ?_
      rw [LinearMap.smul_apply]
      refine zsmul_mem ?_ _
      convert (hH _ _).map_mem hx using 4
      omega
    · -- From the layer `0` to the layer `1`, the arrows are composites across all layers of `H`.
      rw [H.arrow_compress_of_eq_zero_of_eq_one hi hstep.2.1 h₀ h₁]
      have hv₀ : v i * d i = 0 := by simp [h₀]
      have hw₁ : w i * d i = d i := by simp [h₁]
      convert hH.isHomogeneous_compositeArrow i (d i - 1) _ _ using 2
      omega
  · rw [(H.compress i hi).arrow_eq_zero hstep]
    exact LinearMap.isHomogeneous_zero _ _ _

/-- **The compression of a graded hyperbox along the directions of a list `l` is graded**, its
vertex `v` carrying the grading of the vertex `stretchList l d v` of `H`. -/
theorem compressList (hH : H.IsGraded Cg e) (l : List ι) (hd : ∀ i ∈ l, 0 < d i) :
    (H.compressList l hd).IsGraded (fun v ↦ Cg (stretchList l d v)) e := by
  induction l generalizing C d with
  | nil =>
    rw [compressList_nil]
    exact hH
  | cons i l ih =>
    have hi := hd i List.mem_cons_self
    have hd' : ∀ j ∈ l, 0 < Function.update d i 1 j := fun j hj ↦ by
      rw [Function.update_apply]
      split_ifs
      exacts [Nat.one_pos, hd j (List.mem_cons_of_mem i hj)]
    rw [compressList_cons H i l hd hi hd']
    exact ih (hH.compress hi) hd'

/-- **The compression of a graded hyperbox into a hypercube is a graded hypercube**, its vertex at
`S` carrying the grading of the vertex `stretchList l d (cubeVertex 0 S)` of `H`, which is the
corner of the box with the coordinates `d j` for `j ∈ S` and `0` for `j ∉ S` when `l` lists every
direction. So the graded transfer `TauCeti.ChainHypercube.IsGraded.transfer` applies to it. -/
theorem compression (hH : H.IsGraded Cg e) (l : List ι) (hd : ∀ i ∈ l, 0 < d i) :
    (H.compression l hd).IsGraded (fun S ↦ Cg (stretchList l d (cubeVertex 0 S))) e :=
  ChainHypercube.isGraded_iff.2 fun S T ↦ by
    rw [arrow_compression, ← arrow_cube]
    exact ChainHypercube.isGraded_iff.1 ((hH.compressList l hd).cube 0) S T

end IsGraded

end Ring

end TauCeti.ChainHyperbox
