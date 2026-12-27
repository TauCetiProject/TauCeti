/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.FreeMagma
public import TauCeti.Algebra.Lie.Filtration.Basic
public import TauCeti.Algebra.Lie.Presentation.Basic
public import TauCeti.Algebra.Lie.Subalgebra.LieSpan
import Mathlib.Algebra.Lie.Matrix
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Lie trees and their evaluation in a Lie algebra

A **Lie tree** over an alphabet `X` is an element of `FreeMagma X`: its leaves are letters of `X`,
counted by `FreeMagma.length` and listed in evaluation order by `FreeMagma.leaves`, with depth
`FreeMagma.depth`. For `v : X → L` into a bracketed type, `TauCeti.lieTreeEval v t` replaces each
leaf `x` by `v x` and each product by `⁅·, ·⁆`. For additive weights `w : X → M`,
`TauCeti.treeWeight w t` sums the leaf weights of `t`.

## Main definitions and results

* `TauCeti.lieTreeEval` and `TauCeti.treeWeight`: evaluation and additive weight of a Lie tree,
  with `TauCeti.treeWeight_eq_sum_leaves`, `TauCeti.length_le_treeWeight`, and
  `TauCeti.depth_lt_treeWeight`.
* **Functoriality and Lie identities**: `LieHom.map_lieTreeEval`, `TauCeti.lift_lieTreeEval_of`,
  antisymmetry, self-vanishing, Leibniz and Jacobi tree identities, and vanishing on repeated or
  zero leaves.
* **Multilinearity in leaf occurrences**: `TauCeti.leafAt`, `TauCeti.relabelLeaves`, and
  `TauCeti.lieTreeMultilinearMap`, giving `TauCeti.lieTreeEval_smul_fun`,
  `TauCeti.lieTreeEval_finsetSum`, and `TauCeti.lieTreeEval_mem_span_of_forall_mem_span`.
* **Filtrations and nilpotency**: `TauCeti.lieTreeEval_mem_of_bracket_mem`,
  `TauCeti.lieTreeEval_mem_layer`, `TauCeti.lieTreeEval_mem_lowerCentralSeries`, and
  `TauCeti.lieTreeEval_eq_zero_of_lowerCentralSeries_eq_bot`.
* **Right-norming and generation**: `TauCeti.rightNormedTree`,
  `TauCeti.lieTreeEval_mem_span_rightNormedBracket_perm`,
  `LieSubalgebra.coe_lieSpan_range_eq_span_lieTreeEval`, and
  `TauCeti.span_range_lieTreeEval_freeLieAlgebra`.
* **Counting trees**: `TauCeti.prefixCode` and `TauCeti.prefixCode_injective`, giving
  `TauCeti.finite_freeMagma_length_le`, `TauCeti.natCard_freeMagma_length_le_le`,
  `TauCeti.natCard_freeMagma_length_le_le_pow_three_pow`, and
  `TauCeti.natCard_freeMagma_treeWeight_le_le`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1--3*, Chapter II, Section 2.
* B. Green, T. Tao, and T. Ziegler, *An inverse theorem for the Gowers U^{s+1}[N]-norm*,
  Ann. of Math. 176 (2012), 1231--1372, Section 6.
-/

public section

namespace TauCeti

/-! ### Evaluation and weight of a Lie tree -/

section EvalAndWeight

variable {L M X Y : Type*}

/-- Evaluation of a Lie tree `t : FreeMagma X` in a bracketed type `L`: each leaf `x` is replaced
by `v x` and each magma product by `⁅·, ·⁆`. -/
def lieTreeEval [Bracket L L] (v : X → L) : FreeMagma X → L
  | .of x => v x
  | .mul a b => ⁅lieTreeEval v a, lieTreeEval v b⁆

/-- Evaluating a single leaf returns its assigned value. -/
@[simp] theorem lieTreeEval_of [Bracket L L] (v : X → L) (x : X) :
    lieTreeEval v (FreeMagma.of x) = v x := (rfl)

/-- Evaluating a product of two trees returns the bracket of their evaluations. -/
@[simp] theorem lieTreeEval_mul [Bracket L L] (v : X → L) (a b : FreeMagma X) :
    lieTreeEval v (a * b) = ⁅lieTreeEval v a, lieTreeEval v b⁆ := (rfl)

/-- Relabelling leaves before evaluation is the same as precomposing the assignment. -/
@[simp] theorem lieTreeEval_map [Bracket L L] (v : Y → L) (f : X → Y) (t : FreeMagma X) :
    lieTreeEval v (FreeMagma.map f t) = lieTreeEval (v ∘ f) t := by
  induction t using FreeMagma.recOnMul with | ih1 _ => rfl | ih2 _ _ iha ihb => simp [iha, ihb]

/-- Substituting subtrees at leaves via `FreeMagma.lift` composes with evaluation. -/
theorem lieTreeEval_lift [Bracket L L] (v : Y → L) (f : X → FreeMagma Y) (t : FreeMagma X) :
    lieTreeEval v (FreeMagma.lift f t) = lieTreeEval (fun x => lieTreeEval v (f x)) t := by
  induction t using FreeMagma.recOnMul with | ih1 _ => rfl | ih2 _ _ iha ihb => simp [iha, ihb]

/-- Evaluation depends only on the values of `v` at the leaves of the tree. -/
theorem lieTreeEval_congr [Bracket L L] {v₁ v₂ : X → L} {t : FreeMagma X}
    (h : ∀ x ∈ t.leaves, v₁ x = v₂ x) : lieTreeEval v₁ t = lieTreeEval v₂ t := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => exact h x (by simp)
  | ih2 a b iha ihb =>
    rw [FreeMagma.leaves_mul] at h
    rw [lieTreeEval_mul, lieTreeEval_mul, iha fun x hx => h x (List.mem_append_left _ hx),
      ihb fun x hx => h x (List.mem_append_right _ hx)]

/-- The additive weight of a Lie tree: the sum of the weights `w x` over its leaves. -/
def treeWeight [Add M] (w : X → M) : FreeMagma X → M
  | .of x => w x
  | .mul a b => treeWeight w a + treeWeight w b

/-- The weight of a single leaf is its assigned weight. -/
@[simp] theorem treeWeight_of [Add M] (w : X → M) (x : X) :
    treeWeight w (FreeMagma.of x) = w x := (rfl)

/-- The weight of a product of two trees is the sum of their weights. -/
@[simp] theorem treeWeight_mul [Add M] (w : X → M) (a b : FreeMagma X) :
    treeWeight w (a * b) = treeWeight w a + treeWeight w b := (rfl)

/-- Relabelling leaves before taking weights is the same as precomposing the weight function. -/
@[simp] theorem treeWeight_map [Add M] (w : Y → M) (f : X → Y) (t : FreeMagma X) :
    treeWeight w (FreeMagma.map f t) = treeWeight (w ∘ f) t := by
  induction t using FreeMagma.recOnMul with | ih1 _ => rfl | ih2 _ _ iha ihb => simp [iha, ihb]

/-- Substituting subtrees at leaves replaces each leaf weight by the weight of its subtree. -/
theorem treeWeight_lift [Add M] (w : Y → M) (f : X → FreeMagma Y) (t : FreeMagma X) :
    treeWeight w (FreeMagma.lift f t) = treeWeight (fun x => treeWeight w (f x)) t := by
  induction t using FreeMagma.recOnMul with | ih1 _ => rfl | ih2 _ _ iha ihb => simp [iha, ihb]

/-- Tree weight depends only on the weights at the leaves of the tree. -/
theorem treeWeight_congr [Add M] {w₁ w₂ : X → M} {t : FreeMagma X}
    (h : ∀ x ∈ t.leaves, w₁ x = w₂ x) : treeWeight w₁ t = treeWeight w₂ t := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => exact h x (by simp)
  | ih2 a b iha ihb =>
    rw [FreeMagma.leaves_mul] at h
    rw [treeWeight_mul, treeWeight_mul, iha fun x hx => h x (List.mem_append_left _ hx),
      ihb fun x hx => h x (List.mem_append_right _ hx)]

/-- Over an additive monoid, the weight of a tree is the sum of the weights of its leaf list. -/
theorem treeWeight_eq_sum_leaves [AddMonoid M] (w : X → M) (t : FreeMagma X) :
    treeWeight w t = (t.leaves.map w).sum := by
  induction t using FreeMagma.recOnMul with | ih1 _ => simp | ih2 _ _ iha ihb => simp [iha, ihb]

/-- Assigning weight `1` to every letter recovers the leaf count `FreeMagma.length`. -/
@[simp] theorem treeWeight_one (t : FreeMagma X) :
    treeWeight (fun _ : X => (1 : ℕ)) t = t.length := by
  induction t using FreeMagma.recOnMul with | ih1 _ => rfl | ih2 _ _ iha ihb => simp [iha, ihb]

/-- Tree weight is monotone in the leaf weights on the leaves of the tree. -/
theorem treeWeight_mono [Preorder M] [Add M] [AddLeftMono M] [AddRightMono M]
    {w₁ w₂ : X → M} {t : FreeMagma X} (h : ∀ x ∈ t.leaves, w₁ x ≤ w₂ x) :
    treeWeight w₁ t ≤ treeWeight w₂ t := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => exact h x (by simp)
  | ih2 a b iha ihb =>
    rw [FreeMagma.leaves_mul] at h
    exact add_le_add (iha fun x hx => h x (List.mem_append_left _ hx))
      (ihb fun x hx => h x (List.mem_append_right _ hx))

/-- **Leaf count bounded by weight**: for positive natural-number leaf weights, a Lie tree has at
most as many leaves as its weight. -/
theorem length_le_treeWeight {w : X → ℕ} {t : FreeMagma X} (hw : ∀ x ∈ t.leaves, 1 ≤ w x) :
    t.length ≤ treeWeight w t := by
  simpa only [treeWeight_one] using treeWeight_mono hw

/-- For positive natural-number leaf weights, the depth is strictly smaller than the weight. -/
theorem depth_lt_treeWeight {w : X → ℕ} {t : FreeMagma X} (hw : ∀ x ∈ t.leaves, 1 ≤ w x) :
    t.depth < treeWeight w t :=
  lt_of_lt_of_le t.depth_lt_length (length_le_treeWeight hw)

end EvalAndWeight

/-! ### Functoriality and Lie identities -/

section LieIdentities

variable {R L L' X : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L']

/-- **Naturality of tree evaluation**: a Lie algebra homomorphism commutes with `lieTreeEval`. -/
theorem _root_.LieHom.map_lieTreeEval (φ : L →ₗ⁅R⁆ L') (v : X → L) (t : FreeMagma X) :
    φ (lieTreeEval v t) = lieTreeEval (φ ∘ v) t := by
  induction t using FreeMagma.recOnMul with | ih1 _ => rfl | ih2 _ _ iha ihb => simp [iha, ihb]

/-- Evaluating a tree in `FreeLieAlgebra R X` and lifting along `v` gives `lieTreeEval v`. -/
@[simp] theorem lift_lieTreeEval_of (v : X → L) (t : FreeMagma X) :
    _root_.FreeLieAlgebra.lift R v (lieTreeEval (_root_.FreeLieAlgebra.of R) t) =
      lieTreeEval v t := by
  rw [LieHom.map_lieTreeEval, _root_.FreeLieAlgebra.of_comp_lift]

omit [CommRing R] [LieAlgebra R L]

/-- Antisymmetry of Lie tree evaluation: swapping the two subtrees negates the value. -/
theorem lieTreeEval_swap (v : X → L) (a b : FreeMagma X) :
    lieTreeEval v (b * a) = -lieTreeEval v (a * b) := (lie_skew _ _).symm

/-- Self-vanishing of Lie tree evaluation: a tree whose two subtrees coincide evaluates to zero. -/
theorem lieTreeEval_mul_self (v : X → L) (a : FreeMagma X) :
    lieTreeEval v (a * a) = 0 := lie_self _

/-- The Leibniz identity for Lie tree evaluation. -/
theorem lieTreeEval_leibniz (v : X → L) (a b c : FreeMagma X) :
    lieTreeEval v (a * (b * c)) = lieTreeEval v ((a * b) * c) + lieTreeEval v (b * (a * c)) :=
  leibniz_lie _ _ _

/-- Right-norming reduction for Lie tree evaluation: moving a bracket from left to right. -/
theorem lieTreeEval_mul_left (v : X → L) (a b c : FreeMagma X) :
    lieTreeEval v ((a * b) * c) = lieTreeEval v (a * (b * c)) - lieTreeEval v (b * (a * c)) :=
  lie_lie _ _ _

/-- The Jacobi identity for Lie tree evaluation. -/
theorem lieTreeEval_jacobi (v : X → L) (a b c : FreeMagma X) :
    lieTreeEval v (a * (b * c)) + lieTreeEval v (b * (c * a)) + lieTreeEval v (c * (a * b)) = 0 :=
  lie_jacobi _ _ _

/-- Any Lie tree with at least two leaves, all assigned the same element, evaluates to zero. -/
theorem lieTreeEval_eq_zero_of_forall_mem_leaves_eq {v : X → L} {t : FreeMagma X} {y : L}
    (ht : 2 ≤ t.length) (hy : ∀ x ∈ t.leaves, v x = y) : lieTreeEval v t = 0 := by
  induction t using FreeMagma.recOnMul with
  | ih1 _ => simp at ht
  | ih2 a b iha ihb =>
    rw [FreeMagma.leaves_mul] at hy
    have ha : ∀ x ∈ a.leaves, v x = y := fun x hx => hy x (List.mem_append_left _ hx)
    have hb : ∀ x ∈ b.leaves, v x = y := fun x hx => hy x (List.mem_append_right _ hx)
    by_cases ha2 : 2 ≤ a.length
    · rw [lieTreeEval_mul, iha ha2 ha, zero_lie]
    · by_cases hb2 : 2 ≤ b.length
      · rw [lieTreeEval_mul, ihb hb2 hb, lie_zero]
      · cases a with
        | of x => cases b with
          | of z => rw [lieTreeEval_mul, lieTreeEval_of, lieTreeEval_of,
              ha x (by simp), hb z (by simp), lie_self]
          | mul b₁ b₂ => have := b₁.length_pos; have := b₂.length_pos; simp at hb2; omega
        | mul a₁ a₂ => have := a₁.length_pos; have := a₂.length_pos; simp at ha2; omega

/-- If any leaf of `t` is assigned zero, then `lieTreeEval v t = 0`. -/
theorem lieTreeEval_eq_zero_of_exists_mem_leaves_eq_zero {v : X → L} {t : FreeMagma X}
    (h : ∃ x ∈ t.leaves, v x = 0) : lieTreeEval v t = 0 := by
  induction t using FreeMagma.recOnMul with
  | ih1 x =>
    obtain ⟨z, hz, hvz⟩ := h
    simp only [FreeMagma.leaves_of, List.mem_singleton] at hz
    simpa [hz] using hvz
  | ih2 a b iha ihb =>
    obtain ⟨z, hz, hvz⟩ := h; rw [FreeMagma.leaves_mul, List.mem_append] at hz
    rcases hz with hza | hzb
    · rw [lieTreeEval_mul, iha ⟨z, hza, hvz⟩, zero_lie]
    · rw [lieTreeEval_mul, ihb ⟨z, hzb, hvz⟩, lie_zero]

end LieIdentities

/-! ### Multilinearity in leaf occurrences -/

section Multilinear

variable {R L X : Type*}

/-- The `i`-th leaf of `t` in evaluation order, indexed by `Fin t.length`. -/
def leafAt (t : FreeMagma X) (i : Fin t.length) : X :=
  t.leaves[i.val]'(t.length_leaves.symm ▸ i.isLt)

/-- Every leaf accessed by `leafAt` belongs to `t.leaves`. -/
theorem leafAt_mem_leaves (t : FreeMagma X) (i : Fin t.length) : leafAt t i ∈ t.leaves :=
  List.getElem_mem _

/-- The unique leaf of a single-leaf tree is its letter. -/
@[simp] theorem leafAt_of (x : X) (i : Fin (FreeMagma.of x).length) :
    leafAt (FreeMagma.of x) i = x := by simp [leafAt]

/-- Indexing into the left factor of a product accesses the left subtree's leaves. -/
@[simp] theorem leafAt_mul_castAdd (a b : FreeMagma X) (i : Fin a.length) :
    leafAt (a * b) (Fin.castAdd b.length i) = leafAt a i := by
  simp only [leafAt, FreeMagma.leaves_mul, Fin.val_castAdd]
  exact List.getElem_append_left (a.length_leaves.symm ▸ i.isLt)

/-- Indexing into the right factor of a product accesses the right subtree's leaves. -/
@[simp] theorem leafAt_mul_natAdd (a b : FreeMagma X) (j : Fin b.length) :
    leafAt (a * b) (Fin.natAdd a.length j) = leafAt b j := by
  simp only [leafAt, FreeMagma.leaves_mul, Fin.val_natAdd]
  rw [List.getElem_append_right (a.length_leaves.symm ▸ Nat.le_add_right _ _)]
  simp [a.length_leaves]

/-- The tree with the same shape as `t` whose leaves are labelled `0, 1, …, t.length - 1` from
left to right. -/
def relabelLeaves : (t : FreeMagma X) → FreeMagma (Fin t.length)
  | .of _ => FreeMagma.of ⟨0, Nat.zero_lt_one⟩
  | .mul a b =>
    FreeMagma.map (Fin.castAdd b.length) (relabelLeaves a) *
      FreeMagma.map (Fin.natAdd a.length) (relabelLeaves b)

/-- Applying `leafAt t` to the leaf-position tree `relabelLeaves t` recovers `t`. -/
@[simp] theorem map_leafAt_relabelLeaves (t : FreeMagma X) :
    FreeMagma.map (leafAt t) (relabelLeaves t) = t := by
  induction t using FreeMagma.recOnMul with
  | ih1 x =>
    change FreeMagma.of (leafAt (FreeMagma.of x) ⟨0, Nat.zero_lt_one⟩) = FreeMagma.of x
    exact congrArg FreeMagma.of (leafAt_of x _)
  | ih2 a b iha ihb =>
    let g : Fin (a.length + b.length) → X := leafAt (a * b)
    have ha : g ∘ Fin.castAdd b.length = leafAt a := funext (leafAt_mul_castAdd a b)
    have hb : g ∘ Fin.natAdd a.length = leafAt b := funext (leafAt_mul_natAdd a b)
    change FreeMagma.map g
      (FreeMagma.map (Fin.castAdd b.length) (relabelLeaves a) *
        FreeMagma.map (Fin.natAdd a.length) (relabelLeaves b)) = a * b
    rw [map_mul, FreeMagma.map_map, FreeMagma.map_map, ha, hb, iha, ihb]

/-- Relabelling leaves preserves the number of leaves. -/
@[simp] theorem length_relabelLeaves (t : FreeMagma X) : (relabelLeaves t).length = t.length := by
  rw [← FreeMagma.length_map (leafAt t), map_leafAt_relabelLeaves]

/-- Evaluating `relabelLeaves t` at `v ∘ leafAt t` recovers `lieTreeEval v t`. -/
@[simp] theorem lieTreeEval_relabelLeaves_comp_leafAt [Bracket L L] (v : X → L) (t : FreeMagma X) :
    lieTreeEval (v ∘ leafAt t) (relabelLeaves t) = lieTreeEval v t := by
  rw [← lieTreeEval_map, map_leafAt_relabelLeaves]

private theorem lieTreeEval_relabelLeaves_mul_apply [Bracket L L] (a b : FreeMagma X)
    (f : Fin (a.length + b.length) → L) :
    lieTreeEval f (relabelLeaves (a * b)) =
      ⁅lieTreeEval (f ∘ Fin.castAdd b.length) (relabelLeaves a),
        lieTreeEval (f ∘ Fin.natAdd a.length) (relabelLeaves b)⁆ := by
  change lieTreeEval f (FreeMagma.map (Fin.castAdd b.length) (relabelLeaves a) *
    FreeMagma.map (Fin.natAdd a.length) (relabelLeaves b)) = _
  simp only [lieTreeEval_mul, lieTreeEval_map]

private theorem lieTreeEval_relabelLeaves_update_add [LieRing L] (t : FreeMagma X)
    (f : Fin t.length → L) (i : Fin t.length) (x y : L) :
    lieTreeEval (Function.update f i (x + y)) (relabelLeaves t) =
      lieTreeEval (Function.update f i x) (relabelLeaves t) +
        lieTreeEval (Function.update f i y) (relabelLeaves t) := by
  induction t using FreeMagma.recOnMul with
  | ih1 _ =>
    dsimp only [FreeMagma.length] at f i ⊢
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [relabelLeaves, Function.update]
  | ih2 a b iha ihb =>
    suffices ∀ (f : Fin (a.length + b.length) → L) (i : Fin (a.length + b.length)),
        lieTreeEval (Function.update f i (x + y)) (relabelLeaves (a * b)) =
          lieTreeEval (Function.update f i x) (relabelLeaves (a * b)) +
            lieTreeEval (Function.update f i y) (relabelLeaves (a * b)) from this f i
    intro f i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lieTreeEval_relabelLeaves_mul_apply,
        Function.update_comp_eq_of_injective f (Fin.castAdd_injective a.length b.length) j,
        fun z => Function.update_comp_eq_of_forall_ne f z fun k => Fin.natAdd_ne_castAdd j k,
        iha, add_lie]
    · simp only [lieTreeEval_relabelLeaves_mul_apply,
        Function.update_comp_eq_of_injective f (Fin.natAdd_injective b.length a.length) j,
        fun z => Function.update_comp_eq_of_forall_ne f z fun k => Fin.castAdd_ne_natAdd k j,
        ihb, lie_add]

private theorem lieTreeEval_relabelLeaves_update_smul [CommRing R] [LieRing L] [LieAlgebra R L]
    (t : FreeMagma X) (f : Fin t.length → L) (i : Fin t.length) (c : R) (x : L) :
    lieTreeEval (Function.update f i (c • x)) (relabelLeaves t) =
      c • lieTreeEval (Function.update f i x) (relabelLeaves t) := by
  induction t using FreeMagma.recOnMul with
  | ih1 _ =>
    dsimp only [FreeMagma.length] at f i ⊢
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [relabelLeaves, Function.update]
  | ih2 a b iha ihb =>
    suffices ∀ (f : Fin (a.length + b.length) → L) (i : Fin (a.length + b.length)),
        lieTreeEval (Function.update f i (c • x)) (relabelLeaves (a * b)) =
          c • lieTreeEval (Function.update f i x) (relabelLeaves (a * b)) from this f i
    intro f i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lieTreeEval_relabelLeaves_mul_apply,
        Function.update_comp_eq_of_injective f (Fin.castAdd_injective a.length b.length) j,
        fun z => Function.update_comp_eq_of_forall_ne f z fun k => Fin.natAdd_ne_castAdd j k,
        iha, smul_lie]
    · simp only [lieTreeEval_relabelLeaves_mul_apply,
        Function.update_comp_eq_of_injective f (Fin.natAdd_injective b.length a.length) j,
        fun z => Function.update_comp_eq_of_forall_ne f z fun k => Fin.castAdd_ne_natAdd k j,
        ihb, lie_smul]

/-- **Multilinearity in the leaf occurrences**: for a fixed tree shape `t`, evaluation at a tuple
of leaf values `f : Fin t.length → L` is an `R`-multilinear map. -/
def lieTreeMultilinearMap (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (t : FreeMagma X) : (Fin t.length → L) →ₘₗ[R] L where
  toFun f := lieTreeEval f (relabelLeaves t)
  map_update_add' := fun f i x y => by convert lieTreeEval_relabelLeaves_update_add t f i x y
  map_update_smul' := fun f i c x => by convert lieTreeEval_relabelLeaves_update_smul t f i c x

/-- Applying `lieTreeMultilinearMap R L t` evaluates `relabelLeaves t` at `f`. -/
@[simp] theorem lieTreeMultilinearMap_apply [CommRing R] [LieRing L] [LieAlgebra R L]
    (t : FreeMagma X) (f : Fin t.length → L) :
    lieTreeMultilinearMap R L t f = lieTreeEval f (relabelLeaves t) := (rfl)

/-- Evaluating `lieTreeMultilinearMap R L t` on `v ∘ leafAt t` recovers `lieTreeEval v t`. -/
theorem lieTreeMultilinearMap_comp_leafAt [CommRing R] [LieRing L] [LieAlgebra R L]
    (v : X → L) (t : FreeMagma X) :
    lieTreeMultilinearMap R L t (v ∘ leafAt t) = lieTreeEval v t :=
  lieTreeEval_relabelLeaves_comp_leafAt v t

/-- Scaling each letter `x` by `c x` multiplies `lieTreeEval v t` by `(t.leaves.map c).prod`. -/
theorem lieTreeEval_smul_fun [CommRing R] [LieRing L] [LieAlgebra R L]
    (c : X → R) (v : X → L) (t : FreeMagma X) :
    lieTreeEval (fun x => c x • v x) t = (t.leaves.map c).prod • lieTreeEval v t := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => simp
  | ih2 a b iha ihb =>
    rw [lieTreeEval_mul, iha, ihb, smul_lie, lie_smul, smul_smul, FreeMagma.leaves_mul,
      List.map_append, List.prod_append, mul_comm, lieTreeEval_mul]

/-- Uniformly scaling `v` by `c` scales `lieTreeEval v t` by `c ^ t.length`. -/
theorem lieTreeEval_smul [CommRing R] [LieRing L] [LieAlgebra R L]
    (c : R) (v : X → L) (t : FreeMagma X) :
    lieTreeEval (c • v) t = c ^ t.length • lieTreeEval v t := by
  rw [Pi.smul_def, lieTreeEval_smul_fun]
  simp only [List.map_const', List.prod_replicate, FreeMagma.length_leaves]

/-- Multilinear expansion of `lieTreeEval` when each leaf value is a finite sum. -/
theorem lieTreeEval_finsetSum [LieRing L] {ι : Type*} (s : X → Finset ι) (g : X → ι → L)
    (t : FreeMagma X) :
    lieTreeEval (fun x => ∑ j ∈ s x, g x j) t =
      ∑ r ∈ Fintype.piFinset (fun i : Fin t.length => s (leafAt t i)),
        lieTreeEval (fun i => g (leafAt t i) (r i)) (relabelLeaves t) := by
  rw [← lieTreeMultilinearMap_comp_leafAt (R := ℤ)]
  exact (lieTreeMultilinearMap ℤ L t).map_sum_finset
    (fun i j => g (leafAt t i) j) (fun i => s (leafAt t i))

/-- **Span expansion by multilinearity**: if each leaf `v x` lies in `Submodule.span R (S x)`, then
`lieTreeEval v t` lies in the `R`-span of evaluations of `relabelLeaves t` at tuples of generators
`f i ∈ S (leafAt t i)`. -/
theorem lieTreeEval_mem_span_of_forall_mem_span [CommRing R] [LieRing L] [LieAlgebra R L]
    {S : X → Set L} {v : X → L} {t : FreeMagma X}
    (hv : ∀ x ∈ t.leaves, v x ∈ Submodule.span R (S x)) :
    lieTreeEval v t ∈ Submodule.span R
      {y | ∃ f : Fin t.length → L,
        (∀ i, f i ∈ S (leafAt t i)) ∧ lieTreeEval f (relabelLeaves t) = y} := by
  rw [← lieTreeMultilinearMap_comp_leafAt (R := R)]
  refine Submodule.span_mono ?_ ((lieTreeMultilinearMap R L t).map_mem_span_image_pi
    (fun i => S (leafAt t i)) fun i => hv _ (leafAt_mem_leaves t i))
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, fun i => hf i trivial, rfl⟩

end Multilinear

/-! ### Filtration and lower central series bounds -/

section Filtration

variable {R L X : Type*}

/-- If the bracket adds weights across a family `ℒ`, then a Lie tree whose leaves lie in
`ℒ (w x)` evaluates into `ℒ (treeWeight w t)`. -/
theorem lieTreeEval_mem_of_bracket_mem [Bracket L L] {M S : Type*} [Add M] [SetLike S L]
    (ℒ : M → S) (hbr : ∀ {α β x y}, x ∈ ℒ α → y ∈ ℒ β → ⁅x, y⁆ ∈ ℒ (α + β))
    {w : X → M} {v : X → L} {t : FreeMagma X} (hv : ∀ x ∈ t.leaves, v x ∈ ℒ (w x)) :
    lieTreeEval v t ∈ ℒ (treeWeight w t) := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => exact hv x (by simp)
  | ih2 a b iha ihb =>
    rw [FreeMagma.leaves_mul] at hv
    exact hbr (iha fun x hx => hv x (List.mem_append_left _ hx))
      (ihb fun x hx => hv x (List.mem_append_right _ hx))

variable [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Filtered evaluation of a Lie tree**: in any `TauCeti.LieFiltration`, if each leaf `x` of `t`
evaluates into `F.layer (w x)`, then `lieTreeEval v t` lies in `F.layer (treeWeight w t)`. -/
theorem lieTreeEval_mem_layer {I : Type*} [Preorder I] [Add I] (F : LieFiltration I R L)
    {w : X → I} {v : X → L} {t : FreeMagma X} (hv : ∀ x ∈ t.leaves, v x ∈ F.layer (w x)) :
    lieTreeEval v t ∈ F.layer (treeWeight w t) :=
  lieTreeEval_mem_of_bracket_mem F.layer F.lie_mem hv

/-- Antitone form of `lieTreeEval_mem_layer`: if `n ≤ treeWeight w t` and every leaf `x` of `t`
lies in `F.layer (w x)`, then `lieTreeEval v t ∈ F.layer n`. -/
theorem lieTreeEval_mem_layer_of_le {I : Type*} [Preorder I] [Add I] (F : LieFiltration I R L)
    {w : X → I} {v : X → L} {t : FreeMagma X} {n : I}
    (hv : ∀ x ∈ t.leaves, v x ∈ F.layer (w x)) (hn : n ≤ treeWeight w t) :
    lieTreeEval v t ∈ F.layer n :=
  F.antitone hn (lieTreeEval_mem_layer F hv)

/-- Any Lie tree with `n` leaves evaluates into the `(n - 1)`-st lower central term. -/
theorem lieTreeEval_mem_lowerCentralSeries (v : X → L) (t : FreeMagma X) :
    lieTreeEval v t ∈ LieModule.lowerCentralSeries R L L (t.length - 1) := by
  have h := lieTreeEval_mem_layer (LieFiltration.lowerCentral R L) (w := fun _ => 1)
    (v := v) (t := t) fun _ _ => by simp
  simpa only [treeWeight_one, LieFiltration.lowerCentral_layer_eq_toSubmodule,
    LieSubmodule.mem_toSubmodule] using h

/-- In a Lie algebra of class at most `s`, every Lie tree with more than `s` leaves vanishes. -/
theorem lieTreeEval_eq_zero_of_lowerCentralSeries_eq_bot {s : ℕ}
    (hs : LieModule.lowerCentralSeries R L L s = ⊥) (v : X → L) {t : FreeMagma X}
    (ht : s < t.length) : lieTreeEval v t = 0 := by
  have hmem := LieModule.antitone_lowerCentralSeries R L L (by omega : s ≤ t.length - 1)
    (lieTreeEval_mem_lowerCentralSeries (R := R) v t)
  rwa [hs, LieSubmodule.mem_bot] at hmem

end Filtration

/-! ### Right-normed trees and generation -/

section RightNormed

variable {R L X : Type*}

/-- The right-normed Lie tree `x₀ * (x₁ * … * (xₙ₋₁ * x)…)` with innermost leaf `x`. -/
def rightNormedTree (x : X) (w : List X) : FreeMagma X :=
  w.foldr (fun y t => FreeMagma.of y * t) (FreeMagma.of x)

/-- The right-normed tree along the empty list is the innermost leaf. -/
@[simp] theorem rightNormedTree_nil (x : X) : rightNormedTree x [] = FreeMagma.of x := (rfl)

/-- Prepending a letter multiplies on the left by that leaf. -/
@[simp] theorem rightNormedTree_cons (x y : X) (w : List X) :
    rightNormedTree x (y :: w) = FreeMagma.of y * rightNormedTree x w := (rfl)

/-- Evaluating `rightNormedTree x w` produces `TauCeti.rightNormedBracket v x w`. -/
@[simp] theorem lieTreeEval_rightNormedTree [LieRing L] (v : X → L) (x : X) (w : List X) :
    lieTreeEval v (rightNormedTree x w) = rightNormedBracket v x w := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

/-- The leaves of `rightNormedTree x w` are `w` followed by `x`. -/
@[simp] theorem leaves_rightNormedTree (x : X) (w : List X) :
    (rightNormedTree x w).leaves = w ++ [x] := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

/-- The number of leaves of `rightNormedTree x w` is `w.length + 1`. -/
@[simp] theorem length_rightNormedTree (x : X) (w : List X) :
    (rightNormedTree x w).length = w.length + 1 := by
  rw [← FreeMagma.length_leaves, leaves_rightNormedTree, List.length_append, List.length_singleton]

/-- Over an additive commutative monoid, the weight of `rightNormedTree x w` is
`((x :: w).map wt).sum`. -/
theorem treeWeight_rightNormedTree {M : Type*} [AddCommMonoid M] (wt : X → M) (x : X)
    (w : List X) : treeWeight wt (rightNormedTree x w) = ((x :: w).map wt).sum := by
  rw [treeWeight_eq_sum_leaves, leaves_rightNormedTree, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, add_comm]
  rfl

private theorem exists_neg_rightNormedBracket [LieRing L] (v : X → L) (x : X) {w : List X}
    (hw : w ≠ []) :
    ∃ (x' : X) (w' : List X),
      (x' :: w').Perm (x :: w) ∧ -rightNormedBracket v x w = rightNormedBracket v x' w' := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    rcases eq_or_ne w [] with rfl | hw'
    · exact ⟨a, [x], List.Perm.swap x a [], by simp [lie_skew]⟩
    · obtain ⟨x', w', hperm, heq⟩ := ih hw'
      exact ⟨x', a :: w',
        (List.Perm.swap a x' w').trans ((hperm.cons a).trans (List.Perm.swap x a w)),
        by simp only [rightNormedBracket_cons, ← lie_neg, heq]⟩

private theorem neg_mem_closure_rightNormedBracket [LieRing L] (v : X → L) {l : List X}
    (hl : 2 ≤ l.length) {y : L}
    (hy : y ∈ AddSubmonoid.closure
      {z | ∃ (x : X) (w : List X), (x :: w).Perm l ∧ rightNormedBracket v x w = z}) :
    -y ∈ AddSubmonoid.closure
      {z | ∃ (x : X) (w : List X), (x :: w).Perm l ∧ rightNormedBracket v x w = z} := by
  refine AddSubmonoid.closure_induction (motive := fun u _ => -u ∈ AddSubmonoid.closure _) ?_
    (by simp) (fun _ _ _ _ h₁ h₂ => by rw [neg_add]; exact add_mem h₁ h₂) hy
  rintro _ ⟨x, w, hperm, rfl⟩
  have hw : w ≠ [] := by intro h; subst h; have := hperm.length_eq; simp at this; omega
  obtain ⟨x', w', hperm', heq⟩ := exists_neg_rightNormedBracket v x hw
  exact AddSubmonoid.subset_closure ⟨x', w', hperm'.trans hperm, heq.symm⟩

private theorem lie_lieTreeEval_rightNormedBracket_step [LieRing L] (v : X → L)
    {b₁ b₂ : FreeMagma X} {l : List X} {x : X} {w : List X}
    (hb₁ : ∀ z u, ⁅lieTreeEval v b₁, rightNormedBracket v z u⁆ ∈ AddSubmonoid.closure
      {y | ∃ z' u', (z' :: u').Perm (b₁.leaves ++ (z :: u)) ∧ rightNormedBracket v z' u' = y})
    (hb₂ : ⁅lieTreeEval v b₂, rightNormedBracket v x w⁆ ∈ AddSubmonoid.closure
      {y | ∃ z u, (z :: u).Perm (b₂.leaves ++ (x :: w)) ∧ rightNormedBracket v z u = y})
    (hperm : (b₁.leaves ++ b₂.leaves).Perm l) :
    ⁅lieTreeEval v b₁, ⁅lieTreeEval v b₂, rightNormedBracket v x w⁆⁆ ∈ AddSubmonoid.closure
      {y | ∃ z u, (z :: u).Perm (l ++ (x :: w)) ∧ rightNormedBracket v z u = y} := by
  refine AddSubmonoid.closure_induction (motive := fun t _ =>
    ⁅lieTreeEval v b₁, t⁆ ∈ AddSubmonoid.closure _) ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ => by rw [lie_add]; exact add_mem h₁ h₂) hb₂
  rintro _ ⟨z, u, hzu, rfl⟩
  refine AddSubmonoid.closure_mono ?_ (hb₁ z u)
  rintro _ ⟨z', u', hzu', rfl⟩
  refine ⟨z', u', hzu'.trans ?_, rfl⟩
  have h1 : (b₁.leaves ++ (z :: u)).Perm (b₁.leaves ++ b₂.leaves ++ (x :: w)) := by
    rw [List.append_assoc]; exact List.Perm.append_left b₁.leaves hzu
  exact h1.trans (List.Perm.append_right (x :: w) hperm)

private theorem lie_lieTreeEval_rightNormedBracket_mem_closure [LieRing L] (v : X → L)
    (a : FreeMagma X) :
    ∀ (x : X) (w : List X),
      ⁅lieTreeEval v a, rightNormedBracket v x w⁆ ∈ AddSubmonoid.closure
        {y | ∃ (z : X) (u : List X),
          (z :: u).Perm (a.leaves ++ (x :: w)) ∧ rightNormedBracket v z u = y} := by
  induction a using FreeMagma.recOnMul with
  | ih1 s =>
    intro x w
    refine AddSubmonoid.subset_closure ⟨x, s :: w, ?_, by simp⟩
    simpa only [FreeMagma.leaves_of, List.singleton_append] using List.Perm.swap s x w
  | ih2 a₁ a₂ ih₁ ih₂ =>
    intro x w; rw [lieTreeEval_mul, lie_lie, sub_eq_add_neg, FreeMagma.leaves_mul]
    have hlen : 2 ≤ ((a₁.leaves ++ a₂.leaves) ++ (x :: w)).length := by
      have := a₁.length_pos; have := a₂.length_pos
      simp only [List.length_append, List.length_cons, FreeMagma.length_leaves]; omega
    exact add_mem (lie_lieTreeEval_rightNormedBracket_step v ih₁ (ih₂ x w) List.Perm.rfl)
      (neg_mem_closure_rightNormedBracket v hlen
        (lie_lieTreeEval_rightNormedBracket_step v ih₂ (ih₁ x w) List.perm_append_comm))

private theorem lieTreeEval_mem_closure_rightNormedBracket_perm [LieRing L] (v : X → L)
    (t : FreeMagma X) :
    lieTreeEval v t ∈ AddSubmonoid.closure
      {y | ∃ (x : X) (w : List X), (x :: w).Perm t.leaves ∧ rightNormedBracket v x w = y} := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => exact AddSubmonoid.subset_closure ⟨x, [], by simp, by simp⟩
  | ih2 a b _ ihb =>
    rw [lieTreeEval_mul]
    refine AddSubmonoid.closure_induction (motive := fun u _ =>
      ⁅lieTreeEval v a, u⁆ ∈ AddSubmonoid.closure _) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [lie_add]; exact add_mem h₁ h₂) ihb
    rintro _ ⟨x, w, hxw, rfl⟩
    refine AddSubmonoid.closure_mono ?_ (lie_lieTreeEval_rightNormedBracket_mem_closure v a x w)
    rintro _ ⟨z, u, hzu, rfl⟩
    exact ⟨z, u, hzu.trans (by rw [FreeMagma.leaves_mul]; exact List.Perm.append_left _ hxw), rfl⟩

/-- **Leaf-preserving right-norming**: the evaluation of every Lie tree `t` lies in the `R`-span of
right-normed brackets whose letter lists are permutations of `t.leaves`. -/
theorem lieTreeEval_mem_span_rightNormedBracket_perm [Semiring R] [LieRing L] [Module R L]
    (v : X → L) (t : FreeMagma X) :
    lieTreeEval v t ∈ Submodule.span R
      {y | ∃ (x : X) (w : List X), (x :: w).Perm t.leaves ∧ rightNormedBracket v x w = y} :=
  AddSubmonoid.closure_induction (motive := fun u _ => u ∈ Submodule.span R _)
    (fun _ hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
    (lieTreeEval_mem_closure_rightNormedBracket_perm v t)

/-- Every Lie tree evaluation lies in the `R`-span of right-normed brackets of the same length. -/
theorem lieTreeEval_mem_span_rightNormedBracket_length [Semiring R] [LieRing L] [Module R L]
    (v : X → L) (t : FreeMagma X) :
    lieTreeEval v t ∈ Submodule.span R
      {y | ∃ (x : X) (w : List X), w.length + 1 = t.length ∧ rightNormedBracket v x w = y} := by
  refine Submodule.span_mono ?_ (lieTreeEval_mem_span_rightNormedBracket_perm (R := R) v t)
  rintro _ ⟨x, w, hperm, rfl⟩
  exact ⟨x, w, by simpa only [List.length_cons, FreeMagma.length_leaves] using hperm.length_eq, rfl⟩

/-- Every Lie tree evaluation lies in the `R`-span of right-normed brackets of the same weight. -/
theorem lieTreeEval_mem_span_rightNormedBracket_weight [Semiring R] [LieRing L] [Module R L]
    {M : Type*} [AddCommMonoid M] (wt : X → M) (v : X → L) (t : FreeMagma X) :
    lieTreeEval v t ∈ Submodule.span R
      {y | ∃ (x : X) (w : List X),
        ((x :: w).map wt).sum = treeWeight wt t ∧ rightNormedBracket v x w = y} := by
  refine Submodule.span_mono ?_ (lieTreeEval_mem_span_rightNormedBracket_perm (R := R) v t)
  rintro _ ⟨x, w, hperm, rfl⟩
  exact ⟨x, w, by rw [treeWeight_eq_sum_leaves]; exact (hperm.map wt).sum_eq, rfl⟩

/-- Evaluations of all Lie trees and right-normed brackets have the same `R`-linear span. -/
theorem span_range_lieTreeEval_eq_span_rightNormedBracket [Semiring R] [LieRing L] [Module R L]
    (v : X → L) :
    Submodule.span R (Set.range (lieTreeEval v)) =
      Submodule.span R (Set.range fun p : X × List X => rightNormedBracket v p.fst p.snd) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    refine Submodule.span_mono ?_ (lieTreeEval_mem_span_rightNormedBracket_perm (R := R) v t)
    rintro _ ⟨x, w, _, rfl⟩
    exact ⟨(x, w), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨x, w⟩, rfl⟩
    exact Submodule.subset_span ⟨rightNormedTree x w, lieTreeEval_rightNormedTree v x w⟩

variable [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every Lie tree evaluation of `v` lies in the Lie subalgebra generated by `Set.range v`. -/
theorem _root_.LieSubalgebra.lieTreeEval_mem_lieSpan (v : X → L) (t : FreeMagma X) :
    lieTreeEval v t ∈ LieSubalgebra.lieSpan R L (Set.range v) := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => exact LieSubalgebra.subset_lieSpan ⟨x, rfl⟩
  | ih2 _ _ iha ihb => exact LieSubalgebra.lie_mem _ iha ihb

/-- **The generated Lie subalgebra is spanned by Lie tree evaluations.** -/
theorem _root_.LieSubalgebra.coe_lieSpan_range_eq_span_lieTreeEval (v : X → L) :
    (LieSubalgebra.lieSpan R L (Set.range v) : Submodule R L) =
      Submodule.span R (Set.range (lieTreeEval v)) := by
  rw [LieSubalgebra.coe_lieSpan_range_eq_span_rightNormedBracket,
    span_range_lieTreeEval_eq_span_rightNormedBracket]

end RightNormed

/-- Evaluations of Lie trees in the canonical generators span `FreeLieAlgebra R X`. -/
theorem span_range_lieTreeEval_freeLieAlgebra (R : Type*) [CommRing R] (X : Type*) :
    Submodule.span R
      (Set.range (lieTreeEval (_root_.FreeLieAlgebra.of R : X → _root_.FreeLieAlgebra R X))) =
      ⊤ := by
  rw [← LieSubalgebra.coe_lieSpan_range_eq_span_lieTreeEval,
    TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top, LieSubalgebra.top_toSubmodule]

/-! ### Counting Lie trees -/

section Counting

variable {X : Type*}

/-- Polish prefix encoding of a Lie tree into `List (Option X)`. -/
def prefixCode : FreeMagma X → List (Option X)
  | .of x => [some x]
  | .mul a b => none :: (prefixCode a ++ prefixCode b)

/-- The prefix code of a single leaf is the singleton `[some x]`. -/
@[simp] theorem prefixCode_of (x : X) : prefixCode (FreeMagma.of x) = [some x] := (rfl)

/-- The prefix code of a product prepends `none` to the concatenated codes of its factors. -/
@[simp] theorem prefixCode_mul (a b : FreeMagma X) :
    prefixCode (a * b) = none :: (prefixCode a ++ prefixCode b) := (rfl)

/-- The prefix code of a tree with `k` leaves has length `2 * k - 1`. -/
theorem length_prefixCode (t : FreeMagma X) : (prefixCode t).length = 2 * t.length - 1 := by
  induction t using FreeMagma.recOnMul with
  | ih1 _ => rfl
  | ih2 a b iha ihb =>
    have := a.length_pos; have := b.length_pos
    simp only [prefixCode_mul, List.length_cons, List.length_append, iha, ihb, FreeMagma.length]
    omega

private theorem prefixCode_append_injective (a : FreeMagma X) :
    ∀ {b : FreeMagma X} {r₁ r₂ : List (Option X)},
      prefixCode a ++ r₁ = prefixCode b ++ r₂ → a = b ∧ r₁ = r₂ := by
  induction a using FreeMagma.recOnMul with
  | ih1 x =>
    intro b r₁ r₂ h; cases b with
    | of y =>
      simp only [prefixCode_of, List.singleton_append, List.cons.injEq, Option.some.injEq] at h
      exact ⟨congrArg FreeMagma.of h.left, h.right⟩
    | mul b₁ b₂ =>
      simp only [FreeMagma.mul_eq, prefixCode_of, prefixCode_mul, List.cons_append,
        List.cons.injEq, reduceCtorEq, false_and] at h
  | ih2 a₁ a₂ ih₁ ih₂ =>
    intro b r₁ r₂ h; cases b with
    | of y =>
      simp only [prefixCode_mul, prefixCode_of, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and] at h
    | mul b₁ b₂ =>
      simp only [FreeMagma.mul_eq, prefixCode_mul, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, h'⟩ := ih₁ h; obtain ⟨rfl, hr⟩ := ih₂ h'; exact ⟨rfl, hr⟩

/-- The Polish prefix encoding of `FreeMagma X` is injective. -/
theorem prefixCode_injective : Function.Injective (prefixCode (X := X)) := fun a b h =>
  (prefixCode_append_injective a (r₁ := []) (r₂ := []) (by simpa using h)).left

private def paddedPrefixCode (n : ℕ) (t : {t : FreeMagma X // t.length ≤ n}) :
    Fin (2 * n - 1) → Option (Option X) :=
  fun i => (prefixCode t.val)[i.val]?

private theorem paddedPrefixCode_injective (n : ℕ) :
    Function.Injective (paddedPrefixCode (X := X) n) := by
  intro t₁ t₂ h
  refine Subtype.ext (prefixCode_injective (List.ext_getElem? fun i => ?_))
  by_cases hi : i < 2 * n - 1
  · exact congrFun h ⟨i, hi⟩
  · have h₁ : (prefixCode t₁.val).length ≤ i := by
      rw [length_prefixCode]; have := t₁.property; omega
    have h₂ : (prefixCode t₂.val).length ≤ i := by
      rw [length_prefixCode]; have := t₂.property; omega
    rw [List.getElem?_eq_none h₁, List.getElem?_eq_none h₂]

/-- Over a finite alphabet, there are only finitely many Lie trees with at most `n` leaves. -/
theorem finite_freeMagma_length_le [Finite X] (n : ℕ) :
    Finite {t : FreeMagma X // t.length ≤ n} :=
  Finite.of_injective (paddedPrefixCode n) (paddedPrefixCode_injective n)

/-- Over an alphabet of size `q`, at most `(q + 2) ^ (2 * n - 1)` Lie trees have `≤ n` leaves. -/
theorem natCard_freeMagma_length_le_le (n : ℕ) :
    Nat.card {t : FreeMagma X // t.length ≤ n} ≤ (Nat.card X + 2) ^ (2 * n - 1) := by
  by_cases hfin : Finite X
  · have : Fintype X := Fintype.ofFinite X
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Nat.add_assoc] using
      Nat.card_le_card_of_injective (paddedPrefixCode (X := X) n) (paddedPrefixCode_injective n)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty {t : FreeMagma X // t.length ≤ 0} :=
        ⟨fun t => by have := t.val.length_pos; have := t.property; omega⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
    · have : Infinite X := not_finite_iff_infinite.mp hfin
      have : Infinite {t : FreeMagma X // t.length ≤ n} :=
        Infinite.of_injective (fun x : X => ⟨FreeMagma.of x, by simpa using Nat.succ_le_of_lt hn⟩)
          fun _ _ h => by injection congrArg Subtype.val h
      simp

private theorem two_mul_sub_one_le_three_pow (n : ℕ) : 2 * n - 1 ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases n with _ | n
    · decide
    · have : 3 ≤ 3 ^ (n + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < 3) (Nat.succ_pos n)
      rw [pow_succ]; omega

/-- Over an alphabet of size `q`, at most `(q + 2) ^ (3 ^ n)` Lie trees have `≤ n` leaves. -/
theorem natCard_freeMagma_length_le_le_pow_three_pow (n : ℕ) :
    Nat.card {t : FreeMagma X // t.length ≤ n} ≤ (Nat.card X + 2) ^ (3 ^ n) :=
  (natCard_freeMagma_length_le_le (X := X) n).trans
    (Nat.pow_le_pow_right (by omega) (two_mul_sub_one_le_three_pow n))

/-- Over a finite alphabet with positive weights, only finitely many trees have weight `≤ n`. -/
theorem finite_freeMagma_treeWeight_le [Finite X] {w : X → ℕ} (hw : ∀ x, 1 ≤ w x) (n : ℕ) :
    Finite {t : FreeMagma X // treeWeight w t ≤ n} := by
  have := finite_freeMagma_length_le (X := X) n
  exact Finite.of_injective
    (fun t : {t : FreeMagma X // treeWeight w t ≤ n} =>
      (⟨t.val, (length_le_treeWeight fun x _ => hw x).trans t.property⟩ :
        {t : FreeMagma X // t.length ≤ n}))
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : {t : FreeMagma X // t.length ≤ n} → _) h)

/-- If some letter has weight `0`, then infinitely many Lie trees have weight at most `n`. -/
theorem infinite_freeMagma_treeWeight_le_of_eq_zero {w : X → ℕ} {x₀ : X} (hx₀ : w x₀ = 0) (n : ℕ) :
    Infinite {t : FreeMagma X // treeWeight w t ≤ n} := by
  have hwt (k : ℕ) : treeWeight w (rightNormedTree x₀ (List.replicate k x₀)) = 0 := by
    rw [treeWeight_rightNormedTree]; simp [hx₀]
  exact Infinite.of_injective
    (fun k : ℕ =>
      ⟨rightNormedTree x₀ (List.replicate k x₀), by rw [hwt k]; exact Nat.zero_le n⟩)
    fun _ _ h => by
      simpa using congrArg (fun t : {t : FreeMagma X // treeWeight w t ≤ n} => t.val.length) h

/-- Over a finite alphabet of size `q`, at most `(q + 2) ^ (2 * n - 1)` Lie trees have weight at
most `n` (with `Nat.card = 0` when a letter has weight `0` and the subtype is infinite). -/
theorem natCard_freeMagma_treeWeight_le_le [Finite X] (w : X → ℕ) (n : ℕ) :
    Nat.card {t : FreeMagma X // treeWeight w t ≤ n} ≤ (Nat.card X + 2) ^ (2 * n - 1) := by
  by_cases hw : ∀ x, 1 ≤ w x
  · have := finite_freeMagma_length_le (X := X) n
    refine (Nat.card_le_card_of_injective
      (fun t : {t : FreeMagma X // treeWeight w t ≤ n} =>
        (⟨t.val, (length_le_treeWeight fun x _ => hw x).trans t.property⟩ :
          {t : FreeMagma X // t.length ≤ n}))
      fun _ _ h =>
        Subtype.ext (congrArg (Subtype.val : {t : FreeMagma X // t.length ≤ n} → _) h)).trans
        (natCard_freeMagma_length_le_le n)
  · obtain ⟨x₀, hx₀⟩ := not_forall.mp hw
    have := infinite_freeMagma_treeWeight_le_of_eq_zero (by omega : w x₀ = 0) n
    simp

end Counting

/-! ### Concrete checks and sharpness examples -/

section Examples

attribute [local instance 100] LieRing.ofAssociativeRing

-- Sharpness of positivity (`1 ≤ w x`) in `length_le_treeWeight`.
example :
    let w : Unit → ℕ := fun _ => 0
    let t : FreeMagma Unit := FreeMagma.of () * FreeMagma.of ()
    treeWeight w t < t.length := by
  decide

-- Sharpness of positivity (`∀ x, 1 ≤ w x`) in `finite_freeMagma_treeWeight_le`: weight `0` gives
-- infinitely many trees of weight `≤ 0`.
example : Infinite {t : FreeMagma Unit // treeWeight (fun _ => 0) t ≤ 0} :=
  infinite_freeMagma_treeWeight_le_of_eq_zero (x₀ := ()) rfl 0

-- Sharpness of multilinearity in leaf occurrences: `lieTreeEval` is not linear in `v 0` when leaf
-- `0` occurs twice (`t = 0 * (0 * 1)` in `Matrix (Fin 2) (Fin 2) ℤ` on `E₀₀, E₀₁`).
example :
    let t : FreeMagma (Fin 2) := FreeMagma.of 0 * (FreeMagma.of 0 * FreeMagma.of 1)
    let e00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
    let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
    lieTreeEval ![2 • e00, e01] t ≠ (2 : ℤ) • lieTreeEval ![e00, e01] t := by
  intro t e00 e01 h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  simp [t, e00, e01, LieRing.of_associative_ring_bracket] at h01

-- Sharpness of `s < t.length` in `lieTreeEval_eq_zero_of_lowerCentralSeries_eq_bot`: in abelian
-- `ℤ` (`lowerCentralSeries ℤ ℤ ℤ 1 = ⊥`), a tree of length `1 = s` can be nonzero.
example :
    LieModule.lowerCentralSeries ℤ ℤ ℤ 1 = ⊥ ∧
      lieTreeEval (fun _ : Unit => (1 : ℤ)) (FreeMagma.of ()) ≠ 0 := by
  refine ⟨?_, one_ne_zero⟩
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro x _ y _
  simp [LieRing.of_associative_ring_bracket, mul_comm]

-- Concrete tree count on `Fin 2`: there are `2 + 4 = 6` Lie trees with `≤ 2` leaves
-- (strictly below `(2 + 2) ^ 3 = 64`).
example : Nat.card {t : FreeMagma (Fin 2) // t.length ≤ 2} = 6 := by
  have hlen3 (a b c : FreeMagma (Fin 2)) : ¬(a * b * c).length ≤ 2 := by
    have := a.length_pos; have := b.length_pos; have := c.length_pos; simp; omega
  have hlen3' (x : Fin 2) (b c : FreeMagma (Fin 2)) : ¬(FreeMagma.of x * (b * c)).length ≤ 2 := by
    have := b.length_pos; have := c.length_pos; simp; omega
  have heq : {t : FreeMagma (Fin 2) // t.length ≤ 2} ≃ Fin 2 ⊕ (Fin 2 × Fin 2) :=
    { toFun := fun t => match t with
        | ⟨.of x, _⟩ => Sum.inl x
        | ⟨.mul (.of x) (.of y), _⟩ => Sum.inr (x, y)
        | ⟨.mul (.mul a b) c, h⟩ => absurd h (hlen3 a b c)
        | ⟨.mul (.of x) (.mul b c), h⟩ => absurd h (hlen3' x b c)
      invFun := fun s => match s with
        | Sum.inl x => ⟨FreeMagma.of x, by simp⟩
        | Sum.inr (x, y) => ⟨FreeMagma.of x * FreeMagma.of y, by simp⟩
      left_inv := fun ⟨t, h⟩ => by
        cases t with
        | of _ => rfl
        | mul a b => cases a with
          | of x => cases b with
            | of _ => rfl
            | mul b₁ b₂ => exact absurd h (hlen3' x b₁ b₂)
          | mul a₁ a₂ => exact absurd h (hlen3 a₁ a₂ b)
      right_inv := fun s => by rcases s with _ | ⟨_, _⟩ <;> rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

end Examples

end TauCeti
