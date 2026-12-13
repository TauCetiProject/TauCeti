/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Matrices homogeneous with respect to a grading by a `G`-set

Let `A` be an algebra graded by a family of submodules `Ag : G → Submodule R A` over a group `G`,
and let the rows and columns of a matrix over `A` be graded by maps `gr : X → T` and
`gr' : X' → T` into a left `G`-set `T`. A matrix `F` is homogeneous of degree `c` when each entry
`F x x'` is a sum of elements of the degrees `g` with `g • gr' x' = c • gr x`. Read as a map
`x ↦ ∑ x', F x x' ⊗ x'`, such a matrix sends a generator of degree `t` to a sum of terms of
degree `c • t`. This is the grading of the morphisms of type `D` structures over the bordered
algebras of Lipshitz, Ozsváth and Thurston, which are graded by a nonabelian group.

The results assume only the compatibilities they use: `Ag g * Ag h ⊆ Ag (g * h)` for products,
and that a linear map `d` maps `Ag g` into `Ag (l * g)` for the entrywise image. That the parts
span `A` independently is never needed.

## Main definitions

* `TauCeti.homogeneousMatrices Ag gr gr' c`: the matrices homogeneous of degree `c` from the
  grading `gr` to the grading `gr'`.

## Main results

* `TauCeti.mul_mem_homogeneousMatrices`: degrees multiply under products, for a central second
  degree.
* `TauCeti.map_mem_homogeneousMatrices`: a linear map shifting degrees by `l` shifts the degree of
  a homogeneous matrix by `l` entrywise.
* `TauCeti.submatrix_mem_homogeneousMatrices` and `TauCeti.mem_homogeneousMatrices_comp`:
  restricting the rows and columns, or pushing the gradings forward along an equivariant map,
  keeps the degree.
* `TauCeti.mem_homogeneousMatrices_smul_smul_iff` and
  `TauCeti.mem_homogeneousMatrices_smul_right_iff`: translating both gradings by a central
  element `k` keeps the degree, and translating the column grading alone multiplies it by `k`.
* `TauCeti.homogeneousMatrices_mul_left_eq`: when the parts are invariant under left
  multiplication by `z`, the degrees `z * c` and `c` have the same homogeneous matrices.
* `MultilinearMap.map_mem_of_mem_homogeneousMatrices`: to bound a multilinear expression in the
  coefficients of homogeneous matrices along a path of indices, it suffices to treat homogeneous
  inputs.
* `TauCeti.fromBlocks_mem_homogeneousMatrices_iff` and
  `TauCeti.fromCols_mem_homogeneousMatrices_iff`: block matrices on sums of graded index types
  are homogeneous exactly when their blocks are.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5.
-/

public section

namespace TauCeti

variable {R A : Type*} [CommSemiring R] [Semiring A] [Module R A] {G : Type*} [Group G]
  (Ag : G → Submodule R A) {T : Type*} [MulAction G T] {X X' X'' : Type*}

/-- The matrices of coefficients **homogeneous of degree `c`** from the grading `gr : X → T` to
the grading `gr' : X' → T`: each entry `F x x'` is a sum of elements of the degrees `g` with
`g • gr' x' = c • gr x`. Read as a map `x ↦ ∑ x', F x x' ⊗ x'`, such a matrix sends a generator
of degree `t` to a sum of terms of degree `c • t`. -/
def homogeneousMatrices (gr : X → T) (gr' : X' → T) (c : G) : Submodule R (Matrix X X' A) where
  carrier := {F | ∀ x x', F x x' ∈ ⨆ g : {g : G // g • gr' x' = c • gr x}, Ag g}
  add_mem' hF hG x x' := add_mem (hF x x') (hG x x')
  zero_mem' _ _ := zero_mem _
  smul_mem' r _ hF x x' := Submodule.smul_mem _ r (hF x x')

variable {Ag}

@[simp]
theorem mem_homogeneousMatrices_iff {gr : X → T} {gr' : X' → T} {c : G} {F : Matrix X X' A} :
    F ∈ homogeneousMatrices Ag gr gr' c ↔
      ∀ x x', F x x' ∈ ⨆ g : {g : G // g • gr' x' = c • gr x}, Ag g :=
  Iff.rfl

/-- **Degrees add under products**: when `A` is graded, the product of matrices homogeneous of
degrees `c` and `c'`, with `c'` central, is homogeneous of degree `c * c'`. -/
theorem mul_mem_homogeneousMatrices [Fintype X']
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    {gr : X → T} {gr' : X' → T} {gr'' : X'' → T} {c c' : G} (hc' : c' ∈ Subgroup.center G)
    {F : Matrix X X' A} {F' : Matrix X' X'' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c)
    (hF' : F' ∈ homogeneousMatrices Ag gr' gr'' c') :
    F * F' ∈ homogeneousMatrices Ag gr gr'' (c * c') := by
  intro x x''
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun x' _ ↦ ?_
  refine Submodule.iSup_induction _ (motive := fun a ↦ a * F' x' x'' ∈ _) (hF x x') ?_
    (by rw [zero_mul]; exact zero_mem _) fun a a' ha ha' ↦ by rw [add_mul]; exact add_mem ha ha'
  rintro ⟨g, hg⟩ a ha
  refine Submodule.iSup_induction _ (motive := fun b ↦ a * b ∈ _) (hF' x' x'') ?_
    (by rw [mul_zero]; exact zero_mem _) fun b b' hb hb' ↦ by rw [mul_add]; exact add_mem hb hb'
  rintro ⟨h, hh⟩ b hb
  refine Submodule.mem_iSup_of_mem ⟨g * h, ?_⟩ (hA ha hb)
  rw [mul_smul, hh, smul_smul, Subgroup.mem_center_iff.mp hc' g, mul_smul, hg, smul_smul,
    Subgroup.mem_center_iff.mp hc' c]

/-- If `d` maps degree `g` to degree `l * g`, the entrywise differential of a matrix homogeneous of
degree `c` is homogeneous of degree `l * c`. -/
theorem map_mem_homogeneousMatrices {d : A →ₗ[R] A} {l : G}
    (hd : ∀ {g : G} {a : A}, a ∈ Ag g → d a ∈ Ag (l * g)) {gr : X → T} {gr' : X' → T} {c : G}
    {F : Matrix X X' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c) :
    F.map d ∈ homogeneousMatrices Ag gr gr' (l * c) := by
  intro x x'
  rw [Matrix.map_apply]
  refine Submodule.iSup_induction _ (motive := fun a ↦ d a ∈ _) (hF x x') ?_
    (by rw [map_zero]; exact zero_mem _) fun a a' ha ha' ↦ by rw [map_add]; exact add_mem ha ha'
  rintro ⟨g, hg⟩ a ha
  exact Submodule.mem_iSup_of_mem ⟨l * g, by rw [mul_smul, hg, smul_smul]⟩ (hd ha)

/-- **Restricting a homogeneous matrix** to the rows `e` and the columns `e'` keeps its degree for
the restricted gradings. -/
theorem submatrix_mem_homogeneousMatrices {Z Z' : Type*} {gr : X → T} {gr' : X' → T} {c : G}
    {F : Matrix X X' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c) (e : Z → X) (e' : Z' → X') :
    F.submatrix e e' ∈ homogeneousMatrices Ag (gr ∘ e) (gr' ∘ e') c :=
  fun z z' ↦ hF (e z) (e' z')

/-- **Pushing the gradings forward** along a `G`-equivariant map `φ : T → T'` keeps the degree of a
homogeneous matrix. -/
theorem mem_homogeneousMatrices_comp {T' : Type*} [MulAction G T'] {φ : T → T'}
    (hφ : ∀ (g : G) t, φ (g • t) = g • φ t) {gr : X → T} {gr' : X' → T} {c : G}
    {F : Matrix X X' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c) :
    F ∈ homogeneousMatrices Ag (φ ∘ gr) (φ ∘ gr') c := by
  intro x x'
  have hle : (⨆ g : {g : G // g • gr' x' = c • gr x}, Ag g) ≤
      ⨆ g : {g : G // g • φ (gr' x') = c • φ (gr x)}, Ag g :=
    iSup_mono' fun g ↦ ⟨⟨g.val, by rw [← hφ, ← hφ, g.property]⟩, le_rfl⟩
  exact hle (hF x x')

/-- **Translating both gradings by a central element** does not change the degree of a
homogeneous matrix. -/
theorem mem_homogeneousMatrices_smul_smul_iff {k : G} (hk : k ∈ Subgroup.center G)
    {gr : X → T} {gr' : X' → T} {c : G} {F : Matrix X X' A} :
    F ∈ homogeneousMatrices Ag (fun x ↦ k • gr x) (fun x' ↦ k • gr' x') c ↔
      F ∈ homogeneousMatrices Ag gr gr' c := by
  have h (x : X) (x' : X') (g : G) :
      g • k • gr' x' = c • k • gr x ↔ g • gr' x' = c • gr x := by
    rw [smul_smul, smul_smul, Subgroup.mem_center_iff.mp hk g, Subgroup.mem_center_iff.mp hk c,
      mul_smul, mul_smul, smul_left_cancel_iff]
  simp only [mem_homogeneousMatrices_iff]
  refine forall₂_congr fun x x' ↦ ?_
  rw [(Equiv.subtypeEquivRight (h x x')).iSup_congr (f := fun g ↦ Ag g.val) (g := fun g ↦ Ag g.val)
    fun _ ↦ rfl]

/-- **Translating the column grading by a central element `k`** multiplies the degree of a
homogeneous matrix by `k`. -/
theorem mem_homogeneousMatrices_smul_right_iff {k : G} (hk : k ∈ Subgroup.center G)
    {gr : X → T} {gr' : X' → T} {c : G} {F : Matrix X X' A} :
    F ∈ homogeneousMatrices Ag gr (fun x' ↦ k • gr' x') (k * c) ↔
      F ∈ homogeneousMatrices Ag gr gr' c := by
  have h (x : X) (x' : X') (g : G) :
      g • k • gr' x' = (k * c) • gr x ↔ g • gr' x' = c • gr x := by
    rw [smul_smul, Subgroup.mem_center_iff.mp hk g, mul_smul, mul_smul, smul_left_cancel_iff]
  simp only [mem_homogeneousMatrices_iff]
  refine forall₂_congr fun x x' ↦ ?_
  rw [(Equiv.subtypeEquivRight (h x x')).iSup_congr (f := fun g ↦ Ag g.val) (g := fun g ↦ Ag g.val)
    fun _ ↦ rfl]

/-- **Degrees modulo an element fixing the grading.** If the parts of `A` are invariant under left
multiplication of the degree by `z`, a matrix is homogeneous of degree `z * c` exactly when it is
homogeneous of degree `c`. -/
theorem homogeneousMatrices_mul_left_eq {z : G} (hz : ∀ g, Ag (z * g) = Ag g) (gr : X → T)
    (gr' : X' → T) (c : G) :
    homogeneousMatrices Ag gr gr' (z * c) = homogeneousMatrices Ag gr gr' c := by
  ext F
  simp only [mem_homogeneousMatrices_iff]
  refine forall₂_congr fun x x' ↦ ?_
  -- Multiplying the degree by `z` matches the two index sets of the suprema.
  let e := (Equiv.mulLeft z).subtypeEquiv (p := fun g : G ↦ g • gr' x' = c • gr x)
    (q := fun g ↦ g • gr' x' = (z * c) • gr x) fun g ↦ by
      simp only [Equiv.coe_mulLeft, mul_smul, smul_left_cancel_iff]
  rw [e.iSup_congr (f := fun g ↦ Ag g.val) (g := fun g ↦ Ag g.val) fun g ↦ hz g.val]

/-- A **block matrix** is homogeneous of degree `c` for the gradings of the sums of the index
types exactly when its four blocks are. -/
theorem fromBlocks_mem_homogeneousMatrices_iff {Y Y' : Type*} {gr : X → T} {grY : Y → T}
    {gr' : X' → T} {grY' : Y' → T} {c : G} {P : Matrix X X' A} {Q : Matrix X Y' A}
    {P' : Matrix Y X' A} {Q' : Matrix Y Y' A} :
    Matrix.fromBlocks P Q P' Q' ∈
        homogeneousMatrices Ag (Sum.elim gr grY) (Sum.elim gr' grY') c ↔
      P ∈ homogeneousMatrices Ag gr gr' c ∧ Q ∈ homogeneousMatrices Ag gr grY' c ∧
        P' ∈ homogeneousMatrices Ag grY gr' c ∧ Q' ∈ homogeneousMatrices Ag grY grY' c := by
  simp only [mem_homogeneousMatrices_iff, Sum.forall, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Sum.elim_inl, Sum.elim_inr, forall_and]
  tauto

/-- A matrix **partitioned into columns** is homogeneous of degree `c` for the grading of the sum
of the column index types exactly when its two column blocks are. -/
theorem fromCols_mem_homogeneousMatrices_iff {Y' : Type*} {gr : X → T} {gr' : X' → T}
    {grY' : Y' → T} {c : G} {P : Matrix X X' A} {Q : Matrix X Y' A} :
    Matrix.fromCols P Q ∈ homogeneousMatrices Ag gr (Sum.elim gr' grY') c ↔
      P ∈ homogeneousMatrices Ag gr gr' c ∧ Q ∈ homogeneousMatrices Ag gr grY' c := by
  simp only [mem_homogeneousMatrices_iff, Sum.forall, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr, forall_and]

end TauCeti

open TauCeti

/-- **Multilinear expressions in homogeneous coefficients along a path.** Let `F₀, …, Fₙ₋₁` be
matrices, `Fᵢ` homogeneous of degree `cᵢ` from the grading `grᵢ` to the grading `gr'ᵢ`, and
`x 0, …, x n` a path of indices. A multilinear map `f` sends the coefficients
`Fᵢ (x i) (x (i + 1))` along the path into a submodule `p` as soon as it sends there every family
of homogeneous inputs `aᵢ ∈ Ag gᵢ` of the degrees allowed along the path,
`gᵢ • gr'ᵢ (x (i + 1)) = cᵢ • grᵢ (x i)`. -/
theorem MultilinearMap.map_mem_of_mem_homogeneousMatrices {R A : Type*} [CommSemiring R]
    [Semiring A] [Module R A] {G : Type*} [Group G] {Ag : G → Submodule R A} {T : Type*}
    [MulAction G T] {X N : Type*} [AddCommMonoid N] [Module R N] {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N) {p : Submodule R N}
    {gr gr' : Fin n → X → T} {c : Fin n → G} {F : Fin n → Matrix X X A}
    (hF : ∀ i, F i ∈ homogeneousMatrices Ag (gr i) (gr' i) (c i)) (x : Fin (n + 1) → X)
    (h : ∀ (g : Fin n → G) (a : Fin n → A),
      (∀ i, g i • gr' i (x i.succ) = c i • gr i (x i.castSucc)) → (∀ i, a i ∈ Ag (g i)) →
        f a ∈ p) :
    f (fun i ↦ F i (x i.castSucc) (x i.succ)) ∈ p := by
  let D (i : Fin n) : Set A :=
    ⋃ g : {g : G // g • gr' i (x i.succ) = c i • gr i (x i.castSucc)}, (Ag g : Set A)
  have hspan (i : Fin n) : F i (x i.castSucc) (x i.succ) ∈ Submodule.span R (D i) := by
    rw [← Submodule.iSup_eq_span]
    exact mem_homogeneousMatrices_iff.mp (hF i) _ _
  refine Submodule.span_le.mpr ?_ (f.map_mem_span_image_pi D hspan)
  rintro _ ⟨a, ha, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, D, Set.mem_iUnion, SetLike.mem_coe] at ha
  choose g hg using ha
  exact h (fun i ↦ g i) a (fun i ↦ (g i).property) hg
