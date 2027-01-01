/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Bruhat.Basic
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat

import TauCeti.Data.Fin.Basic

/-!
# The standard Tits systems of the general linear groups

Let `B` be the upper-triangular subgroup of `GLₙ₊₁(k)` and let `N` be the monomial subgroup, the
group of products of a diagonal matrix and a permutation matrix. Over every field, these
subgroups form a Tits system whose simple reflections are the classes of the permutation matrices
of the adjacent transpositions `(i i+1)`. The intersection `B ∩ N` is the diagonal torus `T`.

The monomial subgroup is the group of rational points of the scheme-theoretic normalizer of the
diagonal torus. Over a field with a unit other than `1` it is also the normalizer of the group
`T` of diagonal matrices (`TauCeti.glTitsSystem_subgroupN_eq_normalizer`). Over `𝔽₂` the group
`T` is trivial, so its normalizer is all of `GLₙ₊₁(𝔽₂)`, in which `B` is not normal for `n ≥ 1`:
there `B` and the normalizer of `T` do not form a Tits system, while `B` and the monomial
subgroup, the group of permutation matrices, do.

In every rank, the Weyl group is the symmetric group on the coordinates, and
its simple reflections are the adjacent transpositions.

## Main results

* `TauCeti.glTitsSystem`: the standard Tits system of `GLₙ₊₁(k)` over every field, including
  `GL₂(k)` when `n = 1`.
* `TauCeti.glTitsSystem_subgroupN` and `TauCeti.glTitsSystem_subgroupN_eq_normalizer`: its `N` is
  the monomial subgroup, the normalizer of the diagonal torus when the field has a unit other
  than `1`.
* `TauCeti.glTitsSystem_subgroupB_inf_subgroupN`: its `B ∩ N` is the diagonal torus.
* `TauCeti.glTitsSystemWeylGroupMulEquivPerm`: identifies its Weyl group with coordinate
  permutations.
* `TauCeti.glTitsSystemWeylGroupMulEquivPerm_mk_eq_of_eq_diagGL_mul_permutationGL`: its value on
  the class of a monomial matrix.
* `TauCeti.glTitsSystemSimpleRep` and `TauCeti.glTitsSystem_simple`: its simple reflections are
  represented by the permutation matrices of the adjacent transpositions, and
  `TauCeti.glTitsSystemSimple` names the `i`-th one. For `GL₂` there is only one
  (`TauCeti.subsingleton_glTitsSystem_one_simple`).
* `TauCeti.nonempty_glTitsSystem_simple`: for `n ≠ 0` there is a simple reflection.
* `TauCeti.glTitsSystem_simple_eq_preimage`: under the Weyl-group identification, the simple
  reflections are the adjacent transpositions.
* `TauCeti.glTitsSystem_one_standardParabolic_empty`,
  `TauCeti.mem_glTitsSystem_one_standardParabolic_empty_iff`: for `GL₂(k)`, the standard parabolic
  subgroup of the empty set is the upper triangular subgroup.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), Sections 26.2–26.3, 28.1 and 29.1.
* T. A. Springer, *Linear Algebraic Groups*, second edition (1998), Sections 8.3–8.4.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter IV, §2, no. 2, Example 1.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

universe u

noncomputable section

section TitsSystem

variable (k : Type u) [Field k]

private theorem upperTriangularGroup_subgroupOf_monomialGL (m : ℕ) :
    (upperTriangularGroup (Fin m) k).subgroupOf (monomialGL k m) =
      (diagonalTorus k m).subgroupOf (monomialGL k m) := by
  rw [← Subgroup.inf_subgroupOf_right, UpperTriangularGroup.inf_monomialGL_eq]

/-- The intersection `B ∩ N` is normal in `N`: it is the diagonal torus, which the monomial
subgroup normalizes. Stated as an instance because the Weyl quotient `N ⧸ (B ∩ N)` is only a group
once it is available. -/
private instance (m : ℕ) :
    ((upperTriangularGroup (Fin m) k).subgroupOf (monomialGL k m)).Normal := by
  rw [upperTriangularGroup_subgroupOf_monomialGL]
  exact normal_diagonalTorus_subgroupOf_monomialGL k m

/-- The Weyl quotient `N ⧸ (B ∩ N)` is the monomial subgroup modulo the diagonal torus, hence the
permutation group: a permutation corresponds to the class of its permutation matrix. -/
private def monomialQuotientMulEquivPerm (m : ℕ) :
    monomialGL k m ⧸ (upperTriangularGroup (Fin m) k).subgroupOf (monomialGL k m) ≃*
      Equiv.Perm (Fin m) :=
  (QuotientGroup.quotientMulEquivOfEq (upperTriangularGroup_subgroupOf_monomialGL k m)).trans
    (monomialGLQuotientMulEquivPerm k m)

/-- The identification of the Weyl quotient `N ⧸ (B ∩ N)` with the permutation group sends the
class of a monomial matrix with permutation part `σ` to `σ`. -/
private theorem monomialQuotientMulEquivPerm_mk_eq (m : ℕ) (g : monomialGL k m)
    {d : Fin m → kˣ} {σ : Equiv.Perm (Fin m)}
    (hg : (g : GL (Fin m) k) = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ) :
    monomialQuotientMulEquivPerm k m (QuotientGroup.mk g) = σ := by
  rw [monomialQuotientMulEquivPerm, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    monomialGLQuotientMulEquivPerm_mk_eq_of_eq_diagGL_mul_permutationGL k m g hg]

/-- A diagonal left factor does not change a double coset of the upper-triangular subgroup. -/
private theorem doubleCoset_diagGL_mul {m : ℕ} (d : Fin m → kˣ) (g : GL (Fin m) k) :
    DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal d * g)
        (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) =
      DoubleCoset.doubleCoset g
        (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) :=
  DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.mpr
    ⟨GeneralLinearGroup.diagonal d, UpperTriangularGroup.diagonalTorus_le
      (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩), 1, one_mem _, (mul_one _).symm⟩)

/-- The Tits multiplication axiom for an adjacent transposition `s`:
`B s B w B ⊆ B s w B ∪ B w B` for every monomial matrix `w`. -/
private theorem doubleCoset_mul_doubleCoset_subset {m : ℕ} {a b : Fin m}
    (hab : a.val + 1 = b.val) (w : monomialGL k m) :
    DoubleCoset.doubleCoset (permutationGL (k := k) (Equiv.swap a b))
          (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) *
        DoubleCoset.doubleCoset (w : GL (Fin m) k)
          (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) ⊆
      DoubleCoset.doubleCoset (permutationGL (k := k) (Equiv.swap a b) * w)
          (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) ∪
        DoubleCoset.doubleCoset (w : GL (Fin m) k)
          (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) := by
  intro z hz
  obtain ⟨_, hz₁, _, hz₂, rfl⟩ := Set.mem_mul.mp hz
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz₁
  obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz₂
  obtain ⟨d, τ, hw⟩ := mem_monomialGL_iff.mp w.property
  have hd : GeneralLinearGroup.diagonal d ∈ upperTriangularGroup (Fin m) k :=
      diagGL_mem_upperTriangularGroup d
  -- Replace `w = d τ` by the permutation matrix `τ` in both target double cosets.
  have hsw : permutationGL (k := k) (Equiv.swap a b) * w =
      GeneralLinearGroup.diagonal (fun i ↦ d ((Equiv.swap a b)⁻¹ i)) *
        (permutationGL (k := k) (Equiv.swap a b) * permutationGL (k := k) τ) := by
    rw [hw, ← permutationGL_mul_diagGL_mul_inv]
    group
  rw [hsw, doubleCoset_diagGL_mul, hw, doubleCoset_diagGL_mul]
  have hfactor : b₁ * permutationGL (k := k) (Equiv.swap a b) * b₂ *
      (b₃ * (GeneralLinearGroup.diagonal d * permutationGL (k := k) τ) * b₄) =
      b₁ * (permutationGL (k := k) (Equiv.swap a b) * (b₂ * b₃ * GeneralLinearGroup.diagonal d) *
        permutationGL (k := k) τ) * b₄ := by
    group
  rw [hfactor]
  rcases permutationGL_swap_mul_mul_permutationGL_mem (Fin.covBy_of_val_add_one_eq hab)
      (mul_mem (mul_mem hb₂ hb₃) hd) τ with h | h
  · exact Or.inl (DoubleCoset.doubleCoset_eq_of_mem h ▸
      DoubleCoset.mem_doubleCoset.mpr ⟨b₁, hb₁, b₄, hb₄, rfl⟩)
  · exact Or.inr (DoubleCoset.doubleCoset_eq_of_mem h ▸
      DoubleCoset.mem_doubleCoset.mpr ⟨b₁, hb₁, b₄, hb₄, rfl⟩)

/-- Conjugating the upper transvection `x_{ab}(1)` by the transposition of `a` and `b` leaves the
upper-triangular subgroup. -/
private theorem permutationGL_swap_mul_transvectionUnit_mul_inv_notMem {m : ℕ} {a b : Fin m}
    (hab : a < b) :
    permutationGL (k := k) (Equiv.swap a b) * transvectionUnit hab.ne (1 : k) *
        (permutationGL (k := k) (Equiv.swap a b))⁻¹ ∉ upperTriangularGroup (Fin m) k := by
  intro hmem
  rw [permutationGL_swap_inv,
    permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hab.ne] at hmem
  have hentry := UpperTriangularGroup.mem_iff.mp hmem (i := b) (j := a) hab
  simp at hentry

/-- The permutation matrix of the transposition of `i` and `i + 1`, as an element of the
monomial subgroup. -/
private def glSimpleRep (n : ℕ) (i : Fin n) : monomialGL k (n + 1) :=
  permutationMonomialGL k (n + 1) (Equiv.swap i.castSucc i.succ)

/-- The underlying matrix of `glSimpleRep k n i` is the permutation matrix of the transposition
of `i` and `i + 1`. -/
private theorem coe_glSimpleRep (n : ℕ) (i : Fin n) :
    (glSimpleRep k n i : GL (Fin (n + 1)) k) =
      permutationGL (k := k) (Equiv.swap i.castSucc i.succ) :=
  coe_permutationMonomialGL k (n + 1) _

/-- The classes of the adjacent transpositions generate the Weyl quotient `N ⧸ (B ∩ N)`. -/
private theorem closure_range_mk_glSimpleRep (n : ℕ) :
    Subgroup.closure (Set.range fun i : Fin n ↦ (QuotientGroup.mk (glSimpleRep k n i) :
      monomialGL k (n + 1) ⧸
        (upperTriangularGroup (Fin (n + 1)) k).subgroupOf (monomialGL k (n + 1)))) =
      ⊤ := by
  apply Subgroup.closure_eq_top_of_mclosure_eq_top
  have hrange : (Set.range fun i : Fin n ↦ (QuotientGroup.mk (glSimpleRep k n i) :
      monomialGL k (n + 1) ⧸
        (upperTriangularGroup (Fin (n + 1)) k).subgroupOf (monomialGL k (n + 1)))) =
      (monomialQuotientMulEquivPerm k (n + 1)).symm.toMonoidHom ''
        Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i ↦ (MulEquiv.eq_symm_apply _).mpr
      (monomialQuotientMulEquivPerm_mk_eq k (n + 1) _ (d := 1)
        (by rw [coe_glSimpleRep, map_one, one_mul])))
  rw [hrange, ← MonoidHom.map_mclosure, Equiv.Perm.mclosure_swap_castSucc_succ,
    ← MonoidHom.mrange_eq_map, MonoidHom.mrange_eq_top]
  exact (monomialQuotientMulEquivPerm k (n + 1)).symm.surjective

/-- The standard Tits system of `GLₙ₊₁(k)`, over every field: `B` is the upper-triangular
subgroup, `N` is the monomial subgroup, and the simple reflections are the classes of the
permutation matrices of the adjacent transpositions `(i i+1)`. The monomial subgroup is the group
of rational points of the scheme-theoretic normalizer of the diagonal torus; when the field has a
unit other than `1` it is the normalizer of the group of diagonal matrices
(`TauCeti.glTitsSystem_subgroupN_eq_normalizer`). -/
def glTitsSystem (n : ℕ) : TitsSystem (GL (Fin (n + 1)) k) where
  subgroupB := upperTriangularGroup (Fin (n + 1)) k
  subgroupN := monomialGL k (n + 1)
  closure_subgroupB_union_subgroupN := top_unique <|
    (closure_upperTriangularGroup_union_range_permutationGL k (n + 1)).ge.trans <|
      Subgroup.closure_mono <| Set.union_subset_union_right _ <|
        Set.range_subset_iff.mpr permutationGL_mem_monomialGL
  intersection_normal := inferInstance
  simple := Set.range fun i : Fin n ↦ QuotientGroup.mk (glSimpleRep k n i)
  closure_simple := closure_range_mk_glSimpleRep k n
  exists_simpleRep_mul_self_mem s hs := by
    obtain ⟨i, rfl⟩ := hs
    refine ⟨glSimpleRep k n i, rfl, ?_⟩
    rw [glSimpleRep, ← map_mul, Equiv.swap_mul_self, map_one]
    exact one_mem _
  mul_doubleCoset_subset s hs := by
    obtain ⟨i, rfl⟩ := hs
    refine ⟨glSimpleRep k n i, rfl, fun w ↦ ?_⟩
    rw [Subgroup.coe_mul, coe_glSimpleRep]
    exact doubleCoset_mul_doubleCoset_subset k (by simp) w
  exists_conj_not_mem s hs := by
    obtain ⟨i, rfl⟩ := hs
    refine ⟨glSimpleRep k n i, rfl,
      ⟨_, transvectionUnit_mem_upperTriangularGroup (Fin.castSucc_lt_succ (i := i)) 1⟩, ?_⟩
    rw [coe_glSimpleRep]
    exact permutationGL_swap_mul_transvectionUnit_mul_inv_notMem k (Fin.castSucc_lt_succ (i := i))

variable (n : ℕ)

/-- The `B` subgroup of the standard `GLₙ₊₁` Tits system is the upper-triangular subgroup. -/
@[simp]
theorem glTitsSystem_subgroupB :
    (glTitsSystem k n).subgroupB = upperTriangularGroup (Fin (n + 1)) k := by
  rw [glTitsSystem]

/-- The `N` subgroup of the standard `GLₙ₊₁` Tits system is the monomial subgroup. -/
@[simp]
theorem glTitsSystem_subgroupN :
    (glTitsSystem k n).subgroupN = monomialGL k (n + 1) := by
  rw [glTitsSystem]

/-- Over a field with a unit other than `1`, the `N` subgroup of the standard `GLₙ₊₁` Tits system
is the normalizer of the diagonal torus. Over the field with two elements this fails for
`n ≥ 1`: the diagonal torus is trivial, so its normalizer is the whole group. -/
theorem glTitsSystem_subgroupN_eq_normalizer [Nontrivial kˣ] :
    (glTitsSystem k n).subgroupN =
      Subgroup.normalizer (diagonalTorus k (n + 1) : Set (GL (Fin (n + 1)) k)) := by
  rw [glTitsSystem_subgroupN, normalizer_diagonalTorus_eq_monomialGL]

/-- In the standard `GLₙ₊₁` Tits system, `B ∩ N` is the diagonal torus. -/
theorem glTitsSystem_subgroupB_inf_subgroupN :
    (glTitsSystem k n).subgroupB ⊓ (glTitsSystem k n).subgroupN = diagonalTorus k (n + 1) := by
  rw [glTitsSystem_subgroupB, glTitsSystem_subgroupN, UpperTriangularGroup.inf_monomialGL_eq]

/-- In the standard `GLₙ₊₁` Tits system, `B ∩ N` is the diagonal torus inside the monomial
subgroup. -/
theorem glTitsSystem_mem_intersection (g : (glTitsSystem k n).subgroupN) :
    g ∈ (glTitsSystem k n).intersection ↔
      (g : GL (Fin (n + 1)) k) ∈ diagonalTorus k (n + 1) := by
  rw [TitsSystem.mem_intersection, ← glTitsSystem_subgroupB_inf_subgroupN, Subgroup.mem_inf,
    and_iff_left g.property]

/-- The standard representative of the `i`-th simple reflection of the `GLₙ₊₁` Tits system. -/
def glTitsSystemSimpleRep (i : Fin n) : (glTitsSystem k n).subgroupN :=
  glSimpleRep k n i

/-- The `i`-th simple representative is the permutation matrix of the transposition of `i` and
`i + 1`. -/
@[simp]
theorem coe_glTitsSystemSimpleRep (i : Fin n) :
    (glTitsSystemSimpleRep k n i : GL (Fin (n + 1)) k) =
      permutationGL (k := k) (Equiv.swap i.castSucc i.succ) :=
  coe_glSimpleRep k n i

/-- The simple reflections of the standard `GLₙ₊₁` Tits system are the classes of the adjacent
transpositions. -/
@[simp]
theorem glTitsSystem_simple :
    (glTitsSystem k n).simple =
      Set.range fun i : Fin n ↦
        (QuotientGroup.mk (glTitsSystemSimpleRep k n i) : (glTitsSystem k n).WeylGroup) :=
  (rfl)

/-- The `i`-th simple reflection of the standard `GLₙ₊₁` Tits system, the class of the permutation
matrix of the transposition of `i` and `i + 1`. -/
def glTitsSystemSimple (i : Fin n) : (glTitsSystem k n).simple :=
  ⟨QuotientGroup.mk (glTitsSystemSimpleRep k n i), ⟨i, rfl⟩⟩

/-- The `i`-th simple reflection is the class of the `i`-th simple representative. -/
@[simp]
theorem coe_glTitsSystemSimple (i : Fin n) :
    (glTitsSystemSimple k n i : (glTitsSystem k n).WeylGroup) =
      QuotientGroup.mk (glTitsSystemSimpleRep k n i) :=
  (rfl)

/-- The standard Tits system of `GLₙ₊₁(k)` has a simple reflection if `n ≠ 0`. -/
instance nonempty_glTitsSystem_simple [NeZero n] : Nonempty (glTitsSystem k n).simple :=
  ⟨glTitsSystemSimple k n 0⟩

/-- The standard Tits system of `GL₂(k)` has only one simple reflection. -/
instance subsingleton_glTitsSystem_one_simple : Subsingleton (glTitsSystem k 1).simple where
  allEq := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩
    rw [glTitsSystem_simple] at hv hw
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨j, rfl⟩ := hw
    obtain rfl := Subsingleton.elim i j
    rfl

/-- No simple reflection of `GL₂(k)` is different from `glTitsSystemSimple k 1 0`. -/
theorem compl_singleton_glTitsSystemSimple_one_zero_eq_empty :
    ({glTitsSystemSimple k 1 0}ᶜ : Set (glTitsSystem k 1).simple) = ∅ :=
  Set.compl_empty_iff.2 (Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _)

/-- The Weyl group of the standard `GLₙ₊₁` Tits system is the permutation group of its
coordinates: a permutation corresponds to the class of its permutation matrix. -/
noncomputable def glTitsSystemWeylGroupMulEquivPerm :
    (glTitsSystem k n).WeylGroup ≃* Equiv.Perm (Fin (n + 1)) := by
  -- `WeylGroup` unfolds through `glTitsSystem` to this quotient of the monomial subgroup.
  change (monomialGL k (n + 1) ⧸
    (upperTriangularGroup (Fin (n + 1)) k).subgroupOf (monomialGL k (n + 1))) ≃* _
  exact monomialQuotientMulEquivPerm k (n + 1)

/-- The Weyl-group equivalence sends the class of a monomial matrix, the product of a diagonal
matrix and the permutation matrix of `σ`, to the permutation `σ`. -/
theorem glTitsSystemWeylGroupMulEquivPerm_mk_eq_of_eq_diagGL_mul_permutationGL
    (g : (glTitsSystem k n).subgroupN) {d : Fin (n + 1) → kˣ} {σ : Equiv.Perm (Fin (n + 1))}
    (hg : (g : GL (Fin (n + 1)) k) = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ) :
    glTitsSystemWeylGroupMulEquivPerm k n (QuotientGroup.mk g) = σ := by
  -- This exposes the quotient of the monomial subgroup on which the equivalence was defined.
  change monomialQuotientMulEquivPerm k (n + 1) (QuotientGroup.mk g) = σ
  exact monomialQuotientMulEquivPerm_mk_eq k (n + 1) _ hg

/-- The Weyl-group equivalence sends the class of a permutation matrix to that permutation. -/
@[simp]
theorem glTitsSystemWeylGroupMulEquivPerm_mk_permutationGL (σ : Equiv.Perm (Fin (n + 1))) :
    glTitsSystemWeylGroupMulEquivPerm k n
      (QuotientGroup.mk ⟨permutationGL (k := k) σ,
        by simpa only [glTitsSystem_subgroupN] using permutationGL_mem_monomialGL σ⟩) = σ :=
  glTitsSystemWeylGroupMulEquivPerm_mk_eq_of_eq_diagGL_mul_permutationGL k n _ (d := 1)
    (by rw [map_one, one_mul])

/-- The inverse Weyl-group equivalence sends a coordinate permutation to the class of its
permutation matrix. -/
@[simp]
theorem glTitsSystemWeylGroupMulEquivPerm_symm_apply (σ : Equiv.Perm (Fin (n + 1))) :
    (glTitsSystemWeylGroupMulEquivPerm k n).symm σ =
      QuotientGroup.mk ⟨permutationGL (k := k) σ,
        by simpa only [glTitsSystem_subgroupN] using permutationGL_mem_monomialGL σ⟩ := by
  apply (glTitsSystemWeylGroupMulEquivPerm k n).injective
  simp

/-- The `i`-th simple reflection acts by swapping coordinates `i` and `i + 1`. -/
@[simp]
theorem glTitsSystemWeylGroupMulEquivPerm_simpleRep (i : Fin n) :
    glTitsSystemWeylGroupMulEquivPerm k n
      (QuotientGroup.mk (glTitsSystemSimpleRep k n i)) =
        Equiv.swap i.castSucc i.succ :=
  glTitsSystemWeylGroupMulEquivPerm_mk_eq_of_eq_diagGL_mul_permutationGL k n _ (d := 1)
    (by rw [coe_glTitsSystemSimpleRep, map_one, one_mul])

/-- The `i`-th simple reflection acts by swapping coordinates `i` and `i + 1`. -/
theorem glTitsSystemWeylGroupMulEquivPerm_glTitsSystemSimple (i : Fin n) :
    glTitsSystemWeylGroupMulEquivPerm k n (glTitsSystemSimple k n i) =
      Equiv.swap i.castSucc i.succ :=
  glTitsSystemWeylGroupMulEquivPerm_simpleRep k n i

/-- Distinct indices give distinct simple reflections. -/
theorem glTitsSystemSimple_injective : Function.Injective (glTitsSystemSimple k n) := by
  intro i j h
  have h' := congrArg (fun s : (glTitsSystem k n).simple ↦
    glTitsSystemWeylGroupMulEquivPerm k n s i.castSucc) h
  simp only [glTitsSystemWeylGroupMulEquivPerm_glTitsSystemSimple, Equiv.swap_apply_left] at h'
  rw [Equiv.swap_apply_def] at h'
  split_ifs at h' with h₁ h₂
  · exact Fin.castSucc_injective n h₁
  · simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h₂ h'
    omega
  · exact absurd h' (Fin.castSucc_lt_succ (i := i)).ne'

/-- The simple reflections of the standard `GLₙ₊₁` Tits system are the classes corresponding to
the adjacent transpositions under the identification of its Weyl group with permutations. -/
theorem glTitsSystem_simple_eq_preimage :
    (glTitsSystem k n).simple = glTitsSystemWeylGroupMulEquivPerm k n ⁻¹'
      Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ := by
  ext w
  simp only [glTitsSystem_simple, Set.mem_range, Set.mem_preimage]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (glTitsSystemWeylGroupMulEquivPerm_simpleRep k n i).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (glTitsSystemWeylGroupMulEquivPerm k n).injective
      (by rw [glTitsSystemWeylGroupMulEquivPerm_simpleRep, hi])⟩

/-- In the standard Tits system of `GL₂(k)`, the standard parabolic subgroup of the empty set of
simple reflections is the upper triangular subgroup. -/
theorem glTitsSystem_one_standardParabolic_empty :
    (glTitsSystem k 1).standardParabolic ∅ = GL2Borel k := by
  rw [TitsSystem.standardParabolic_empty, glTitsSystem_subgroupB]

variable {k} in
/-- In the standard Tits system of `GL₂(k)`, the standard parabolic subgroup of the empty set of
simple reflections consists of the matrices with lower left entry `0`. -/
theorem mem_glTitsSystem_one_standardParabolic_empty_iff {g : GL (Fin 2) k} :
    g ∈ (glTitsSystem k 1).standardParabolic ∅ ↔ g 1 0 = 0 := by
  rw [glTitsSystem_one_standardParabolic_empty, GL2Borel.mem_iff]

end TitsSystem

end

end TauCeti
