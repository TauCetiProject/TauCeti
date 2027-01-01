/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.SubsetInversions
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Upper triangular representatives of the minuscule double cosets of `GL_n`

Let `R` be a discrete valuation ring with uniformizer `ϖ` and residue field `k`, let `K` be a field
and an `R`-algebra in which `ϖ` is not zero, and let `K₀ = GL_n(R)`. For `j ≤ n` let
`η_j = diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ` (`HeckeRing.GLn.minusculeDiag`). This file
gives upper triangular representatives of the left cosets of `K₀` in `K₀ η_j K₀`.

An *inversion* of a set `I` of indices is a pair `a < b` with `a ∈ I` and `b ∉ I`, that is, an
inversion (`Finset.inversions`) of the word `i ↦ decide (i ∈ I)`. For a function `x` on the
inversions of `I` let `u_I(x)` be the unipotent matrix with entries `x` at the inversions of `I` and
`0` at the other places off the diagonal (`Finset.inversionUnipotent`), and let `ϖ^I` be the
diagonal matrix with entries `ϖ` at `I` and `1` elsewhere. The representatives are the matrices
`u_I(x) ϖ^I`, for the `j`-element sets `I`, with `x` running over a set of representatives modulo
`ϖ`. For a finite residue field of `q` elements the set `I` contributes `q ^ inv(I)` cosets, where
`inv(I)` is the number of inversions of `I`.

The matrices lie in different cosets: if `u_J(y) ϖ^J = u_I(x) ϖ^I k` with `k` integral, then
comparing entries gives `I = J` and `x ≡ y` modulo `ϖ`. They represent all cosets because the coset
`g K₀` in `K₀ η_j K₀` is determined by the kernel of the reduction of `gᵀ`
(`HeckeRing.GLn.mul_inv_mem_integralGL_iff_residueKer_eq`), that is, by the column space `W ⊆ kⁿ` of
the reduction of `g`, and `W` is spanned by the columns `b ∉ I` of `u_I(x)` for some `I` and `x`
over `k`, its reduced echelon basis (`Finset.exists_span_col_inversionUnipotent_eq`).

For `n = 2` and `j = 1` these are the representatives `!![π, α i; 0, 1]` and `diag(1, π)` of
`TauCeti.isCosetSystem_diagGL_upperTriangular`. The representatives in
`HeckeRing.GLn.isCosetSystem_minusculeDiag_transpose_reps` are indexed by the subspaces of the
residue space and are not explicit matrices.

## Main results

* `HeckeRing.GLn.isCosetSystem_minusculeDiag_upperTriangular`: the matrices `u_I(x) ϖ^I` represent
  the left cosets in `K₀ η_j K₀`.
* `HeckeRing.GLn.doubleCosetOperator_minusculeDiag_apply_eq_sum_upperTriangular`: the operator
  `[K₀ η_j K₀]` on `K₀`-invariant vectors as a sum over these matrices.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.
-/

public section

open DoubleCoset Finset IsLocalRing Matrix TauCeti UpperUnitriangularGroup

namespace HeckeRing.GLn

/-! ### Relations between the matrices `u_I(x) ϖ^I` -/

section Relations

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CommRing A]

/-- Let `D_I` be the diagonal matrix with entries `ϖ` at `I` and `1` elsewhere. If
`u_J(y) D_J = u_I(x) D_I k`, then the rows of `k` outside `I` are those of `u_J(y) D_J`, and this
expresses the rows in `I` of `u_J(y) D_J` through `k`. -/
private theorem apply_eq_of_mul_diagonal_eq {ϖ : A} {I J : Finset ι}
    {x : (univ.inversions fun i ↦ decide (i ∈ I)) → A}
    {y : (univ.inversions fun i ↦ decide (i ∈ J)) → A} {k : Matrix ι ι A}
    (h : (inversionUnipotent J y : Matrix ι ι A) * diagonal (fun a ↦ if a ∈ J then ϖ else 1) =
      inversionUnipotent I x * diagonal (fun a ↦ if a ∈ I then ϖ else 1) * k)
    {a : ι} (ha : a ∈ I) (b : ι) :
    inversionUnipotent J y a b * (if b ∈ J then ϖ else 1) = ϖ * k a b +
      ∑ c ∈ univ.erase a, inversionUnipotent I x a c *
        (inversionUnipotent J y c b * if b ∈ J then ϖ else 1) := by
  have hentry (a : ι) : inversionUnipotent J y a b * (if b ∈ J then ϖ else 1) =
      ∑ c, inversionUnipotent I x a c * (if c ∈ I then ϖ else 1) * k c b := by
    have hab := congrFun (congrFun h a) b
    rw [mul_diagonal, Matrix.mul_apply] at hab
    simpa only [mul_diagonal] using hab
  have hrow {c : ι} (hc : c ∉ I) :
      inversionUnipotent J y c b * (if b ∈ J then ϖ else 1) = k c b := by
    rw [hentry c, sum_eq_single c (fun d _ hd ↦ ?_) (by simp)]
    · simp [hc]
    · simp [hd.symm, hc]
  rw [hentry a, ← add_sum_erase _ _ (mem_univ a)]
  congr 1
  · simp [ha]
  · refine sum_congr rfl fun c hc ↦ ?_
    by_cases hcI : c ∈ I
    · simp [(ne_of_mem_erase hc).symm, hcI]
    · rw [hrow hcI, ite_eq_right hcI, mul_one]

/-- If `u_J(y) D_J = u_I(x) D_I k` with `ϖ` not a unit, then `I ⊆ J`. -/
private theorem subset_of_mul_diagonal_eq {ϖ : A} (hϖ : ¬ IsUnit ϖ) {I J : Finset ι}
    {x : (univ.inversions fun i ↦ decide (i ∈ I)) → A}
    {y : (univ.inversions fun i ↦ decide (i ∈ J)) → A} {k : Matrix ι ι A}
    (h : (inversionUnipotent J y : Matrix ι ι A) * diagonal (fun a ↦ if a ∈ J then ϖ else 1) =
      inversionUnipotent I x * diagonal (fun a ↦ if a ∈ I then ϖ else 1) * k) : I ⊆ J := by
  intro a ha
  by_contra haJ
  -- the entry at `(a, a)` reads `1 = ϖ * k a a`
  refine hϖ (IsUnit.of_mul_eq_one (k a a) ?_)
  have hsum := apply_eq_of_mul_diagonal_eq h ha a
  rw [sum_eq_zero fun c hc ↦ ?_] at hsum
  · simpa [haJ] using hsum.symm
  · have hca := ne_of_mem_erase hc
    rcases lt_or_gt_of_ne hca with hlt | hlt
    · simp [hca.symm, hlt.not_gt]
    · simp [hca, hlt.not_gt]

/-- If `u_I(y) D_I = u_I(x) D_I k`, then `x` and `y` are congruent modulo `ϖ`. -/
private theorem dvd_sub_of_mul_diagonal_eq {ϖ : A} {I : Finset ι}
    {x y : (univ.inversions fun i ↦ decide (i ∈ I)) → A} {k : Matrix ι ι A}
    (h : (inversionUnipotent I y : Matrix ι ι A) * diagonal (fun a ↦ if a ∈ I then ϖ else 1) =
      inversionUnipotent I x * diagonal (fun a ↦ if a ∈ I then ϖ else 1) * k)
    (p : univ.inversions fun i ↦ decide (i ∈ I)) : ϖ ∣ y p - x p := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain ⟨hab, ha, hb⟩ : a < b ∧ a ∈ I ∧ b ∉ I := mem_univ_inversions_decide_mem.1 hp
  -- the entry at `(a, b)` reads `y (a, b) = ϖ * k a b + x (a, b)`
  have hsum := apply_eq_of_mul_diagonal_eq h ha b
  rw [sum_eq_single b (fun c hc hcb ↦ ?_) (by simp [hab.ne'])] at hsum
  · refine ⟨k a b, ?_⟩
    rw [inversionUnipotent_apply_of_lt_of_mem_of_notMem x hab ha hb,
      inversionUnipotent_apply_of_lt_of_mem_of_notMem y hab ha hb,
      inversionUnipotent_apply_self, ite_eq_right hb, mul_one, mul_one, mul_one] at hsum
    rw [hsum, add_sub_cancel_right]
  · by_cases hcI : c ∈ I
    · simp [(ne_of_mem_erase hc).symm, hcI]
    · simp [hcb, hcI]

/-- If a ring homomorphism `f` sends `ϖ` to the unit `π`, it sends `u_I(x) ϖ^I` to
`u_I(f ∘ x) π^I`. -/
private theorem map_inversionUnipotent_mul_diagonal {B : Type*} [CommRing B] (f : A →+* B) {ϖ : A}
    {π : Bˣ} (hπ : f ϖ = π) (I : Finset ι) (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    ((inversionUnipotent I x : Matrix ι ι A) * diagonal fun a ↦ if a ∈ I then ϖ else 1).map f =
      (inversionUnipotent I (f ∘ x) *
        GeneralLinearGroup.diagonal fun a ↦ if a ∈ I then π else 1 : GL ι B) := by
  rw [Matrix.map_mul, diagonal_map (map_zero _), ← map_inversionUnipotent, Units.val_mul,
    GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.val_map_apply]
  congr 2 with a
  split_ifs <;> simp [hπ]

end Relations

/-! ### The coset system -/

section Cosets

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- For `x` integral and `#I = j ≤ n`, the matrix `u_I(x) ϖ^I` lies in `GL_n(R) η_j GL_n(R)`. -/
theorem inversionUnipotent_mul_diagonal_mem_doubleCoset (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (I : Finset (Fin n))
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → R) :
    inversionUnipotent I (algebraMap R K ∘ x) *
        GeneralLinearGroup.diagonal (fun a ↦ if a ∈ I then π else 1) ∈
      doubleCoset (minusculeDiag π n #I) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  have hdiag : diagonal (fun a ↦ if a ∈ I then ϖ else 1) *
      diagonal (fun a ↦ if a ∈ I then 1 else ϖ) = ϖ • (1 : Matrix (Fin n) (Fin n) R) := by
    rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1 with a
    split_ifs <;> simp
  rw [mem_doubleCoset_minusculeDiag_iff hϖ hπ (card_finset_fin_le I)]
  refine ⟨inversionUnipotent I x * diagonal fun a ↦ if a ∈ I then ϖ else 1,
    (diagonal fun a ↦ if a ∈ I then 1 else ϖ) * (inversionUnipotent I x)⁻¹.val,
    map_inversionUnipotent_mul_diagonal _ hπ I x, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), hdiag, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · have hu : (inversionUnipotent I x : Matrix (Fin n) (Fin n) R).det = 1 :=
      (mem_iff.1 (inversionUnipotent_mem_upperUnitriangularGroup I x)).det_eq_one
    rw [det_mul, hu, det_diagonal, prod_ite_mem, univ_inter, prod_const, one_mul]

/-- If `(u_I(x) ϖ^I)⁻¹ u_J(y) ϖ^J` is integral, for integral `x` and `y`, then the relation
`u_J(y) ϖ^J = u_I(x) ϖ^I k` holds already over `R`. -/
private theorem exists_mul_diagonal_eq_of_mem_integralGL (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {I J : Finset (Fin n)}
    {x : (univ.inversions fun i ↦ decide (i ∈ I)) → R}
    {y : (univ.inversions fun i ↦ decide (i ∈ J)) → R}
    (h : (inversionUnipotent I (algebraMap R K ∘ x) *
        GeneralLinearGroup.diagonal fun a ↦ if a ∈ I then π else 1)⁻¹ *
      (inversionUnipotent J (algebraMap R K ∘ y) *
        GeneralLinearGroup.diagonal fun a ↦ if a ∈ J then π else 1) ∈ integralGL R K (Fin n)) :
    ∃ k : Matrix (Fin n) (Fin n) R,
      (inversionUnipotent J y : Matrix (Fin n) (Fin n) R) *
          diagonal (fun a ↦ if a ∈ J then ϖ else 1) =
        inversionUnipotent I x * diagonal (fun a ↦ if a ∈ I then ϖ else 1) * k := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, Matrix.map_injective
    (IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ) ?_⟩
  dsimp only
  rw [map_inversionUnipotent_mul_diagonal _ hπ, Matrix.map_mul,
    map_inversionUnipotent_mul_diagonal _ hπ, ← GeneralLinearGroup.val_map_apply, ← Units.val_mul]
  exact congrArg Units.val (eq_mul_of_inv_mul_eq hk.symm)

/-- **The left cosets `u_I(x) ϖ^I GL_n(R)` are distinct**: for `I` of a given size, such a coset
determines `I` and the residues of the integral entries `x`. -/
private theorem injective_mk_inversionUnipotent_mul_diagonal (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (j : ℕ) {κ : Type*} {α : κ → R}
    (hα : Function.Injective (residue R ∘ α)) :
    Function.Injective fun p : (I : {I : Finset (Fin n) // #I = j}) ×
        ((univ.inversions fun i ↦ decide (i ∈ I.val)) → κ) ↦
      ((inversionUnipotent p.1.val (algebraMap R K ∘ α ∘ p.2) *
        GeneralLinearGroup.diagonal fun a ↦ if a ∈ p.1.val then π else 1 : GL (Fin n) K) :
          GL (Fin n) K ⧸ integralGL R K (Fin n)) := by
  rintro ⟨⟨I, hI⟩, c⟩ ⟨⟨J, hJ⟩, d⟩ h
  obtain ⟨k, hk⟩ := exists_mul_diagonal_eq_of_mem_integralGL hϖ hπ (QuotientGroup.eq.1 h)
  obtain rfl : I = J :=
    eq_of_subset_of_card_le (subset_of_mul_diagonal_eq hϖ.not_isUnit hk) (hJ.trans hI.symm).le
  congr 1
  refine funext fun p ↦ hα (Eq.symm ?_)
  rw [Function.comp_apply, Function.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  exact dvd_sub_of_mul_diagonal_eq hk p

/-- For `x` integral with reduction `x'`, the kernel of the reduction of `(u_I(x) ϖ^I)ᵀ` consists of
the `y` with `(y u_I(x'))_b = 0` for all `b ∉ I`. -/
private theorem mem_residueKer_transpose_iff (hϖ : Irreducible ϖ) (I : Finset (Fin n))
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → R) (y : Fin n → ResidueField R) :
    y ∈ ((inversionUnipotent I x : Matrix (Fin n) (Fin n) R) *
        diagonal fun a ↦ if a ∈ I then ϖ else 1)ᵀ.residueKer ↔
      ∀ b ∉ I, (y ᵥ* (inversionUnipotent I (residue R ∘ x) :
        Matrix (Fin n) (Fin n) (ResidueField R))) b = 0 := by
  rw [mem_residueKer, transpose_map, Matrix.map_mul, mulVec_transpose, ← vecMul_vecMul,
    ← GeneralLinearGroup.val_map_apply, map_inversionUnipotent, diagonal_map (map_zero _),
    funext_iff]
  refine forall_congr' fun b ↦ ?_
  rw [vecMul_diagonal]
  by_cases hb : b ∈ I <;> simp [hb, (residue_eq_zero_iff ϖ).2 hϖ.not_isUnit]

/-- **The left cosets `u_I(x) ϖ^I GL_n(R)` cover `GL_n(R) η_j GL_n(R)`**, for the `j`-element sets
`I` and `x` running over representatives of the residue classes. -/
private theorem exists_inv_mul_mem_integralGL (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {j : ℕ} (hj : j ≤ n) {κ : Type*} {α : κ → R} (hα : Function.Surjective (residue R ∘ α))
    {g : GL (Fin n) K}
    (hg : g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n))) :
    ∃ I : Finset (Fin n), #I = j ∧ ∃ c : (univ.inversions fun i ↦ decide (i ∈ I)) → κ,
      (inversionUnipotent I (algebraMap R K ∘ α ∘ c) *
        GeneralLinearGroup.diagonal fun a ↦ if a ∈ I then π else 1)⁻¹ * g ∈
          integralGL R K (Fin n) := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible (K := K) hϖ hπ
  obtain ⟨A, B, hA, hAB, hdet⟩ := (mem_doubleCoset_minusculeDiag_iff hϖ hπ hj _).1
    ((transpose_mem_doubleCoset_minusculeDiag_iff π j g).2 hg)
  -- the column space of the reduction of `g` is spanned by the columns `b ∉ I` of some `u_I(x)`
  obtain ⟨I, x, hW⟩ := exists_span_col_inversionUnipotent_eq
    (Submodule.span (ResidueField R) (Set.range (A.map (residue R)).row))
  choose c hc using fun p ↦ hα (x p)
  obtain ⟨A', B', hA', hAB', hdet'⟩ := (mem_doubleCoset_minusculeDiag_iff hϖ hπ
    (card_finset_fin_le I) _).1
    ((transpose_mem_doubleCoset_minusculeDiag_iff π #I _).2
      (inversionUnipotent_mul_diagonal_mem_doubleCoset hϖ hπ I (α ∘ c)))
  obtain rfl : A' = ((inversionUnipotent I (α ∘ c) : Matrix (Fin n) (Fin n) R) *
      diagonal fun a ↦ if a ∈ I then ϖ else 1)ᵀ := Matrix.map_injective hinj <| by
    dsimp only
    rw [hA', transpose_map, map_inversionUnipotent_mul_diagonal _ hπ,
      GeneralLinearGroup.coe_unop_transposeMulEquiv]
  have hker : A.residueKer = ((inversionUnipotent I (α ∘ c) : Matrix (Fin n) (Fin n) R) *
      diagonal fun a ↦ if a ∈ I then ϖ else 1)ᵀ.residueKer := by
    ext y
    have hx : residue R ∘ α ∘ c = x := funext hc
    rw [mem_residueKer_transpose_iff hϖ, mem_residueKer, hx]
    -- both sides say that `y` is orthogonal to this column space
    have h := congrArg (· ≤ LinearMap.ker (dotProductBilin (ResidueField R) (ResidueField R) y)) hW
    simp only [Submodule.span_le, Set.subset_def, Set.forall_mem_image, Set.forall_mem_range,
      Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, dotProductBilin_apply_apply] at h
    simp only [funext_iff, mulVec_apply, vecMul_apply, dotProduct_comm _ y, Pi.zero_apply]
    exact h.symm.to_iff
  have h := (mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA hAB hA' hAB').2 hker
  have hI : #I = j := by
    rw [← finrank_residueKer_eq_of_associated_det hϖ hAB' hdet', ← hker,
      finrank_residueKer_eq_of_associated_det hϖ hAB hdet]
  refine ⟨I, hI, c, ?_⟩
  rwa [← transpose_inv_mul_transpose_mem_integralGL_iff,
    GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv,
    GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv] at h

/-- **Upper triangular representatives of `K₀ η_j K₀`.** Let `K₀ = GL_n(R)` and `j ≤ n`, and let
`α : κ → R` be a system of representatives of the residue field. The matrices `u_I(α ∘ c) ϖ^I`, for
the `j`-element subsets `I` of `Fin n` and all functions `c` from the inversions of `I` to `κ`, name
each left coset of `K₀` in `K₀ η_j K₀` exactly once. -/
theorem isCosetSystem_minusculeDiag_upperTriangular (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) {κ : Type*} {α : κ → R}
    (hα : Function.Bijective (residue R ∘ α)) :
    Subgroup.IsCosetSystem (integralGL R K (Fin n)) (integralGL R K (Fin n)) (minusculeDiag π n j)
      fun p : (I : {I : Finset (Fin n) // #I = j}) ×
          ((univ.inversions fun i ↦ decide (i ∈ I.val)) → κ) ↦
        inversionUnipotent p.1.val (algebraMap R K ∘ α ∘ p.2) *
          GeneralLinearGroup.diagonal fun a ↦ if a ∈ p.1.val then π else 1 := by
  refine ⟨?_, fun g hg ↦ ?_, injective_mk_inversionUnipotent_mul_diagonal hϖ hπ j hα.injective⟩
  · rintro ⟨⟨I, rfl⟩, c⟩
    exact inversionUnipotent_mul_diagonal_mem_doubleCoset hϖ hπ I (α ∘ c)
  · obtain ⟨I, hI, c, hc⟩ := exists_inv_mul_mem_integralGL hϖ hπ hj hα.surjective hg
    exact Set.mem_iUnion.2 ⟨⟨⟨I, hI⟩, c⟩, (mem_leftCoset_iff _).2 hc⟩

/-- **`[K₀ η_j K₀]` as a sum over upper triangular matrices.** Let `K₀ = GL_n(R)` and `j ≤ n`, and
let `α : κ → R` be a system of representatives of the residue field. On a `K₀`-invariant vector `v`
of a representation `ρ` of `GL_n(K)`, the double coset operator of `K₀ η_j K₀` is
`v ↦ ∑_I ∑_c ρ(u_I(α ∘ c) ϖ^I) v`, over the `j`-element subsets `I` of `Fin n` and the functions `c`
from the inversions of `I` to `κ`. -/
theorem doubleCosetOperator_minusculeDiag_apply_eq_sum_upperTriangular {S V : Type*}
    [CommSemiring S] [AddCommMonoid V] [Module S V] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) {κ : Type*} [Fintype κ] {α : κ → R}
    (hα : Function.Bijective (residue R ∘ α)) (ρ : Representation S (GL (Fin n) K) V) {v : V}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard j,
        ∑ c : (univ.inversions fun i ↦ decide (i ∈ I)) → κ,
        ρ (inversionUnipotent I (algebraMap R K ∘ α ∘ c) *
          GeneralLinearGroup.diagonal fun a ↦ if a ∈ I then π else 1) v := by
  rw [Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (isCosetSystem_minusculeDiag_upperTriangular hϖ hπ hj hα) hv, finsum_eq_sum_of_fintype,
    Fintype.sum_sigma]
  exact (sum_subtype (univ.powersetCard j) (by simp [mem_powersetCard]) fun I ↦
    ∑ c : (univ.inversions fun i ↦ decide (i ∈ I)) → κ,
      ρ (inversionUnipotent I (algebraMap R K ∘ α ∘ c) *
      GeneralLinearGroup.diagonal fun a ↦ if a ∈ I then π else 1) v).symm

end Cosets

end HeckeRing.GLn
