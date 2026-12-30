/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Basic
import Mathlib.Algebra.DirectSum.LinearMap
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.LinearAlgebra.Dimension.TensorProduct
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.TensorProduct.Basic
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.Submodule.Prod.Basic
import TauCeti.LinearAlgebra.TensorProduct.Decomposition

/-!
# Weight patterns of endomorphisms

Let `A` be an endomorphism of a vector space `V` over a normed field `K`, and fix a real `q`. The
*weight pattern* of `A` records, for each integer `i`, the dimension `A.weightPattern q i` of the
sum of the eigenspaces of `A` at the eigenvalues of norm `(√q) ^ i = q ^ (i / 2)`; only eigenvalues
lying in `K` contribute. For a semisimple element `s` of a complex reductive group whose
eigenvalues on every representation have absolute values in `q ^ (ℤ / 2)`, the function
`(τ, i) ↦ (τ s).weightPattern q i` is the weight pattern of Ciubotaru and Harris, which detects the
positive real part of `s` up to conjugacy.

The pattern is built from the subspace `A.normEigenspace r`, the sum of the eigenspaces of `A` at
the eigenvalues of norm `r`: the `Module.End.eigenPart` of the whole space selected by `‖μ‖ = r`.
These subspaces are independent for distinct `r`.

The laws below concern an endomorphism that is *`q`-geometric and semisimple*: its eigenvectors
with eigenvalues of norm in `(√q) ^ ℤ` span the space, written
`⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤`. By `Module.End.iSup_normEigenspace_zpow_eq_top_iff` this
says that `A` is diagonalizable over `K` and that each of its eigenvalues has norm an integral power
of `√q`. Diagonalizability is needed for the tensor law: a unipotent Jordan block `J` of size two
has pattern `1` in degree `0`, while `J ⊗ J` has a two-dimensional `1`-eigenspace, so its pattern
is `2` in degree `0`. The condition passes to direct sums, tensor products, transposes and
inverses, so the laws below can be chained.

## Main definitions

* `Module.End.normEigenspace`: the sum of the eigenspaces at the eigenvalues of a given norm.
* `Module.End.weightPattern`: the dimension of `A.normEigenspace ((√q) ^ i)`.

## Main results

* `Module.End.weightPattern_eq_finsum`: on a finite-dimensional space, `A.weightPattern q i` is
  the sum of the geometric multiplicities `dim ker (A - μ)` over the eigenvalues `μ` of norm
  `(√q) ^ i`.
* `Module.End.finsum_weightPattern`: for `0 < q ≠ 1`, the pattern of a `q`-geometric semisimple
  endomorphism sums to `dim V`.
* `Module.End.trace_eq_finsum_weightPattern_mul`: for `0 < q ≠ 1`, an endomorphism acting on the
  norm eigenspace of `(√q) ^ i` of a `q`-geometric semisimple `A` by a scalar `c i` has trace
  `∑ᶠ i, n_A(i) c(i)`.
* `Module.End.weightPattern_prodMap`: patterns add under direct sums.
* `Module.End.weightPattern_one`: for `q ≠ 1` the identity has its whole dimension in degree `0`.
* `Module.End.weightPattern_tensorProduct`: for `0 < q ≠ 1` and `q`-geometric semisimple `A` and
  `B`, the pattern of `A ⊗ B` is the convolution `i ↦ ∑ᶠ j, n_A(j) n_B(i - j)`.
* `Module.End.weightPattern_eq_of_intertwine`: endomorphisms intertwined by a linear equivalence,
  in particular similar ones, have equal patterns.
* `Module.End.weightPattern_dualMap` and `LinearMap.GeneralLinearGroup.weightPattern_inv`: the
  transpose has the pattern of `A`, and the inverse of an automorphism has the reflected pattern
  `i ↦ n(-i)`. Together they give the pattern of the contragredient `(A⁻¹)ᵀ`.
* `Module.End.iSup_normEigenspace_zpow_prodMap_eq_top`,
  `Module.End.iSup_normEigenspace_zpow_tensorProduct_eq_top`,
  `Module.End.iSup_normEigenspace_zpow_dualMap_eq_top` and
  `LinearMap.GeneralLinearGroup.iSup_normEigenspace_zpow_inv_eq_top`: the `q`-geometric
  semisimple condition is preserved by direct sums, tensor products, transposes and inverses.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §10.1 (the weight pattern).

## Provenance

The `normEigenspace`-via-`eigenPart` design and the shape of the direct-sum, intertwining and
inverse lemmas follow the approach of @bwebste-tauceti-bot,
[Tau Ceti PR #64782](https://github.com/TauCetiProject/TauCeti/pull/64782).
-/

public section

open Module
open scoped TensorProduct

namespace Module.End

variable {K V W : Type*} [NormedField K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-! ### Norm eigenspaces -/

/-- The sum of the eigenspaces of `A` at the eigenvalues of norm `r`: the part of the whole space
selected by the eigenvalue condition `‖μ‖ = r`. -/
noncomputable def normEigenspace (A : End K V) (r : ℝ) : Submodule K V :=
  A.eigenPart ⊤ fun μ ↦ ‖μ‖ = r

/-- `A.normEigenspace r` is the supremum of the eigenspaces of `A` at the eigenvalues of norm
`r`. -/
lemma normEigenspace_def (A : End K V) (r : ℝ) :
    A.normEigenspace r = ⨆ (μ : K) (_ : ‖μ‖ = r), A.eigenspace μ := by
  rw [normEigenspace, eigenPart_def, top_inf_eq]

/-- Each eigenspace lies in the norm eigenspace of the norm of its eigenvalue. -/
lemma eigenspace_le_normEigenspace (A : End K V) (μ : K) :
    A.eigenspace μ ≤ A.normEigenspace ‖μ‖ :=
  A.normEigenspace_def ‖μ‖ ▸ le_iSup₂_of_le μ rfl le_rfl

/-- A subspace contains `A.normEigenspace r` exactly when it contains every eigenspace of `A` at
an eigenvalue of norm `r`. -/
lemma normEigenspace_le_iff {A : End K V} {r : ℝ} {p : Submodule K V} :
    A.normEigenspace r ≤ p ↔ ∀ μ : K, ‖μ‖ = r → A.eigenspace μ ≤ p := by
  rw [normEigenspace_def, iSup₂_le_iff]

/-- The subspaces `A.normEigenspace r` for distinct norms `r` are independent. -/
theorem iSupIndep_normEigenspace (A : End K V) : iSupIndep A.normEigenspace := fun r ↦
  (A.disjoint_eigenPart ⊤ (p := (‖·‖ = r)) (q := (‖·‖ ≠ r)) fun _ h h' ↦ h' h).mono_right
    (iSup₂_le fun _ hs ↦ A.eigenPart_mono ⊤ fun _ hμ ↦ hμ ▸ hs)

/-- On a finite-dimensional space, `A.normEigenspace r` has as dimension the sum of the dimensions
of the eigenspaces at the eigenvalues of norm `r`. -/
theorem finrank_normEigenspace [FiniteDimensional K V] (A : End K V) (r : ℝ) :
    finrank K (A.normEigenspace r) = ∑ᶠ (μ : K) (_ : ‖μ‖ = r), finrank K (A.eigenspace μ) := by
  have hind : iSupIndep fun μ : K ↦ ⨆ (_ : ‖μ‖ = r), A.eigenspace μ :=
    A.eigenspaces_iSupIndep.mono fun _ ↦ iSup_le fun _ ↦ le_rfl
  rw [normEigenspace_def, TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep hind]
  classical
  refine finsum_congr fun μ ↦ ?_
  rw [finsum_eq_if]
  split_ifs with h
  · rw [iSup_pos h]
  · rw [iSup_neg h, finrank_bot]

/-- The norm eigenspaces of the direct sum of two endomorphisms are the direct sums of theirs. -/
@[simp]
theorem normEigenspace_prodMap (A : End K V) (B : End K W) (r : ℝ) :
    normEigenspace (A.prodMap B) r = (A.normEigenspace r).prod (B.normEigenspace r) := by
  simp only [normEigenspace_def, eigenspace_prodMap, TauCeti.iSup_prod_submodule]

/-- A linear equivalence intertwining two endomorphisms carries the norm eigenspaces of the first
onto those of the second. -/
theorem map_normEigenspace_eq_of_intertwine {A : End K V} {B : End K W} (e : V ≃ₗ[K] W)
    (h : ∀ x, e (A x) = B (e x)) (r : ℝ) :
    (A.normEigenspace r).map e.toLinearMap = B.normEigenspace r := by
  simp only [normEigenspace_def, Submodule.map_iSup, TauCeti.eigenspace_eq_comap_of_intertwine h,
    Submodule.map_comap_eq_of_surjective e.surjective]

/-- The identity has the whole space as its norm eigenspace at `1`, and `⊥` at every other
norm. -/
@[simp]
theorem normEigenspace_one (r : ℝ) :
    (1 : End K V).normEigenspace r = if r = 1 then ⊤ else ⊥ := by
  split_ifs with hr
  · subst hr
    exact eq_top_iff.2 fun x _ ↦ norm_one (α := K) ▸ eigenspace_le_normEigenspace 1 1 (by simp)
  · refine eq_bot_iff.2 (normEigenspace_le_iff.2 fun μ hμ ↦ ?_)
    have h1 : (1 : K) - μ ≠ 0 := sub_ne_zero.2 fun h ↦ hr (by rw [← hμ, ← h, norm_one])
    have h : (1 : End K V) - μ • 1 = (1 - μ) • 1 := by rw [sub_smul, one_smul]
    rw [eigenspace_def, h, LinearMap.ker_smul _ _ h1, one_eq_id, LinearMap.ker_id]

/-- The tensor product of an eigenvector at an eigenvalue of norm `r` and one at an eigenvalue of
norm `s` lies in the norm eigenspace of `A ⊗ B` at `r * s`. -/
theorem map₂_mk_normEigenspace_le_normEigenspace_tensorProduct (A : End K V) (B : End K W)
    (r s : ℝ) :
    Submodule.map₂ (TensorProduct.mk K V W) (A.normEigenspace r) (B.normEigenspace s) ≤
      normEigenspace (TensorProduct.map A B) (r * s) := by
  simp only [normEigenspace_def, Submodule.map₂_iSup_left, Submodule.map₂_iSup_right]
  refine iSup₂_le fun ν hν ↦ iSup₂_le fun μ hμ ↦ ?_
  refine (map₂_mk_eigenspace_le_eigenspace_tensorProduct A B μ ν).trans ?_
  exact le_iSup₂_of_le (μ * ν) (by rw [norm_mul, hμ, hν]) le_rfl

/-! ### The `q`-geometric semisimple condition -/

/-- The norms `(√q) ^ i`, `i : ℤ`, are distinct for `0 < q ≠ 1`. -/
private lemma injective_sqrt_zpow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) :
    Function.Injective fun i : ℤ ↦ √q ^ i :=
  zpow_right_injective₀ (Real.sqrt_pos.2 hq₀) (by rwa [ne_eq, Real.sqrt_eq_one])

/-- **The `q`-geometric semisimple condition.** The eigenvectors of `A` at eigenvalues of norm in
`(√q) ^ ℤ` span the space exactly when `A` is diagonalizable over `K` and each of its eigenvalues
has norm an integral power of `√q`. -/
theorem iSup_normEigenspace_zpow_eq_top_iff {A : End K V} {q : ℝ} :
    ⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤ ↔
      ⨆ μ, A.eigenspace μ = ⊤ ∧ ∀ μ, A.HasEigenvalue μ → ∃ i : ℤ, ‖μ‖ = √q ^ i := by
  have hle : ⨆ i : ℤ, A.normEigenspace (√q ^ i) ≤ ⨆ (μ : K) (_ : ∃ i : ℤ, ‖μ‖ = √q ^ i),
      A.eigenspace μ :=
    iSup_le fun i ↦ normEigenspace_le_iff.2 fun μ hμ ↦ le_iSup₂_of_le μ ⟨i, hμ⟩ le_rfl
  refine ⟨fun h ↦ ⟨eq_top_iff.2 (h ▸ hle.trans (iSup_mono fun _ ↦ iSup_const_le)),
    fun μ hμ ↦ ?_⟩, fun ⟨hA, hgeom⟩ ↦ ?_⟩
  · -- The eigenspace of `μ` meets the span of the other eigenspaces only in `0`.
    by_contra hne
    exact hasEigenvalue_iff.1 hμ ((A.eigenspaces_iSupIndep μ).eq_bot_of_le
      ((le_top.trans (h ▸ hle)).trans
        (iSup₂_le fun ν hν ↦ le_iSup₂_of_le ν (fun h ↦ hne (h ▸ hν)) le_rfl)))
  · rw [← iSup_ne_bot_subtype A.eigenspace] at hA
    refine eq_top_iff.2 (hA ▸ iSup_le fun μ ↦ ?_)
    obtain ⟨i, hi⟩ := hgeom μ (hasEigenvalue_iff.2 μ.property)
    exact le_iSup_of_le i (hi ▸ A.eigenspace_le_normEigenspace μ)

/-- For `0 < q ≠ 1`, the norm eigenspaces at the norms `(√q) ^ i` of a `q`-geometric semisimple
endomorphism decompose the space. -/
theorem isInternal_normEigenspace_zpow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) {A : End K V}
    (hA : ⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤) :
    DirectSum.IsInternal fun i : ℤ ↦ A.normEigenspace (√q ^ i) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (A.iSupIndep_normEigenspace.comp (injective_sqrt_zpow hq₀ hq₁)) hA

/-- The `q`-geometric semisimple condition passes to direct sums. -/
theorem iSup_normEigenspace_zpow_prodMap_eq_top {q : ℝ} {A : End K V} {B : End K W}
    (hA : ⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤) (hB : ⨆ i : ℤ, B.normEigenspace (√q ^ i) = ⊤) :
    ⨆ i : ℤ, normEigenspace (A.prodMap B) (√q ^ i) = ⊤ := by
  simp only [normEigenspace_prodMap, TauCeti.iSup_prod_submodule, hA, hB, Submodule.prod_top]

/-- For `0 < q`, the `q`-geometric semisimple condition passes to tensor products: the pure
tensors of eigenvectors of `A` and `B` span `V ⊗ W`. -/
theorem iSup_normEigenspace_zpow_tensorProduct_eq_top {q : ℝ} (hq₀ : 0 < q) {A : End K V}
    {B : End K W} (hA : ⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤)
    (hB : ⨆ i : ℤ, B.normEigenspace (√q ^ i) = ⊤) :
    ⨆ i : ℤ, normEigenspace (TensorProduct.map A B) (√q ^ i) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← TensorProduct.map₂_mk_top_top_eq_top, ← hA, ← hB, Submodule.map₂_iSup_left]
  refine iSup_le fun j ↦ ?_
  rw [Submodule.map₂_iSup_right]
  refine iSup_le fun k ↦
    (map₂_mk_normEigenspace_le_normEigenspace_tensorProduct A B _ _).trans ?_
  rw [← zpow_add₀ (Real.sqrt_pos.2 hq₀).ne']
  exact le_iSup (fun i : ℤ ↦ normEigenspace (TensorProduct.map A B) (√q ^ i)) (j + k)

/-- On a finite-dimensional space, the `q`-geometric semisimple condition passes to the
transpose. -/
theorem iSup_normEigenspace_zpow_dualMap_eq_top [FiniteDimensional K V] {q : ℝ} {A : End K V}
    (hA : ⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤) :
    ⨆ i : ℤ, normEigenspace A.dualMap (√q ^ i) = ⊤ := by
  obtain ⟨hdiag, hgeom⟩ := iSup_normEigenspace_zpow_eq_top_iff.1 hA
  refine iSup_normEigenspace_zpow_eq_top_iff.2
    ⟨Submodule.eq_top_of_finrank_eq ?_, fun μ hμ ↦ hgeom μ ((hasEigenvalue_dualMap_iff A μ).1 hμ)⟩
  have hD := eigenspaces_iSupIndep A.dualMap
  have hV := A.eigenspaces_iSupIndep
  rw [TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep hD,
    Subspace.dual_finrank_eq,
    ← finrank_top K V, ← hdiag, TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep hV]
  exact finsum_congr fun μ ↦ finrank_eigenspace_dualMap A μ

/-! ### Weight patterns -/

/-- The weight pattern of an endomorphism `A` with respect to `q`: in degree `i`, the dimension
of the sum of the eigenspaces of `A` at the eigenvalues of norm `(√q) ^ i`, that is
`q ^ (i / 2)`. This follows Ciubotaru–Harris, §10.1, where `A` is the action of a semisimple group
element on a representation. Only eigenvalues lying in `K` contribute, and for a non-diagonalizable
`A` it counts eigenvectors, not generalized eigenvectors. -/
noncomputable def weightPattern (A : End K V) (q : ℝ) (i : ℤ) : ℕ :=
  finrank K (A.normEigenspace (√q ^ i))

/-- The weight pattern in degree `i` is the dimension of the norm eigenspace at `(√q) ^ i`. -/
lemma weightPattern_def (A : End K V) (q : ℝ) (i : ℤ) :
    A.weightPattern q i = finrank K (A.normEigenspace (√q ^ i)) := (rfl)

/-- **The weight pattern counts eigenvalues with geometric multiplicity.** On a
finite-dimensional space, `A.weightPattern q i` is the sum of the dimensions of the eigenspaces at
the eigenvalues of norm `(√q) ^ i`. -/
theorem weightPattern_eq_finsum [FiniteDimensional K V] (A : End K V) (q : ℝ) (i : ℤ) :
    A.weightPattern q i = ∑ᶠ (μ : K) (_ : ‖μ‖ = √q ^ i), finrank K (A.eigenspace μ) :=
  A.finrank_normEigenspace _

/-- The weight pattern of an endomorphism of the zero space vanishes. -/
@[simp]
theorem weightPattern_eq_zero_of_subsingleton [Subsingleton V] (A : End K V) (q : ℝ) (i : ℤ) :
    A.weightPattern q i = 0 :=
  finrank_zero_of_subsingleton

/-- **The weight pattern sums to the dimension.** For `0 < q ≠ 1`, the pattern of a `q`-geometric
semisimple endomorphism sums to `dim V`. -/
theorem finsum_weightPattern [FiniteDimensional K V] {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1)
    {A : End K V} (hA : ⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤) :
    ∑ᶠ i, A.weightPattern q i = finrank K V := by
  have h := isInternal_normEigenspace_zpow hq₀ hq₁ hA
  exact TauCeti.finsum_finrank_eq_finrank_of_isInternal h

/-- **The trace of an endomorphism that is scalar on the norm eigenspaces.** For `0 < q ≠ 1` and
a `q`-geometric semisimple endomorphism `A` of a finite-dimensional space, an endomorphism `B`
acting on each norm eigenspace `A.normEigenspace ((√q) ^ i)` by a scalar `c i` has trace
`∑ᶠ i, n_A(i) c(i)`, where `n_A` is the weight pattern of `A`. For `B = 1` and `c = 1`
this is the image in `K` of `Module.End.finsum_weightPattern`. -/
theorem trace_eq_finsum_weightPattern_mul [FiniteDimensional K V] {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q ≠ 1) {A : End K V} (hA : ⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤) {B : End K V}
    (c : ℤ → K) (hB : ∀ i, ∀ v ∈ A.normEigenspace (√q ^ i), B v = c i • v) :
    LinearMap.trace K V B = ∑ᶠ i, (A.weightPattern q i : K) * c i := by
  have h := isInternal_normEigenspace_zpow hq₀ hq₁ hA
  have hmaps (i : ℤ) : Set.MapsTo B (A.normEigenspace (√q ^ i)) (A.normEigenspace (√q ^ i)) :=
    fun v hv ↦ (hB i v hv).symm ▸ Submodule.smul_mem _ _ hv
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep h.submodule_iSupIndep
  have hres (i : ℤ) : B.restrict (hmaps i) = c i • LinearMap.id :=
    LinearMap.ext fun v ↦ Subtype.ext (hB i v v.property)
  rw [LinearMap.trace_eq_sum_trace_restrict' h hfin hmaps,
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun i hi ↦ ?_]
  · simp only [hres, map_smul, LinearMap.trace_id, smul_eq_mul, weightPattern_def, mul_comm]
  · rw [Set.Finite.coe_toFinset]
    refine fun hbot ↦ hi ?_
    dsimp only
    rw [weightPattern_def, Submodule.finrank_eq_zero.2 hbot, Nat.cast_zero, zero_mul]

/-- **Weight patterns add under direct sums.** -/
@[simp]
theorem weightPattern_prodMap [FiniteDimensional K V] [FiniteDimensional K W] (A : End K V)
    (B : End K W) (q : ℝ) (i : ℤ) :
    weightPattern (A.prodMap B) q i = A.weightPattern q i + B.weightPattern q i := by
  rw [weightPattern, normEigenspace_prodMap, Submodule.finrank_prod, weightPattern, weightPattern]

/-- **The weight pattern of the identity.** For `q ≠ 1`, the identity has pattern `dim V` in
degree `0` and zero elsewhere; for the one-dimensional trivial representation, the unit of the
tensor product, this is the indicator of `0`. -/
@[simp]
theorem weightPattern_one {q : ℝ} (hq₁ : q ≠ 1) (i : ℤ) :
    (1 : End K V).weightPattern q i = if i = 0 then finrank K V else 0 := by
  have h : √q ^ i = 1 ↔ i = 0 :=
    zpow_eq_one_iff_right₀ (Real.sqrt_nonneg q) (by rwa [ne_eq, Real.sqrt_eq_one])
  rw [weightPattern_def, normEigenspace_one]
  by_cases hi : i = 0
  · rw [ite_eq_left (h.2 hi), finrank_top, ite_eq_left hi]
  · rw [ite_eq_right (mt h.1 hi), finrank_bot, ite_eq_right hi]

/-- **Weight patterns of tensor products are convolutions.** For `0 < q ≠ 1` and `q`-geometric
semisimple endomorphisms `A` and `B` of finite-dimensional spaces, the pattern of `A ⊗ B` in degree
`i` is `∑ⱼ n_A(j) n_B(i - j)`. -/
theorem weightPattern_tensorProduct [FiniteDimensional K V] [FiniteDimensional K W] {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≠ 1) {A : End K V} {B : End K W}
    (hA : ⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤) (hB : ⨆ i : ℤ, B.normEigenspace (√q ^ i) = ⊤)
    (i : ℤ) :
    weightPattern (TensorProduct.map A B) q i =
      ∑ᶠ j, A.weightPattern q j * B.weightPattern q (i - j) := by
  -- The tensor products of the norm eigenspaces of `A` and `B` decompose `V ⊗ W`.
  let C (p : ℤ × ℤ) : Submodule K (V ⊗[K] W) :=
    Submodule.map₂ (TensorProduct.mk K V W) (A.normEigenspace (√q ^ p.1))
      (B.normEigenspace (√q ^ p.2))
  have hC : DirectSum.IsInternal C := DirectSum.IsInternal.tensorProduct
    (fun j : ℤ ↦ A.normEigenspace (√q ^ j)) (fun k : ℤ ↦ B.normEigenspace (√q ^ k))
    (isInternal_normEigenspace_zpow hq₀ hq₁ hA) (isInternal_normEigenspace_zpow hq₀ hq₁ hB)
  -- Grouping them by total degree gives the norm eigenspaces of `A ⊗ B`.
  have hle : (fun i ↦ ⨆ j, C (j, i - j)) ≤
      fun i ↦ normEigenspace (TensorProduct.map A B) (√q ^ i) :=
    fun i ↦ iSup_le fun j ↦
      (map₂_mk_normEigenspace_le_normEigenspace_tensorProduct A B _ _).trans_eq
      (by rw [← zpow_add₀ (Real.sqrt_pos.2 hq₀).ne', add_sub_cancel])
  have htop : ⨆ i, ⨆ j, C (j, i - j) = ⊤ :=
    eq_top_iff.2 (hC.submodule_iSup_eq_top ▸ iSup_le fun p ↦
      le_iSup₂_of_le (p.1 + p.2) p.1 (by simp))
  have heq := (((iSupIndep_normEigenspace (TensorProduct.map A B)).comp
    (injective_sqrt_zpow hq₀ hq₁)).le_iff_eq_of_iSup_eq_top htop).1 hle
  have hind : iSupIndep fun j ↦ C (j, i - j) :=
    hC.submodule_iSupIndep.comp fun _ _ h ↦ (Prod.ext_iff.1 h).1
  rw [weightPattern, show normEigenspace (TensorProduct.map A B) (√q ^ i) = ⨆ j, C (j, i - j) from
    (congrFun heq i).symm, TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep hind]
  exact finsum_congr fun j ↦ Submodule.finrank_map₂_tensorProductMk _ _

/-- **Intertwined endomorphisms have equal weight patterns.** In particular this holds for similar
endomorphisms, and for the actions of a group element on isomorphic representations. -/
theorem weightPattern_eq_of_intertwine {A : End K V} {B : End K W} (e : V ≃ₗ[K] W)
    (h : ∀ x, e (A x) = B (e x)) (q : ℝ) (i : ℤ) :
    A.weightPattern q i = B.weightPattern q i := by
  rw [weightPattern, weightPattern, ← map_normEigenspace_eq_of_intertwine e h,
    LinearEquiv.finrank_map_eq]

/-- Conjugation by a linear equivalence does not change the weight pattern. -/
@[simp]
theorem weightPattern_conj (e : V ≃ₗ[K] W) (A : End K V) (q : ℝ) (i : ℤ) :
    (e.conj A).weightPattern q i = A.weightPattern q i :=
  (weightPattern_eq_of_intertwine e (fun x ↦ by simp [LinearEquiv.conj_apply]) q i).symm

/-- **The transpose has the same weight pattern.** -/
@[simp]
theorem weightPattern_dualMap [FiniteDimensional K V] (A : End K V) (q : ℝ) (i : ℤ) :
    weightPattern A.dualMap q i = A.weightPattern q i := by
  simp only [weightPattern_eq_finsum, finrank_eigenspace_dualMap]

end Module.End

namespace LinearMap.GeneralLinearGroup

open Module.End

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]

/-- The norm eigenspaces of the inverse of an automorphism are those of the automorphism at the
inverse norms. -/
@[simp]
theorem normEigenspace_inv (g : GeneralLinearGroup K V) (r : ℝ) :
    normEigenspace ((g⁻¹ : GeneralLinearGroup K V) : End K V) r =
      normEigenspace (g : End K V) r⁻¹ := by
  rw [normEigenspace_def, normEigenspace_def, ← (Equiv.inv K).iSup_comp]
  refine iSup_congr fun μ ↦ ?_
  rw [Equiv.inv_apply, norm_inv, inv_eq_iff_eq_inv]
  exact iSup_congr fun _ ↦ genEigenspace_inv g μ 1

/-- The `q`-geometric semisimple condition passes to the inverse of an automorphism. -/
theorem iSup_normEigenspace_zpow_inv_eq_top {q : ℝ} {g : GeneralLinearGroup K V}
    (hg : ⨆ i : ℤ, normEigenspace (g : End K V) (√q ^ i) = ⊤) :
    ⨆ i : ℤ, normEigenspace ((g⁻¹ : GeneralLinearGroup K V) : End K V) (√q ^ i) = ⊤ := by
  simp only [normEigenspace_inv, ← zpow_neg]
  rw [← hg]
  exact neg_surjective.iSup_comp fun i : ℤ ↦ normEigenspace (g : End K V) (√q ^ i)

/-- **Inverting an automorphism reflects its weight pattern.** The pattern of `g⁻¹` in degree `i`
is that of `g` in degree `-i`. Combined with `Module.End.weightPattern_dualMap` this gives the
pattern `i ↦ n(-i)` of the contragredient `(g⁻¹)ᵀ`. -/
@[simp]
theorem weightPattern_inv (g : GeneralLinearGroup K V) (q : ℝ) (i : ℤ) :
    weightPattern ((g⁻¹ : GeneralLinearGroup K V) : End K V) q i =
      weightPattern (g : End K V) q (-i) := by
  rw [weightPattern, weightPattern, normEigenspace_inv, zpow_neg]

end LinearMap.GeneralLinearGroup
