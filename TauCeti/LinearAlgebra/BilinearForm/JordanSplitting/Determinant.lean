/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Parity
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# The determinant of a Jordan splitting

Let `N` be a Jordan splitting of a bilinear form `B` with respect to `π`. The Gram matrix of `B`
in a basis collected from bases of the constituents is block diagonal, with blocks `π ^ i` times
the Gram matrices of the unimodular rescalings of the constituents. So in any finite basis the
Gram determinant of `B` is `π ^ (∑ i, i * nᵢ)`, where `nᵢ` is the rank of `N i`, times the product
of the determinants of these rescalings, up to the square of a unit
(`LinearMap.BilinForm.IsJordanSplitting.exists_det_toMatrix_eq`). Over `ℤ_p` this is where the
compatibilities of a `p`-adic symbol with the determinant of a lattice come from: the valuation of
the determinant is `∑ i * nᵢ`, and its unit part is the product of the unit determinants of the
constituents up to a square.

## The lower constituents

Let `B` be a symmetric form on a finite free module over a local domain, with a Jordan splitting
`N` with respect to `π`, where `2 ∣ π`. The sum `L₍ⱼ₎` of the constituents of index at most `j` is
not an isometry invariant of `B` when `π = 2`, and neither is its Gram determinant up to squares.
Over `ℤ_[2]`, `⟨1⟩ ⊥ ⟨2⟩ ≅ ⟨3⟩ ⊥ ⟨6⟩`, as the vectors `(1, 1)` and `(-2, 1)` show, while
`3` is not a square. But if one of the constituents `N j` and `N (j + 1)` is even at its own scale
(of type II, possibly zero), then the Gram determinant of `L₍ⱼ₎` is an isometry invariant up to
squares and a factor in `1 + 2πR`
(`LinearMap.BilinForm.IsJordanSplitting.exists_sq_mul_det_toMatrix_eq_of_equivalent`). Over
`ℤ_[2]` the unit part of the determinant of `L₍ⱼ₎` is then an invariant modulo `4`. Conditions on
the determinants of the partial sums `L₍ⱼ₎` of this kind enter O'Meara's classification of
lattices over dyadic local fields (93:28). In the Conway–Sloane calculus of 2-adic symbols, sign
walking across such a `j` multiplies the determinant of `L₍ⱼ₎` by `5`, which is `1` modulo `4`.

The factor `1 + 2πR` cannot be dropped, even though, when `R` is `π`-adically complete, the sum
of the constituents of index at most `j` is an isometry invariant when both `N j` and `N (j + 1)`
are of type II
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_restrict_biSup_Iic_of_equivalent`). Over
`ℤ_[2]`, `⟨1⟩ ⊥ 2 !![0, 1; 1, 0] ≅ ⟨5⟩ ⊥ 2 !![2, 1; 1, 2]`
(`TauCeti.equivalent_toBilin'_unary_two_hyperbolic`) has its constituent of index `1` of type II,
and `!![0, 1; 1, 0] ⊥ ⟨2⟩ ≅ !![2, 1; 1, 2] ⊥ ⟨-6⟩` has its constituent of index `0` of type II;
in both, the determinants `1, 5` and `-1, 3` of the constituents of index `0` differ by the
nonsquare `5` modulo squares.

## Main results

* `LinearMap.BilinForm.IsJordanSplitting.exists_det_toMatrix_eq`: the Gram determinant of a form
  with a Jordan splitting is `π ^ (∑ i, i * nᵢ)` times the product of the determinants of the
  unimodular rescalings of the constituents, up to the square of a unit.
* `LinearMap.BilinForm.IsJordanSplitting.exists_sq_mul_det_toMatrix_eq_of_equivalent`: if `N j`
  or `N (j + 1)` is even at its own scale, then the Gram determinants of the sums of the
  constituents of index at most `j` of Jordan splittings of isometric forms agree up to a square
  and a factor in `1 + 2πR`.

## Implementation notes

Let `ε : B ≅ B'`, let `L₍ⱼ₎` and `K₍ⱼ₎` be the sums of the constituents of index at most `j` of the
two splittings, and let `p` be the projection to `L₍ⱼ₎` along the constituents of index above `j`.
Then `φ = p ∘ ε⁻¹` carries `B'` on `K₍ⱼ₎` to `B` on `L₍ⱼ₎` modulo `π ^ (j + 1)`, and the
self-pairings modulo `2 π ^ (j + 1)` when `N (j + 1)` is of type II
(`LinearMap.BilinForm.IsJordanSplitting.pow_succ_dvd_sub_apply_projectionOnto` and
`LinearMap.BilinForm.IsJordanSplitting.two_mul_pow_succ_dvd_sub_apply_projectionOnto`). So
`Pᵀ G P = G' - π ^ (j + 1) • E` for the Gram matrices `G` and `G'`, the matrix `P` of `φ`, and a
symmetric `E`, with even diagonal when `N (j + 1)` is of type II. The Gram matrix `G'` has a
symmetric partner `H` with `G' * H = π ^ j • 1`, with even diagonal when `N j` is of type II
(`LinearMap.BilinForm.IsJordanSplitting.exists_basis_restrict_biSup_Iic`), and
`LinearMap.BilinForm.IsSymm.exists_sq_mul_det_toMatrix_eq_of_dvd_sub`, with `a = π ^ j` and
`r = π`, compares the determinants.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §93, in particular 93:28.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

public section

open Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section Total

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}
  {N : ℕ → Submodule R M} {π : R}

/-- **The Gram determinant of a Jordan splitting.** Let `N` be a Jordan splitting of a bilinear
form `B` with respect to `π`, and let `d i` be finite bases of the constituents `N i`. In any
finite basis of the module, the Gram determinant of `B` is the square of a unit times
`π ^ (∑ i, i * nᵢ)` times the product of the Gram determinants of the unimodular rescalings
`h.constituentForm i` in the bases `d i`, where `nᵢ` is the rank of `N i`. These Gram
determinants are units, so over a discrete valuation ring with uniformizer `π` the valuation of the
determinant is `∑ i, i * nᵢ` and its unit part is the product of the unit determinants of the
constituents, up to a unit square. -/
theorem IsJordanSplitting.exists_det_toMatrix_eq [Nontrivial R] [Module.Finite R M]
    (h : B.IsJordanSplitting π N) {κ : ℕ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (d : ∀ i, Basis (κ i) R (N i)) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    ∃ u : Rˣ, (B.toMatrix b).det = (u : R) ^ 2 * π ^ (∑ i ∈ h.ranks.support, i * h.ranks i) *
      ∏ i ∈ h.ranks.support, ((h.constituentForm i).toMatrix (d i)).det := by
  classical
  have : Finite {i // N i ≠ ⊥} := h.hasFiniteSupport.to_subtype
  have : Fintype {i // N i ≠ ⊥} := Fintype.ofFinite _
  have hP : DirectSum.IsInternal fun i : {i // N i ≠ ⊥} ↦ N i :=
    DirectSum.isInternal_ne_bot_iff'.mpr h.isInternal
  -- Compare `b` with the basis collected from the `d i`, in which the Gram matrix is block
  -- diagonal with blocks `π ^ i • Cᵢ`.
  obtain ⟨u, hu⟩ := (Equivalent.refl B).exists_det_eq_unit_sq_mul_det b
    (hP.collectedBasis fun i ↦ d i)
  refine ⟨u, ?_⟩
  have hblock (i : ℕ) : ((B.restrict (N i)).toMatrix (d i)).det =
      π ^ (i * h.ranks i) * ((h.constituentForm i).toMatrix (d i)).det := by
    rw [← h.pow_smul_constituentForm i, map_smul, Matrix.det_smul, ← pow_mul,
      h.ranks_apply, Module.finrank_eq_card_basis (d i)]
  -- Only the nonzero constituents enter, and the others contribute `1`.
  have hsub : h.ranks.support ⊆ h.hasFiniteSupport.toFinset := fun i hi ↦
    (Set.Finite.mem_toFinset _).mpr fun hbot ↦ by
      rw [Finsupp.mem_support_iff, h.ranks_apply, hbot, finrank_bot] at hi
      exact hi rfl
  have hone (i : ℕ) (hi : i ∉ h.ranks.support) :
      π ^ (i * h.ranks i) * ((h.constituentForm i).toMatrix (d i)).det = 1 := by
    have h0 : h.ranks i = 0 := Finsupp.notMem_support_iff.mp hi
    have : IsEmpty (κ i) := by
      rw [← Fintype.card_eq_zero_iff, ← Module.finrank_eq_card_basis (d i), ← h.ranks_apply, h0]
    rw [h0, mul_zero, pow_zero, one_mul, Matrix.det_isEmpty]
  rw [hu, toMatrix_collectedBasis hP (fun i i' hii ↦ h.apply_eq_zero i i' fun e ↦ hii
      (Subtype.ext e)), Matrix.det_blockDiagonal', mul_assoc, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, Finset.prod_subset hsub fun i _ hi ↦ hone i hi,
    Finset.prod_subtype (p := fun i ↦ N i ≠ ⊥) (F := this) _ (fun i ↦ by simp)]
  simp only [hblock]

end Total

variable {R M M' : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R M'] {B : BilinForm R M} {N : ℕ → Submodule R M}
  {π : R}

/-- **The determinant of the lower constituents of a Jordan splitting.** Let `R` be a local
domain, `π ≠ 0` with `2 ∣ π`, for instance `ℤ_[2]` with `π = 2`. Let `B` be a symmetric form on a
finite free module, isometric to a form `B'`, and let `N` and `N'` be Jordan splittings of `B` and
`B'` with respect to `π`. Suppose that `N j` or `N (j + 1)` is even at its own scale (of type II,
possibly zero). Then in any bases of the sums of the constituents of index at most `j` of the two
splittings, the Gram determinant `d` of the first and `d'` of the second satisfy
`c ^ 2 * d = (1 + 2 π t) * d'` for some `c` and `t`. Over `ℤ_[2]` the two sums have constituents
of the same ranks, so `d = 2 ^ e u` and `d' = 2 ^ e u'` with units `u` and `u'`, and this says
`u ≡ u'` modulo `4`, since unit squares are `1` modulo `8`.

Neither the hypothesis nor the factor `1 + 2 π t` can be dropped: over `ℤ_[2]`,
`⟨1⟩ ⊥ ⟨2⟩ ≅ ⟨3⟩ ⊥ ⟨6⟩`, both constituents of index `0` and `1` being of type I, and
`⟨1⟩ ⊥ 2 !![0, 1; 1, 0] ≅ ⟨5⟩ ⊥ 2 !![2, 1; 1, 2]`, while `3` and `5` are not squares. -/
theorem IsJordanSplitting.exists_sq_mul_det_toMatrix_eq_of_equivalent [Module.Free R M]
    [Module.Finite R M] {B' : BilinForm R M'} {N' : ℕ → Submodule R M'}
    (h : B.IsJordanSplitting π N) (h' : B'.IsJordanSplitting π N') (hB : B.IsSymm)
    (hBB' : B.Equivalent B') (hπ : π ≠ 0) (h2 : 2 ∣ π) {j : ℕ}
    (htype : (∀ w ∈ N j, 2 * π ^ j ∣ B w w) ∨ ∀ w ∈ N (j + 1), 2 * π ^ (j + 1) ∣ B w w)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R ↥(⨆ i ∈ Set.Iic j, N i))
    (b' : Basis ι R ↥(⨆ i ∈ Set.Iic j, N' i)) :
    ∃ c t : R, c ^ 2 * ((B.restrict (⨆ i ∈ Set.Iic j, N i)).toMatrix b).det =
      (1 + 2 * π * t) * ((B'.restrict (⨆ i ∈ Set.Iic j, N' i)).toMatrix b').det := by
  have hπ' : π ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hπ
  obtain ⟨ε⟩ := _root_.id hBB'
  have : Module.Free R M' := .of_equiv ε.toLinearEquiv
  have : Module.Finite R M' := .equiv ε.toLinearEquiv
  have hB' : B'.IsSymm := ⟨fun x y ↦ by rw [← ε.symm.map_app, ← ε.symm.map_app, hB.eq]⟩
  obtain ⟨ι₀, _, _, b₀, H, hGH, -, hHd⟩ := h'.exists_basis_restrict_biSup_Iic hB' hπ j
  -- Project along the constituents of index above `j`, after pulling back by the isometry.
  refine (hB.restrict _).exists_sq_mul_det_toMatrix_eq_of_dvd_sub (hB'.restrict _)
    h2 b₀ hGH ((⨆ i ∈ Set.Iic j, N i).projectionOnto _
      (h.isCompl_biSup_Iic_biSup_Ici j) ∘ₗ ε.symm.toLinearMap ∘ₗ Submodule.subtype _)
    (fun x y ↦ ?_) ?_ b b'
  · simpa [ε.symm.map_app, ← pow_succ] using
      h.pow_succ_dvd_sub_apply_projectionOnto j (ε.symm x) (ε.symm y)
  · rcases htype with heven | hnext
    · exact .inl (hHd h2 (h.forall_two_mul_pow_dvd_of_equivalent h' hBB' hπ' h2 heven))
    · refine .inr fun x ↦ ?_
      simpa [ε.symm.map_app, ← pow_succ] using
        h.two_mul_pow_succ_dvd_sub_apply_projectionOnto h2 hnext (ε.symm x)

end LinearMap.BilinForm
