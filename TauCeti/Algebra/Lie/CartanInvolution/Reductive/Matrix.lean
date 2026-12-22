/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Basic
import TauCeti.Algebra.Lie.Reductive.AdjointClosed
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Lie algebras of matrices closed under conjugate transpose are reductive

Let `𝕜` be `ℝ` or `ℂ` and let `L` be a real Lie subalgebra of `𝔤𝔩_n(𝕜)` closed under conjugate
transpose. For the inner product `⟪X, Y⟫ = Re tr(X Yᴴ)` the adjoint of `ad X` is `ad Xᴴ`
(`LieSubalgebra.isAdjointPair_reTraceForm_ad`), so the reductivity criterion for forms closed under
adjoints (`LinearMap.BilinForm.hasTrivialRadical_derivedSeries_one_of_adjointClosed`) shows that
the derived algebra `⁅L, L⁆` has trivial radical. As a Lie subalgebra of `𝔤𝔩_n(𝕜)`, `⁅L, L⁆` is
again closed under conjugate transpose, so `X ↦ -Xᴴ` is a Cartan involution of it (Knapp,
Prop. 6.28, `LieSubalgebra.isCartanInvolution_restrictNegConjTranspose`).

Hence `X ↦ -Xᴴ` is a reductive Cartan involution of `L`
(`LieSubalgebra.isReductiveCartanInvolution_restrictNegConjTranspose`). Through the API of
`LieEquiv.IsReductiveCartanInvolution`, `L` is reductive and splits as `L = 𝔷(L) ⊕ ⁅L, L⁆` with
`⁅L, L⁆` semisimple. For `𝕜 = ℝ` this applies to every Lie algebra of real matrices closed under
transposition, with `θ X = -Xᵀ`, such as the Lie algebra of a closed subgroup of `GL(n, ℝ)` stable
under transposition.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter I, §8, Chapter VI, §2, Proposition 6.28, and Chapter VII, §2.
-/

public section

open LieAlgebra Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSubalgebra

open TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  (L : LieSubalgebra ℝ (Matrix n n 𝕜)) (hL : ∀ X ∈ L, Xᴴ ∈ L)
include hL

/-- On a real Lie subalgebra of `𝔤𝔩_n(𝕜)` closed under conjugate transpose, the adjoint of every
`ad x` for `Re tr(X Yᴴ)` is the inner derivation `ad xᴴ`. -/
private theorem exists_isAdjointPair_reTraceForm (x : L) :
    ∃ x' : L, LinearMap.IsAdjointPair L.reTraceForm L.reTraceForm
      (LieModule.toEnd ℝ L L x') (LieModule.toEnd ℝ L L x) := by
  have hx : (⟨(x : Matrix n n 𝕜)ᴴᴴ, by simp⟩ : L) = x :=
    Subtype.ext (conjTranspose_conjTranspose _)
  have h := L.isAdjointPair_reTraceForm_ad ⟨_, hL _ x.property⟩ (by simp)
  rw [hx] at h
  exact ⟨_, h⟩

/-- **A real Lie algebra of matrices closed under conjugate transpose is reductive**: `X ↦ -Xᴴ`
is a reductive Cartan involution of it, that is, its restriction to `⁅L, L⁆` is a Cartan
involution. -/
theorem isReductiveCartanInvolution_restrictNegConjTranspose :
    (L.restrictNegConjTranspose hL).IsReductiveCartanInvolution := by
  set D := derivedSeries ℝ L 1
  set θ := L.restrictNegConjTranspose hL
  have : HasTrivialRadical ℝ D :=
    LinearMap.BilinForm.hasTrivialRadical_derivedSeries_one_of_adjointClosed _
      L.isSymm_reTraceForm.isRefl L.posDef_reTraceForm.anisotropic
      (exists_isAdjointPair_reTraceForm L hL)
  -- `⁅L, L⁆` as a Lie subalgebra `D'` of matrices, isomorphic to `D` through the inclusion.
  let D' : LieSubalgebra ℝ (Matrix n n 𝕜) := D.toLieSubalgebra.map L.incl
  let e : D ≃ₗ⁅ℝ⁆ D' := D.toLieSubalgebra.equivMapOfInjective L.incl Subtype.val_injective
  -- The `simps!` lemma for `equivMapOfInjective` is stated on the carrier of `K.toSubmodule`, which
  -- is `D` only up to unfolding, so `simp` cannot use it directly; we restate it on `D`.
  have he : ∀ y : D, (e y : Matrix n n 𝕜) = ((y : L) : Matrix n n 𝕜) :=
    fun y ↦ LieSubalgebra.equivMapOfInjective_toFun_coe L.incl D.toLieSubalgebra _ y
  have hD' : ∀ X ∈ D', Xᴴ ∈ D' := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨-(θ.derivedSeriesCongr 1 ⟨y, hy⟩ : L),
      D.neg_mem (θ.derivedSeriesCongr 1 ⟨y, hy⟩).property, ?_⟩
    simp [θ]
  have : HasTrivialRadical ℝ D' := hasTrivialRadical_of_equiv e
  refine (θ.isReductiveCartanInvolution_iff).mpr ⟨L.restrictNegConjTranspose_involutive hL,
    (LieEquiv.isCartanInvolution_iff_of_intertwine e fun x ↦ ?_).mp
      (D'.isCartanInvolution_restrictNegConjTranspose hD')⟩
  ext1
  simp [he, θ, D]

end LieSubalgebra
