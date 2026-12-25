/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.Data.Int.Interval
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex

/-!
# The integral Morse complex as the complex of a graded matrix

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, and `𝔬` orientations of the unstable manifolds. The **signed
Morse matrix** (`TauCeti.IsAdaptedPseudoGradient.signedMorseMatrix`) is the square matrix on the
critical points whose entry at `(p, q)` is the coefficient of `q` in the integral Morse boundary of
`p`, read in a ring `R`: the signed count of the trajectories from `p` to `q` when
`ind p = ind q + 1`, and `0` otherwise. Read by rows, as in `TauCeti.gradedMatrixComplex`, it is the
Morse boundary, so it lowers the Morse index by one and squares to zero
(`signedMorseMatrix_mul_self`).

Placing each critical point `p` in the cochain degree `c - ind p`, for an integer `c`, the matrix is
therefore the differential of a cochain complex of free modules on the critical points. This
complex is the integral Morse chain complex `signedMorseComplex` read along `j ↦ c - j`
(`gradedMatrixComplexIsoSignedMorseComplex`), each critical point going to itself. Its cohomology
in degree `c - j` is the integral Morse homology in degree `j`
(`gradedMatrixHomologyIsoSignedMorseHomology`), so the total rank of its cohomology over the
degrees `[c - dim M, c]` is the total rank of the Morse homology
(`sum_finrank_homology_gradedMatrixComplex_signedMorseMatrix`).

This is the form in which the Floer chain-rank and PSS comparisons, stated for an abstract Morse
complex given by a graded matrix, consume the Morse complex of an actual Morse–Smale pair.

The declarations cited without a prefix are in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.signedMorseMatrix`: the matrix of the integral Morse boundary.
* `gradedMatrixComplexIsoSignedMorseComplex`: the complex of the signed Morse matrix in the degrees
  `c - ind` is the integral Morse complex read along `j ↦ c - j`.
* `gradedMatrixHomologyIsoSignedMorseHomology`: its cohomology in degree `c - j` is the integral
  Morse homology in degree `j`.

## Main results

* `signedMorseMatrix_mul_self`: the signed Morse matrix squares to zero.
* `signedMorseComplex_d_basisSingleOne_repr`: the signed Morse matrix is the matrix of the
  differential of the integral Morse complex on the bases of critical points.
* `homologyπ_gradedMatrixHomologyIsoSignedMorseHomology_hom`: the isomorphism in homology sends the
  class of a cocycle to the class of its image in the Morse complex.
* `sum_finrank_homology_gradedMatrixComplex_signedMorseMatrix`: the total rank of the cohomology of
  the graded matrix complex is that of Morse homology.
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

section Matrix

variable (hX : IsAdaptedPseudoGradient f X) (𝔬 : MorseOrientation f X) (R : Type*) [Ring R]

/-- **The signed Morse matrix.** The square matrix on the critical points of `f` whose entry at
`(p, q)` is the coefficient `signedMorseBoundaryCoeff` of `q` in the integral Morse boundary of `p`,
read in `R`. Read by rows, it is the integral Morse boundary. -/
noncomputable def signedMorseMatrix :
    Matrix (criticalPoints 𝓘(ℝ, E) f) (criticalPoints 𝓘(ℝ, E) f) R :=
  Matrix.of fun p q ↦ (hX.signedMorseBoundaryCoeff 𝔬 p q : R)

variable {hX 𝔬 R}

@[simp]
theorem signedMorseMatrix_apply (p q : criticalPoints 𝓘(ℝ, E) f) :
    hX.signedMorseMatrix 𝔬 R p q = (hX.signedMorseBoundaryCoeff 𝔬 p q : R) :=
  (rfl)

/-- The signed Morse matrix over `R'` is the image of the signed Morse matrix over `R` under any
ring homomorphism `R → R'`, its entries being integers. -/
@[simp]
theorem map_signedMorseMatrix {R' : Type*} [Ring R'] (φ : R →+* R') :
    (hX.signedMorseMatrix 𝔬 R).map φ = hX.signedMorseMatrix 𝔬 R' := by
  ext p q
  simp

/-- A nonzero entry of the signed Morse matrix joins critical points of consecutive index. -/
theorem morseIndex_eq_add_one_of_signedMorseMatrix_ne_zero {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : hX.signedMorseMatrix 𝔬 R p q ≠ 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 :=
  hX.morseIndex_eq_add_one_of_signedMorseBoundaryCoeff_ne_zero (𝔬 := 𝔬) fun h0 ↦ hpq (by simp [h0])

/-- The signed Morse matrix raises the cochain degree `c - ind` by one. -/
theorem signedMorseMatrix_degree (c : ℤ) (p q : criticalPoints 𝓘(ℝ, E) f)
    (hpq : hX.signedMorseMatrix 𝔬 R p q ≠ 0) :
    c - (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) =
      c - (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) + 1 := by
  have := morseIndex_eq_add_one_of_signedMorseMatrix_ne_zero hpq
  omega

end Matrix

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (𝔬 : MorseOrientation f X)
  (hf : IsMorse 𝓘(ℝ, E) f) [Fintype (criticalPoints 𝓘(ℝ, E) f)]

include h hf in
/-- **The signed Morse matrix squares to zero**, since the integral Morse boundary does. -/
theorem signedMorseMatrix_mul_self (R : Type*) [Ring R] :
    hX.signedMorseMatrix 𝔬 R * hX.signedMorseMatrix 𝔬 R = 0 := by
  ext p q
  have hsum := finsum_signedMorseBoundaryCoeff_mul_eq_zero hf
    (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) p q
  rw [finsum_eq_sum_of_fintype] at hsum
  simp only [Matrix.mul_apply, signedMorseMatrix_apply, Matrix.zero_apply, ← Int.cast_mul,
    ← Int.cast_sum, hsum, Int.cast_zero]

section Complex

variable {R : Type*} [CommRing R] (c : ℤ)

omit [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
/-- **The signed Morse matrix is the matrix of the integral Morse differential.** On the bases of
critical points, the coordinate at `q` of the differential of the integral Morse complex applied to
`p` is the entry of the signed Morse matrix at `(p, q)`. -/
theorem signedMorseComplex_d_basisSingleOne_repr (n : ℕ)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1})
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = n}) :
    Finsupp.basisSingleOne.repr (((h.signedMorseComplex 𝔬 hf R).d (n + 1) n).hom
        (Finsupp.basisSingleOne p)) q =
      hX.signedMorseMatrix 𝔬 R p q := by
  rw [signedMorseMatrix_apply, ← one_mul (hX.signedMorseBoundaryCoeff 𝔬 p q : R),
    ← signedMorseBoundaryAt_single_apply, ← signedMorseComplex_d_apply]
  -- The basis vectors are the single functions, with coordinates their values, in the terms of the
  -- Morse complex, which are the modules of finitely supported functions only after unfolding
  -- `ModuleCat.of`.
  rfl

/-- **The integral Morse complex as a graded matrix complex.** With each critical point `p` placed
in the cochain degree `c - ind p`, the complex of the signed Morse matrix is the integral Morse
chain complex read along `j ↦ c - j`. The isomorphism sends each critical point to itself
(`extendXIso_hom_gradedMatrixComplexIsoSignedMorseComplex_hom_f_basis`). -/
noncomputable def gradedMatrixComplexIsoSignedMorseComplex :
    gradedMatrixComplex
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ c - manifoldMorseIndex 𝓘(ℝ, E) f p)
        (hX.signedMorseMatrix 𝔬 R) (signedMorseMatrix_degree c)
        (h.signedMorseMatrix_mul_self 𝔬 hf R) ≅
      (h.signedMorseComplex 𝔬 hf R).extend (ComplexShape.embeddingUpIntLE c) :=
  gradedMatrixComplexIsoExtendOfBasis (ComplexShape.embeddingUpIntLE c)
    (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p) _ _ _
    (fun _ ↦ Finsupp.basisSingleOne) (h.signedMorseComplex_d_basisSingleOne_repr 𝔬 hf)

/-- The isomorphism `gradedMatrixComplexIsoSignedMorseComplex` sends each critical point `p` of
Morse index `n`, a generator in degree `a = c - n`, to the critical point `p` of the integral Morse
complex in degree `n`. -/
@[simp]
theorem extendXIso_hom_gradedMatrixComplexIsoSignedMorseComplex_hom_f_basis {n : ℕ} {a : ℤ}
    (ha : (ComplexShape.embeddingUpIntLE c).f n = a)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // c - manifoldMorseIndex 𝓘(ℝ, E) f p = a}) :
    ((h.signedMorseComplex 𝔬 hf R).extendXIso (ComplexShape.embeddingUpIntLE c) ha).hom.hom
        (((h.gradedMatrixComplexIsoSignedMorseComplex 𝔬 hf c).hom.f a).hom
          (gradedMatrixComplexBasis _ _ _ _ a p)) =
      Finsupp.single (⟨p, by simp only [ComplexShape.embeddingUpIntLE_f] at ha; omega⟩ :
        {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = n}) 1 := by
  rw [gradedMatrixComplexIsoSignedMorseComplex]
  exact (extendXIso_hom_gradedMatrixComplexIsoExtendOfBasis_hom_f_basis _ _ _ _ _ _ _ ha p).trans
    (congrFun Finsupp.coe_basisSingleOne _)

/-- **The cohomology of the signed Morse matrix complex is integral Morse homology.** With each
critical point `p` placed in the cochain degree `c - ind p`, the cohomology of the complex of the
signed Morse matrix in degree `c - j` is the integral Morse homology in degree `j`. -/
noncomputable def gradedMatrixHomologyIsoSignedMorseHomology (j : ℕ) :
    (gradedMatrixComplex
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ c - manifoldMorseIndex 𝓘(ℝ, E) f p)
        (hX.signedMorseMatrix 𝔬 R) (signedMorseMatrix_degree c)
        (h.signedMorseMatrix_mul_self 𝔬 hf R)).homology (c - j) ≅
      (h.signedMorseComplex 𝔬 hf R).homology j :=
  HomologicalComplex.homologyMapIso (h.gradedMatrixComplexIsoSignedMorseComplex 𝔬 hf c) (c - j) ≪≫
    (h.signedMorseComplex 𝔬 hf R).extendHomologyIso (ComplexShape.embeddingUpIntLE c) rfl

/-- The isomorphism `gradedMatrixHomologyIsoSignedMorseHomology` sends the class of a cocycle of the
signed Morse matrix complex in degree `c - j` to the class of its image in the integral Morse
complex under `gradedMatrixComplexIsoSignedMorseComplex`. -/
@[reassoc (attr := simp)]
theorem homologyπ_gradedMatrixHomologyIsoSignedMorseHomology_hom (j : ℕ) :
    (gradedMatrixComplex
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ c - manifoldMorseIndex 𝓘(ℝ, E) f p)
        (hX.signedMorseMatrix 𝔬 R) (signedMorseMatrix_degree c)
        (h.signedMorseMatrix_mul_self 𝔬 hf R)).homologyπ (c - j) ≫
        (h.gradedMatrixHomologyIsoSignedMorseHomology 𝔬 hf c j).hom =
      HomologicalComplex.cyclesMap (h.gradedMatrixComplexIsoSignedMorseComplex 𝔬 hf c).hom
          (c - j) ≫
        ((h.signedMorseComplex 𝔬 hf R).extendCyclesIso (ComplexShape.embeddingUpIntLE c) rfl).hom ≫
          (h.signedMorseComplex 𝔬 hf R).homologyπ j := by
  simp [gradedMatrixHomologyIsoSignedMorseHomology]

/-- **Total rank.** The ranks of the cohomology of the signed Morse matrix complex, in the cochain
degrees `c - ind`, summed over the degrees `[c - dim M, c]`, add up to the total rank of the
integral Morse homology. -/
theorem sum_finrank_homology_gradedMatrixComplex_signedMorseMatrix :
    ∑ a ∈ Finset.Icc (c - Module.finrank ℝ E) c, Module.finrank R
        ((gradedMatrixComplex
          (fun p : criticalPoints 𝓘(ℝ, E) f ↦ c - manifoldMorseIndex 𝓘(ℝ, E) f p)
          (hX.signedMorseMatrix 𝔬 R) (signedMorseMatrix_degree c)
          (h.signedMorseMatrix_mul_self 𝔬 hf R)).homology a) =
      ∑ j ∈ Finset.range (Module.finrank ℝ E + 1),
        Module.finrank R ((h.signedMorseComplex 𝔬 hf R).homology j) := by
  rw [Finset.sum_Icc_sub_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦
    (h.gradedMatrixHomologyIsoSignedMorseHomology 𝔬 hf c j).toLinearEquiv.finrank_eq

end Complex

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
