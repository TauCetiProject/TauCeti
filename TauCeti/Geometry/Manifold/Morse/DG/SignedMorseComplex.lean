/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex
public import TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Slice
import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation

/-!
# The augmented Barraud–Cornea complex is the integral Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient satisfying the Morse–Smale condition, orientations `𝔬` of its unstable manifolds,
and `S` a twisting chain system on its trajectory spaces, with coefficients in a commutative ring
`R`, that gives each trajectory between critical points of consecutive index its sign for `𝔬`, as
the oriented fundamental chains of the trajectory spaces of index difference one do. The augmented
complex `𝒦` of the Barraud–Cornea cocycle of `S`
(`TauCeti.TwistingCocycle.augmentedCochainComplex`) is the complex of free modules on the critical
points, the critical point `x` in degree `-ind x`, whose differential has the augmentations
`ε(m x y)` of the entries of the cocycle as matrix. With coefficients acted on trivially through
`ε`, such as the chains on the fibre of a trivial fibration, the DG Morse complex only sees `𝒦`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTrivialActionIso`). Here:

* the augmented matrix is the matrix of the integral Morse boundary coefficients
  (`augmentedMatrix_barraudCorneaCocycle_eq_signedMorseBoundaryCoeff`): between critical points of
  consecutive index the augmentation of an entry is the sum of the coefficients of the
  trajectories, which are their signs, and elsewhere both vanish
  (`loopChainAugmentation_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff`, entry by entry);
* in particular, if `q` is the only critical point of index `0`, every entry `m x q` has
  augmentation zero, since the integral Morse boundary never reaches `q`
  (`loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero_of_trajectorySign`);
* hence `𝒦` is the integral Morse chain complex with coefficients in `R` (`signedMorseComplex`),
  extended along `n ↦ -n` (`augmentedCochainComplexIsoSignedMorseComplex`), each critical point
  going to itself;
* so the cohomology of `𝒦` in degree `-n` is the integral Morse homology with coefficients in `R`
  in degree `n` (`augmentedHomologyIsoSignedMorseHomology`).

Over a semisimple ring, for coefficients acted on trivially and in particular for the DG local
system of the trivial fibration `Y × F → Y`, the Künneth isomorphisms of the DG Morse complex
therefore have the Morse homology of `f` as second factor
(`dgMorseHomologyTrivialActionSignedMorseKunnethIso`,
`dgMorseHomologyFstSignedMorseKunnethIso`): the DG Morse homology of the trivial fibration is
`⨁_{p + q = n} Hᵖ(C_*(F)) ⊗ H^q(C)`, where `C` is the integral Morse complex of `f` with
coefficients in `R` extended along `n ↦ -n`. Over a principal ideal domain such as `ℤ`, the
augmented complex is the second factor of the Künneth sequence with its `Tor₁` terms
(`TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyFstKunnethShortComplex_shortExact`), and
`augmentedHomologyIsoSignedMorseHomology` identifies its cohomology with integral Morse homology.
Over `ZMod 2`, where the signs are all `1`, the comparison with the mod-two Morse complex is in
`TauCeti.Geometry.Manifold.Morse.DG.MorseComplex`.

The declarations cited without a prefix are in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `augmentedCochainComplexIsoSignedMorseComplex`: the augmented complex is the extension of the
  integral Morse complex along `n ↦ -n`.
* `augmentedHomologyIsoSignedMorseHomology`: its cohomology in degree `-n` is the integral Morse
  homology in degree `n`.
* `dgMorseHomologyTrivialActionSignedMorseKunnethIso`,
  `dgMorseHomologyFstSignedMorseKunnethIso`: over a semisimple ring, the Künneth isomorphisms of
  the DG Morse complex with the cohomology of the extended integral Morse complex as second
  factor, for coefficients acted on trivially and for the trivial fibration.

## Main results

* `loopChainAugmentation_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff`: the augmentation of
  an entry of the cocycle is the integral Morse boundary coefficient.
* `augmentedMatrix_barraudCorneaCocycle_eq_signedMorseBoundaryCoeff`: the augmented matrix is the
  matrix of the integral Morse boundary coefficients.
* `loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero_of_trajectorySign`: at
  a unique critical point of index `0`, the entries ending there have augmentation zero.
* `extendXIso_hom_augmentedCochainComplexIsoSignedMorseComplex_hom_f_basis`: the isomorphism sends
  each critical point to itself.
* `homologyπ_augmentedHomologyIsoSignedMorseHomology_hom`: the isomorphism in homology sends the
  class of a cocycle to the class of its image in the Morse complex.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
-/

public section

noncomputable section

open CategoryTheory MulOpposite Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

universe u

section Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))

/-! ### The augmented matrix -/

/-- **An entry of the augmented Barraud–Cornea matrix is an integral Morse boundary coefficient.**
If the chain of `S` on the trajectory space `L(x, y)` gives every trajectory its sign for the
orientations `𝔬` when `ind x = ind y + 1`, then the augmentation of the entry at `(x, y)` of the
Barraud–Cornea cocycle of `S` is the coefficient of `y` in the integral Morse boundary of `x`, read
in `R`: between critical points of consecutive index it is the sum of the coefficients of the
trajectories, which are their signs, and elsewhere both vanish. -/
theorem loopChainAugmentation_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hSxy : ∀ (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w)) :
    loopChainAugmentation Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y) =
      (hX.signedMorseBoundaryCoeff 𝔬 x y : R) := by
  by_cases hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1
  · have := (h.finite_morseTrajectorySlice hf hxy).to_subtype
    set e := h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy
    have : Finite (hX.morseBrokenTrajectorySpace c x y) := .of_equiv _ e.symm
    set a := NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)
    rw [← augmentation_loopChainToGroupAlgebra, hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m,
      map_finsuppSum]
    simp only [MonoidAlgebra.augmentation_single]
    -- The sum of the coefficients of `a` is the sum of the signs of the trajectories, read on the
    -- middle-level slice through `e`.
    rw [Finsupp.sum, ← finsum_eq_sum_of_support_subset _ (Finsupp.fun_support_eq a).subset,
      signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hxy, signedTrajectoryCount_def,
      ← finsum_set_coe_eq_finsum_mem, ← eq_intCast (Int.castRingHom R),
      map_finsum _ (Set.toFinite _), ← finsum_comp_equiv e]
    exact finsum_congr fun w ↦ (hSxy hxy w).trans (eq_intCast (Int.castRingHom R) _).symm
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hxy, Int.cast_zero,
      ← TwistingCocycle.augmentedMatrix_apply]
    exact TwistingCocycle.augmentedMatrix_eq_zero _ _ (by omega)

include hS in
/-- **The augmented Barraud–Cornea matrix is the integral Morse boundary.** If the chain system `S`
gives every trajectory between critical points of consecutive index its sign for the orientations
`𝔬`, the augmented matrix of its Barraud–Cornea cocycle has as entry at `(x, y)` the coefficient of
`y` in the integral Morse boundary of `x`, read in `R`. -/
theorem augmentedMatrix_barraudCorneaCocycle_eq_signedMorseBoundaryCoeff :
    (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedMatrix (loopChainAugmentation Y y₀ R) =
      Matrix.of fun x y ↦ (hX.signedMorseBoundaryCoeff 𝔬 x y : R) := by
  ext x y
  rw [Matrix.of_apply, TwistingCocycle.augmentedMatrix_apply]
  exact h.loopChainAugmentation_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff hf hdense hθ hc
    S 𝔬 (hS x y)

/-- **At a unique minimum the cocycle has augmentation zero, with signs.** Let `q` be the only
critical point of index `0`, and let the chain of `S` give every trajectory ending at `q` from a
critical point of index `1` its sign for the orientations `𝔬`, as the oriented fundamental chains
of the trajectory spaces do. Then, over every commutative ring, every entry `m x q` of the
Barraud–Cornea cocycle of `S` ending at `q` has augmentation zero: the two trajectories from a
critical point of index `1` to `q` carry opposite signs, and every other entry has nonzero degree.
This is the integral form of
`IsMorseSmale.loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero`, which
weights every trajectory `1` and needs `2 = 0`. -/
theorem loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero_of_trajectorySign
    {q : criticalPoints 𝓘(ℝ, E) f}
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → manifoldMorseIndex 𝓘(ℝ, E) f y = 0 → y = q)
    (hSq : ∀ (x : criticalPoints 𝓘(ℝ, E) f)
      (hxq : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
      (w : hX.morseBrokenTrajectorySpace c x q),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x q 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart q) (𝔬.orientation x) (𝔬.orientation q) hxq
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x q) hxq w))
    (x : criticalPoints 𝓘(ℝ, E) f) :
    loopChainAugmentation Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x q) = 0 := by
  rw [h.loopChainAugmentation_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff hf hdense hθ hc S
    𝔬 (hSq x), h.signedMorseBoundaryCoeff_eq_zero_of_unique_index_zero hf 𝔬 huniq, Int.cast_zero]

end Matrix

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))

/-! ### The augmented complex -/

include hS in
/-- **The augmented Barraud–Cornea complex is the integral Morse complex.** If the chain system `S`
gives every trajectory between critical points of consecutive index its sign for the orientations
`𝔬`, the augmented complex of its Barraud–Cornea cocycle is the integral Morse chain complex of `f`
with coefficients in `R`, extended along `n ↦ -n` to a cochain complex indexed by `ℤ`. The
isomorphism sends each critical point to itself
(`extendXIso_hom_augmentedCochainComplexIsoSignedMorseComplex_hom_f_basis`). -/
def augmentedCochainComplexIsoSignedMorseComplex :
    (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ R) ≅
      (h.signedMorseComplex 𝔬 hf R).extend ComplexShape.embeddingDownNat :=
  gradedMatrixComplexIsoExtendOfBasis (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      manifoldMorseIndex 𝓘(ℝ, E) f x) _ _ _ (fun _ ↦ Finsupp.basisSingleOne) fun n x q ↦ by
    rw [h.augmentedMatrix_barraudCorneaCocycle_eq_signedMorseBoundaryCoeff hf hdense hθ hc S 𝔬 hS,
      Matrix.of_apply, ← one_mul (hX.signedMorseBoundaryCoeff 𝔬 x q : R),
      ← signedMorseBoundaryAt_single_apply, ← signedMorseComplex_d_apply]
    -- The basis vectors are the single functions, with coordinates their values, in the terms of
    -- the Morse complex, which are the modules of finitely supported functions only after unfolding
    -- `ModuleCat.of`.
    rfl

/-- The isomorphism `augmentedCochainComplexIsoSignedMorseComplex` sends each critical point `x` of
Morse index `n`, a generator of the augmented complex in degree `j = -n`, to the critical point `x`
of the integral Morse complex in degree `n`. -/
@[simp]
theorem extendXIso_hom_augmentedCochainComplexIsoSignedMorseComplex_hom_f_basis {n : ℕ} {j : ℤ}
    (hj : ComplexShape.embeddingDownNat.f n = j)
    (x : {x : criticalPoints 𝓘(ℝ, E) f // -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = j}) :
    ((h.signedMorseComplex 𝔬 hf R).extendXIso ComplexShape.embeddingDownNat hj).hom.hom
        (((h.augmentedCochainComplexIsoSignedMorseComplex hf hdense hθ hc S 𝔬 hS).hom.f j).hom
          (gradedMatrixComplexBasis _ _ _ _ j x)) =
      Finsupp.single (⟨x, by simpa [← hj] using x.property⟩ :
        {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) 1 := by
  rw [augmentedCochainComplexIsoSignedMorseComplex]
  exact (extendXIso_hom_gradedMatrixComplexIsoExtendOfBasis_hom_f_basis _ _ _ _ _ _ hj x).trans
    (congrFun Finsupp.coe_basisSingleOne _)

/-- **The cohomology of the augmented Barraud–Cornea complex is integral Morse homology.** If the
chain system `S` gives every trajectory between critical points of consecutive index its sign for
the orientations `𝔬`, the cohomology in degree `-n` of the augmented complex of its Barraud–Cornea
cocycle is the integral Morse homology of `f` with coefficients in `R` in degree `n`. -/
def augmentedHomologyIsoSignedMorseHomology (n : ℕ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ R)).homology (-(n : ℤ)) ≅
      (h.signedMorseComplex 𝔬 hf R).homology n :=
  HomologicalComplex.homologyMapIso
      (h.augmentedCochainComplexIsoSignedMorseComplex hf hdense hθ hc S 𝔬 hS) (-(n : ℤ)) ≪≫
    (h.signedMorseComplex 𝔬 hf R).extendHomologyIso ComplexShape.embeddingDownNat rfl

/-- The isomorphism `augmentedHomologyIsoSignedMorseHomology` sends the class of a cocycle of the
augmented complex in degree `-n` to the class of its image in the integral Morse complex under
`augmentedCochainComplexIsoSignedMorseComplex`. -/
@[reassoc (attr := simp)]
theorem homologyπ_augmentedHomologyIsoSignedMorseHomology_hom (n : ℕ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ R)).homologyπ (-(n : ℤ)) ≫
        (h.augmentedHomologyIsoSignedMorseHomology hf hdense hθ hc S 𝔬 hS n).hom =
      HomologicalComplex.cyclesMap
          (h.augmentedCochainComplexIsoSignedMorseComplex hf hdense hθ hc S 𝔬 hS).hom
          (-(n : ℤ)) ≫
        ((h.signedMorseComplex 𝔬 hf R).extendCyclesIso ComplexShape.embeddingDownNat rfl).hom ≫
          (h.signedMorseComplex 𝔬 hf R).homologyπ n := by
  simp [augmentedHomologyIsoSignedMorseHomology]

/-! ### The Künneth theorem over a semisimple ring -/

/-- **The Künneth theorem for the DG Morse complex with coefficients acted on trivially, through
integral Morse homology.** If the chains on the loops act on a DG local system `𝓕` through their
augmentation, and `S` gives every trajectory between critical points of consecutive index its sign
for the orientations `𝔬`, then over a semisimple ring `R`, for instance a field, the homology of
the DG Morse complex of `f` with coefficients in `𝓕` is

`Hⁿ ≅ ⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(C)`,

where `C` is the integral Morse chain complex of `f` with coefficients in `R` extended along
`n ↦ -n`, whose cohomology in degree `-k` is the Morse homology in degree `k`
(`augmentedHomologyIsoSignedMorseHomology`). -/
def dgMorseHomologyTrivialActionSignedMorseKunnethIso [IsSemisimpleRing R]
    (𝓕 : DGLocalSystem.{u} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology n ≅
      GradedObject.Monoidal.tensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ ((h.signedMorseComplex 𝔬 hf R).extend ComplexShape.embeddingDownNat).homology q)
        n :=
  hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S 𝓕 h𝓕 n ≪≫
    Pi.isoApp (GradedObject.Monoidal.tensorIso (Iso.refl _)
      ((HomologicalComplex.gradedHomologyFunctor _ _).mapIso
        (h.augmentedCochainComplexIsoSignedMorseComplex hf hdense hθ hc S 𝔬 hS))) n

/-- On the summand `Hᵖ(𝓕) ⊗ H^q(C)`, the inverse of
`dgMorseHomologyTrivialActionSignedMorseKunnethIso` is the map in cohomology of the inverse of
`augmentedCochainComplexIsoSignedMorseComplex` on the second factor, followed by the inverse of
`dgMorseHomologyTrivialActionKunnethIso` on the summand `Hᵖ(𝓕) ⊗ H^q(𝒦)`, which
`ι_dgMorseHomologyTrivialActionKunnethIso_inv` describes. -/
@[reassoc (attr := simp)]
theorem ι_dgMorseHomologyTrivialActionSignedMorseKunnethIso_inv [IsSemisimpleRing R]
    (𝓕 : DGLocalSystem.{u} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ ((h.signedMorseComplex 𝔬 hf R).extend ComplexShape.embeddingDownNat).homology q)
        p q n hpq ≫
        (h.dgMorseHomologyTrivialActionSignedMorseKunnethIso hf hdense hθ hc S 𝔬 hS 𝓕 h𝓕 n).inv =
      MonoidalCategory.whiskerLeft (𝓕.toCochainComplex.homology p) (HomologicalComplex.homologyMap
          (h.augmentedCochainComplexIsoSignedMorseComplex hf hdense hθ hc S 𝔬 hS).inv q) ≫
        GradedObject.Monoidal.ιTensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
          (fun q ↦ ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
            (loopChainAugmentation Y y₀ R)).homology q) p q n hpq ≫
          (hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S 𝓕 h𝓕 n).inv := by
  simp only [dgMorseHomologyTrivialActionSignedMorseKunnethIso, Iso.trans_inv, Pi.isoApp_inv,
    GradedObject.Monoidal.tensorIso_inv, Iso.refl_inv, Functor.mapIso_inv,
    GradedObject.Monoidal.ι_tensorHom_assoc, HomologicalComplex.gradedHomologyFunctor_obj,
    GradedObject.categoryOfGradedObjects_id, HomologicalComplex.gradedHomologyFunctor_map,
    MonoidalCategory.id_tensorHom]
  -- The second factor of the summand inclusion is an object of `gradedHomologyFunctor`, which is
  -- the cohomology of `𝒦` after unfolding the functor.
  rfl

/-- **The DG Morse homology of a trivial fibration, through integral Morse homology.** If `S` gives
every trajectory between critical points of consecutive index its sign for the orientations `𝔬`,
then over a semisimple ring `R`, for instance a field, the homology of the DG Morse complex of `f`
with coefficients in the DG local system `C_*(F')` of the projection `Y × F → Y` is

`Hⁿ ≅ ⨁_{p + q = n} Hᵖ(C_*(F)) ⊗ H^q(C)`,

where `C_*(F)` is the complex of chains on the fibre of the projection and `C` is the integral
Morse chain complex of `f` with coefficients in `R` extended along `n ↦ -n`, whose cohomology in
degree `-k` is the Morse homology in degree `k` (`augmentedHomologyIsoSignedMorseHomology`). -/
def dgMorseHomologyFstSignedMorseKunnethIso [IsSemisimpleRing R] (F : Type u) [TopologicalSpace F]
    (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        (fibrationLocalSystem R (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ (liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F))
          y₀).toCochainComplex.homology p)
        (fun q ↦ ((h.signedMorseComplex 𝔬 hf R).extend ComplexShape.embeddingDownNat).homology q)
        n :=
  hX.dgMorseHomologyFstKunnethIso hf hdense hθ hc S F n ≪≫
    Pi.isoApp (GradedObject.Monoidal.tensorIso (Iso.refl _)
      ((HomologicalComplex.gradedHomologyFunctor _ _).mapIso
        (h.augmentedCochainComplexIsoSignedMorseComplex hf hdense hθ hc S 𝔬 hS))) n

/-- The inverse of `dgMorseHomologyFstSignedMorseKunnethIso`, followed by the map in homology of
transport, is the inverse of `dgMorseHomologyTrivialActionSignedMorseKunnethIso` for the chains on
the fibre, which `ι_dgMorseHomologyTrivialActionSignedMorseKunnethIso_inv` describes on each
summand. -/
@[reassoc]
theorem dgMorseHomologyFstSignedMorseKunnethIso_inv_comp_homologyMap [IsSemisimpleRing R]
    (F : Type u) [TopologicalSpace F] (n : ℤ) :
    (h.dgMorseHomologyFstSignedMorseKunnethIso hf hdense hθ hc S 𝔬 hS F n).inv ≫
        HomologicalComplex.homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n =
      (h.dgMorseHomologyTrivialActionSignedMorseKunnethIso hf hdense hθ hc S 𝔬 hS _
        (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).inv := by
  -- As for `dgMorseHomologyFstKunnethIso_inv_comp_homologyMap`, the source of the transport map is
  -- an object of `dgMorseComplexFunctor`, so the composite is reassociated up to unfolding.
  exact (Category.assoc _ _ _).trans <|
    whisker_eq _ (hX.dgMorseHomologyFstKunnethIso_inv_comp_homologyMap hf hdense hθ hc S F n)

end Complex

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
