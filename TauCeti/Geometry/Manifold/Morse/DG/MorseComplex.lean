/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import TauCeti.Geometry.Manifold.Morse.Boundary.ChainComplex
public import TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration

/-!
# The augmented Barraud–Cornea complex is the mod-two Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient satisfying the Morse–Smale condition, and `S` a twisting chain system on its
trajectory spaces with coefficients in `ZMod 2`. The augmented complex `𝒦` of the Barraud–Cornea
cocycle of `S` (`TauCeti.TwistingCocycle.augmentedCochainComplex`) is the complex of free modules
on the critical points, the critical point `x` in degree `-ind x`, whose differential has the
augmentations `ε(m x y)` of the entries of the cocycle as matrix. With coefficients acted on
trivially through `ε`, such as the chains on the fibre of a trivial fibration, the DG Morse complex
only sees `𝒦` (`TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyTrivialActionKunnethIso`).

If `S` gives every trajectory between critical points of consecutive index the coefficient `1`, as
the mod-two fundamental chain of a finite set of points does, then:

* the augmented matrix is the matrix of the mod-two Morse boundary coefficients
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.augmentedMatrix_barraudCorneaCocycle`), between
  critical points of consecutive index by the count of trajectories and elsewhere since both
  vanish;
* hence `𝒦` is the mod-two Morse chain complex
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseComplex`), reindexed cohomologically: the
  extension of the Morse complex along `n ↦ -n` from `ℕ` to `ℤ`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.augmentedCochainComplexIsoMorseComplex`), which
  sends each critical point to itself;
* so the cohomology of `𝒦` in degree `-n` is the mod-two Morse homology in degree `n`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.augmentedHomologyIsoMorseHomology`).

For coefficients acted on trivially, and in particular for the DG local system of the trivial
fibration `Y × F → Y`, the Künneth isomorphisms of the DG Morse complex then have the mod-two Morse
homology of `f` as second factor
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseHomologyTrivialActionMorseKunnethIso`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseHomologyFstMorseKunnethIso`): the DG Morse
homology of the trivial fibration is `⨁_{p + q = n} Hᵖ(C_*(F)) ⊗ H^q(C)`, where `C` is the mod-two
Morse complex of `f` extended along `n ↦ -n`. Its cohomology `H^q(C)` vanishes for `q > 0` and is
the mod-two Morse homology `H_{-q}(f; ZMod 2)` for `q ≤ 0`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.augmentedHomologyIsoMorseHomology`). This is a
Künneth-type splitting of DG Morse homology. Neither the identification of the DG Morse homology of
the trivial fibration with `H_*(Y × F)` nor that of Morse homology with singular homology is made
here.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `augmentedCochainComplexIsoMorseComplex`: the augmented complex is the extension of the mod-two
  Morse complex along `n ↦ -n`.
* `augmentedHomologyIsoMorseHomology`: its cohomology in degree `-n` is the mod-two Morse homology
  in degree `n`.
* `dgMorseHomologyTrivialActionMorseKunnethIso`, `dgMorseHomologyFstMorseKunnethIso`: the Künneth
  isomorphisms of the DG Morse complex with the cohomology of the extended mod-two Morse complex
  as second factor, for coefficients acted on trivially and for the trivial fibration.

## Main results

* `augmentedMatrix_barraudCorneaCocycle`: the augmented matrix is the matrix of the mod-two Morse
  boundary coefficients.
* `extendXIso_hom_augmentedCochainComplexIsoMorseComplex_hom_f_basis`: the isomorphism sends each
  critical point to itself.
* `homologyπ_augmentedHomologyIsoMorseHomology_hom`: the isomorphism in homology sends the class of
  a cocycle to the class of its image in the Morse complex.
* `ι_dgMorseHomologyTrivialActionMorseKunnethIso_inv`,
  `dgMorseHomologyFstMorseKunnethIso_inv_comp_homologyMap`: the inverses of the two Künneth
  isomorphisms on each summand, in terms of those with the augmented complex as second factor.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex).
-/

public section

noncomputable section

open CategoryTheory MulOpposite Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

section Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2))
  (hS : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1)

include hS in
/-- **The augmented Barraud–Cornea matrix is the mod-two Morse boundary.** If the chain system `S`
gives every trajectory between critical points of consecutive index the coefficient `1`, the
augmented matrix of its Barraud–Cornea cocycle has as entry at `(x, y)` the coefficient of `y` in
the mod-two Morse boundary of `x`. -/
theorem augmentedMatrix_barraudCorneaCocycle :
    (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedMatrix
        (loopChainAugmentation Y y₀ (ZMod 2)) =
      Matrix.of (h.morseBoundaryCoeff hf) := by
  ext x y
  rw [Matrix.of_apply]
  by_cases hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1
  · rw [TwistingCocycle.augmentedMatrix_apply, ← TwistingCocycle.map_m]
    exact h.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff hf hdense hc hθ S hxy (hS x y hxy)
  · rw [h.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf hxy]
    exact TwistingCocycle.augmentedMatrix_eq_zero _ _ (by omega)

end Matrix

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2))
  (hS : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1)

/-- The critical points of cohomological degree `-n` are those of Morse index `n`. -/
private def degreeEquiv (n : ℕ) :
    {x : criticalPoints 𝓘(ℝ, E) f //
        -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = (ComplexShape.embeddingUpIntLE 0).f n} ≃
      {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} :=
  Equiv.subtypeEquivRight fun x ↦ by simp

/-- The term of degree `n` of the restriction of the augmented complex along `n ↦ -n` is the term of
degree `n` of the Morse complex, matching the generators. -/
private def augmentedRestrictionXIso (n : ℕ) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ (ZMod 2))).restriction (ComplexShape.embeddingUpIntLE 0)).X n ≅
      (h.morseComplex hf).X n :=
  ((gradedMatrixComplexBasis _ _ _ _ _).equiv Finsupp.basisSingleOne (degreeEquiv n)).toModuleIso

/-- The comparison `augmentedRestrictionXIso` sends each generator to the same critical point. -/
private theorem augmentedRestrictionXIso_hom_basis (n : ℕ) (x) :
    (augmentedRestrictionXIso h hf hdense hθ hc S n).hom.hom
        (gradedMatrixComplexBasis _ _ _ _ _ x) = Finsupp.single (degreeEquiv n x) 1 := by
  -- The morphism of `ModuleCat` underlying `LinearEquiv.toModuleIso` is the linear equivalence.
  exact (Module.Basis.equiv_apply _ _ _ _).trans (congrFun Finsupp.coe_basisSingleOne _)

include hS in
/-- The restriction of the augmented complex along `n ↦ -n` is the Morse complex. -/
private def augmentedRestrictionIso :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ (ZMod 2))).restriction (ComplexShape.embeddingUpIntLE 0) ≅
      h.morseComplex hf :=
  HomologicalComplex.Hom.isoOfComponents (augmentedRestrictionXIso h hf hdense hθ hc S)
    fun i j hij ↦ by
      obtain rfl : j + 1 = i := hij
      refine ModuleCat.hom_ext <| (gradedMatrixComplexBasis _ _ _ _ _).ext fun x ↦ ?_
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.restriction_d]
      rw [augmentedRestrictionXIso_hom_basis, gradedMatrixComplex_d_basis, map_sum,
        morseComplex_d_apply]
      simp_rw [map_smul, augmentedRestrictionXIso_hom_basis,
        h.augmentedMatrix_barraudCorneaCocycle hf hdense hθ hc S hS, Matrix.of_apply]
      rw [← (degreeEquiv j).symm.sum_comp]
      -- The sum is taken in the term of the Morse complex, whose module structure is that of the
      -- finitely supported functions only after unfolding `ModuleCat.of`.
      change (_ : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = j} →₀ ZMod 2) =
        ∑ q, h.morseBoundaryCoeff hf x ((degreeEquiv j).symm q) •
          Finsupp.single (degreeEquiv j ((degreeEquiv j).symm q)) 1
      ext q
      simp only [degreeEquiv, Equiv.subtypeEquivRight_apply_coe,
        Equiv.subtypeEquivRight_symm_apply_coe, morseBoundaryAt_single_apply, one_mul,
        Equiv.apply_symm_apply, Finsupp.smul_single_one]
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem q (Finset.mem_univ q)
        fun r _ hr ↦ Finsupp.single_eq_of_ne hr.symm, Finsupp.single_eq_same]

/-- The comparison with the Morse complex extends along `n ↦ -n`: no index is at the lower boundary
of this embedding, since every `n` is the target of the differential from `n + 1`. -/
private theorem hasLift_augmentedRestrictionIso_hom :
    (ComplexShape.embeddingUpIntLE 0).HasLift
      (augmentedRestrictionIso h hf hdense hθ hc S hS).hom :=
  fun _ hj ↦ ((ComplexShape.embeddingUpIntLE 0).not_boundaryGE_next rfl hj).elim

include hS in
/-- The comparison of the restriction along `n ↦ -n`, extended to a morphism from the augmented
complex to the extension of the Morse complex. -/
private def augmentedToExtend :
    (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ (ZMod 2)) ⟶
      (h.morseComplex hf).extend (ComplexShape.embeddingUpIntLE 0) :=
  (ComplexShape.embeddingUpIntLE 0).liftExtend (augmentedRestrictionIso h hf hdense hθ hc S hS).hom
    (hasLift_augmentedRestrictionIso_hom h hf hdense hθ hc S hS)

/-- The morphism `augmentedToExtend` is an isomorphism: in degree `-n` it is the comparison with the
Morse complex, and in positive degrees both complexes vanish. -/
private theorem isIso_augmentedToExtend : IsIso (augmentedToExtend h hf hdense hθ hc S hS) := by
  have (a : ℤ) : IsIso ((augmentedToExtend h hf hdense hθ hc S hS).f a) := by
    by_cases ha : ∃ n, (ComplexShape.embeddingUpIntLE 0).f n = a
    · obtain ⟨n, rfl⟩ := ha
      exact (ComplexShape.Embedding.isIso_liftExtend_f_iff _ _ _ rfl).2 inferInstance
    · -- Off the image of `n ↦ -n`, both terms vanish: there are no critical points of positive
      -- cohomological degree.
      have ha' : 0 < a := (ComplexShape.notMem_range_embeddingUpIntLE_iff 0 a).1 (by simpa using ha)
      exact Limits.isIso_of_source_target_iso_zero _
        (isZero_gradedMatrixComplex_X fun x ↦ by dsimp only; omega).isoZero
        (((h.morseComplex hf).isZero_extend_X _ a (by simpa using ha))).isoZero
  exact HomologicalComplex.Hom.isIso_of_components _

include hS in
/-- **The augmented Barraud–Cornea complex is the mod-two Morse complex.** If the chain system `S`
gives every trajectory between critical points of consecutive index the coefficient `1`, the
augmented complex of its Barraud–Cornea cocycle is the mod-two Morse chain complex of `f`, extended
along `n ↦ -n` to a cochain complex indexed by `ℤ`. The isomorphism sends each critical point to
itself (`extendXIso_hom_augmentedCochainComplexIsoMorseComplex_hom_f_basis`). -/
def augmentedCochainComplexIsoMorseComplex :
    (hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ (ZMod 2)) ≅
      (h.morseComplex hf).extend (ComplexShape.embeddingUpIntLE 0) :=
  haveI := isIso_augmentedToExtend h hf hdense hθ hc S hS
  asIso (augmentedToExtend h hf hdense hθ hc S hS)

/-- The isomorphism `augmentedCochainComplexIsoMorseComplex` sends each critical point `x` of Morse
index `n`, a generator of the augmented complex in degree `j = -n`, to the critical point `x` of the
Morse complex in degree `n`. -/
@[simp]
theorem extendXIso_hom_augmentedCochainComplexIsoMorseComplex_hom_f_basis {n : ℕ} {j : ℤ}
    (hj : (ComplexShape.embeddingUpIntLE 0).f n = j)
    (x : {x : criticalPoints 𝓘(ℝ, E) f // -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = j}) :
    ((h.morseComplex hf).extendXIso (ComplexShape.embeddingUpIntLE 0) hj).hom.hom
        (((h.augmentedCochainComplexIsoMorseComplex hf hdense hθ hc S hS).hom.f j).hom
          (gradedMatrixComplexBasis _ _ _ _ j x)) =
      Finsupp.single (⟨x, by simpa [← hj] using x.property⟩ :
        {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) 1 := by
  subst hj
  rw [augmentedCochainComplexIsoMorseComplex, asIso_hom, augmentedToExtend,
    ComplexShape.Embedding.liftExtend_f _ _ _ rfl]
  simp only [HomologicalComplex.restrictionXIso, augmentedRestrictionIso, eqToIso_refl,
    Iso.refl_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
    Iso.inv_hom_id_apply, HomologicalComplex.Hom.isoOfComponents_hom_f]
  -- `degreeEquiv n x` is `x` with the same underlying critical point.
  exact augmentedRestrictionXIso_hom_basis h hf hdense hθ hc S n x

/-- **The cohomology of the augmented Barraud–Cornea complex is mod-two Morse homology.** If the
chain system `S` gives every trajectory between critical points of consecutive index the coefficient
`1`, the cohomology in degree `-n` of the augmented complex of its Barraud–Cornea cocycle is the
mod-two Morse homology of `f` in degree `n`. -/
def augmentedHomologyIsoMorseHomology (n : ℕ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ (ZMod 2))).homology (-(n : ℤ)) ≅
      (h.morseComplex hf).homology n :=
  HomologicalComplex.homologyMapIso (h.augmentedCochainComplexIsoMorseComplex hf hdense hθ hc S hS)
      (-(n : ℤ)) ≪≫
    (h.morseComplex hf).extendHomologyIso (ComplexShape.embeddingUpIntLE 0) (by simp)

/-- The isomorphism `augmentedHomologyIsoMorseHomology` sends the class of a cocycle of the
augmented complex in degree `-n` to the class of its image in the Morse complex under
`augmentedCochainComplexIsoMorseComplex`. -/
@[reassoc (attr := simp)]
theorem homologyπ_augmentedHomologyIsoMorseHomology_hom (n : ℕ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
        (loopChainAugmentation Y y₀ (ZMod 2))).homologyπ (-(n : ℤ)) ≫
        (h.augmentedHomologyIsoMorseHomology hf hdense hθ hc S hS n).hom =
      HomologicalComplex.cyclesMap
          (h.augmentedCochainComplexIsoMorseComplex hf hdense hθ hc S hS).hom (-(n : ℤ)) ≫
        ((h.morseComplex hf).extendCyclesIso (ComplexShape.embeddingUpIntLE 0) (by simp)).hom ≫
          (h.morseComplex hf).homologyπ n := by
  simp [augmentedHomologyIsoMorseHomology]

/-- **The Künneth theorem for the DG Morse complex with coefficients acted on trivially, through
Morse homology.** If the chains on the loops act on a DG local system `𝓕` over `ZMod 2` through
their augmentation, and `S` gives every trajectory between critical points of consecutive index the
coefficient `1`, the homology of the DG Morse complex of `f` with coefficients in `𝓕` is

`Hⁿ ≅ ⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(C)`,

where `C` is the mod-two Morse chain complex of `f` extended along `n ↦ -n`, whose cohomology in
degree `-k` is the mod-two Morse homology in degree `k` (`augmentedHomologyIsoMorseHomology`). -/
def dgMorseHomologyTrivialActionMorseKunnethIso (𝓕 : DGLocalSystem.{0} Y y₀ (ZMod 2))
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ (ZMod 2)) (α : 𝓕),
      op a • α = loopChainAugmentation Y y₀ (ZMod 2) a • α)
    (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology n ≅
      GradedObject.Monoidal.tensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ ((h.morseComplex hf).extend (ComplexShape.embeddingUpIntLE 0)).homology q) n :=
  hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S 𝓕 h𝓕 n ≪≫
    Pi.isoApp (GradedObject.Monoidal.tensorIso (Iso.refl _)
      ((HomologicalComplex.gradedHomologyFunctor _ _).mapIso
        (h.augmentedCochainComplexIsoMorseComplex hf hdense hθ hc S hS))) n

/-- On the summand `Hᵖ(𝓕) ⊗ H^q(C)`, the inverse of `dgMorseHomologyTrivialActionMorseKunnethIso` is
the map in cohomology of the inverse of `augmentedCochainComplexIsoMorseComplex` on the second
factor, followed by the inverse of `dgMorseHomologyTrivialActionKunnethIso` on the summand
`Hᵖ(𝓕) ⊗ H^q(𝒦)`, which `ι_dgMorseHomologyTrivialActionKunnethIso_inv` describes. -/
@[reassoc (attr := simp)]
theorem ι_dgMorseHomologyTrivialActionMorseKunnethIso_inv (𝓕 : DGLocalSystem.{0} Y y₀ (ZMod 2))
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ (ZMod 2)) (α : 𝓕),
      op a • α = loopChainAugmentation Y y₀ (ZMod 2) a • α)
    (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ ((h.morseComplex hf).extend (ComplexShape.embeddingUpIntLE 0)).homology q)
        p q n hpq ≫
        (h.dgMorseHomologyTrivialActionMorseKunnethIso hf hdense hθ hc S hS 𝓕 h𝓕 n).inv =
      MonoidalCategory.whiskerLeft (𝓕.toCochainComplex.homology p) (HomologicalComplex.homologyMap
          (h.augmentedCochainComplexIsoMorseComplex hf hdense hθ hc S hS).inv q) ≫
        GradedObject.Monoidal.ιTensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
          (fun q ↦ ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
            (loopChainAugmentation Y y₀ (ZMod 2))).homology q) p q n hpq ≫
          (hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S 𝓕 h𝓕 n).inv := by
  simp only [dgMorseHomologyTrivialActionMorseKunnethIso, Iso.trans_inv, Pi.isoApp_inv,
    GradedObject.Monoidal.tensorIso_inv, Iso.refl_inv, Functor.mapIso_inv,
    GradedObject.Monoidal.ι_tensorHom_assoc, HomologicalComplex.gradedHomologyFunctor_obj,
    GradedObject.categoryOfGradedObjects_id, HomologicalComplex.gradedHomologyFunctor_map,
    MonoidalCategory.id_tensorHom]
  -- The second factor of the summand inclusion is an object of `gradedHomologyFunctor`, which is
  -- the cohomology of `𝒦` after unfolding the functor.
  rfl

/-- **The DG Morse homology of a trivial fibration, through Morse homology.** If `S` gives every
trajectory between critical points of consecutive index the coefficient `1`, the homology over
`ZMod 2` of the DG Morse complex of `f` with coefficients in the DG local system `C_*(F')` of the
projection `Y × F → Y` is

`Hⁿ ≅ ⨁_{p + q = n} Hᵖ(C_*(F)) ⊗ H^q(C)`,

where `C_*(F)` is the complex of chains on the fibre of the projection and `C` is the mod-two Morse
chain complex of `f` extended along `n ↦ -n`, whose cohomology in degree `-k` is the mod-two Morse
homology in degree `k` (`augmentedHomologyIsoMorseHomology`). This is a Künneth-type splitting of
DG Morse homology; its comparison with the homology of `Y × F` is not established here. -/
def dgMorseHomologyFstMorseKunnethIso (F : Type) [TopologicalSpace F] (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        (fibrationLocalSystem (ZMod 2) (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ (liftingLocalSystem (R := ZMod 2) (MooreLiftingFunction.isTransitive_fst (F := F))
          y₀).toCochainComplex.homology p)
        (fun q ↦ ((h.morseComplex hf).extend (ComplexShape.embeddingUpIntLE 0)).homology q) n :=
  hX.dgMorseHomologyFstKunnethIso hf hdense hθ hc S F n ≪≫
    Pi.isoApp (GradedObject.Monoidal.tensorIso (Iso.refl _)
      ((HomologicalComplex.gradedHomologyFunctor _ _).mapIso
        (h.augmentedCochainComplexIsoMorseComplex hf hdense hθ hc S hS))) n

/-- The inverse of `dgMorseHomologyFstMorseKunnethIso`, followed by the map in homology of
transport, is the inverse of `dgMorseHomologyTrivialActionMorseKunnethIso` for the chains on the
fibre, which `ι_dgMorseHomologyTrivialActionMorseKunnethIso_inv` describes on each summand. -/
@[reassoc]
theorem dgMorseHomologyFstMorseKunnethIso_inv_comp_homologyMap (F : Type) [TopologicalSpace F]
    (n : ℤ) :
    (h.dgMorseHomologyFstMorseKunnethIso hf hdense hθ hc S hS F n).inv ≫
        HomologicalComplex.homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n =
      (h.dgMorseHomologyTrivialActionMorseKunnethIso hf hdense hθ hc S hS _
        (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).inv := by
  -- As for `dgMorseHomologyFstKunnethIso_inv_comp_homologyMap`, the source of the transport map is
  -- an object of `dgMorseComplexFunctor`, so the composite is reassociated up to unfolding.
  exact (Category.assoc _ _ _).trans <|
    whisker_eq _ (hX.dgMorseHomologyFstKunnethIso_inv_comp_homologyMap hf hdense hθ hc S F n)

end Complex

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
