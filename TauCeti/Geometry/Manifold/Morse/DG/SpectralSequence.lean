/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.Independence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ZeroCell
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration

/-!
# The index spectral sequence of the DG Morse complex and the Serre spectral sequence

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, `θ : M → Y` a map sending every critical point to `y₀`, and suppose that the
path-loop fibration has the homology of a point, so that the Barraud–Cornea cocycle with the
evaluated Latour cells is a Brown model (`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`). For a
map `p : Z → Y` and a CW structure `W` on `Y`, the fibration comparison
`C_*(F'_{y₀}) ⊗ ⟨Crit f⟩ → C_*(Z')` carries the index filtration of the DG Morse complex into the
filtration of the chains of the Moore-path replacement `Z'` by the preimages of the skeleta of `W`,
as soon as the Latour cell of each critical point of index `k` evaluates into the `k`-skeleton. It
then induces a morphism from the index spectral sequence of the DG Morse complex to the Serre
spectral sequence of `Z' → Y` (`TauCeti.BrownModel.serreSpectralSequenceMap`). This file proves
that this morphism is an isomorphism, from the first page on, for the Morse functions with a single
minimum and all other critical points of one index `n`, such as the height function of a sphere,
and for a CW structure whose `(n - 1)`-skeleton is the point `y₀`
(`TauCeti.IsAdaptedPseudoGradient.isIso_serreSpectralSequenceMap_morseBrownModel`).

By `TauCeti.BrownModel.isIso_serreSpectralSequenceMap` it is enough that the comparison be a
quasi-isomorphism on every stage of the filtrations (`TauCeti.BrownModel.IsStageBoundary`).

* **Below `0`** both stages vanish.
* **Between `0` and `n - 1`** the stage of the index filtration consists of the coefficients at the
  minimum `q`, and the stage of the chains of `Z'` consists of the chains over the preimage of
  `y₀`. Every point `(y, w)` of the Latour cell of the minimum has a Moore path of length
  `f q - f y = 0`, so the cell evaluates to the constant Moore path of length zero
  (`TauCeti.IsAdaptedPseudoGradient.morseCellEvaluation_eq_refl_of_forall_le`), and its evaluated
  chain is the augmentation of its chain times the point chain of that path
  (`TauCeti.IsAdaptedPseudoGradient.evaluatedChain_morseCellEvaluation_of_forall_le`). Appending
  the constant path is a homotopy equivalence of the fibre onto the preimage of `y₀`, so the stage
  comparison is a quasi-isomorphism when the augmentation is a unit, as Brown's theorem shows over
  the zero-skeleton (in the namespace `TauCeti`,
  `exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_zero`).
* **From `n` on** both stages are everything, and the comparison is a quasi-isomorphism by Brown's
  theorem for the Morse fibration comparison (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
  `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq`).

For every Morse function, with no condition on the indices of its critical points, and every CW
complex `W ⊆ Y` containing the path component of `y₀`, the index spectral sequence of the DG Morse
complex is isomorphic to the Serre spectral sequence of `Z' → Y` from the second page `E₂` on,
and to the Serre spectral sequence of `p` on singular chains when `p` is a Serre fibration (in the
namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_forall_isIso_hom_cubicalSerreSpectralSequence_morseBrownModel` and
`exists_forall_isIso_hom_serreSpectralSequence_morseBrownModel`).
This is the case of the Brown model of the Morse function in
`TauCeti.BrownModel.exists_forall_isIso_hom_cubicalSerreSpectralSequence`: the isomorphism goes
through Brown's model of `W`, and is not claimed to be induced by the fibration comparison.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseBrownModel_comparison_mem_pathFromChainSkeleton`: the Latour cells evaluate into the
  skeleta of `W`.
* `isIso_serreSpectralSequenceMap_morseBrownModel`: the index spectral sequence of the DG Morse
  complex with coefficients in the chains on the fibre is the Serre spectral sequence.
* `exists_forall_isIso_hom_cubicalSerreSpectralSequence_morseBrownModel`,
  `exists_forall_isIso_hom_serreSpectralSequence_morseBrownModel`: for every Morse function, the
  same from `E₂` on.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

open CategoryTheory Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold

namespace TauCeti

open MooreReplacement

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)

variable {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) [T2Space Y]
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  {W : Set Y} [CWComplex W] {n : ℕ} {q : criticalPoints 𝓘(ℝ, E) f}

/-! ### The skeletal filtrations -/

/-- **The Latour cells evaluate into the skeleta.** Let `q` be a minimum of `f` of index `0`, all
other critical points of index `n`, and `W` a CW structure on `Y` whose zero-skeleton contains `y₀`
and whose `n`-skeleton is all of `Y`. Then the evaluated Latour cell of every critical point `x`
lies in the stage `ind x` of the skeletal filtration of the chains on the Moore paths from `y₀`. -/
theorem morseBrownModel_comparison_mem_pathFromChainSkeleton (hq : ∀ y, f q ≤ f y)
    (hq₀ : ind q = 0) (hind : ∀ x, x ≠ q → ind x = n)
    (hy₀ : y₀ ∈ (skeletonLT W ((1 : ℕ) : ℕ∞) : Set Y))
    (hWn : (skeletonLT W ((n + 1 : ℕ) : ℕ∞) : Set Y) = univ) (x : criticalPoints 𝓘(ℝ, E) f) :
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε).comparison x ∈
      pathFromChainSkeleton y₀ W K R (ind x) := by
  rw [morseBrownModel_comparison, mem_pathFromChainSkeleton]
  by_cases hx : x = q
  · subst hx
    rw [hX.evaluatedChain_morseCellEvaluation_of_forall_le h hf hc hdense hθ K Γ hq hq₀]
    refine Submodule.smul_mem _ _
      (cubicalChainModuleLof_ofCube_mem_cubicalChainModuleSupportedIn ?_)
    rintro _ ⟨t, rfl⟩
    rw [mem_preimageSkeleton_iff, hq₀, zero_add, Int.toNat_one]
    convert hy₀
    simp [MoorePathFrom.endpoint_apply]
  · rw [hind x hx, preimageSkeleton_def, Int.toNat_natCast_add_one, hWn,
      preimage_univ, cubicalChainModuleSupportedIn_univ]
    exact Submodule.mem_top

/-! ### The stages -/

variable {Z : Type} [TopologicalSpace Z] (p : C(Z, Y))

/-- **The stages below `0`**: the stage of the index filtration and the chains over the preimage of
the stage of the skeletal filtration both vanish. -/
private theorem isStageBoundary_of_neg (hind₀ : ∀ x, 0 ≤ ind x) {s : ℤ} (hs : s < 0) :
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε).IsStageBoundary W p s := by
  refine (BrownModel.isStageBoundary_iff W _ p).2 fun u hu w hw _ _ ↦ ?_
  have hu0 : u = 0 := Finsupp.ext fun x ↦ (mem_rowFiniteIndexFiltration_iff ind).1 hu x (by
    have := hind₀ x
    omega)
  rw [preimageSkeleton_eq_empty _ hs, cubicalChainModuleSupportedIn_empty,
    Submodule.mem_bot] at hw
  exact ⟨0, zero_mem _, 0, zero_mem _, by rw [map_zero, hu0],
    by rw [map_zero, map_zero, add_zero, hw]⟩

omit [T2Space Y] in
/-- A cycle in a stage `s < n` of the index filtration is a cycle of `C_*(F'_{y₀})` placed at the
minimum, where the twisted differential is the differential. -/
private theorem eq_single_and_coefficientDifferential_single (hq₀ : ind q = 0)
    (hind : ∀ x, x ≠ q → ind x = n) {s : ℤ} (hsn : s < n)
    {u : criticalPoints 𝓘(ℝ, E) f →₀ cubicalChainModule (Fiber p y₀) (MooreLoopSpace Y y₀) R}
    (hu : u ∈ rowFiniteIndexFiltration (R := R) ind s)
    (hdu : (hX.morseBrownModel h hf hc hdense hθ K Γ hε).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p y₀) (MooreLoopSpace Y y₀) R) u = 0) :
    u = Finsupp.single q (u q) ∧
      (∀ α, (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p y₀) (MooreLoopSpace Y y₀) R)
        (Finsupp.single q α) =
          Finsupp.single q (cubicalChainModuleDifferential _ (MooreLoopSpace Y y₀) R α)) ∧
      cubicalChainModuleDifferential _ (MooreLoopSpace Y y₀) R (u q) = 0 := by
  have hus : u = Finsupp.single q (u q) := Finsupp.eq_single_iff.2 ⟨fun x hx ↦
    Finset.mem_singleton.2 (by_contra fun hxq ↦ Finsupp.mem_support_iff.1 hx
      ((mem_rowFiniteIndexFiltration_iff ind).1 hu x (by rw [hind x hxq]; omega))), rfl⟩
  have hrow (z : criticalPoints 𝓘(ℝ, E) f) :
      (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m q z = 0 := by
    rw [TwistingCocycle.toRowFinite_m]
    refine (hX.barraudCorneaCocycle hf hdense hθ hc S).m_eq_zero_of_le ?_
    rw [hq₀]
    rcases eq_or_ne z q with rfl | hz
    · exact hq₀.ge
    · rw [hind z hz]
      exact Int.natCast_nonneg n
  have hD (α : cubicalChainModule (Fiber p y₀) (MooreLoopSpace Y y₀) R) :=
    (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite
      |>.coefficientDifferential_single_of_forall_m_eq_zero
        (cubicalChainModule_isDGRightModule (Fiber p y₀) (MooreLoopSpace Y y₀) R) q α hrow
  refine ⟨hus, hD, ?_⟩
  rw [morseBrownModel_cocycle, hus, hD] at hdu
  exact Finsupp.single_eq_zero.1 hdu

/-- At the minimum, the fibration comparison is the augmentation of the chain of its Latour cell
times the pairing with the point chain of a path of length zero from `y₀` to a zero-cell. -/
private theorem fibrationComparison_single_of_forall_le (hq : ∀ y, f q ≤ f y) (hq₀ : ind q = 0)
    (τ₀ : ∀ j : cell W 0, MoorePathBetween Y y₀ (zeroCellCenter W j))
    (hτ₀ : ∀ j, (τ₀ j).toMoorePath = MoorePath.refl y₀) (j₀ : cell W 0)
    (α : cubicalChainModule (Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε).fibrationComparison p (Finsupp.single q α) =
      coefficientPairing (fun j ↦ cubicalChainModuleLinearMap (G' := K) R
        (MoorePathBetween.toMoorePathFrom y₀ _) (pathChainPoint R (τ₀ j)))
        (Fiber.appendFromMap p y₀)
        (Finsupp.single j₀ (NormalizedCubicalChain.augment _ R (Γ.chain q 0) • α)) := by
  -- The path of length zero from `y₀` to `j₀` is the constant path at `y₀`.
  have hτ : MoorePathBetween.toMoorePathFrom y₀ _ (τ₀ j₀) = MoorePathFrom.refl Y y₀ :=
    MoorePathFrom.ext (by
      rw [MoorePathFrom.toMoorePath_refl, MoorePathBetween.toMoorePath_toMoorePathFrom, hτ₀])
  rw [fibrationComparison_morseBrownModel, morseFibrationComparison_single,
    hX.evaluatedChain_morseCellEvaluation_of_forall_le h hf hc hdense hθ K Γ hq hq₀]
  -- Evaluate the pairing on the point chain of the constant path.
  simp [coefficientPairing_single, pathChainPoint_def, cubicalChainModuleLinearMap_lof,
    NormalizedCubicalChain.map_ofCube, SingularCube.comp_point, hτ]

/-- **The stages between `0` and `n - 1`**: the stage of the index filtration consists of the
coefficients at the minimum `q`, the chains over the preimage of the stage of the skeletal
filtration are the chains over the preimage of `y₀`, and the comparison is the augmentation of the
chain of the Latour cell of `q` times appending the constant path, a quasi-isomorphism when the
augmentation is a unit. -/
private theorem isStageBoundary_of_lt (hq : ∀ y, f q ≤ f y) (hq₀ : ind q = 0)
    (hind : ∀ x, x ≠ q → ind x = n)
    (hskel : ∀ k : ℕ, 1 ≤ k → k ≤ n → (skeletonLT W (k : ℕ∞) : Set Y) = {y₀})
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ R (Γ.chain q 0))) {s : ℤ} (hs₀ : 0 ≤ s)
    (hsn : s < n) : (hX.morseBrownModel h hf hc hdense hθ K Γ hε).IsStageBoundary W p s := by
  refine (BrownModel.isStageBoundary_iff W _ p).2 fun u hu w hw hdu huw ↦ ?_
  classical
  -- `u` is carried by the minimum, where the twisted differential is the differential.
  obtain ⟨hus, hD, hdα⟩ :=
    hX.eq_single_and_coefficientDifferential_single h hf hc hdense hθ K Γ hε p hq₀ hind hsn hu hdu
  -- The stage of the skeletal filtration is the preimage of the zero-skeleton, the point `y₀`.
  have h1 : (skeletonLT W ((1 : ℕ) : ℕ∞) : Set Y) = {y₀} := hskel 1 le_rfl (by omega)
  have hpre : preimageSkeleton W (endpoint p) s = preimageSkeleton W (endpoint p) 0 := by
    rw [preimageSkeleton_def, preimageSkeleton_def, hskel ((s + 1).toNat) (by omega) (by omega),
      zero_add, Int.toNat_one, h1]
  have hz (j : cell W 0) : (zeroCellCenter W j : Y) = y₀ := by
    have hj : (zeroCellCenter W j : Y) ∈ ({y₀} : Set Y) := by
      rw [← h1]
      exact (zeroCellCenter W j).property
    exact hj
  have hsub (j j' : cell W 0) : j = j' :=
    zeroCellCenter_injective W (Subtype.ext ((hz j).trans (hz j').symm))
  have hy₀ : y₀ ∈ (skeletonLT W ((1 : ℕ) : ℕ∞) : Set Y) := h1 ▸ mem_singleton y₀
  let j₀ : cell W 0 := (zeroCellEquiv W).symm ⟨y₀, hy₀⟩
  let τ₀ (j : cell W 0) : MoorePathBetween Y y₀ (zeroCellCenter W j) :=
    ⟨MoorePath.refl y₀, MoorePath.source_refl y₀, (MoorePath.target_refl y₀).trans (hz j).symm⟩
  -- The comparison at the minimum is the augmentation times appending the constant path.
  have hΨ := hX.fibrationComparison_single_of_forall_le h hf hc hdense hθ K Γ hε p hq hq₀ τ₀
    (fun _ ↦ MoorePathBetween.toMoorePath_mk _ _) j₀
  obtain ⟨c', w', hw', hc', hcw'⟩ :=
    exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_zero
      (H := K) τ₀ (Finsupp.single j₀ (NormalizedCubicalChain.augment _ R (Γ.chain q 0) • u q)) w
      (by rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, map_smul, hdα,
        smul_zero, Finsupp.single_zero])
      (hpre ▸ hw) (by rw [← hΨ, ← hus, huw, sub_self]; exact zero_mem _)
  rw [preimageSkeleton_eq_empty _ (by norm_num), cubicalChainModuleSupportedIn_empty,
    Submodule.mem_bot, sub_eq_zero] at hcw'
  have hc's : c' = Finsupp.single j₀ (c' j₀) :=
    Finsupp.ext fun j ↦ by rw [hsub j j₀, Finsupp.single_eq_same]
  have hdc : cubicalChainModuleDifferential _ _ R (c' j₀) =
      NormalizedCubicalChain.augment _ R (Γ.chain q 0) • u q := by
    simpa using DFunLike.congr_fun hc' j₀
  refine ⟨Finsupp.single q ((↑hΓ.unit⁻¹ : R) • c' j₀), (mem_rowFiniteIndexFiltration_iff ind).2
    fun x hx ↦ ?_, w', hpre ▸ hw', ?_, ?_⟩
  · refine Finsupp.single_eq_of_ne fun hxq ↦ ?_
    rw [hxq, hq₀] at hx
    omega
  · rw [morseBrownModel_cocycle, hD, map_smul, hdc, smul_smul, IsUnit.val_inv_mul, one_smul, ← hus]
  · rw [hΨ, smul_smul, IsUnit.mul_val_inv, one_smul, ← hc's, hcw']

/-- **The stages from `n` on**: both stages are everything, and the comparison is a
quasi-isomorphism by Brown's theorem for the Morse fibration comparison. -/
private theorem isStageBoundary_of_le
    (τ : ∀ (k : ℕ) (j : cell W k), MoorePathBetween Y y₀ (map k j 0)) (hindn : ∀ x, ind x ≤ n)
    (hWn : (skeletonLT W ((n + 1 : ℕ) : ℕ∞) : Set Y) = univ)
    {s : ℤ} (hns : n ≤ s) :
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε).IsStageBoundary W p s := by
  refine (BrownModel.isStageBoundary_iff W _ p).2 fun u _ w _ hdu huw ↦ ?_
  rw [morseBrownModel_cocycle] at hdu ⊢
  rw [fibrationComparison_morseBrownModel] at huw ⊢
  have hW : W = univ := eq_univ_of_univ_subset (hWn ▸ (skeletonLT W _).subset_complex)
  obtain ⟨u', w', hdu', huw'⟩ :=
    hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq h hf hc hdense hθ K Γ
      hε τ (hW ▸ subset_univ _) (hW ▸ subset_univ _) u w hdu huw
  have hpre : preimageSkeleton W (endpoint p) s = univ :=
    eq_univ_of_univ_subset
      ((preimageSkeleton_natCast_sub_one_add_one_eq_univ _ hWn).symm.subset.trans
        (monotone_preimageSkeleton _ (by omega)))
  refine ⟨u', (mem_rowFiniteIndexFiltration_iff ind).2 fun x hx ↦ ?_, w', by
    rw [hpre, cubicalChainModuleSupportedIn_univ]
    exact Submodule.mem_top, hdu', huw'⟩
  have := hindn x
  omega

/-! ### The spectral sequences -/

/-- **The index spectral sequence of the DG Morse complex is the Serre spectral sequence**
(Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, the comparison of spectral sequences, for
the Morse functions with a single minimum and all other critical points of one index). Let `q` be
a critical point of index `0` at which `f` takes its least value, whose Latour cell carries a chain
of unit augmentation, and suppose that every other critical point has index `n`. Let `W` be a CW
structure on `Y` whose `(n - 1)`-skeleton is the point `y₀` and whose `n`-skeleton is all of `Y`.
If the path-loop fibration has the homology of a point, then for every map `p : Z → Y` the
morphism induced by the fibration comparison, from the index spectral sequence of the DG Morse
complex with coefficients in the chains on the fibre `F'_{y₀}` of the Moore-path replacement of `p`
to the Serre spectral sequence on cubical chains of `Z' → Y`, is an isomorphism, on every page from
the first one on. -/
theorem isIso_serreSpectralSequenceMap_morseBrownModel (hq : ∀ y, f q ≤ f y) (hq₀ : ind q = 0)
    (hind : ∀ x, x ≠ q → ind x = n)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ R (Γ.chain q 0)))
    (hskel : ∀ k : ℕ, 1 ≤ k → k ≤ n → (skeletonLT W (k : ℕ∞) : Set Y) = {y₀})
    (hWn : (skeletonLT W ((n + 1 : ℕ) : ℕ∞) : Set Y) = univ)
    (τ : ∀ (k : ℕ) (j : cell W k), MoorePathBetween Y y₀ (map k j 0)) :
    IsIso ((hX.morseBrownModel h hf hc hdense hθ K Γ hε).serreSpectralSequenceMap p
      (hX.morseBrownModel_comparison_mem_pathFromChainSkeleton h hf hc hdense hθ K Γ hε hq hq₀ hind
        (by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · rw [hWn]
            exact mem_univ _
          · rw [hskel 1 le_rfl hn]
            exact mem_singleton _) hWn)
      (fun _ _ ↦ hX.morseBrownModel_cocycle_m_eq_zero h hf hc hdense hθ K Γ hε)) :=
  BrownModel.isIso_serreSpectralSequenceMap _ p _ _ fun s ↦ by
    -- The indices lie between `0` and `n`.
    have hbound (x : criticalPoints 𝓘(ℝ, E) f) : 0 ≤ ind x ∧ ind x ≤ n := by
      by_cases hx : x = q
      · rw [hx, hq₀]
        omega
      · rw [hind x hx]
        omega
    rcases lt_or_ge s 0 with hs | hs₀
    · exact hX.isStageBoundary_of_neg h hf hc hdense hθ K Γ hε p (fun x ↦ (hbound x).1) hs
    rcases lt_or_ge s n with hsn | hns
    · exact hX.isStageBoundary_of_lt h hf hc hdense hθ K Γ hε p hq hq₀ hind hskel hΓ hs₀ hsn
    · exact hX.isStageBoundary_of_le h hf hc hdense hθ K Γ hε p τ (fun x ↦ (hbound x).2) hWn hns

/-! ### Every Morse function, from `E₂` on -/

/-- **The index spectral sequence of the DG Morse complex is the Serre spectral sequence from `E₂`
on** (Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, the comparison of spectral sequences),
for every Morse function. If the path-loop fibration has the homology of a point, then for every CW
complex `W ⊆ Y` containing the path component of `y₀` and every map `p : Z → Y`, there is a
morphism from the index spectral sequence of the DG Morse complex with coefficients in the chains
on the fibre `F'_{y₀}` of the Moore-path replacement of `p` to the Serre spectral sequence on
cubical chains of `Z' → Y`, which is an isomorphism on every page `r ≥ 3`, that is from `E₂` on.
Unlike `TauCeti.IsAdaptedPseudoGradient.isIso_serreSpectralSequenceMap_morseBrownModel`, nothing is
asked of the indices of the critical points or of the skeleta of `W`, and the first pages need not
be isomorphic. -/
theorem exists_forall_isIso_hom_cubicalSerreSpectralSequence_morseBrownModel
    (τ : ∀ (k : ℕ) (j : cell W k), MoorePathBetween Y y₀ (map k j 0))
    (hW : pathComponent y₀ ⊆ W) :
    ∃ φ : (hX.morseBrownModel h hf hc hdense hθ K Γ hε).cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p y₀) (MooreLoopSpace Y y₀) R)
        (fun _ _ hle ↦ (hX.morseBrownModel h hf hc hdense hθ K Γ hε).cocycle_m_eq_zero_of_le hle) ⟶
      TopCat.cubicalSerreSpectralSequence W (TopCat.ofHom (endpoint p)) R,
      ∀ (r : ℤ) (hr : 3 ≤ r), IsIso (φ.hom r) :=
  (hX.morseBrownModel h hf hc hdense hθ K Γ hε).exists_forall_isIso_hom_cubicalSerreSpectralSequence
    τ hW p

/-- **The index spectral sequence of the DG Morse complex is the Serre spectral sequence of a Serre
fibration from `E₂` on**, for every Morse function. If the path-loop fibration has the homology of
a point, then for every CW complex `W ⊆ Y` containing the path component of `y₀` and every Serre
fibration `p : Z → Y`, there is a morphism from the index spectral sequence of the DG Morse complex
with coefficients in the chains on the fibre `F'_{y₀}` of the Moore-path replacement of `p` to the
Serre spectral sequence of `p` on singular chains, which is an isomorphism on every page `r ≥ 3`. -/
theorem exists_forall_isIso_hom_serreSpectralSequence_morseBrownModel
    (τ : ∀ (k : ℕ) (j : cell W k), MoorePathBetween Y y₀ (map k j 0))
    (hW : pathComponent y₀ ⊆ W) (hp : TopCat.serreFibrations (TopCat.ofHom p)) :
    ∃ φ : (hX.morseBrownModel h hf hc hdense hθ K Γ hε).cocycle.indexSpectralSequence
        (cubicalChainModule_isDGRightModule (Fiber p y₀) (MooreLoopSpace Y y₀) R)
        (fun _ _ hle ↦ (hX.morseBrownModel h hf hc hdense hθ K Γ hε).cocycle_m_eq_zero_of_le hle) ⟶
      TopCat.serreSpectralSequence W (TopCat.ofHom p) R,
      ∀ (r : ℤ) (hr : 3 ≤ r), IsIso (φ.hom r) :=
  (hX.morseBrownModel h hf hc hdense hθ K Γ hε).exists_forall_isIso_hom_serreSpectralSequence
    τ hW hp

end IsAdaptedPseudoGradient

end TauCeti
