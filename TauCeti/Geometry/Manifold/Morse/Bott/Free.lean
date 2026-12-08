/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Free
public import TauCeti.Geometry.Manifold.Morse.Bott.Vanishing

/-!
# Free homology from a Morse–Bott function over a principal ideal ring

Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function, and let the negative normal
bundle `ν⁻ j` of the piece `S j` have rank `r j`, the index of the piece. Over every commutative
ring `K`, crossing a critical level `c` changes the homology of the sublevels by

`Hₙ({f ≤ b}, {f ≤ a}; K) ≅ ⨁_{r j ≤ n} H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`,

the sum running over the pieces on the level `c`
(`TauCeti.IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology`).
Over a field this gives the Morse–Bott inequalities, which only see dimensions. This file draws an
integral consequence instead: over a principal ideal ring `K` without zero divisors, such as `ℤ`,
the homology of `M` is free in every degree `n` in which the pieces contribute free groups and
contribute nothing in degree `n + 1`.

* Along a critical-band cut `a : ℤ → ℝ`, `Hₙ({f ≤ a q'}, {f ≤ a q}; K)` is free as soon as, for
  every piece with values in `(a q, a q']`, the group `H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` is free when
  `r j ≤ n` and `H_{n + 1 - r j}(S j; o(ν⁻ j) ⊗ K)` vanishes when `r j ≤ n + 1` (in the namespace
  `TauCeti.IsMorseBottFamily`,
  `free_singularHomology_sublevelPair_of_forall_free_twistedHomology`).
* On a compact manifold, `Hₙ(M; K)` is free under the same conditions on all pieces
  (`TauCeti.IsMorseBottFamily.free_singularHomology_of_forall_free_twistedHomology`).
* **The integral lacunary principle.** If the twisted homology of every piece is free and vanishes
  in every degree `k` with `k + r j` odd, then `Hₙ(M; K)` vanishes for odd `n`, over any
  commutative ring
  (`TauCeti.IsMorseBottFamily.isZero_singularHomology_of_odd_of_forall_isZero_twistedHomology`),
  and is free for every `n` (in the same namespace,
  `free_singularHomology_of_forall_free_twistedHomology_of_forall_isZero_twistedHomology`).

Neither condition can be dropped. On the real projective plane a Morse function with one critical
point of each index `0, 1, 2` has pieces with free homology, but in degree `n = 1` the piece of
index `2` contributes `ℤ` to degree `n + 1 = 2`, and `H₁(ℝP²; ℤ) ≅ ℤ/2` is not free. The function
`[x : y : z] ↦ (x² + y²) / (x² + y² + z²)` instead has a minimum and a critical circle of index one,
whose negative normal bundle is a Möbius line; nothing contributes to degree `2`, but the twisted
`H₀` of the circle is `ℤ/2`
(`TauCeti.nonempty_twistedHomology_projectiveHyperplaneEmbedding_int_linearEquiv_of_even`), which is
not free.

These statements are the Morse–Bott counterparts of the integral lacunary principle for Morse
functions (`TauCeti.IsMorse.free_singularHomology_int_of_forall_ne_add_one`), where every piece is
a point. When the negative normal bundle of a piece is orientable, its orientation local system is
trivial and the twisted groups are the ordinary homology groups of the piece. This is the situation
of Frankel's study of the fixed components of a circle action on a compact Kähler manifold, whose
negative normal bundles are complex.

The proof cuts the values of `f` into critical bands and adds one band at a time. The homology of a
band is a finite coproduct of free modules, and freeness passes along the long exact sequence of a
triple of sublevels once the next degree of the new band vanishes
(`Monotone.free_singularHomology_ofInclusion_of_forall_mem_Ico`, from
`TauCeti.TopTriple.free_singularHomology_totalPair`).

## Main results

In the namespace `TauCeti.IsMorseBottFamily`:

* `free_singularHomology_sublevelPair_of_forall_free_twistedHomology`: freeness of the relative
  homology of two sublevels of a critical-band cut.
* `free_singularHomology_of_forall_free_twistedHomology`: freeness of the homology of a compact
  manifold.
* `isZero_singularHomology_of_odd_of_forall_isZero_twistedHomology` and
  `free_singularHomology_of_forall_free_twistedHomology_of_forall_isZero_twistedHomology`:
  the integral lacunary principle.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* T. Frankel, *Fixed points and torsion on Kähler manifolds*, Annals of Mathematics 70 (1959),
  1–8.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorems 15.4 and 15.7.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Module Set
open TauCeti.LocalCoefficientSystem TauCeti.VectorBundleOrientationCover
open scoped ContDiff Manifold

namespace TauCeti.IsMorseBottFamily

universe u

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] {ι : Type*} {E' H' P : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, (J j).Boundaryless] [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)]
  [∀ j, FiniteDimensional ℝ (P j)] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i f)
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
  {κ : ι → Type u} [∀ j, Fintype (κ j)]
  (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, HasLocalSubbundleFrames (P j) (κ j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))
  (K : Type u) [CommRing K]

section PID

variable [NoZeroDivisors K] [IsPrincipalIdealRing K]

/-- **Freeness across critical bands over a principal ideal ring.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a Hausdorff second-countable boundaryless
manifold, with pieces modelled on boundaryless models, let `g j` be smooth fibre metrics on the
normal bundles of the pieces, and let the negative normal spaces relative to `g j` have continuous
local frames indexed by a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of
rank `|κ j|`, the index of the piece. Let `K` be a principal ideal ring without zero divisors, for
instance `ℤ`, let `a : ℤ → ℝ` be a critical-band cut of `f` and let `q ≤ q'`. Suppose that, for
every piece with values in `(a q, a q']`, the group `H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)` is free if
`|κ j| ≤ n`, and `H_{n + 1 - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` if `|κ j| ≤ n + 1`. Then
`Hₙ({f ≤ a q'}, {f ≤ a q}; K)` is free. No orientation of the bundles `ν⁻ j` is assumed. -/
theorem free_singularHomology_sublevelPair_of_forall_free_twistedHomology {a : ℤ → ℝ}
    (ha : IsCriticalBandCut I f a) {q q' : ℤ} (hqq' : q ≤ q') (n : ℕ)
    (hfree : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) :=
        fun j ↦ subbundleTopology (P j)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric)
      letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).fiberBundle
      haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).vectorBundle
      ∀ j, (∀ s, f (i j s) ∈ Ioc (a q) (a q')) → Fintype.card (κ j) ≤ n →
        Module.Free K (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j))))
    (hz : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) :=
        fun j ↦ subbundleTopology (P j)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric)
      letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).fiberBundle
      haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).vectorBundle
      ∀ j, (∀ s, f (i j s) ∈ Ioc (a q) (a q')) → Fintype.card (κ j) ≤ n + 1 →
        IsZero (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n + 1 - Fintype.card (κ j)))) :
    Module.Free K ((sublevelPair f (ha.monotone hqq')).singularHomology (ModuleCat.of K K) n :
      ModuleCat K) := by
  -- Add the critical bands `f⁻¹[a p, a (p + 1)]`, `q ≤ p < q'`, one at a time.
  refine Monotone.free_singularHomology_ofInclusion_of_forall_mem_Ico (Y := TopCat.of M)
    (X := fun q ↦ {x | f x ≤ a q}) ((sublevel_mono f).comp ha.monotone) (ModuleCat.of K K) hqq' n
    (fun p hp ↦ ?_) fun p hp ↦ ?_
  all_goals
    obtain ⟨hqp, hpq'⟩ := Finset.mem_Ico.1 hp
    have hband (j : ι) (hj : ∀ s, f (i j s) ∈ Ioc (a p) (a (p + 1))) (s : S j) :
        f (i j s) ∈ Ioc (a q) (a q') :=
      ⟨(ha.monotone hqp).trans_lt (hj s).1,
        (hj s).2.trans (ha.monotone (Int.add_one_le_iff.2 hpq'))⟩
  · -- The band homology is the sum of the twisted homologies of the pieces on its critical
    -- level, each of which is free.
    obtain ⟨c, hc, hcrit⟩ := (ha.isCriticalBand p).exists_mem_Ioo_forall_eq
    obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology hn hc.1 hc.2
      (ha.isCriticalBand p).isCompact hcrit hdim g hV K n
    have : Finite {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_apply_eq (ha.isCriticalBand p).isCompact
        (Ioo_subset_Icc_self hc) fun _ ↦ And.left
    have := Fintype.ofFinite {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n}
    have (j : {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n}) :=
      hfree j.val (hband j.val fun s ↦ by
        rw [j.property.1 s]
        exact ⟨hc.1, hc.2.le⟩) j.property.2
    -- A finite coproduct of modules is their product, which is free; the summands are reindexed by
    -- `Fin _` because `ModuleCat.biproductIsoPi` takes an index type in `Type`.
    let σ := Fintype.equivFin {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n}
    exact .of_equiv (e ≪≫ (biproduct.isoCoproduct _).symm ≪≫
      (biproduct.whiskerEquiv σ.symm fun _ ↦ Iso.refl _).symm ≪≫
      ModuleCat.biproductIsoPi _).symm.toLinearEquiv
  · -- In degree `n + 1` the band homology vanishes.
    exact h.isZero_singularHomology_sublevelPair_of_forall_isZero_twistedHomology hn hdim g hV K ha
      (lt_add_one p).le (n + 1) fun j hj hcard ↦ hz j (hband j hj) hcard

/-- **Freeness of the homology of a compact manifold over a principal ideal ring.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a compact Hausdorff boundaryless manifold,
with pieces modelled on boundaryless models, let `g j` be smooth fibre metrics on the normal
bundles of the pieces, and let the negative normal spaces relative to `g j` have continuous local
frames indexed by a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of rank
`|κ j|`, the index of the piece. Let `K` be a principal ideal ring without zero divisors, for
instance `ℤ`. If `H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)` is free for every piece of index `|κ j| ≤ n`
and `H_{n + 1 - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index `|κ j| ≤ n + 1`, then
`Hₙ(M; K)` is free. No orientation of the bundles `ν⁻ j` is assumed. -/
theorem free_singularHomology_of_forall_free_twistedHomology [CompactSpace M] (n : ℕ)
    (hfree : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) :=
        fun j ↦ subbundleTopology (P j)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric)
      letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).fiberBundle
      haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).vectorBundle
      ∀ j, Fintype.card (κ j) ≤ n →
        Module.Free K (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j))))
    (hz : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) :=
        fun j ↦ subbundleTopology (P j)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric)
      letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).fiberBundle
      haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).vectorBundle
      ∀ j, Fintype.card (κ j) ≤ n + 1 →
        IsZero (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n + 1 - Fintype.card (κ j)))) :
    Module.Free K (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).obj
      (TopCat.of M)) := by
  -- Cut the finitely many critical values of `f` by a critical-band cut running from below to
  -- above all values of `f`; then `M` is the relative sublevel pair `({f ≤ a q₁}, {f ≤ a q₀})`.
  obtain ⟨a, ha, ⟨q₀, hq₀⟩, q₁, hq₁⟩ := exists_isCriticalBandCut_of_finite_image_criticalPoints
    (I := I) h.contMDiff.continuous (h.finite_image_criticalPoints hn)
  have hq₁' (x : M) : f x ≤ a (max q₀ q₁) := (hq₁ x).trans (ha.monotone (le_max_right _ _))
  have := h.free_singularHomology_sublevelPair_of_forall_free_twistedHomology hn hdim g hV K ha
    (le_max_left q₀ q₁) n (fun j _ ↦ hfree j) fun j _ ↦ hz j
  exact .of_equiv (singularHomologyIsoSublevelPair (ha.monotone (le_max_left _ _)) hq₀ hq₁' _
    n).symm.toLinearEquiv

end PID

/-- **Odd homology vanishes when the pieces only contribute in even degrees.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a compact Hausdorff boundaryless manifold,
with pieces modelled on boundaryless models, let `g j` be smooth fibre metrics on the normal
bundles of the pieces, and let the negative normal spaces relative to `g j` have continuous local
frames indexed by a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of rank
`|κ j|`, the index of the piece. Let `K` be a commutative ring. If
`Hₖ(S j; o(ν⁻ j) ⊗ K) = 0` whenever `k + |κ j|` is odd, then `Hₙ(M; K) = 0` for every odd `n`. -/
theorem isZero_singularHomology_of_odd_of_forall_isZero_twistedHomology [CompactSpace M]
    (hodd : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) :=
        fun j ↦ subbundleTopology (P j)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric)
      letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).fiberBundle
      haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).vectorBundle
      ∀ j k, Odd (k + Fintype.card (κ j)) → IsZero (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (k)))
    {n : ℕ} (hn' : Odd n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).obj
      (TopCat.of M)) :=
  h.isZero_singularHomology_of_forall_isZero_twistedHomology hn hdim g hV K n fun j hj ↦
    hodd j _ (by rwa [Nat.sub_add_cancel hj])

/-- **The integral lacunary principle for Morse–Bott functions.** Let the family `i j : S j → M`
exhibit `f` as a Morse–Bott function on a compact Hausdorff boundaryless manifold, with pieces
modelled on boundaryless models, let `g j` be smooth fibre metrics on the normal bundles of the
pieces, and let the negative normal spaces relative to `g j` have continuous local frames indexed by
a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of rank `|κ j|`, the index
of the piece. Let `K` be a principal ideal ring without zero divisors, for instance `ℤ`. If every
twisted homology group `Hₖ(S j; o(ν⁻ j) ⊗ K)` is free, and vanishes whenever `k + |κ j|` is odd,
then `Hₙ(M; K)` is free for every `n` (and vanishes for odd `n`,
`TauCeti.IsMorseBottFamily.isZero_singularHomology_of_odd_of_forall_isZero_twistedHomology`). -/
theorem free_singularHomology_of_forall_free_twistedHomology_of_forall_isZero_twistedHomology
    [CompactSpace M] [NoZeroDivisors K] [IsPrincipalIdealRing K]
    (hfree : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) :=
        fun j ↦ subbundleTopology (P j)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric)
      letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).fiberBundle
      haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).vectorBundle
      ∀ j k, Module.Free K (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (k)))
    (hodd : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) :=
        fun j ↦ subbundleTopology (P j)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric)
      letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).fiberBundle
      haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).vectorBundle
      ∀ j k, Odd (k + Fintype.card (κ j)) → IsZero (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (k)))
    (n : ℕ) :
    Module.Free K (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).obj
      (TopCat.of M)) := by
  rcases Nat.even_or_odd n with hn' | hn'
  · -- In even degree `n` the pieces contribute free groups to `n` and nothing to `n + 1`.
    refine h.free_singularHomology_of_forall_free_twistedHomology hn hdim g hV K n
      (fun j _ ↦ hfree j _) fun j hj ↦ hodd j _ ?_
    rw [Nat.sub_add_cancel hj]
    exact hn'.add_one
  · have := ModuleCat.isZero_iff_subsingleton.1
      (h.isZero_singularHomology_of_odd_of_forall_isZero_twistedHomology hn hdim g hV K hodd hn')
    infer_instance

end TauCeti.IsMorseBottFamily
