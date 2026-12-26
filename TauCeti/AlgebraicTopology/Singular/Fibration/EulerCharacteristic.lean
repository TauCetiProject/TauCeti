/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Singular.Fibration.AttachedToBase

import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
import TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Finrank
import TauCeti.Topology.CWComplex.Comparison
import TauCeti.Topology.Category.TopCat.Trivialization
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# The Euler characteristic of the total space of a fibration

Let `p : E ⟶ B` be a Serre fibration whose base has finite CW type and whose fibres have
finite-dimensional homology over a field `k`, vanishing in large degrees, with the same alternating
sum `χ` of dimensions. Then the homology of `E` over `k` is finite-dimensional, vanishes in large
degrees, and has alternating sum of dimensions `χ(B) · χ`. No model of `E` as a finite CW complex is
assumed, and the action of the fundamental group of `B` on the homology of the fibres plays no role.
In particular, for a fibre bundle with base `B` and fibre `F` of finite CW type

```text
∑ᵢ (-1)ⁱ dim Hᵢ(E; k) = χ(B) · χ(F).
```

The alternating sum is computed on the first page of the Serre spectral sequence associated to
the skeletal filtration.
Over a finite relative CW complex `C ⊆ B` with skeleta `Xⁿ`, the homology of
`(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` in degree `n + q` is the sum over the `n`-cells of the homology in degree `q`
of the fibres over their centres (`TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma`), so
its alternating sum of dimensions is `(-1)ⁿ` times the sum over the `n`-cells of that of the fibres.
Euler's equality adds up the steps of the filtration. The fibres need not have the same alternating
sum here, so the count over `C` is a sum over the cells. A base of finite CW type is replaced by a
finite CW complex by pulling `p` back along a homotopy equivalence, which changes neither the fibres
nor the homology of the total space.

The alternating sums of ranks can be computed over any Noetherian ring
with the rank–nullity property, such as a division ring or a principal ideal domain, including when
the fibre has finite CW type.

## Main results

* `TauCeti.TopCat.finsum_finrank_singularHomology_preimageSkeletonPair`: the alternating sum for a
  pair of consecutive preimages of skeleta.
* `TauCeti.TopCat.finsum_finrank_singularHomology_preimageComplexBasePair`: for a finite relative CW
  complex `(C, D)` in the base, the alternating sum for the pair `(p⁻¹(C), p⁻¹(D))` is the
  alternating sum over the cells of `C` of those of the fibres over their centres.
* `TauCeti.TopCat.finsum_finrank_singularHomology_of_mem_serreFibrations`: the alternating sum of
  the ranks of the homology of the total space of a Serre fibration over a base of finite CW type,
  with `TauCeti.TopCat.finite_singularHomology_of_mem_serreFibrations` and
  `TauCeti.TopCat.eventually_isZero_singularHomology_of_mem_serreFibrations`: this homology is
  finitely generated and vanishes in large degrees.
* `TauCeti.TopCat.finsum_finrank_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace`:
  over a path-connected base, the hypotheses on the fibres need only be made at one point.
* `TauCeti.TopCat.finsum_finrank_singularHomology_of_mem_serreFibrations_of_finiteCWType_fiber`:
  over a path-connected base, with a fibre of finite CW type, the alternating sum is the product of
  the Euler characteristics of the base and of that fibre.
* `TauCeti.finsum_finrank_singularHomology_fiberBundle`: **multiplicativity for fibre bundles**,
  with `TauCeti.finite_singularHomology_fiberBundle` and
  `TauCeti.eventually_isZero_singularHomology_fiberBundle`: the homology of the total space of a
  bundle with base and fibre of finite CW type is finitely generated over a noetherian ring and
  vanishes in large degrees.
* `TauCeti.TopCat.eulerChar_eq_mul_of_mem_serreFibrations` and `TauCeti.eulerChar_totalSpace`:
  `χ(E) = χ(B) · χ(F)` when the total space has finite CW type as well.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapters II and III.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Theorem 2.44, for the Euler–Poincaré equality.
* J. R. Klein, C. Malkiewich, M. Ramzi, *On the multiplicativity of the Euler characteristic*,
  arXiv:2211.04992, Theorem A and the introduction.
-/

public section

noncomputable section

universe u

open AlgebraicTopology Bundle CategoryTheory Limits Module Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

section CWComplex

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (hp : serreFibrations p) {k : Type u} [Ring k]

include hp

/-! ### One stage of the skeletal filtration -/

/-- If `C` has finitely many `n`-cells and the fibres of the Serre fibration `p` over their centres
have finitely generated homology in degree `i - n`, then the pair `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` of
consecutive preimages of skeleta has finitely generated homology in degree `i`. For `i < n` nothing
is asked of the fibres. -/
theorem finite_singularHomology_preimageSkeletonPair (n : ℕ) [_root_.Finite (cell C n)] (i : ℕ)
    (hfin : ∀ j : cell C n, ∀ q, q + n = i → Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber (map n j 0)))) :
    Module.Finite k ((preimageSkeletonPair p C n).singularHomology (ModuleCat.of k k) i :
      ModuleCat k) := by
  rcases lt_or_ge i n with hi | hi
  · exact ModuleCat.finite_of_isZero (isZero_singularHomology_preimageSkeletonPair_of_lt hp k hi)
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have := fun j ↦ hfin j q rfl
    exact ModuleCat.finite_of_iso_sigma (preimageSkeletonPairSingularHomologyIsoSigma C hp _ n q)

/-- If `C` has finitely many `n`-cells and the homology of the fibres of the Serre fibration `p`
over their centres vanishes in large degrees, then so does that of the pair
`(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` of consecutive preimages of skeleta. -/
theorem eventually_isZero_singularHomology_preimageSkeletonPair (n : ℕ)
    [_root_.Finite (cell C n)]
    (hzero : ∀ j : cell C n, ∀ᶠ q in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber (map n j 0)))) :
    ∀ᶠ i in Filter.atTop,
      IsZero ((preimageSkeletonPair p C n).singularHomology (ModuleCat.of k k) i) := by
  rw [← Filter.map_add_atTop_eq_nat n, Filter.eventually_map]
  filter_upwards [Filter.eventually_all.2 hzero] with q hq
  exact ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j ↦ (hq j).eq_of_src _ _)).of_iso
    (preimageSkeletonPairSingularHomologyIsoSigma C hp _ n q)

/-- **The Euler characteristic of a stage of the skeletal filtration of a Serre fibration.** Let `C`
have finitely many `n`-cells, and let the homology of the fibres of the Serre fibration `p` over
their centres be finitely generated and vanish in large degrees. The alternating sum of the ranks
of the homology of the pair `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` is `(-1)ⁿ` times the sum, over the `n`-cells,
of the alternating sums of the ranks of the homology of these fibres. -/
theorem finsum_finrank_singularHomology_preimageSkeletonPair [StrongRankCondition k]
    [HasRankNullity.{u} k] (n : ℕ) [_root_.Finite (cell C n)]
    (hfin : ∀ (j : cell C n) (q : ℕ), Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber (map n j 0))))
    (hzero : ∀ j : cell C n, ∀ᶠ q in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber (map n j 0)))) :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank k
        ((preimageSkeletonPair p C n).singularHomology (ModuleCat.of k k) i : ModuleCat k) =
      (-1) ^ n * ∑ᶠ j : cell C n, ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
          (p.fiber (map n j 0))) := by
  have := Fintype.ofFinite (cell C n)
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all.2 hzero).and
    (eventually_isZero_singularHomology_preimageSkeletonPair hp n hzero))
  -- In degree `n + q` the pair has the homology of the fibres in degree `q`.
  have hrank (q : ℕ) : finrank k
      ((preimageSkeletonPair p C n).singularHomology (ModuleCat.of k k) (n + q) : ModuleCat k) =
        ∑ j : cell C n, finrank k
          (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
            (p.fiber (map n j 0))) := by
    have := finite_singularHomology_preimageSkeletonPair hp n (q + n) fun j q _ ↦ hfin j q
    rw [add_comm n q]
    exact ModuleCat.finrank_eq_sum_of_iso_sigma
      (preimageSkeletonPairSingularHomologyIsoSigma C hp _ n q)
  have hfiber (j : cell C n) := ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range
    fun q hq ↦ (hQ q hq).1 j
  -- Below degree `n` the pair has no homology.
  have hlow : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * finrank k
      ((preimageSkeletonPair p C n).singularHomology (ModuleCat.of k k) i : ModuleCat k) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [ModuleCat.finrank_eq_zero_of_isZero
        (isZero_singularHomology_preimageSkeletonPair_of_lt hp k (Finset.mem_range.1 hi))]
  rw [ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range (N := n + Q)
    fun i hi ↦ (hQ i (by lia)).2, Finset.sum_range_add, hlow, zero_add]
  simp_rw [hfiber, finsum_eq_sum_of_fintype, hrank, pow_add, Nat.cast_sum, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

/-! ### The preimage of a finite relative CW complex -/

omit hp in
/-- If the stage `N` of the skeletal filtration of `C` is `S`, the pair of the preimages of the
stages `N` and `0` is the pair `(p⁻¹(S), p⁻¹(D))`. -/
private lemma ofInclusion_preimage_skeletonLT_eq {N : ℕ} {S : Set B}
    (hN : (skeletonLT C (N : ℕ∞) : Set B) = S)
    (h : p ⁻¹' (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B) ⊆ p ⁻¹' (skeletonLT C (N : ℕ∞) : Set B))
    (hS : p ⁻¹' D ⊆ p ⁻¹' S) :
    TopPair.ofInclusion (X := E) h = TopPair.ofInclusion (X := E) hS :=
  TopPair.ofInclusion_congr _ _ (by simp [skeletonLT_zero_eq_base]) (congrArg (p ⁻¹' ·) hN)

/-- Let `p` be a Serre fibration and `(C, D)` a relative CW complex in its base with finitely many
cells through degree `i`. If, for every `n ≤ i`, the fibres over the centres of the `n`-cells have
finitely generated homology in degree `i - n` over a noetherian ring, then the pair
`(p⁻¹(C), p⁻¹(D))` has finitely generated homology in degree `i`. -/
theorem finite_singularHomology_preimageComplexBasePair
    [IsNoetherianRing k] (i : ℕ) (hfinite : ∀ n ≤ i, _root_.Finite (cell C n))
    (hfin : ∀ (n : ℕ) (j : cell C n), ∀ q, q + n = i → Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber (map n j 0)))) :
    Module.Finite k ((preimageComplexBasePair p C).singularHomology (ModuleCat.of k k) i :
      ModuleCat k) := by
  -- The preimage of the `i`-skeleton carries the homology in degree `i`.
  have hinner : Module.Finite k ((preimageSkeletonBasePair p C (i + 1)).singularHomology
      (ModuleCat.of k k) i : ModuleCat k) := by
    have hA : Monotone fun n : ℕ ↦ p ⁻¹' (skeletonLT C (n : ℕ∞) : Set B) :=
      fun _ _ h ↦ preimage_mono (skeletonLT_mono (mod_cast h))
    rw [preimageSkeletonBasePair, ← ofInclusion_preimage_skeletonLT_eq rfl (hA (i + 1).zero_le)]
    refine finite_singularHomology_ofInclusion_of_monotone hA _ i fun n hn ↦ ?_
    have : _root_.Finite (cell C n) := hfinite n hn
    exact finite_singularHomology_preimageSkeletonPair hp n i (hfin n)
  let T := TopTriple.ofInclusions (X := E)
    (preimage_mono (f := p) (skeletonLT C ((i + 1 : ℕ) : ℕ∞)).base_subset)
    (preimage_mono (f := p) (skeletonLT C ((i + 1 : ℕ) : ℕ∞)).subset_complex)
  have : Module.Finite k ((TopTriple.innerPair.obj T).singularHomology (ModuleCat.of k k) i :
      ModuleCat k) := hinner
  have : Module.Finite k ((TopTriple.outerPair.obj T).singularHomology (ModuleCat.of k k) i :
      ModuleCat k) :=
    ModuleCat.finite_of_isZero <| (TopPair.isZero_singularHomology_ofInclusion_congr _ _ _
      (by rw [skeletonLT_top]) (by rw [Nat.cast_succ]) i).1
        (isZero_singularHomology_preimage_skeletonLT hp _ (C := C) (k := ⊤) le_top le_rfl)
  exact T.finite_singularHomology_totalPair (ModuleCat.of k k) i

/-- If the homology of the fibres over the centres of the cells vanishes in large degrees, there is
a degree from which on the homology of finitely many pairs of consecutive preimages of skeleta
vanishes. -/
private lemma eventually_forall_isZero_singularHomology_preimageSkeletonPair
    (hzero : ∀ (n : ℕ) (j : cell C n), ∀ᶠ q in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber (map n j 0)))) (N : ℕ)
    (hfinite : ∀ n ≤ N, _root_.Finite (cell C n)) :
    ∀ᶠ i in Filter.atTop, ∀ n ≤ N,
      IsZero ((preimageSkeletonPair p C n).singularHomology (ModuleCat.of k k) i) := by
  refine ((Finset.range (N + 1)).eventually_all.2 fun n hn ↦ ?_).mono
    fun i hi n hn ↦ hi n (Finset.mem_range_succ_iff.2 hn)
  have : _root_.Finite (cell C n) := hfinite n (Finset.mem_range_succ_iff.1 hn)
  exact eventually_isZero_singularHomology_preimageSkeletonPair hp n (hzero n)

variable [RelCWComplex.Finite C]

/-- Let `p` be a Serre fibration and `(C, D)` a finite relative CW complex in its base. If the
homology of the fibres over the centres of the cells vanishes in large degrees, then so does that
of the pair `(p⁻¹(C), p⁻¹(D))`. -/
theorem eventually_isZero_singularHomology_preimageComplexBasePair
    (hzero : ∀ (n : ℕ) (j : cell C n), ∀ᶠ q in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber (map n j 0)))) :
    ∀ᶠ i in Filter.atTop,
      IsZero ((preimageComplexBasePair p C).singularHomology (ModuleCat.of k k) i) := by
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_complex C
  have hA : Monotone fun n : ℕ ↦ p ⁻¹' (skeletonLT C (n : ℕ∞) : Set B) :=
    fun _ _ h ↦ preimage_mono (skeletonLT_mono (mod_cast h))
  rw [preimageComplexBasePair,
    ← ofInclusion_preimage_skeletonLT_eq (hN (N + 1) N.le_succ) (hA (N + 1).zero_le)]
  filter_upwards [eventually_forall_isZero_singularHomology_preimageSkeletonPair hp hzero N
    (fun n _ ↦ FiniteType.finite_cell n)]
    with i hi
  exact prop_singularHomology_ofInclusion_of_monotone hA _ IsZero i hi

/-- **The Euler characteristic of a Serre fibration over a finite relative CW complex, cell by
cell.** Let `p` be a Serre fibration and `(C, D)` a finite relative CW complex in its base, and let
the homology of the fibres over the centres of the cells be finitely generated and vanish in large
degrees. The alternating sum of the ranks of the homology of the pair `(p⁻¹(C), p⁻¹(D))` is the
alternating sum, over the cells of `C`, of the alternating sums of the ranks of the homology of the
fibres over their centres. -/
theorem finsum_finrank_singularHomology_preimageComplexBasePair [IsNoetherianRing k]
    [HasRankNullity.{u} k]
    (hfin : ∀ (n : ℕ) (j : cell C n) (q : ℕ), Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber (map n j 0))))
    (hzero : ∀ (n : ℕ) (j : cell C n), ∀ᶠ q in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber (map n j 0)))) :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank k
        ((preimageComplexBasePair p C).singularHomology (ModuleCat.of k k) i : ModuleCat k) =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * ∑ᶠ j : cell C n, ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
          (p.fiber (map n j 0))) := by
  have hcell (n : ℕ) : _root_.Finite (cell C n) := FiniteType.finite_cell n
  -- `C` has no cells of dimension above `N`, and no pair has homology in degrees `≥ M`.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := C) (D := D))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((eventually_forall_isZero_singularHomology_preimageSkeletonPair hp hzero N
      (fun n _ ↦ hcell n)).and
      (eventually_isZero_singularHomology_preimageComplexBasePair hp hzero))
  have hA : Monotone fun n : ℕ ↦ p ⁻¹' (skeletonLT C (n : ℕ∞) : Set B) :=
    fun _ _ h ↦ preimage_mono (skeletonLT_mono (mod_cast h))
  have hC : TopPair.ofInclusion (X := E) (hA (N + 1).zero_le) = preimageComplexBasePair p C :=
    ofInclusion_preimage_skeletonLT_eq (skeletonLT_eq_complex_of_isEmpty_cell C (N + 1)
      fun m hm ↦ hN m (by lia)) _ _
  have hstage (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :=
    (ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range (N := M + 1)
      fun i hi ↦ (hM i (by lia)).1 n (Finset.mem_range_succ_iff.1 hn)).symm.trans
        (finsum_finrank_singularHomology_preimageSkeletonPair hp n (hfin n) (hzero n))
  -- Truncate both sides and add up the stages `n ≤ N` of the filtration.
  calc
    _ = ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * finrank k
        ((TopPair.ofInclusion (X := E) (hA (N + 1).zero_le)).singularHomology
          (ModuleCat.of k k) i : ModuleCat k) := by
      rw [hC]
      exact ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range fun i hi ↦ (hM i (by lia)).2
    _ = _ := sum_range_neg_one_pow_mul_finrank_singularHomology_ofInclusion_eq_of_monotone hA _
      (fun n _ i ↦ finite_singularHomology_preimageSkeletonPair hp n i fun j q _ ↦ hfin n j q)
      (hM (M + 1) M.le_succ).1
    _ = _ := Finset.sum_congr rfl hstage
    _ = _ := (finsum_eq_sum_range_of_forall_eq_zero (K := N + 1) fun n hn ↦ by
      have := hN n (by lia)
      simp [finsum_of_isEmpty]).symm

end CWComplex

/-! ### A base of finite CW type -/

section FiniteCWType

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) {k : Type u} [Ring k]

include hp

/-- For the base change `p'` of a Serre fibration `p : E ⟶ B` along a weak homotopy equivalence
`g : Z ⟶ B`, the homology of the pair `(p'⁻¹(Z), p'⁻¹(∅))` is that of `E`. -/
private def singularHomologyPreimageUnivPullbackIso (k : Type u) [Ring k] {Z : _root_.TopCat.{u}}
    {g : Z ⟶ B} (hg : g.hom.IsWeakHomotopyEquivalence)
    (h : (_root_.TopCat.pullbackFst g p) ⁻¹' ∅ ⊆ (_root_.TopCat.pullbackFst g p) ⁻¹' univ)
    (i : ℕ) :
    (TopPair.ofInclusion h).singularHomology (ModuleCat.of k k) i ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj E :=
  haveI : IsEmpty (TopPair.ofInclusion h).snd := Set.isEmpty_coe_sort.2 Set.preimage_empty
  haveI := (isWeakHomotopyEquivalence_pullbackSnd hp hg).isIso_singularHomologyMap
    (ModuleCat.of k k) i
  (asIso ((TopPair.ofInclusion h).singularHomologyπ (ModuleCat.of k k) i)).symm ≪≫
    ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).mapIso
      (_root_.TopCat.isoOfHomeo (Homeomorph.Set.univ _)) ≪≫
    asIso (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).map
      (_root_.TopCat.pullbackSnd g p))

/-- **Reduction to a finite CW complex.** For a Serre fibration `p : E ⟶ B` over a base of finite CW
type there is a Serre fibration `p'` over a finite CW complex `Z` with the Euler characteristic of
`B`, such that the homology of the pair `(p'⁻¹(Z), p'⁻¹(∅))` is that of `E` and every fibre of `p'`
has the homology of a fibre of `p`. -/
private lemma exists_serreFibration_finite_cwComplex (k : Type u) [Ring k] [FiniteCWType B] :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CWComplex (univ : Set Z))
      (E' : _root_.TopCat.{u}) (p' : E' ⟶ _root_.TopCat.of Z),
      RelCWComplex.Finite (univ : Set Z) ∧ eulerChar B = cwEulerChar (univ : Set Z) ∧
      serreFibrations p' ∧
      (∀ i, Nonempty ((preimageComplexBasePair p' (univ : Set Z)).singularHomology
        (ModuleCat.of k k) i ≅
          ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj E)) ∧
      ∀ z, ∃ b, ∀ q, Nonempty
        (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (p'.fiber z) ≅
          ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
            (p.fiber b)) := by
  obtain ⟨Z, _, _, _, hZ, ⟨e⟩⟩ := FiniteCWType.exists_homotopyEquiv_univ B
  let g : _root_.TopCat.of Z ⟶ B := _root_.TopCat.ofHom e.symm.toFun
  exact ⟨Z, _, ‹_›, ‹_›, _, _root_.TopCat.pullbackFst g p, hZ,
    eulerChar_eq_cwEulerChar (e.trans (Homeomorph.Set.univ Z).symm.toHomotopyEquiv),
    mem_serreFibrations_pullbackFst hp g,
    fun i ↦ ⟨singularHomologyPreimageUnivPullbackIso hp k (g := g)
      e.symm.isWeakHomotopyEquivalence _ i⟩,
    fun z ↦ ⟨g z, fun q ↦ ⟨((singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).mapIso (p.fiberPullbackFstIso g z)⟩⟩⟩

variable [FiniteCWType B]

/-- Let `p : E ⟶ B` be a Serre fibration over a base of finite CW type. If its fibres have finitely
generated homology in degrees `≤ i` over a noetherian ring, then its total space has finitely
generated homology in degree `i`. -/
theorem finite_singularHomology_of_mem_serreFibrations [IsNoetherianRing k] (i : ℕ)
    (hfin : ∀ b : B, ∀ q ≤ i, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (p.fiber b))) :
    Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj E) := by
  obtain ⟨Z, _, _, _, E', p', _, -, hp', hE, hF⟩ := exists_serreFibration_finite_cwComplex hp k
  have := finite_singularHomology_preimageComplexBasePair (C := (univ : Set Z)) hp' (k := k) i
    (fun n _ ↦ FiniteType.finite_cell n) fun n j q hq ↦
      have ⟨b, e⟩ := hF (map n j 0)
      have := hfin b q (by lia)
      .equiv (e q).some.symm.toLinearEquiv
  exact .equiv (hE i).some.toLinearEquiv

/-- Let `p : E ⟶ B` be a Serre fibration over a base of finite CW type. If the homology of each
fibre vanishes in large degrees, then so does that of the total space. -/
theorem eventually_isZero_singularHomology_of_mem_serreFibrations
    (hzero : ∀ b : B, ∀ᶠ q in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (p.fiber b))) :
    ∀ᶠ i in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj E) := by
  obtain ⟨Z, _, _, _, E', p', _, -, hp', hE, hF⟩ := exists_serreFibration_finite_cwComplex hp k
  filter_upwards [eventually_isZero_singularHomology_preimageComplexBasePair
    (C := (univ : Set Z)) hp' (k := k) fun n j ↦
      have ⟨b, e⟩ := hF (map n j 0)
      (hzero b).mono fun q hq ↦ hq.of_iso (e q).some] with i hi
  exact hi.of_iso (hE i).some.symm

/-- **The Euler characteristic of a Serre fibration.** Let `p : E ⟶ B` be a Serre fibration over a
base of finite CW type, and let the homology of its fibres be finitely generated and vanish in large
degrees, with the same alternating sum `χ` of ranks for all fibres. The alternating sum of the ranks
of the homology of `E` is `eulerChar B * χ`. The base may be disconnected and the fibres empty, and
nothing is assumed on the action of the fundamental groupoid of `B` on the homology of the
fibres. -/
theorem finsum_finrank_singularHomology_of_mem_serreFibrations [IsNoetherianRing k]
    [HasRankNullity.{u} k]
    (hfin : ∀ (b : B) (q : ℕ), Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (p.fiber b)))
    (hzero : ∀ b : B, ∀ᶠ q in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (p.fiber b)))
    {χ : ℤ} (hχ : ∀ b : B, ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p.fiber b)) = χ) :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj E) =
      eulerChar B * χ := by
  obtain ⟨Z, _, _, _, E', p', _, hB, hp', hE, hF⟩ := exists_serreFibration_finite_cwComplex hp k
  have hχ' (z : Z) : ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (p'.fiber z)) = χ := by
    obtain ⟨b, e⟩ := hF z
    rw [← hχ b]
    exact finsum_congr fun q ↦ by rw [(e q).some.toLinearEquiv.finrank_eq]
  calc
    _ = _ := finsum_congr fun i ↦ by rw [← (hE i).some.toLinearEquiv.finrank_eq]
    _ = _ := finsum_finrank_singularHomology_preimageComplexBasePair (C := (univ : Set Z)) hp'
      (fun n j q ↦
        have ⟨b, e⟩ := hF (map n j 0)
        have := hfin b q
        .equiv (e q).some.symm.toLinearEquiv)
      fun n j ↦
        have ⟨b, e⟩ := hF (map n j 0)
        (hzero b).mono fun q hq ↦ hq.of_iso (e q).some
    _ = eulerChar B * χ := by
      rw [hB, cwEulerChar_def, finsum_mul]
      refine finsum_congr fun n ↦ ?_
      simp only [hχ', finsum_const, nsmul_eq_mul, mul_assoc]

/-- **The Euler characteristic of a Serre fibration over a path-connected base.** Let `p : E ⟶ B`
be a Serre fibration over a path-connected base of finite CW type, and let the homology of the fibre
over some point `b` be finitely generated and vanish in large degrees. The alternating sum of the
ranks of the homology of `E` is the product of the Euler characteristic of `B` and of the
alternating sum of the ranks of the homology of that fibre. -/
theorem finsum_finrank_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace
    [PathConnectedSpace B] [IsNoetherianRing k] [HasRankNullity.{u} k] (b : B)
    (hfin : ∀ q : ℕ, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (p.fiber b)))
    (hzero : ∀ᶠ q in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (p.fiber b))) :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj E) =
      eulerChar B * ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
          (p.fiber b)) := by
  -- Transport along a path identifies the homology of any fibre with that of the fibre over `b`.
  let e (b' : B) (q : ℕ) :=
    asIso (fiberHomologyTransport hp (ModuleCat.of k k) q (PathConnectedSpace.somePath b' b))
  exact finsum_finrank_singularHomology_of_mem_serreFibrations hp
    (fun b' q ↦ have := hfin q; .equiv (e b' q).symm.toLinearEquiv)
    (fun b' ↦ hzero.mono fun q hq ↦ hq.of_iso (e b' q))
    fun b' ↦ finsum_congr fun q ↦ by rw [(e b' q).toLinearEquiv.finrank_eq]

omit hp in
/-- Apply the fibration formula to the identity, whose fibres have Euler characteristic one. -/
private theorem eulerChar_eq_finsum_rank (X : Type u) [TopologicalSpace X] [FiniteCWType X]
    (k : Type u) [Ring k] [IsNoetherianRing k] [HasRankNullity.{u} k] :
    eulerChar X = ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        (_root_.TopCat.of X)) := by
  let B := _root_.TopCat.of X
  have (b : B) : Unique (_root_.TopCat.Hom.fiber (𝟙 B) b) :=
    ⟨⟨⟨b, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
  symm
  rw [← mul_one (eulerChar X)]
  refine finsum_finrank_singularHomology_of_mem_serreFibrations (k := k)
    (MorphismProperty.id_mem _ B) (fun b q ↦ by infer_instance) (fun b ↦ ?_) (fun b ↦ ?_)
  · filter_upwards [Filter.eventually_gt_atTop 0] with q hq
    exact isZero_singularHomologyFunctor_of_contractibleSpace _ _ hq.ne'
  · rw [finsum_eq_single _ 0 (fun q hq ↦ by simp [hq])]
    simp

/-- **The Euler characteristic of a Serre fibration with a fibre of finite CW type.** Let
`p : E ⟶ B` be a Serre fibration over a path-connected base of finite CW type, and let the fibre
over some point `b` have finite CW type. The alternating sum of the ranks of the homology of
`E` over a Noetherian ring with rank–nullity is the product of the Euler characteristics of
`B` and of that fibre. -/
theorem finsum_finrank_singularHomology_of_mem_serreFibrations_of_finiteCWType_fiber
    [PathConnectedSpace B] (b : B) [FiniteCWType (p.fiber b)] (k : Type u) [Ring k]
    [IsNoetherianRing k] [HasRankNullity.{u} k] :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj E) =
      eulerChar B * eulerChar (p.fiber b) := by
  rw [eulerChar_eq_finsum_rank (p.fiber b) k]
  exact finsum_finrank_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace hp b
    (finite_singularHomology_of_finiteCWType (p.fiber b) (ModuleCat.of k k))
    (eventually_isZero_singularHomology_of_finiteCWType (p.fiber b) (ModuleCat.of k k))

/-- **Multiplicativity of the Euler characteristic for Serre fibrations.** If `p : E ⟶ B` is a Serre
fibration over a path-connected base, and `E`, `B` and the fibre over `b` have finite CW type, then
`χ(E) = χ(B) · χ(p⁻¹(b))`. -/
theorem eulerChar_eq_mul_of_mem_serreFibrations [PathConnectedSpace B] [FiniteCWType E] (b : B)
    [FiniteCWType (p.fiber b)] : eulerChar E = eulerChar B * eulerChar (p.fiber b) := by
  rw [eulerChar_eq_finsum_finrank_singularHomology E (ULift.{u} ℚ)]
  exact finsum_finrank_singularHomology_of_mem_serreFibrations_of_finiteCWType_fiber hp b
    (ULift.{u} ℚ)

end FiniteCWType

end TopCat

/-! ### Fibre bundles -/

section FiberBundle

variable {B F : Type u} [TopologicalSpace B] [TopologicalSpace F] (E : B → Type u)
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [FiniteCWType B] [FiniteCWType F]

omit [FiniteCWType B] [FiniteCWType F] in
/-- The homology of the fibre of a bundle over a point is that of the model fibre `F`. -/
private def singularHomologyFiberBundleFiberIso (k : Type u) [Ring k] (b : B) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj
        ((TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩ :
          TopCat.of (TotalSpace F E) ⟶ TopCat.of B).fiber b) ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (TopCat.of F) :=
  ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).mapIso
    (Trivialization.fiberIso (p := TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩)
      (F := TopCat.of F) (trivializationAt F E b) (FiberBundle.mem_baseSet_trivializationAt F E b))

/-- For a fibre bundle with base and fibre of finite CW type, the homology of the total space over a
noetherian ring is finitely generated in every degree. -/
theorem finite_singularHomology_fiberBundle (k : Type u) [Ring k] [IsNoetherianRing k] (i : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj
      (TopCat.of (TotalSpace F E))) :=
  TopCat.finite_singularHomology_of_mem_serreFibrations (TopCat.mem_serreFibrations_proj F E) i
    fun b q _ ↦
      have := finite_singularHomology_of_finiteCWType F (ModuleCat.of k k) q
      .equiv (singularHomologyFiberBundleFiberIso E k b q).symm.toLinearEquiv

/-- For a fibre bundle with base and fibre of finite CW type, the homology of the total space
vanishes in all sufficiently large degrees. -/
theorem eventually_isZero_singularHomology_fiberBundle (k : Type u) [Ring k] :
    ∀ᶠ i in Filter.atTop, IsZero
      (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj
        (TopCat.of (TotalSpace F E))) :=
  TopCat.eventually_isZero_singularHomology_of_mem_serreFibrations
    (TopCat.mem_serreFibrations_proj F E) fun b ↦
      (eventually_isZero_singularHomology_of_finiteCWType F (ModuleCat.of k k)).mono
        fun q hq ↦ hq.of_iso (singularHomologyFiberBundleFiberIso E k b q)

/-- **Multiplicativity of the Euler characteristic for fibre bundles.** For a fibre bundle with base
`B` and fibre `F` of finite CW type, the alternating sum of the ranks of the singular homology
of the total space over a Noetherian ring with rank–nullity is `χ(B) · χ(F)`. The monodromy is
arbitrary, and
the total space is not assumed to have finite CW type. -/
theorem finsum_finrank_singularHomology_fiberBundle (k : Type u) [Ring k]
    [IsNoetherianRing k] [HasRankNullity.{u} k] :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank k
        (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj
          (TopCat.of (TotalSpace F E))) =
      eulerChar B * eulerChar F :=
  TopCat.finsum_finrank_singularHomology_of_mem_serreFibrations
    (TopCat.mem_serreFibrations_proj F E)
    (fun b q ↦
      have := finite_singularHomology_of_finiteCWType F (ModuleCat.of k k) q
      .equiv (singularHomologyFiberBundleFiberIso E k b q).symm.toLinearEquiv)
    (fun b ↦ (eventually_isZero_singularHomology_of_finiteCWType F (ModuleCat.of k k)).mono
      fun q hq ↦ hq.of_iso (singularHomologyFiberBundleFiberIso E k b q))
    fun b ↦ by
      rw [TopCat.eulerChar_eq_finsum_rank F k]
      exact finsum_congr fun q ↦ by
        rw [(singularHomologyFiberBundleFiberIso E k b q).toLinearEquiv.finrank_eq]

/-- **Multiplicativity of the Euler characteristic for fibre bundles** whose base, fibre and total
space all have finite CW type: the Euler characteristic of the total space is `χ(B) · χ(F)`. -/
theorem eulerChar_totalSpace [FiniteCWType (TotalSpace F E)] :
    eulerChar (TotalSpace F E) = eulerChar B * eulerChar F := by
  rw [eulerChar_eq_finsum_finrank_singularHomology _ (ULift.{u} ℚ)]
  exact finsum_finrank_singularHomology_fiberBundle E (ULift.{u} ℚ)

end FiberBundle

end TauCeti
