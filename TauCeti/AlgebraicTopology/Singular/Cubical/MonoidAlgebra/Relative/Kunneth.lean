/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Support
import TauCeti.Algebra.Category.ModuleCat.DirectSum
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Kunneth
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Basic
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.QuasiIso

/-!
# Free models of relative chains from cells of several dimensions

Let `F` be a space and `P i = (Uᵢ, Aᵢ)` a family of topological pairs, each with relative homology
`R` in one degree `m i` and zero in the others, such as discs of dimensions `m i` relative to their
boundary spheres. Let the maps of pairs `Ψ i : F × (Uᵢ, Aᵢ) ⟶ (X, A)` exhibit the relative homology
of `(X, A)` as the coproduct of the relative homologies of the products, in every degree. This is
the situation of a fibration with fibre `F` over a space obtained from another by attaching cells
`Uᵢ`, over which the fibration is trivial up to fibre homotopy.

Choose chains `c i` of `Uᵢ` representing generators of `H_{m i}(Uᵢ, Aᵢ; R)`. This file proves that
the map `(yᵢ)ᵢ ↦ ∑ᵢ (Ψ i)_* (yᵢ × c i)`, from finitely supported families of chains of `F` to the
chains of `X`, is a quasi-isomorphism onto the chains of `X` relative to those of `A`
(`TauCeti.exists_differential_eq_and_sum_cubicalChainPairing_add_sub_mem`). The statement is on
elements, every relative cycle is a relative boundary, and the chains of `X` are read in a space
`Y` in which `X` embeds, as chains supported in the image of `X` modulo those supported in the image
of `A`.

The dimensions `m i` may differ from one index to another, which is what happens for the critical
points of a Morse function on one level. For a single index the statement is the relative Künneth
theorem: `z ↦ z × c i` is an isomorphism from `H_q(F)` to `H_{q + m i}(F × Uᵢ, F × Aᵢ)`
(`TauCeti.cubicalHomologyProdLeftEquiv`), and the relative homology vanishes below degree `m i`.

## Main results

* `TauCeti.exists_differential_eq_and_sum_cubicalChainPairing_add_sub_mem`: the free model of
  relative chains of cells of several dimensions.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and §7.2.
-/

public section

noncomputable section

open CategoryTheory Limits Topology

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] {F : Type u} [TopologicalSpace F] (G H : Type*)

/-! ### Representatives of relative classes, on the graded chains -/

section Representative

variable {P : TopPair.{u}} {n : ℕ}

/-- A chain of the ambient space of a pair whose differential is supported in the subspace
represents a relative class. -/
private theorem exists_isCubicalRepresentative_of_differential_mem
    (b : NormalizedCubicalChain P.fst R n)
    (hb : cubicalChainModuleDifferential P.fst H R (cubicalChainModuleLof P.fst H R n b) ∈
      cubicalChainModuleSupportedIn H R (Set.range P.map)) :
    ∃ x, P.IsCubicalRepresentative R b x := by
  cases n with
  | zero => exact TopPair.exists_isCubicalRepresentative_of_dim_zero b
  | succ n =>
    rw [cubicalChainModuleDifferential_lof_succ,
      cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff,
      ← NormalizedCubicalChain.range_map_eq_supportedIn_range R P.isEmbedding_map.isInducing] at hb
    obtain ⟨a, ha⟩ := hb
    exact TopPair.exists_isCubicalRepresentative_of_map_eq_boundary b a ha

/-- The differential of a chain representing a relative class is supported in the subspace. -/
private theorem differential_mem_of_isCubicalRepresentative {b : NormalizedCubicalChain P.fst R n}
    {x : (P.cubicalChainComplex R).homology n} (hb : P.IsCubicalRepresentative R b x) :
    cubicalChainModuleDifferential P.fst H R (cubicalChainModuleLof P.fst H R n b) ∈
      cubicalChainModuleSupportedIn H R (Set.range P.map) := by
  cases n with
  | zero =>
    rw [cubicalChainModuleDifferential_lof_zero]
    exact zero_mem _
  | succ n =>
    rw [cubicalChainModuleDifferential_lof_succ,
      cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff,
      ← NormalizedCubicalChain.range_map_eq_supportedIn_range R P.isEmbedding_map.isInducing]
    exact hb.exists_map_eq_boundary

/-- A chain represents the zero class exactly when it is a differential, modulo the chains supported
in the subspace. -/
private theorem eq_zero_iff_exists_sub_differential_mem {b : NormalizedCubicalChain P.fst R n}
    {x : (P.cubicalChainComplex R).homology n} (hb : P.IsCubicalRepresentative R b x) :
    x = 0 ↔ ∃ a : NormalizedCubicalChain P.fst R (n + 1), cubicalChainModuleLof P.fst H R n b -
        cubicalChainModuleDifferential P.fst H R (cubicalChainModuleLof P.fst H R (n + 1) a) ∈
      cubicalChainModuleSupportedIn H R (Set.range P.map) := by
  rw [hb.eq_zero_iff_exists_map_eq]
  refine exists_congr fun a ↦ ?_
  rw [cubicalChainModuleDifferential_lof_succ, ← map_sub,
    cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff,
    ← NormalizedCubicalChain.range_map_eq_supportedIn_range R P.isEmbedding_map.isInducing]
  exact Iff.rfl

end Representative

/-! ### One pair -/

section OnePair

variable {P : TopPair.{u}} {m : ℕ}
  (hP : ∀ q ≠ m, IsZero ((P.cubicalChainComplex R).homology q))
  {ν : (P.cubicalChainComplex R).homology m}
  (hν : Function.Bijective (LinearMap.toSpanSingleton R _ ν))
  {c : NormalizedCubicalChain P.fst R m} (hc : P.IsCubicalRepresentative R c ν)

/-- The cross product with `c`, on homogeneous chains. -/
private theorem cubicalChainPairing_id_lof {q n : ℕ} (h : q + m = n)
    (a : NormalizedCubicalChain F R q) :
    cubicalChainPairing G H R (ContinuousMap.id (F × P.fst)) (cubicalChainModuleLof F G R q a)
        (cubicalChainModuleLof P.fst H R m c) =
      cubicalChainModuleLof (F × P.fst) H R n (NormalizedCubicalChain.cast R h
        (NormalizedCubicalChain.crossProduct F P.fst R q m a c)) := by
  rw [cubicalChainPairing_lof_lof, NormalizedCubicalChain.map_id, LinearMap.id_apply,
    cubicalChainModuleLof_cast]

include hP hν hc in
/-- **Injectivity for one pair.** The cross product `y × c` of a cycle `y` of `F` represents a
relative class of `F × (U, A)`, and if this class is zero, `y` is a boundary. -/
private theorem exists_isCubicalRepresentative_and_exists_differential_eq (n : ℕ)
    {y : cubicalChainModule F G R} (hy : y ∈ cubicalChainModuleGrading F G R (-(n : ℤ) + m))
    (hdy : cubicalChainModuleDifferential F G R y = 0) :
    ∃ (x : ((P.prodLeft (TopCat.of F)).cubicalChainComplex R).homology n)
      (b : NormalizedCubicalChain (F × P.fst) R n),
      cubicalChainPairing G H R (ContinuousMap.id (F × P.fst)) y
          (cubicalChainModuleLof P.fst H R m c) = cubicalChainModuleLof (F × P.fst) H R n b ∧
        (P.prodLeft (TopCat.of F)).IsCubicalRepresentative R b x ∧
          (x = 0 → ∃ y' ∈ cubicalChainModuleGrading F G R (-(n : ℤ) - 1 + m),
            cubicalChainModuleDifferential F G R y' = y) := by
  rcases lt_or_ge n m with hn | hn
  · obtain rfl := eq_zero_of_mem_cubicalChainModuleGrading hy (by omega)
    exact ⟨0, 0, by simp, TopPair.isCubicalRepresentative_zero, fun _ ↦ ⟨0, zero_mem _, map_zero _⟩⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨a, rfl⟩ := exists_cubicalChainModuleLof_eq hy q (by push_cast; ring)
  have hda : cubicalChainDifferential F R (cubicalChainLof F R q a) = 0 := by
    rw [← cubicalChainModuleEquiv_lof (G := G), ← cubicalChainModuleEquiv_differential, hdy,
      map_zero]
  obtain ⟨z, rfl⟩ := exists_iCycles_eq_of_cubicalChainDifferential_lof_eq_zero q hda
  refine ⟨_, _, cubicalChainPairing_id_lof G H rfl _,
    isCubicalRepresentative_cubicalHomologyProdLeftEquiv _ hP hν rfl hc z, fun hx ↦ ?_⟩
  rw [LinearEquiv.map_eq_zero_iff, HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq
    _ (m := q + 1) (by simp)] at hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨cubicalChainModuleLof F G R (q + 1) (normalizedCubicalChainComplexXEquiv _ (q + 1) a),
    ?_, ?_⟩
  · convert cubicalChainModuleLof_mem _ using 2
    push_cast
    ring
  · rw [cubicalChainModuleDifferential_lof_succ, ← ha]
    exact congrArg _ (normalizedCubicalChainComplexXEquiv_d_apply (TopCat.of F) q a).symm

include hP hν hc in
/-- **Surjectivity for one pair.** Every relative class of `F × (U, A)` is represented by the cross
product `y × c` of a cycle `y` of `F`. -/
private theorem exists_differential_eq_zero_and_isCubicalRepresentative (n : ℕ)
    (x : ((P.prodLeft (TopCat.of F)).cubicalChainComplex R).homology n) :
    ∃ (y : cubicalChainModule F G R) (b : NormalizedCubicalChain (F × P.fst) R n),
      cubicalChainModuleDifferential F G R y = 0 ∧
      cubicalChainPairing G H R (ContinuousMap.id (F × P.fst)) y
          (cubicalChainModuleLof P.fst H R m c) = cubicalChainModuleLof (F × P.fst) H R n b ∧
        (P.prodLeft (TopCat.of F)).IsCubicalRepresentative R b x := by
  rcases lt_or_ge n m with hn | hn
  · obtain rfl : x = 0 := (ModuleCat.subsingleton_of_isZero
      (isZero_cubicalHomology_prodLeft_of_lt _ hP hν hn)).elim _ _
    exact ⟨0, 0, map_zero _, by simp, TopPair.isCubicalRepresentative_zero⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨x, rfl⟩ := (cubicalHomologyProdLeftEquiv _ hP hν rfl).surjective x
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q x
  refine ⟨cubicalChainModuleLof F G R q (normalizedCubicalChainComplexXEquiv _ q
    (((normalizedCubicalChainComplex R).obj (TopCat.of F)).iCycles q z)), _,
    (cubicalChainModuleEquiv F G R).injective ?_, cubicalChainPairing_id_lof G H rfl _,
    isCubicalRepresentative_cubicalHomologyProdLeftEquiv _ hP hν rfl hc z⟩
  rw [cubicalChainModuleEquiv_differential, cubicalChainModuleEquiv_lof, map_zero]
  exact cubicalChainDifferential_lof_iCycles _ _

end OnePair

/-! ### A family of pairs -/

section Family

variable {κ : Type u} {P : κ → TopPair.{u}} {m : κ → ℕ}
  (hP : ∀ i, ∀ q ≠ m i, IsZero (((P i).cubicalChainComplex R).homology q))
  {ν : ∀ i, ((P i).cubicalChainComplex R).homology (m i)}
  (hν : ∀ i, Function.Bijective (LinearMap.toSpanSingleton R _ (ν i)))
  {c : ∀ i, NormalizedCubicalChain (P i).fst R (m i)}
  (hc : ∀ i, (P i).IsCubicalRepresentative R (c i) (ν i))

variable (c) in
/-- The map `(yᵢ)ᵢ ↦ ∑ᵢ (φ i)_* (yᵢ × c i)`. -/
private def sumPairing {Y : Type*} [TopologicalSpace Y] (φ : ∀ i, C(F × (P i).fst, Y)) :
    (κ →₀ cubicalChainModule F G R) →ₗ[R] cubicalChainModule Y H R :=
  Finsupp.lsum R fun i ↦
    (cubicalChainPairing G H R (φ i)).flip (cubicalChainModuleLof (P i).fst H R (m i) (c i))

private theorem sumPairing_apply {Y : Type*} [TopologicalSpace Y] (φ : ∀ i, C(F × (P i).fst, Y))
    (y : κ →₀ cubicalChainModule F G R) :
    sumPairing G H c φ y = y.sum fun i a ↦ cubicalChainPairing G H R (φ i) a
      (cubicalChainModuleLof (P i).fst H R (m i) (c i)) :=
  rfl

private theorem sumPairing_single {Y : Type*} [TopologicalSpace Y]
    (φ : ∀ i, C(F × (P i).fst, Y)) (i : κ) (a : cubicalChainModule F G R) :
    sumPairing G H c φ (Finsupp.single i a) = cubicalChainPairing G H R (φ i) a
      (cubicalChainModuleLof (P i).fst H R (m i) (c i)) := by
  rw [sumPairing_apply, Finsupp.sum_single_index (by simp)]

variable {Q : TopPair.{u}} {Ψ : ∀ i, (P i).prodLeft (TopCat.of F) ⟶ Q}
  {φ : ∀ i, C(F × (P i).fst, Q.fst)} (hφ : ∀ i, φ i = (TopPair.Hom.fst (Ψ i)).hom)

include hφ in
/-- If the cross products `yᵢ × c i` are the chains `bᵢ`, representing the classes `xᵢ`, then
`∑ᵢ (φ i)_* (yᵢ × c i)` is a chain representing `∑ᵢ (Ψ i)_* xᵢ`. -/
private theorem exists_sumPairing_eq_lof_and_isCubicalRepresentative {n : ℕ} (s : Finset κ)
    {y : κ → cubicalChainModule F G R} {b : ∀ i, NormalizedCubicalChain (F × (P i).fst) R n}
    {x : ∀ i, (((P i).prodLeft (TopCat.of F)).cubicalChainComplex R).homology n}
    (hb : ∀ i, cubicalChainPairing G H R (ContinuousMap.id (F × (P i).fst)) (y i)
      (cubicalChainModuleLof (P i).fst H R (m i) (c i)) =
        cubicalChainModuleLof (F × (P i).fst) H R n (b i))
    (hx : ∀ i, ((P i).prodLeft (TopCat.of F)).IsCubicalRepresentative R (b i) (x i)) :
    ∃ a : NormalizedCubicalChain Q.fst R n,
      sumPairing G H c φ (∑ i ∈ s, Finsupp.single i (y i)) = cubicalChainModuleLof Q.fst H R n a ∧
        Q.IsCubicalRepresentative R a (∑ i ∈ s, HomologicalComplex.homologyMap
          (TopPair.cubicalChainComplexMap R (Ψ i)) n (x i)) := by
  refine ⟨∑ i ∈ s, NormalizedCubicalChain.map R (φ i) n (b i), ?_,
    TopPair.IsCubicalRepresentative.sum fun i _ ↦ hφ i ▸ (hx i).map (Ψ i)⟩
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sumPairing_single, ← cubicalChainModuleLinearMap_lof (G := H), ← hb,
    cubicalChainModuleLinearMap_cubicalChainPairing, ContinuousMap.comp_id]

variable (hΨ : ∀ n, Nonempty (IsColimit (Cofan.mk ((Q.cubicalChainComplex R).homology n)
  fun i ↦ HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap R (Ψ i)) n)))

include hP hν hc hφ hΨ in
/-- **Injectivity on relative homology.** -/
private theorem exists_mapRange_eq_of_sumPairing_sub_mem {i : ℤ}
    {y : κ →₀ cubicalChainModule F G R}
    (hy : ∀ j, y j ∈ cubicalChainModuleGrading F G R (i + m j))
    (hdy : Finsupp.mapRange.linearMap (cubicalChainModuleDifferential F G R) y = 0)
    {u : cubicalChainModule Q.fst H R} (hu : u ∈ cubicalChainModuleGrading Q.fst H R (i - 1))
    (hyu : sumPairing G H c φ y - cubicalChainModuleDifferential Q.fst H R u ∈
      cubicalChainModuleSupportedIn H R (Set.range Q.map)) :
    ∃ y' : κ →₀ cubicalChainModule F G R,
      (∀ j, y' j ∈ cubicalChainModuleGrading F G R (i - 1 + m j)) ∧
        Finsupp.mapRange.linearMap (cubicalChainModuleDifferential F G R) y' = y := by
  classical
  rcases lt_or_ge 0 i with hi | hi
  · refine ⟨0, fun _ ↦ zero_mem _, (map_zero _).trans (Finsupp.ext fun j ↦ ?_)⟩
    exact (eq_zero_of_mem_cubicalChainModuleGrading (hy j) (by positivity)).symm
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  obtain ⟨u, rfl⟩ := exists_cubicalChainModuleLof_eq hu (n + 1) (by push_cast; ring)
  choose x b hb hbx hx using fun j ↦ exists_isCubicalRepresentative_and_exists_differential_eq
    G H (hP j) (hν j) (hc j) n (hy j) (DFunLike.congr_fun hdy j)
  -- The classes `x j` have vanishing sum in the relative homology of `Q`, so they vanish.
  obtain ⟨a, ha, hax⟩ :=
    exists_sumPairing_eq_lof_and_isCubicalRepresentative G H hφ y.support hb hbx
  have hsum : ∑ j ∈ y.support, Finsupp.single j (y j) = y := Finsupp.sum_single y
  rw [hsum] at ha
  have h0 := (eq_zero_iff_exists_sub_differential_mem H hax).2 ⟨u, ha ▸ hyu⟩
  choose! y' hy' hdy' using fun j hj ↦
    hx j (ModuleCat.eq_zero_of_sum_inj_eq_zero_of_isColimit (hΨ n).some h0 hj)
  refine ⟨∑ j ∈ y.support, Finsupp.single j (y' j), fun k ↦ ?_, ?_⟩
  · rw [sum_apply]
    refine sum_mem fun j hj ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hy' j hj
    · exact zero_mem _
  · rw [map_sum]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hsum
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hdy' j hj]

include hP hν hc hφ hΨ in
/-- **Surjectivity on relative homology.** -/
private theorem exists_mapRange_eq_zero_and_sub_sumPairing_sub_mem {i : ℤ}
    {r : cubicalChainModule Q.fst H R} (hr : r ∈ cubicalChainModuleGrading Q.fst H R i)
    (hdr : cubicalChainModuleDifferential Q.fst H R r ∈
      cubicalChainModuleSupportedIn H R (Set.range Q.map)) :
    ∃ (y : κ →₀ cubicalChainModule F G R) (u : cubicalChainModule Q.fst H R),
      Finsupp.mapRange.linearMap (cubicalChainModuleDifferential F G R) y = 0 ∧
        r - sumPairing G H c φ y - cubicalChainModuleDifferential Q.fst H R u ∈
          cubicalChainModuleSupportedIn H R (Set.range Q.map) := by
  rcases lt_or_ge 0 i with hi | hi
  · refine ⟨0, 0, map_zero _, ?_⟩
    rw [eq_zero_of_mem_cubicalChainModuleGrading hr hi]
    simp
  obtain ⟨r, rfl⟩ := exists_cubicalChainModuleLof_eq hr (-i).toNat (by omega)
  obtain ⟨μ, hμ⟩ := exists_isCubicalRepresentative_of_differential_mem H r hdr
  obtain ⟨s, x, hx⟩ := ModuleCat.exists_sum_inj_eq_of_isColimit (hΨ (-i).toNat).some μ
  choose y b hdy hb hbx using fun j ↦ exists_differential_eq_zero_and_isCubicalRepresentative
    G H (hP j) (hν j) (hc j) (-i).toNat (x j)
  obtain ⟨a, ha, hax⟩ := exists_sumPairing_eq_lof_and_isCubicalRepresentative G H hφ s hb hbx
  obtain ⟨u, hu⟩ := (eq_zero_iff_exists_sub_differential_mem H (hμ.sub hax)).1
    (sub_eq_zero.2 hx.symm)
  refine ⟨∑ j ∈ s, Finsupp.single j (y j), cubicalChainModuleLof _ H R _ u, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hdy, Finsupp.single_zero]
  · rw [ha, ← map_sub]
    exact hu

include hc hφ in
/-- The map `(yᵢ)ᵢ ↦ ∑ᵢ (φ i)_* (yᵢ × c i)` commutes with the differentials modulo the chains of the
subspace, since the differential of `c i` is supported in the subspace of `P i`. -/
private theorem differential_sumPairing_sub_mem {i : ℤ} {y : κ →₀ cubicalChainModule F G R}
    (hy : ∀ j, y j ∈ cubicalChainModuleGrading F G R (i + m j)) :
    cubicalChainModuleDifferential Q.fst H R (sumPairing G H c φ y) -
        sumPairing G H c φ (Finsupp.mapRange.linearMap (cubicalChainModuleDifferential F G R) y) ∈
      cubicalChainModuleSupportedIn H R (Set.range Q.map) := by
  have hsum : ∑ j ∈ y.support, Finsupp.single j (y j) = y := Finsupp.sum_single y
  rw [← hsum]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ ↦ ?_
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, sumPairing_single,
    sumPairing_single, cubicalChainModuleDifferential_cubicalChainPairing _ (hy j),
    add_sub_cancel_left, Units.smul_def]
  refine zsmul_mem (cubicalChainPairing_mem_cubicalChainModuleSupportedIn (fun a z hz ↦ ?_) _
    (differential_mem_of_isCubicalRepresentative H (hc j))) _
  rw [hφ]
  obtain ⟨v, hv⟩ := (TopPair.mem_range_prodLeft_map (X := TopCat.of F) (x := (a, z))).2 hz
  exact ⟨TopPair.Hom.snd (Ψ j) v, (TopPair.Hom.w_apply (Ψ j) v).trans (congrArg _ hv)⟩

include hP hν hc hΨ in
/-- **Free models of relative chains from cells of several dimensions.** Let the relative homology
of each pair `P i = (Uᵢ, Aᵢ)` be free on one generator `ν i` in degree `m i` and zero in the others,
and let the chain `c i` represent `ν i`. Let the maps of pairs `Ψ i : F × (Uᵢ, Aᵢ) ⟶ Q` exhibit the
relative homology of `Q = (X, A)` as the coproduct of the relative homologies of the products, in
every degree. Read `Q` in a space `Y` through an embedding `ι : X → Y`, and `Ψ i` as the map
`φ i : F × Uᵢ → Y`. Then the map `(yᵢ)ᵢ ↦ ∑ᵢ (φ i)_* (yᵢ × c i)`, on finitely supported families of
chains of `F`, is a quasi-isomorphism onto the chains supported in `ι(X)` modulo those supported in
`ι(A)`: every relative cycle `(y, w)` is a relative boundary `(d y', ∑ᵢ (φ i)_* (y'ᵢ × c i) + d w')`
modulo the chains supported in `ι(A)`. -/
theorem exists_differential_eq_and_sum_cubicalChainPairing_add_sub_mem {Y : Type u}
    [TopologicalSpace Y] {ι : C(Q.fst, Y)} (hι : IsEmbedding ι) {φ : ∀ i, C(F × (P i).fst, Y)}
    (hφ : ∀ i z, φ i z = ι (TopPair.Hom.fst (Ψ i) z)) {y : κ →₀ cubicalChainModule F G R}
    {w : cubicalChainModule Y H R}
    (hy : Finsupp.mapRange.linearMap (cubicalChainModuleDifferential F G R) y = 0)
    (hw : w ∈ cubicalChainModuleSupportedIn H R (Set.range ι))
    (hyw : (y.sum fun i a ↦ cubicalChainPairing G H R (φ i) a
        (cubicalChainModuleLof (P i).fst H R (m i) (c i))) -
          cubicalChainModuleDifferential Y H R w ∈
      cubicalChainModuleSupportedIn H R (ι '' Set.range Q.map)) :
    ∃ (y' : κ →₀ cubicalChainModule F G R) (w' : cubicalChainModule Y H R),
      w' ∈ cubicalChainModuleSupportedIn H R (Set.range ι) ∧
        Finsupp.mapRange.linearMap (cubicalChainModuleDifferential F G R) y' = y ∧
          (y'.sum fun i a ↦ cubicalChainPairing G H R (φ i) a
              (cubicalChainModuleLof (P i).fst H R (m i) (c i))) +
              cubicalChainModuleDifferential Y H R w' - w ∈
            cubicalChainModuleSupportedIn H R (ι '' Set.range Q.map) := by
  let ψ (i : κ) : C(F × (P i).fst, Q.fst) := (TopPair.Hom.fst (Ψ i)).hom
  have hφψ (i : κ) : φ i = ι.comp (ψ i) := ContinuousMap.ext (hφ i)
  have hQ : QuasiIso (TopPair.cubicalChainComplexMap R (𝟙 Q)) := by
    rw [TopPair.cubicalChainComplexMap_id]
    infer_instance
  exact exists_relative_boundary_of_comp
    (𝒢 := rowFiniteTotalGrading (cubicalChainModuleGrading F G R) fun i ↦ (m i : ℤ))
    (𝒦 := cubicalChainModuleGrading Q.fst H R) (𝒩 := cubicalChainModuleGrading Y H R)
    (dM := Finsupp.mapRange.linearMap (cubicalChainModuleDifferential F G R))
    (Ψ := sumPairing G H c ψ) (π := cubicalChainModuleLinearMap (G' := H) R ι)
    (Φ := sumPairing G H c φ) (Z := cubicalChainModuleSupportedIn H R (Set.range Q.map))
    (LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ (mem_rowFiniteTotalGrading_iff _ _).2 fun j ↦ by
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, add_right_comm]
      exact (cubicalChainModuleDifferential_isHomogeneous F G R).map_mem
        ((mem_rowFiniteTotalGrading_iff _ _).1 hy j))
    (cubicalChainModuleDifferential_isHomogeneous _ H R)
    (cubicalChainModuleDifferential_isHomogeneous _ H R)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ sum_mem fun j _ ↦ by
      simpa using cubicalChainPairing_mem (ψ j) ((mem_rowFiniteTotalGrading_iff _ _).1 hy j)
        (cubicalChainModuleLof_mem (c j)))
    (cubicalChainModuleLinearMap_isHomogeneous _)
    (fun y ↦ by
      simp only [sumPairing_apply, map_finsuppSum, cubicalChainModuleLinearMap_cubicalChainPairing,
        hφψ])
    (cubicalChainModuleDifferential_linearMap _)
    (isHomogeneous_cubicalChainModuleSupportedIn _) (isHomogeneous_cubicalChainModuleSupportedIn _)
    (isHomogeneous_cubicalChainModuleSupportedIn _)
    (fun x ↦ by
      rw [← range_cubicalChainModuleLinearMap (G := H) hι.isInducing]
      exact LinearMap.mem_range_self _ x)
    (fun _ hx ↦ cubicalChainModuleLinearMap_mem_cubicalChainModuleSupportedIn
      (Set.mapsTo_image _ _) hx)
    (fun _ _ hy ↦ differential_sumPairing_sub_mem G H hc (fun _ ↦ rfl)
      ((mem_rowFiniteTotalGrading_iff _ _).1 hy))
    (fun x hx y hy hxy ↦
      exists_add_differential_sub_mem_cubicalChainModuleSupportedIn_of_quasiIso H (𝟙 Q)
        (Homeomorph.refl _) hι ι (fun _ ↦ rfl) (Set.image_id _) rfl rfl hx hy hxy)
    (fun _ _ hy hdy _ hu hyu ↦ by
      obtain ⟨y', hy', h⟩ := exists_mapRange_eq_of_sumPairing_sub_mem G H hP hν hc (fun _ ↦ rfl) hΨ
        ((mem_rowFiniteTotalGrading_iff _ _).1 hy) hdy hu hyu
      exact ⟨y', (mem_rowFiniteTotalGrading_iff _ _).2 hy', h⟩)
    (fun _ _ hr hdr ↦ exists_mapRange_eq_zero_and_sub_sumPairing_sub_mem G H hP hν hc
      (fun _ ↦ rfl) hΨ hr hdr) hy hw hyw

end Family

end TauCeti
