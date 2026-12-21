/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Tower
public import TauCeti.LowDimTopology.Plumbing.Signed.Genus.Basic

/-!
# Némethi's lattice cohomology cochain complex

Let `w` be a weight on the cubes of the lattice `V → ℤ`, face monotone: a face never weighs more
than the cube (`TauCeti.PlumbingCube.IsFaceMonotone`). Némethi's lattice cohomology of `w`
(Némethi, §3.1.4) is the cohomology of the cochains

`F^q = Hom(C_q, T⁺)`,

the *full* linear dual of the free module `C_q` on the oriented `q`-cubes, with values in the tower
`T⁺ = R[U, U⁻¹] ⧸ U · R[U]` (`TauCeti.TowerPlus`). Such a cochain is an arbitrary function from
the `q`-cubes to `T⁺`, with no finiteness condition on its support, and here the cochains of all
dimensions are the functions `PlumbingCube V → TowerPlus R`; those of dimension `q` are the
functions vanishing off the `q`-cubes (`TauCeti.PlumbingCube.latticeCochains`). They form an
`R[U]`-module through the action of `U` on values, and the coboundary evaluates a cochain on the
weighted faces of a cube (`TauCeti.PlumbingCube.latticeCoboundary`):

`(δ_w φ)(C) = Σ_v (-1) ^ i (U ^ (w C - w C⁻ᵥ) φ(C⁻ᵥ) - U ^ (w C - w C⁺ᵥ) φ(C⁺ᵥ))`,

where `C⁻ᵥ` and `C⁺ᵥ` are the lower and upper faces of `C` in its direction `v`, in position `i` of
the directions of `C`. This is Némethi's `δ_w`, with the orientation sign `(-1) ^ i` of the
homological complex `TauCeti.PlumbingCube.signedWeightedBoundary`, which counts the position `i`
from one; the convention `(-1) ^ (i - 1)` negates every coboundary and gives an isomorphic complex.

**The coboundary is the dual of the weighted boundary.** Evaluating a cochain `φ` on chains, by
`Finsupp.linearCombination`, makes it an `R[U]`-linear map `C_* ⊗ R[U] → T⁺`, and evaluating
`δ_w φ` is evaluating `φ` after the weighted boundary
(`TauCeti.PlumbingCube.linearCombination_latticeCoboundary`). So `δ_w ∘ δ_w = 0`
(`TauCeti.PlumbingCube.latticeCoboundary_comp_self`) because the weighted boundary squares to zero,
which is Némethi's Lemma 3.1.5. The coboundary raises the dimension of cochains by one
(`TauCeti.PlumbingCube.latticeCoboundary_mem_latticeCochains`), and the cochains form a cochain
complex of `R[U]`-modules (`TauCeti.PlumbingCube.latticeCochainComplex`), whose cohomology is the
lattice cohomology (`TauCeti.PlumbingCube.latticeCohomology`).

**The grading.** A cochain is homogeneous of degree `n` when its value on every cube `C` is
homogeneous of degree `n - 2 w(C)` in `T⁺`, where `U⁻ᵈ` has degree `2 d`
(`TauCeti.PlumbingCube.latticeCochainGrading`). The coboundary is homogeneous of degree zero
(`TauCeti.PlumbingCube.latticeCoboundary_mem_latticeCochainGrading`), since the drop of weight
along a face is the power of `U` it carries, and `U` lowers degrees by two.

**The augmentation.** For an integer `m` bounding the weights of the lattice points from below, the
augmentation sends `t ∈ T⁺` to the `0`-cochain `l ↦ U ^ (w(l) - m) t`
(`TauCeti.PlumbingCube.latticeCochainAugmentation`). Its coboundary vanishes, and it is injective
when `m` is attained
(`TauCeti.PlumbingCube.latticeCoboundary_comp_latticeCochainAugmentation`,
`TauCeti.PlumbingCube.latticeCochainAugmentation_injective`): this is Némethi's Lemma 3.1.7, for his
`m_w = min w`. It raises degrees by `2 m`, matching Némethi's source `T⁺_{2 m}`.

**Degree zero.** No cochains of negative dimension exist, so no coboundary enters degree zero and
`H⁰` is the module of `0`-cocycles, the cochains of dimension zero killed by `δ_w`
(`TauCeti.PlumbingCube.latticeZeroCocycles`, `TauCeti.PlumbingCube.latticeCohomologyZeroEquiv`).

**Plumbing graphs.** For a plumbing graph with a characteristic covector `k` and genus decorations
`g`, Némethi's weights are the genus-corrected cube weights
`TauCeti.PlumbingGraph.genusCubeWeight` of the integral chain model (§3.2.1): the lattice point `l`
weighs `χ_k(l)`, the edge from `l` to `l + E_v` weighs
`max (χ_k(l), χ_k(l + E_v)) + M^(g_v)(|χ_k(l + E_v) - χ_k(l)|)`, and a higher cube weighs the most
of its edges. The resulting cochain complex is
`TauCeti.PlumbingGraph.genusLatticeCochainComplex`, with cohomology
`TauCeti.PlumbingGraph.genusLatticeCohomology`, Némethi's `H^*(Γ, k)` over `R`. On a
negative-definite plumbing only finitely many cubes have weight at most `n`
(`TauCeti.PlumbingGraph.IsNegativeDefinite.finite_setOfPred_genusCubeWeight_le`), so every
sublevel set is a finite cube complex: Némethi's finiteness condition (3.1.4)(a), for cubes.

## Main definitions

* `TauCeti.PlumbingCube.latticeCochains`: the cochains of dimension `q`, vanishing off the
  `q`-cubes.
* `TauCeti.PlumbingCube.latticeCoboundary`: Némethi's weighted coboundary `δ_w`.
* `TauCeti.PlumbingCube.latticeCochainComplex`: the cochain complex of `R[U]`-modules.
* `TauCeti.PlumbingCube.latticeCohomology`: its cohomology.
* `TauCeti.PlumbingCube.latticeCochainGrading`: the homogeneous cochains of degree `n`.
* `TauCeti.PlumbingCube.latticeCochainAugmentation`: the augmentation `T⁺ → F⁰`.
* `TauCeti.PlumbingCube.latticeZeroCocycles`: the `0`-cocycles.
* `TauCeti.PlumbingCube.latticeCohomologyZeroEquiv`: `H⁰` is the module of `0`-cocycles.
* `TauCeti.PlumbingGraph.genusLatticeCohomologyZeroEquiv`: the same for a plumbing graph, with
  its class lemma `TauCeti.PlumbingGraph.genusLatticeCohomologyZeroEquiv_moduleCatKerHomologyClass`.
* `TauCeti.PlumbingGraph.genusLatticeCochainComplex` and
  `TauCeti.PlumbingGraph.genusLatticeCohomology`: the complex and cohomology of a plumbing graph
  with genus decorations.

## Main results

* `TauCeti.PlumbingCube.latticeCoboundary_apply_eq_sum`: the face-evaluation formula for `δ_w`.
* `TauCeti.PlumbingCube.latticeCoboundary_apply_mk_empty`,
  `TauCeti.PlumbingCube.latticeCoboundary_apply_mk_singleton`: `δ_w` on lattice points and edges.
* `TauCeti.PlumbingCube.linearCombination_latticeCoboundary`: `δ_w` is dual to the weighted
  boundary.
* `TauCeti.PlumbingCube.latticeCoboundary_comp_self`: `δ_w ∘ δ_w = 0`.
* `TauCeti.PlumbingCube.latticeCoboundary_mem_latticeCochains`: `δ_w` raises the dimension by one.
* `TauCeti.PlumbingCube.latticeCoboundary_mem_latticeCochainGrading`: `δ_w` preserves degrees.
* `TauCeti.PlumbingCube.latticeCoboundary_comp_latticeCochainAugmentation` and
  `TauCeti.PlumbingCube.latticeCochainAugmentation_injective`: the augmentation is injective with
  vanishing coboundary.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*, Publ. RIMS **44** (2008),
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §3.1.2–§3.1.8 (the tower `T⁺`, the cochains
  `F^q`, the coboundary `δ_w`, the grading and the augmentation) and §3.2.1 (the weights of a
  plumbing graph).
-/

public section

open Polynomial CategoryTheory

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} {R : Type*} [CommRing R]

/-! ### Cochains of a fixed dimension -/

variable (R) in
/-- The **cochains of dimension `q`**, Némethi's `F^q = Hom(C_q, T⁺)`: the functions on cubes
vanishing off the cubes of dimension `q`. The index is an integer, so that the cochains of negative
dimension are zero. -/
def latticeCochains (q : ℤ) : Submodule R[X] (PlumbingCube V → TowerPlus R) where
  carrier := {φ | ∀ C : PlumbingCube V, (C.dimension : ℤ) ≠ q → φ C = 0}
  add_mem' hφ hψ C hC := by rw [Pi.add_apply, hφ C hC, hψ C hC, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' p φ hφ C hC := by rw [Pi.smul_apply, hφ C hC, smul_zero]

theorem mem_latticeCochains_iff {q : ℤ} {φ : PlumbingCube V → TowerPlus R} :
    φ ∈ latticeCochains R q ↔ ∀ C : PlumbingCube V, (C.dimension : ℤ) ≠ q → φ C = 0 :=
  Iff.rfl

/-! ### The grading -/

variable (R) in
/-- The **homogeneous cochains of degree `n`**: the cochains whose value on each cube `C` is
homogeneous of degree `n - 2 w(C)` in the tower, where `U⁻ᵈ` has degree `2 d`. -/
def latticeCochainGrading (w : PlumbingCube V → ℤ) (n : ℤ) :
    Submodule R (PlumbingCube V → TowerPlus R) where
  carrier := {φ | ∀ C : PlumbingCube V, φ C ∈ TowerPlus.piece (n - 2 * w C)}
  add_mem' hφ hψ C := add_mem (hφ C) (hψ C)
  zero_mem' _ := zero_mem _
  smul_mem' a _ hφ C := Submodule.smul_mem _ a (hφ C)

theorem mem_latticeCochainGrading_iff {w : PlumbingCube V → ℤ} {n : ℤ}
    {φ : PlumbingCube V → TowerPlus R} :
    φ ∈ latticeCochainGrading R w n ↔ ∀ C : PlumbingCube V, φ C ∈ TowerPlus.piece (n - 2 * w C) :=
  Iff.rfl

/-- `U` lowers the degree of cochains by two. -/
theorem X_smul_mem_latticeCochainGrading {w : PlumbingCube V → ℤ} {n : ℤ}
    {φ : PlumbingCube V → TowerPlus R} (hφ : φ ∈ latticeCochainGrading R w n) :
    (X : R[X]) • φ ∈ latticeCochainGrading R w (n - 2) := fun C => by
  rw [Pi.smul_apply, show n - 2 - 2 * w C = n - 2 * w C - 2 by ring]
  exact TowerPlus.X_smul_mem_piece (hφ C)

/-! ### The augmentation -/

variable (R) in
/-- The **augmentation** of the lattice cochains for an integer `m`, meant to bound the weights of
the lattice points from below: it sends `t ∈ T⁺` to the `0`-cochain `l ↦ U ^ (w(l) - m) t`. For
`m = min w` this is Némethi's augmentation `T⁺_{2m} → F⁰`, with `t` standing for `U⁻ᵐ t`. -/
noncomputable def latticeCochainAugmentation (w : PlumbingCube V → ℤ) (m : ℤ) :
    TowerPlus R →ₗ[R[X]] PlumbingCube V → TowerPlus R :=
  LinearMap.pi fun C =>
    if C.dimension = 0 then (X : R[X]) ^ (w C - m).toNat • LinearMap.id else 0

theorem latticeCochainAugmentation_apply_of_dimension_eq_zero (w : PlumbingCube V → ℤ) (m : ℤ)
    (t : TowerPlus R) {C : PlumbingCube V} (hC : C.dimension = 0) :
    latticeCochainAugmentation R w m t C = (X : R[X]) ^ (w C - m).toNat • t := by
  simp [latticeCochainAugmentation, hC]

theorem latticeCochainAugmentation_apply_of_dimension_ne_zero (w : PlumbingCube V → ℤ) (m : ℤ)
    (t : TowerPlus R) {C : PlumbingCube V} (hC : C.dimension ≠ 0) :
    latticeCochainAugmentation R w m t C = 0 := by
  simp [latticeCochainAugmentation, hC]

/-- The augmentation takes values in the cochains of dimension zero. -/
theorem latticeCochainAugmentation_mem_latticeCochains (w : PlumbingCube V → ℤ) (m : ℤ)
    (t : TowerPlus R) : latticeCochainAugmentation R w m t ∈ latticeCochains R 0 := fun C hC =>
  latticeCochainAugmentation_apply_of_dimension_ne_zero w m t (by exact_mod_cast hC)

/-- **The augmentation is injective** when `m` is the weight of some lattice point. -/
theorem latticeCochainAugmentation_injective (w : PlumbingCube V → ℤ) {m : ℤ} {C : PlumbingCube V}
    (hC : C.dimension = 0) (hm : w C = m) :
    Function.Injective (latticeCochainAugmentation R w m) := fun s t h => by
  have h' := congrFun h C
  rwa [latticeCochainAugmentation_apply_of_dimension_eq_zero w m s hC,
    latticeCochainAugmentation_apply_of_dimension_eq_zero w m t hC, hm, sub_self, Int.toNat_zero,
    pow_zero, one_smul, one_smul] at h'

/-- **The augmentation raises degrees by `2 m`**, for `m` bounding the weights of the lattice points
from below: it is homogeneous of degree zero from Némethi's `T⁺_{2m}`. -/
theorem latticeCochainAugmentation_mem_latticeCochainGrading (w : PlumbingCube V → ℤ) {m : ℤ}
    (hm : ∀ C : PlumbingCube V, C.dimension = 0 → m ≤ w C) {n : ℤ} {t : TowerPlus R}
    (ht : t ∈ TowerPlus.piece n) :
    latticeCochainAugmentation R w m t ∈ latticeCochainGrading R w (n + 2 * m) := fun C => by
  by_cases hC : C.dimension = 0
  · rw [latticeCochainAugmentation_apply_of_dimension_eq_zero w m t hC]
    have h := TowerPlus.X_pow_smul_mem_piece ht (w C - m).toNat
    rwa [Int.toNat_of_nonneg (by linarith [hm C hC]),
      show n - 2 * (w C - m) = n + 2 * m - 2 * w C by ring] at h
  · rw [latticeCochainAugmentation_apply_of_dimension_ne_zero w m t hC]
    exact zero_mem _

variable [LinearOrder V]

/-! ### The coboundary -/

variable (R) in
/-- **Némethi's weighted coboundary** `δ_w` on the cochains `PlumbingCube V → T⁺`: the value of
`δ_w φ` on a cube `C` is the value of `φ` on the weighted oriented boundary of `C`,
`Σ_v (-1) ^ i (U ^ (w C - w C⁻ᵥ) φ(C⁻ᵥ) - U ^ (w C - w C⁺ᵥ) φ(C⁺ᵥ))`. -/
noncomputable def latticeCoboundary (w : PlumbingCube V → ℤ) :
    (PlumbingCube V → TowerPlus R) →ₗ[R[X]] PlumbingCube V → TowerPlus R where
  toFun φ C := Finsupp.linearCombination R[X] φ (signedWeightedBoundaryOnGenerator R w C)
  map_add' φ ψ := funext fun C => by
    simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]
  map_smul' p φ := funext fun C => by
    simp only [Finsupp.linearCombination_apply, Pi.smul_apply, RingHom.id_apply, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => smul_comm _ _ _

/-- The value of `δ_w φ` on a cube is the value of `φ`, extended linearly, on the weighted oriented
boundary of the cube. -/
theorem latticeCoboundary_apply (w : PlumbingCube V → ℤ) (φ : PlumbingCube V → TowerPlus R)
    (C : PlumbingCube V) :
    latticeCoboundary R w φ C =
      Finsupp.linearCombination R[X] φ (signedWeightedBoundaryOnGenerator R w C) :=
  (rfl)

/-- **The face-evaluation formula** for Némethi's coboundary: the value of `δ_w φ` on `C` is the
signed sum, over the directions `v` of `C`, of the values of `φ` on its two faces in the direction
`v`, each multiplied by the power of `U` given by the drop in weight. -/
theorem latticeCoboundary_apply_eq_sum (w : PlumbingCube V → ℤ) (φ : PlumbingCube V → TowerPlus R)
    (C : PlumbingCube V) :
    latticeCoboundary R w φ C =
      C.directions.attach.sum fun v =>
        (-1 : R[X]) ^ C.directionIndex v •
          ((X : R[X]) ^ (w C - w (C.lowerFace v v.property)).toNat •
              φ (C.lowerFace v v.property) -
            (X : R[X]) ^ (w C - w (C.upperFace v v.property)).toNat •
              φ (C.upperFace v v.property)) := by
  simp only [latticeCoboundary_apply, signedWeightedBoundaryOnGenerator_def, map_sum, map_smul,
    map_sub, Finsupp.linearCombination_single]

/-- The coboundary vanishes on lattice points, which have no faces. -/
@[simp]
theorem latticeCoboundary_apply_mk_empty (w : PlumbingCube V → ℤ)
    (φ : PlumbingCube V → TowerPlus R) (x : V → ℤ) : latticeCoboundary R w φ ⟨x, ∅⟩ = 0 := by
  rw [latticeCoboundary_apply_eq_sum]
  simp

/-- The value of `δ_w φ` on the edge `[x, x + E_v]`: the value of `φ` on its upper end minus the
value on its lower end, each multiplied by the power of `U` given by the drop in weight. The sign
`(-1) ^ 1` of the only direction turns the oriented boundary `[x] - [x + E_v]` around. -/
theorem latticeCoboundary_apply_mk_singleton (w : PlumbingCube V → ℤ)
    (φ : PlumbingCube V → TowerPlus R) (x : V → ℤ) (v : V) :
    latticeCoboundary R w φ ⟨x, {v}⟩ =
      (X : R[X]) ^ (w ⟨x, {v}⟩ - w ⟨x + Pi.single v 1, ∅⟩).toNat • φ ⟨x + Pi.single v 1, ∅⟩ -
        (X : R[X]) ^ (w ⟨x, {v}⟩ - w ⟨x, ∅⟩).toNat • φ ⟨x, ∅⟩ := by
  rw [latticeCoboundary_apply_eq_sum, Finset.sum_eq_single_of_mem ⟨v, Finset.mem_singleton_self v⟩
    (Finset.mem_attach _ _) fun b _ hb =>
      absurd (Subtype.ext (Finset.mem_singleton.1 b.property)) hb]
  simp only [directionIndex_mk, lowerFace_mk, upperFace_mk, Finset.erase_singleton,
    Finset.filter_true_of_mem fun _ hy => (Finset.mem_singleton.1 hy).le, Finset.card_singleton,
    pow_one, neg_one_smul, neg_sub]

/-- **The coboundary is dual to the weighted boundary**: evaluating `δ_w φ` on chains is evaluating
`φ` on their weighted boundary. -/
theorem linearCombination_latticeCoboundary (w : PlumbingCube V → ℤ)
    (φ : PlumbingCube V → TowerPlus R) :
    Finsupp.linearCombination R[X] (latticeCoboundary R w φ) =
      Finsupp.linearCombination R[X] φ ∘ₗ signedWeightedBoundary R w := by
  refine Finsupp.lhom_ext fun C a => ?_
  rw [LinearMap.comp_apply, signedWeightedBoundary_single, map_smul,
    Finsupp.linearCombination_single, latticeCoboundary_apply]

/-- **`δ_w ∘ δ_w = 0`** for a face-monotone weight (Némethi, Lemma 3.1.5). -/
theorem latticeCoboundary_comp_self {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) :
    latticeCoboundary R w ∘ₗ latticeCoboundary R w = 0 := by
  refine LinearMap.ext fun φ => funext fun C => ?_
  rw [LinearMap.comp_apply, latticeCoboundary_apply, linearCombination_latticeCoboundary,
    LinearMap.comp_apply, signedWeightedBoundary_signedWeightedBoundaryOnGenerator_eq_zero hw,
    map_zero, LinearMap.zero_apply, Pi.zero_apply]

/-- `δ_w (δ_w φ) = 0` for a face-monotone weight. -/
@[simp]
theorem latticeCoboundary_latticeCoboundary {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (φ : PlumbingCube V → TowerPlus R) :
    latticeCoboundary R w (latticeCoboundary R w φ) = 0 :=
  LinearMap.congr_fun (latticeCoboundary_comp_self hw) φ


/-- **The coboundary raises the dimension of cochains by one**: the faces of a cube have one
dimension less. -/
theorem latticeCoboundary_mem_latticeCochains (w : PlumbingCube V → ℤ) {q : ℤ}
    {φ : PlumbingCube V → TowerPlus R} (hφ : φ ∈ latticeCochains R q) :
    latticeCoboundary R w φ ∈ latticeCochains R (q + 1) := fun C hC => by
  rw [latticeCoboundary_apply_eq_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  have hpos : 0 < C.dimension := Finset.card_pos.mpr ⟨v, v.property⟩
  have hface : ((C.dimension - 1 : ℕ) : ℤ) ≠ q := by omega
  rw [hφ _ (by rwa [dimension_lowerFace_of_mem]), hφ _ (by rwa [dimension_upperFace_of_mem]),
    smul_zero, smul_zero, sub_zero, smul_zero]

/-- The coboundary as a homogeneous map of degree one for the dimension of cochains. -/
theorem isHomogeneous_latticeCoboundary (w : PlumbingCube V → ℤ) :
    LinearMap.IsHomogeneous (latticeCoboundary R w) (latticeCochains R) (latticeCochains R) 1 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hφ => latticeCoboundary_mem_latticeCochains w hφ

variable (R) in
/-- **Némethi's lattice cochain complex** of a face-monotone weight: the cochains of dimension `q`
in degree `q`, with the weighted coboundary `δ_w`. -/
noncomputable def latticeCochainComplex {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) :
    CochainComplex (ModuleCat R[X]) ℤ :=
  gradedCochainComplex (latticeCochains R) (latticeCoboundary R w)
    (isHomogeneous_latticeCoboundary w) fun _ φ =>
      latticeCoboundary_latticeCoboundary hw (φ : PlumbingCube V → TowerPlus R)

/-- The term of degree `q` of the lattice cochain complex is the module of cochains of dimension
`q`. -/
theorem latticeCochainComplex_X {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) (q : ℤ) :
    (latticeCochainComplex R hw).X q = ModuleCat.of R[X] (latticeCochains (V := V) R q) :=
  gradedCochainComplex_X q

/-- The term of degree `q` of the lattice cochain complex, as a linear equivalence with the
cochains of dimension `q`. -/
noncomputable def latticeCochainComplexXEquiv {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (q : ℤ) : (latticeCochainComplex R hw).X q ≃ₗ[R[X]] latticeCochains (V := V) R q :=
  gradedCochainComplexXEquiv q

/-- Under `TauCeti.PlumbingCube.latticeCochainComplexXEquiv`, the differential of the lattice
cochain complex is the weighted coboundary. -/
theorem latticeCochainComplexXEquiv_d {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) (q : ℤ)
    (φ : (latticeCochainComplex R hw).X q) :
    (latticeCochainComplexXEquiv hw (q + 1) (((latticeCochainComplex R hw).d q (q + 1)).hom φ) :
        PlumbingCube V → TowerPlus R) =
      latticeCoboundary R w (latticeCochainComplexXEquiv hw q φ) :=
  gradedCochainComplexXEquiv_d q φ

/-- The differential of the lattice cochain complex on a cochain `φ` of dimension `q` is `δ_w φ`. -/
theorem latticeCochainComplexXEquiv_d_symm_apply {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (q : ℤ) (φ : latticeCochains (V := V) R q) :
    (latticeCochainComplexXEquiv hw (q + 1)
        (((latticeCochainComplex R hw).d q (q + 1)).hom
          ((latticeCochainComplexXEquiv hw q).symm φ)) :
        PlumbingCube V → TowerPlus R) =
      latticeCoboundary R w φ := by
  rw [latticeCochainComplexXEquiv_d, LinearEquiv.apply_symm_apply]

/-- The term of degree `q` of the lattice cochain complex vanishes when no cube has dimension
`q`. -/
theorem subsingleton_latticeCochainComplex_X {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    {q : ℤ} (hq : ∀ C : PlumbingCube V, (C.dimension : ℤ) ≠ q) :
    Subsingleton ((latticeCochainComplex R hw).X q) :=
  subsingleton_gradedCochainComplex_X (eq_bot_iff.2 fun _ hφ =>
    (Submodule.mem_bot _).2 (funext fun C => mem_latticeCochains_iff.1 hφ C (hq C)))

variable (R) in
/-- **Némethi's lattice cohomology** `H^q` of a face-monotone weight, an `R[U]`-module. -/
noncomputable def latticeCohomology {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) (q : ℤ) :
    ModuleCat R[X] :=
  (latticeCochainComplex R hw).homology q

/-- The lattice cohomology is the cohomology of the lattice cochain complex. -/
theorem latticeCohomology_def {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) (q : ℤ) :
    latticeCohomology R hw q = (latticeCochainComplex R hw).homology q :=
  (rfl)

/-! ### The coboundary preserves degrees and kills the augmentation -/

omit [LinearOrder V] in
private theorem X_pow_smul_mem_piece_sub {w : PlumbingCube V → ℤ} {n : ℤ}
    {φ : PlumbingCube V → TowerPlus R} (hφ : φ ∈ latticeCochainGrading R w n)
    {C F : PlumbingCube V} (hF : w F ≤ w C) :
    (X : R[X]) ^ (w C - w F).toNat • φ F ∈ TowerPlus.piece (n - 2 * w C) := by
  have h := TowerPlus.X_pow_smul_mem_piece (hφ F) (w C - w F).toNat
  rwa [Int.toNat_of_nonneg (by omega), show n - 2 * w F - 2 * (w C - w F) = n - 2 * w C by ring]
    at h

/-- **The coboundary preserves degrees** for a face-monotone weight: the drop of weight along a
face is the power of `U` it carries, and `U` lowers degrees by two. -/
theorem latticeCoboundary_mem_latticeCochainGrading {w : PlumbingCube V → ℤ}
    (hw : IsFaceMonotone w) {n : ℤ} {φ : PlumbingCube V → TowerPlus R}
    (hφ : φ ∈ latticeCochainGrading R w n) :
    latticeCoboundary R w φ ∈ latticeCochainGrading R w n := fun C => by
  rw [latticeCoboundary_apply_eq_sum]
  refine Submodule.sum_mem _ fun v _ => TowerPlus.neg_one_pow_smul_mem_piece (sub_mem ?_ ?_) _
  · exact X_pow_smul_mem_piece_sub hφ ((isFaceMonotone_iff w).1 hw C v v.property).1
  · exact X_pow_smul_mem_piece_sub hφ ((isFaceMonotone_iff w).1 hw C v v.property).2

/-- **The coboundary of the augmentation vanishes** (Némethi, Lemma 3.1.7): along an edge from `a`
to `b`, both faces contribute `U ^ (w(edge) - m) t`, for a face-monotone weight bounded below by
`m` on the lattice points. -/
theorem latticeCoboundary_comp_latticeCochainAugmentation {w : PlumbingCube V → ℤ}
    (hw : IsFaceMonotone w) {m : ℤ} (hm : ∀ C : PlumbingCube V, C.dimension = 0 → m ≤ w C) :
    latticeCoboundary R w ∘ₗ latticeCochainAugmentation R w m = 0 := by
  refine LinearMap.ext fun t => funext fun C => ?_
  rw [LinearMap.comp_apply, latticeCoboundary_apply_eq_sum, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  have hpos : 0 < C.dimension := Finset.card_pos.mpr ⟨v, v.property⟩
  have hl := dimension_lowerFace_of_mem C v.property
  have hu := dimension_upperFace_of_mem C v.property
  have hmono := (isFaceMonotone_iff w).1 hw C v v.property
  by_cases he : C.dimension = 1
  · have hl0 : (C.lowerFace v v.property).dimension = 0 := by omega
    have hu0 : (C.upperFace v v.property).dimension = 0 := by omega
    have hlm := hm _ hl0
    have hum := hm _ hu0
    -- Both faces carry the power `U ^ (w C - m)`.
    have hexp : (w C - w (C.lowerFace v v.property)).toNat +
          (w (C.lowerFace v v.property) - m).toNat =
        (w C - w (C.upperFace v v.property)).toNat + (w (C.upperFace v v.property) - m).toNat := by
      omega
    rw [latticeCochainAugmentation_apply_of_dimension_eq_zero w m t hl0,
      latticeCochainAugmentation_apply_of_dimension_eq_zero w m t hu0, smul_smul, smul_smul,
      ← pow_add, ← pow_add, hexp, sub_self, smul_zero]
  · rw [latticeCochainAugmentation_apply_of_dimension_ne_zero w m t (by omega),
      latticeCochainAugmentation_apply_of_dimension_ne_zero w m t (by omega), smul_zero, smul_zero,
      sub_zero, smul_zero]

/-! ### Cohomology in degree zero -/

variable (R) in
/-- The **`0`-cocycles** of a weight: the cochains of dimension zero killed by the coboundary. -/
noncomputable def latticeZeroCocycles (w : PlumbingCube V → ℤ) :
    Submodule R[X] (PlumbingCube V → TowerPlus R) :=
  latticeCochains R 0 ⊓ LinearMap.ker (latticeCoboundary R w)

theorem mem_latticeZeroCocycles_iff {w : PlumbingCube V → ℤ} {φ : PlumbingCube V → TowerPlus R} :
    φ ∈ latticeZeroCocycles R w ↔ φ ∈ latticeCochains R 0 ∧ latticeCoboundary R w φ = 0 :=
  Iff.rfl

/-- The cochains of dimension zero killed by the differential of the cochain complex, read as
`0`-cocycles. -/
private noncomputable def latticeKerToZeroCocycles {w : PlumbingCube V → ℤ}
    (hw : IsFaceMonotone w) :
    LinearMap.ker ((latticeCochainComplex R hw).d 0 1).hom →ₗ[R[X]] latticeZeroCocycles R w where
  toFun z := ⟨(latticeCochainComplexXEquiv hw 0 z.val : PlumbingCube V → TowerPlus R),
    (latticeCochainComplexXEquiv hw 0 z.val).property, by
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← latticeCochainComplexXEquiv_d]
    have hz : ((latticeCochainComplex R hw).d 0 (0 + 1)).hom z.val = 0 := by
      rw [zero_add]
      exact z.property
    rw [hz, map_zero, Submodule.coe_zero]⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

private theorem coe_latticeKerToZeroCocycles {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (z : LinearMap.ker ((latticeCochainComplex R hw).d 0 1).hom) :
    (latticeKerToZeroCocycles hw z : PlumbingCube V → TowerPlus R) =
      (latticeCochainComplexXEquiv hw 0 z.val : PlumbingCube V → TowerPlus R) :=
  rfl

/-- **The cohomology in degree zero is the module of `0`-cocycles**: no cochains of negative
dimension enter, so no `0`-cocycle is a coboundary but zero. The class of a cocycle `z` of the
cochain complex goes to `z` itself
(`TauCeti.PlumbingCube.latticeCohomologyZeroEquiv_moduleCatKerHomologyClass`). -/
noncomputable def latticeCohomologyZeroEquiv {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w) :
    latticeCohomology R hw 0 ≃ₗ[R[X]] latticeZeroCocycles R w :=
  (latticeCochainComplex R hw).homologyLinearEquivOfSurjective (by simp) (p := -1) (by simp)
    (latticeKerToZeroCocycles hw)
    (fun φ => by
      let x : latticeCochains R 0 := ⟨(φ : PlumbingCube V → TowerPlus R), φ.property.left⟩
      refine ⟨⟨(latticeCochainComplexXEquiv hw 0).symm x, ?_⟩, Subtype.ext ?_⟩
      · -- The equivalence in degree `0 + 1` applies to the target of `d 0 1`: the integer
        -- `0 + 1` reduces to `1` by evaluation.
        refine LinearMap.mem_ker.2 ((latticeCochainComplexXEquiv hw (0 + 1)).injective ?_)
        rw [map_zero]
        exact Subtype.ext ((latticeCochainComplexXEquiv_d_symm_apply hw 0 x).trans φ.property.2)
      · rw [coe_latticeKerToZeroCocycles, LinearEquiv.apply_symm_apply])
    (fun z => by
      have := subsingleton_latticeCochainComplex_X (R := R) hw (q := -1) fun C => by omega
      rw [(latticeCochainComplex R hw).range_d_eq_bot_of_forall_eq_zero (n := 0) (p := -1)
          fun y => Subsingleton.elim y 0, Submodule.mem_bot]
      constructor
      · intro h
        have h' := congrArg Subtype.val h
        rw [coe_latticeKerToZeroCocycles, ZeroMemClass.coe_zero] at h'
        exact (latticeCochainComplexXEquiv hw 0).map_eq_zero_iff.1 (Subtype.ext h')
      · intro h
        have hz : z = 0 := Subtype.ext h
        rw [hz, map_zero])

/-- The identification of the cohomology in degree zero with the `0`-cocycles sends the class of a
cocycle of the cochain complex to that cocycle. -/
theorem latticeCohomologyZeroEquiv_moduleCatKerHomologyClass {w : PlumbingCube V → ℤ}
    (hw : IsFaceMonotone w) (z : LinearMap.ker ((latticeCochainComplex R hw).d 0 1).hom) :
    (latticeCohomologyZeroEquiv hw (eqToHom (latticeCohomology_def hw 0).symm
        ((latticeCochainComplex R hw).moduleCatKerHomologyClass (by simp) z)) :
          PlumbingCube V → TowerPlus R) =
      (latticeCochainComplexXEquiv hw 0 z.val : PlumbingCube V → TowerPlus R) := by
  rw [latticeCohomologyZeroEquiv]
  -- The cohomology is the homology of the complex by definition, so `eqToHom` is the identity.
  exact congrArg Subtype.val
    ((latticeCochainComplex R hw).homologyLinearEquivOfSurjective_moduleCatKerHomologyClass
      _ _ _ _ _ z)

end PlumbingCube

/-! ### Plumbing graphs with genus decorations -/

namespace PlumbingGraph

variable {V : Type*} [LinearOrder V] [Fintype V] (P : PlumbingGraph V)
  (k : P.characteristicVectors) (g : V → ℕ) (R : Type*) [CommRing R]

/-- **Némethi's lattice cochain complex** of a plumbing graph with genus decorations `g`, for a
characteristic covector `k`: the cochains of the cubes of the lattice with values in the tower
`T⁺`, with the coboundary weighted by the genus-corrected cube weights (Némethi, §3.2.1). -/
noncomputable def genusLatticeCochainComplex : CochainComplex (ModuleCat R[X]) ℤ :=
  PlumbingCube.latticeCochainComplex R (P.isFaceMonotone_genusCubeWeight k g)

/-- **Némethi's lattice cohomology** `H^q(Γ, k)` over `R` of a plumbing graph with genus
decorations `g`. -/
noncomputable def genusLatticeCohomology (q : ℤ) : ModuleCat R[X] :=
  PlumbingCube.latticeCohomology R (P.isFaceMonotone_genusCubeWeight k g) q

/-- The lattice cochain complex of a plumbing graph is that of its genus-corrected weights. -/
theorem genusLatticeCochainComplex_def :
    P.genusLatticeCochainComplex k g R =
      PlumbingCube.latticeCochainComplex R (P.isFaceMonotone_genusCubeWeight k g) :=
  (rfl)

/-- The lattice cohomology of a plumbing graph is the cohomology of its cochain complex. -/
theorem genusLatticeCohomology_def (q : ℤ) :
    P.genusLatticeCohomology k g R q = (P.genusLatticeCochainComplex k g R).homology q :=
  (rfl)

/-- **Némethi's `H⁰(Γ, k)` is the module of `0`-cocycles** of the genus-corrected weights. -/
noncomputable def genusLatticeCohomologyZeroEquiv :
    P.genusLatticeCohomology k g R 0 ≃ₗ[R[X]]
      PlumbingCube.latticeZeroCocycles R (P.genusCubeWeight k g) :=
  PlumbingCube.latticeCohomologyZeroEquiv (P.isFaceMonotone_genusCubeWeight k g)

/-- The identification of Némethi's `H⁰(Γ, k)` with the `0`-cocycles sends the class of a cocycle
of the cochain complex (`TauCeti.PlumbingGraph.genusLatticeCochainComplex_def`) to that cocycle. -/
theorem genusLatticeCohomologyZeroEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker
      ((PlumbingCube.latticeCochainComplex R (P.isFaceMonotone_genusCubeWeight k g)).d 0 1).hom) :
    (P.genusLatticeCohomologyZeroEquiv k g R
        (eqToHom (X := (PlumbingCube.latticeCochainComplex R
            (P.isFaceMonotone_genusCubeWeight k g)).homology 0)
          (Y := P.genusLatticeCohomology k g R 0)
          (by rw [genusLatticeCohomology_def, genusLatticeCochainComplex_def])
          ((PlumbingCube.latticeCochainComplex R
            (P.isFaceMonotone_genusCubeWeight k g)).moduleCatKerHomologyClass (by simp) z)) :
          PlumbingCube V → TowerPlus R) =
      (PlumbingCube.latticeCochainComplexXEquiv (P.isFaceMonotone_genusCubeWeight k g) 0 z.val :
        PlumbingCube V → TowerPlus R) := by
  rw [genusLatticeCohomologyZeroEquiv]
  -- `genusLatticeCohomology` is the cohomology of the genus-corrected weights by definition
  -- (`genusLatticeCohomology_def`, `genusLatticeCochainComplex_def`), so this `eqToHom` is the one
  -- of the `PlumbingCube` lemma; its target type cannot be rewritten, as `eqToHom` depends on it.
  exact PlumbingCube.latticeCohomologyZeroEquiv_moduleCatKerHomologyClass _ z

end PlumbingGraph

end TauCeti
