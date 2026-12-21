/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Covector.Square
public import TauCeti.LowDimTopology.Plumbing.Tower
import TauCeti.LowDimTopology.Plumbing.DiagonalDominance
import TauCeti.LowDimTopology.Plumbing.TopDegree
import TauCeti.LowDimTopology.Plumbing.Weight.Polarization

/-!
# The lattice homology of a one-vertex plumbing

Némethi's lattice homology of a plumbing graph `P` with a characteristic covector `k` is the
homology of the free `𝔽₂[U]`-module on the cubes of the lattice `V → ℤ`, each codimension-one
face in the differential weighted by the drop in the characteristic cube weight. This file
computes the total, ungraded homology of that complex when `P` has a single vertex of negative
framing, the smallest plumbing whose differential is not forced to vanish: the answer is a single
`U`-tower,

`ℍ(P, k) ≅ 𝔽₂[U]`,

for every characteristic covector, hence for every spin^c structure. A one-vertex plumbing with
framing `w < 0` is the disc bundle over the sphere with Euler number `w`, whose boundary is the lens
space `L(-w, 1)`, and one tower per spin^c structure agrees with the lens-space computation of
Ozsváth–Szabó, [arXiv:math/0203265](https://arxiv.org/abs/math/0203265).

Two facts drive the computation. First, the lattice is `ℤ`, so the only cubes are lattice points
and edges; the lattice differential is injective on chains of edges, so every cycle is a chain of
lattice points. Second, the characteristic weight is a convex quadratic in the single lattice
coordinate: its first difference `χ_k(x + E) - χ_k(x) = -(k_v + w) / 2 - w x` increases with `x`
because `w < 0`, so from a minimizer `x₀` the weight is nondecreasing to the right and
nonincreasing to the left. An edge therefore relates its two endpoints by
`[x'] = U ^ (χ_k(x') - χ_k(x)) [x]` with `x` the lighter endpoint, and inducting in both
directions along the lattice writes every lattice point as `U ^ (χ_k(x) - min χ_k)` times `[x₀]`.
So the class of `x₀` generates lattice homology, and the augmentation already used for the
`U`-tower shows it generates freely.

The lattice correction term `(k² + 1) / 4 - 2 m_k` of `TauCeti.PlumbingGraph.latticeCorrectionTerm`
is explicit as well. Write `k₀ = k 0` for the single integer entry of `k`. For framing `w`, the
rational square `k²` is `k₀² / w`, and for framing `-p < 0` and a representative with `|k₀| ≤ p`
the minimum `m_k` vanishes, so the correction term is `(p - k₀²) / (4 p)`. For the `(-1)`-framed
vertex, whose boundary is the three-sphere, every characteristic covector is spin^c equivalent to
`1`, and the correction term is `0`.

## Main definitions

* `TauCeti.PlumbingGraph.coefficientEquivLatticeHomologyOfUnique`: the lattice homology of a
  one-vertex negative-definite plumbing, identified with `𝔽₂[U]` using a specified
  augmentation-one cycle.
* `TauCeti.oneVertexPlumbing`: the plumbing graph with a single vertex of a given framing.

## Main results

* `TauCeti.PlumbingGraph.directions_eq_empty_of_latticeDifferential_eq_zero_of_unique`: on a
  rank-one lattice every cycle is a chain of lattice points.
* `TauCeti.PlumbingGraph.single_sub_smul_single_mem_range_of_unique`: every lattice point of a
  rank-one negative-definite plumbing lattice is a `U`-multiple of a minimal-weight one, modulo
  boundaries.
* `TauCeti.PlumbingGraph.latticeHomologyCycleMap_bijective_of_unique`: for a rank-one
  negative-definite plumbing, the cycle map of any augmentation-one cycle is an isomorphism
  `𝔽₂[U] ≅ ℍ(P, k)`.
* `TauCeti.coefficientEquivOneVertexPlumbingLatticeHomology`: that isomorphism for the explicit
  one-vertex plumbing of negative framing.
* `TauCeti.oneVertexPlumbing_covectorSquare`: the rational square of a covector `k` is
  `k₀² / w`, where `k₀ = k 0`.
* `TauCeti.two_mul_characteristicWeight_oneVertexPlumbing`: for framing `-p` the lattice point
  `n E` has characteristic weight `(p n² - k₀ n) / 2`, where `k₀ = k 0`.
* `TauCeti.characteristicWeight_oneVertexPlumbing_nonneg`: for framing `-p` and `|k₀| ≤ p`, where
  `k₀ = k 0`, the characteristic weights are nonnegative.
* `TauCeti.oneVertexPlumbing_latticeCorrectionTerm`: for framing `-p < 0` and `|k₀| ≤ p`, the
  lattice correction term is `(p - k₀²) / (4 p)`.
* `TauCeti.isCharacteristicVector_oneVertexPlumbing_neg_one_one`: the covector `1` is
  characteristic on the `(-1)`-framed vertex.
* `TauCeti.characteristicWeight_oneVertexPlumbing_neg_one_single`: for that covector the
  generator `E` has characteristic weight `0`; so do the constant families `1` and `0`
  (`TauCeti.characteristicWeight_oneVertexPlumbing_neg_one_one_one`,
  `TauCeti.characteristicWeight_oneVertexPlumbing_neg_one_one_zero`).
* `TauCeti.two_mul_characteristicWeight_oneVertexPlumbing_neg_one_one`: and the lattice point
  `n E` has characteristic weight `n (n - 1) / 2`.
* `TauCeti.characteristicWeight_oneVertexPlumbing_neg_one_one_nonneg`,
  `TauCeti.characteristicWeight_oneVertexPlumbing_neg_one_one_add_one`: so these weights are
  nonnegative and increase by `n` from `n E` to `(n + 1) E`.
* `TauCeti.oneVertexPlumbing_neg_one_latticeCorrectionTerm`: for framing `-1` it is `0`.

## References

The complex and its weights follow A. Némethi, [arXiv:0709.0841](https://arxiv.org/abs/0709.0841),
Section 3. The comparison computation for `HF⁻` of lens spaces is due to P. Ozsváth and Z. Szabó,
[arXiv:math/0203265](https://arxiv.org/abs/math/0203265).
-/

public section

namespace TauCeti

universe u

namespace PlumbingChain

variable {V : Type u}

/-- Telescoping one step: comparing `a` with a multiple of `c` splits into the comparison of `a`
with a multiple of an intermediate chain `b` and that comparison for `b` and `c`. -/
private theorem sub_mul_smul (r s : PlumbingCoefficient) (a b c : PlumbingChain V) :
    a - (r * s) • c = (a - r • b) + r • (b - s • c) := by
  rw [smul_sub, smul_smul]
  abel

end PlumbingChain

namespace PlumbingGraph

variable {V : Type u} [DecidableEq V] [Fintype V]

/-! ### The rank-one lattice -/

section Unique

variable [Unique V] (P : PlumbingGraph V) (k : P.characteristicVectors)

/-- On a rank-one lattice the first difference of the characteristic weight along the unique basis
direction is an affine function of the lattice coordinate, with slope the negative of the
framing. -/
private theorem characteristicWeight_add_single_sub (x : V → ℤ) :
    P.characteristicWeight k (x + Pi.single default 1) - P.characteristicWeight k x =
      -((k.val default + P.weight default) / 2) - x default * P.weight default := by
  have hsum : (∑ i, x i * P.intersectionMatrix i default) = x default * P.weight default := by
    rw [Finset.univ_unique, Finset.sum_singleton, intersectionMatrix_diag]
  rw [characteristicWeight_add_single, hsum]
  ring

/-- The first difference of the characteristic weight is monotone along the lattice, since the
framing of a negative-definite plumbing is negative. -/
private theorem characteristicWeight_add_single_sub_le (hw : P.weight default < 0) (x y : V → ℤ)
    (hxy : x default ≤ y default) :
    P.characteristicWeight k (x + Pi.single default 1) - P.characteristicWeight k x ≤
      P.characteristicWeight k (y + Pi.single default 1) - P.characteristicWeight k y := by
  rw [characteristicWeight_add_single_sub, characteristicWeight_add_single_sub]
  nlinarith

variable {x₀ : V → ℤ}
  (hmin : ∀ y : V → ℤ, P.characteristicWeight k x₀ ≤ P.characteristicWeight k y)

include hmin in
/-- Beyond a minimizer the characteristic weight is nondecreasing. -/
private theorem characteristicWeight_le_add_single (hw : P.weight default < 0) {x : V → ℤ}
    (hle : x₀ default ≤ x default) :
    P.characteristicWeight k x ≤ P.characteristicWeight k (x + Pi.single default 1) := by
  have h0 : 0 ≤ P.characteristicWeight k (x₀ + Pi.single default 1) -
      P.characteristicWeight k x₀ := sub_nonneg.mpr (hmin _)
  have := characteristicWeight_add_single_sub_le P k hw x₀ x hle
  linarith

include hmin in
/-- Before a minimizer the characteristic weight is nonincreasing. -/
private theorem characteristicWeight_add_single_le (hw : P.weight default < 0) {x : V → ℤ}
    (hlt : x default < x₀ default) :
    P.characteristicWeight k (x + Pi.single default 1) ≤ P.characteristicWeight k x := by
  have hz : (x₀ - Pi.single default (1 : ℤ)) + Pi.single default 1 = x₀ := sub_add_cancel _ _
  have hzd : (x₀ - Pi.single default (1 : ℤ) : V → ℤ) default = x₀ default - 1 := by simp
  have h0 : P.characteristicWeight k ((x₀ - Pi.single default (1 : ℤ)) + Pi.single default 1) -
      P.characteristicWeight k (x₀ - Pi.single default (1 : ℤ)) ≤ 0 := by
    rw [hz]
    linarith [hmin (x₀ - Pi.single default (1 : ℤ))]
  have := characteristicWeight_add_single_sub_le P k hw x (x₀ - Pi.single default (1 : ℤ))
    (by omega)
  linarith

omit [Unique V] in
/-- Compose two congruences modulo lattice boundaries. -/
private theorem sub_smul_mem_range_trans {r s : PlumbingCoefficient} {a b c : PlumbingChain V}
    (h₁ : a - r • b ∈ LinearMap.range (P.latticeDifferential k))
    (h₂ : b - s • c ∈ LinearMap.range (P.latticeDifferential k)) :
    a - (r * s) • c ∈ LinearMap.range (P.latticeDifferential k) := by
  rw [PlumbingChain.sub_mul_smul]
  exact Submodule.add_mem _ h₁ (Submodule.smul_mem _ r h₂)

/-- Powers of `U` telescope when the three exponents come from an ordered triple of weights. -/
private theorem X_pow_sub_mul_X_pow_sub {a b c : ℤ} (hcb : c ≤ b) (hba : b ≤ a) :
    (Polynomial.X : PlumbingCoefficient) ^ (a - b).toNat *
        Polynomial.X ^ (b - c).toNat = Polynomial.X ^ (a - c).toNat := by
  rw [← pow_add]
  congr 1
  omega

include hmin in
/-- The lattice-point generation statement, as an induction on the lattice coordinate: from a
minimizer the characteristic weight increases monotonically in both directions, so each step
across an edge multiplies the class of the previous point by the intervening `U`-power. -/
private theorem single_sub_smul_single_mem_range_aux (hw : P.weight default < 0) :
    ∀ n : ℤ, ∀ y : V → ℤ, y default = n →
      Finsupp.single (⟨y, ∅⟩ : PlumbingCube V) 1 -
          (Polynomial.X : PlumbingCoefficient) ^
              (P.characteristicWeight k y - P.characteristicWeight k x₀).toNat •
            Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 ∈
        LinearMap.range (P.latticeDifferential k) := by
  have hbase : ∀ y : V → ℤ, y default = x₀ default →
      Finsupp.single (⟨y, ∅⟩ : PlumbingCube V) 1 -
          (Polynomial.X : PlumbingCoefficient) ^
              (P.characteristicWeight k y - P.characteristicWeight k x₀).toNat •
            Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 ∈
        LinearMap.range (P.latticeDifferential k) := by
    intro y hy
    have hyx : y = x₀ := funext fun i => by rw [Subsingleton.elim i default]; exact hy
    rw [hyx, sub_self, Int.toNat_zero, pow_zero, one_smul, sub_self]
    exact Submodule.zero_mem _
  intro n
  rcases le_total (x₀ default) n with hle | hle
  · induction n, hle using Int.leInduction with
    | base => exact hbase
    | succ n hn ih =>
      intro y hy
      have hzd : (y - Pi.single default (1 : ℤ) : V → ℤ) default = n := by simp [hy]
      have hzy : y - Pi.single default (1 : ℤ) + Pi.single default 1 = y := sub_add_cancel _ _
      have hle' : P.characteristicWeight k (y - Pi.single default (1 : ℤ)) ≤
          P.characteristicWeight k (y - Pi.single default (1 : ℤ) + Pi.single default 1) :=
        characteristicWeight_le_add_single P k hmin hw (by rw [hzd]; exact hn)
      have hminz := hmin (y - Pi.single default (1 : ℤ))
      have hstep :=
        single_add_sub_smul_single_mem_range P k (y - Pi.single default (1 : ℤ)) default hle'
      have hind := ih (y - Pi.single default (1 : ℤ)) hzd
      have hsum := sub_smul_mem_range_trans P k hstep hind
      rw [X_pow_sub_mul_X_pow_sub hminz hle'] at hsum
      rwa [hzy] at hsum
  · induction n, hle using Int.leInductionDown with
    | base => exact hbase
    | pred n hn ih =>
      intro y hy
      have hyd : (y + Pi.single default (1 : ℤ) : V → ℤ) default = n := by simp [hy]
      have hle' : P.characteristicWeight k (y + Pi.single default 1) ≤
          P.characteristicWeight k y :=
        characteristicWeight_add_single_le P k hmin hw (by omega)
      have hminz := hmin (y + Pi.single default (1 : ℤ))
      have hstep := single_sub_smul_single_add_mem_range P k y default hle'
      have hind := ih (y + Pi.single default (1 : ℤ)) hyd
      have hsum := sub_smul_mem_range_trans P k hstep hind
      rwa [X_pow_sub_mul_X_pow_sub hminz hle'] at hsum

include hmin in
/-- Modulo boundaries, a chain of lattice points is its augmentation times a fixed minimal-weight
lattice point. -/
private theorem sub_augmentation_smul_single_mem_range_aux (hw : P.weight default < 0)
    (hx₀ : P.characteristicWeight k x₀ = P.sInfCharacteristicWeight k) {c : PlumbingChain V}
    (hc : ∀ C ∈ c.support, C.directions = ∅) :
    c - P.latticeAugmentation k c • Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 ∈
      LinearMap.range (P.latticeDifferential k) := by
  classical
  set F : PlumbingChain V →ₗ[PlumbingCoefficient] PlumbingChain V :=
    LinearMap.id - (LinearMap.toSpanSingleton PlumbingCoefficient (PlumbingChain V)
      (Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1)).comp (P.latticeAugmentation k) with hF
  have hFapply : ∀ z : PlumbingChain V,
      F z = z - P.latticeAugmentation k z •
        Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 := by
    intro z
    rw [hF]
    rfl
  have hcsum : F c = c.sum fun C a => F (Finsupp.single C a) := by
    rw [← map_finsuppSum, Finsupp.sum_single]
  rw [← hFapply c, hcsum, Finsupp.sum]
  refine Submodule.sum_mem _ fun C hC => ?_
  rw [← Finsupp.smul_single_one C (c C), map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [hFapply, latticeAugmentation_single,
    P.latticeAugmentationCoefficient_of_directions_eq_empty k (hc C hC), one_mul]
  have hbase := single_sub_smul_single_mem_range_aux P k hmin hw (C.base default) C.base rfl
  rw [hx₀, ← (PlumbingCube.ext rfl (hc C hC) : C = ⟨C.base, ∅⟩)] at hbase
  exact hbase

end Unique

/-! ### Cycles of a rank-one lattice -/

/-- On a rank-one plumbing lattice every cycle is a chain of lattice points: the only cubes of
positive dimension are the edges, and the lattice differential is injective on chains of edges. -/
theorem directions_eq_empty_of_latticeDifferential_eq_zero_of_unique [Unique V]
    (P : PlumbingGraph V)
    (k : P.characteristicVectors) {c : PlumbingChain V} (hc : P.latticeDifferential k c = 0)
    {C : PlumbingCube V} (hC : C ∈ c.support) : C.directions = ∅ := by
  classical
  by_contra hne
  set p : PlumbingCube V → Prop := fun D => D.directions = ∅
  have hzero : P.latticeDifferential k (c.filter p) = 0 := by
    refine P.latticeDifferential_eq_zero_of_forall_directions_eq_empty k fun D hD => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hD
    exact hD.2
  have hdir : ∀ D ∈ (c.filter fun D => ¬ p D).support, D.directions = (Finset.univ : Finset V) := by
    intro D hD
    rw [Finsupp.support_filter, Finset.mem_filter] at hD
    rw [Finset.univ_unique]
    refine (Finset.subset_singleton_iff.mp ?_).resolve_left hD.2
    rw [← Finset.univ_unique]
    exact Finset.subset_univ D.directions
  have hne' : (c.filter fun D => ¬ p D) ≠ 0 := by
    intro h0
    have : C ∈ (c.filter fun D => ¬ p D).support := by
      rw [Finsupp.support_filter, Finset.mem_filter]
      exact ⟨hC, hne⟩
    rw [h0] at this
    simp at this
  refine P.latticeDifferential_ne_zero_of_directions_eq k (Finset.mem_univ (default : V))
    hdir hne' ?_
  have hsum := Finsupp.filter_add_filter_not c p
  rw [← hsum, map_add, hzero, zero_add] at hc
  exact hc

/-! ### The lattice homology of a one-vertex plumbing -/

section Homology

variable [Unique V] (P : PlumbingGraph V) (k : P.characteristicVectors)

omit [Unique V] in
/-- A lattice point realizing the infimum of the characteristic weight is a minimizer. -/
private theorem characteristicWeight_le_of_eq_sInf (h : P.IsNegativeDefinite) {x₀ : V → ℤ}
    (hx₀ : P.characteristicWeight k x₀ = P.sInfCharacteristicWeight k) (y : V → ℤ) :
    P.characteristicWeight k x₀ ≤ P.characteristicWeight k y := by
  rw [hx₀]
  exact P.sInfCharacteristicWeight_le h k y

/-- Every lattice point of a rank-one negative-definite plumbing lattice is, modulo boundaries,
`U ^ (χ_k(x) - min χ_k)` times a fixed lattice point of minimal weight. -/
theorem single_sub_smul_single_mem_range_of_unique (h : P.IsNegativeDefinite) {x₀ : V → ℤ}
    (hx₀ : P.characteristicWeight k x₀ = P.sInfCharacteristicWeight k) (x : V → ℤ) :
    Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1 -
        (Polynomial.X : PlumbingCoefficient) ^
            (P.characteristicWeight k x - P.sInfCharacteristicWeight k).toNat •
          Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 ∈
      LinearMap.range (P.latticeDifferential k) := by
  have hmin := characteristicWeight_le_of_eq_sInf P k h hx₀
  have hbase := single_sub_smul_single_mem_range_aux P k hmin
    (IsNegativeDefinite.weight_neg P h default) (x default) x rfl
  rwa [hx₀] at hbase

/-- On a rank-one negative-definite plumbing every cycle differs from a multiple of a fixed
minimal-weight lattice point by a boundary: cycles are chains of lattice points, and each lattice
point is a `U`-multiple of the minimal one. -/
theorem sub_augmentation_smul_single_mem_range_of_unique (h : P.IsNegativeDefinite)
    {x₀ : V → ℤ}
    (hx₀ : P.characteristicWeight k x₀ = P.sInfCharacteristicWeight k) {c : PlumbingChain V}
    (hc : P.latticeDifferential k c = 0) :
    c - P.latticeAugmentation k c • Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1 ∈
      LinearMap.range (P.latticeDifferential k) := by
  have hmin := characteristicWeight_le_of_eq_sInf P k h hx₀
  exact sub_augmentation_smul_single_mem_range_aux P k hmin
    (IsNegativeDefinite.weight_neg P h default) hx₀
    fun C hC => P.directions_eq_empty_of_latticeDifferential_eq_zero_of_unique k hc hC

/-- **The lattice homology of a one-vertex negative-definite plumbing is a single `U`-tower.**
The cycle map of any augmentation-one cycle is a bijection. -/
theorem latticeHomologyCycleMap_bijective_of_unique (h : P.IsNegativeDefinite)
    (c : PlumbingChain V)
    (hc : P.latticeDifferential k c = 0) (hone : P.latticeAugmentation k c = 1) :
    Function.Bijective (P.latticeHomologyCycleMap k c hc) := by
  -- Injectivity is the `U`-tower of `latticeHomologyCycleMap_injective`; surjectivity holds
  -- because every cycle is a chain of lattice points and every lattice point is a `U`-multiple
  -- of a minimal-weight one.
  obtain ⟨x₀, hx₀⟩ := P.exists_characteristicWeight_eq_sInfCharacteristicWeight k
  refine ⟨P.latticeHomologyCycleMap_injective h k c hc hone,
    P.latticeHomologyCycleMap_surjective k c hc fun z hz => ⟨P.latticeAugmentation k z, ?_⟩⟩
  have hz₀ := sub_augmentation_smul_single_mem_range_of_unique P k h hx₀ hz
  have hc₀ := sub_augmentation_smul_single_mem_range_of_unique P k h hx₀ hc
  rw [hone, one_smul] at hc₀
  have hsplit : z - P.latticeAugmentation k z • c =
      (z - P.latticeAugmentation k z • Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1) -
        P.latticeAugmentation k z •
          (c - Finsupp.single (⟨x₀, ∅⟩ : PlumbingCube V) 1) := by
    rw [smul_sub]
    abel
  rw [hsplit]
  exact Submodule.sub_mem _ hz₀ (Submodule.smul_mem _ _ hc₀)

/-- The class of a specified augmentation-one cycle identifies `𝔽₂[U]` with the lattice
homology of a rank-one negative-definite plumbing. -/
noncomputable def coefficientEquivLatticeHomologyOfUnique (h : P.IsNegativeDefinite)
    (c : PlumbingChain V) (hc : P.latticeDifferential k c = 0)
    (hone : P.latticeAugmentation k c = 1) :
    PlumbingCoefficient ≃ₗ[PlumbingCoefficient] P.latticeHomology k :=
  LinearEquiv.ofBijective
    (P.latticeHomologyCycleMap k c hc)
    (latticeHomologyCycleMap_bijective_of_unique P k h c hc hone)

/-- The equivalence specified by an augmentation-one cycle sends a coefficient to the homology
class of its multiple of that cycle. -/
@[simp]
theorem coefficientEquivLatticeHomologyOfUnique_apply (h : P.IsNegativeDefinite)
    (c : PlumbingChain V) (hc : P.latticeDifferential k c = 0)
    (hone : P.latticeAugmentation k c = 1) (a : PlumbingCoefficient) :
    coefficientEquivLatticeHomologyOfUnique P k h c hc hone a =
      P.latticeHomologyCycleMap k c hc a := by
  rw [coefficientEquivLatticeHomologyOfUnique]
  rfl

end Homology

end PlumbingGraph

/-! ### The one-vertex plumbings -/

/-- The one-vertex plumbing with framing `w`: a single sphere of self-intersection `w`. For
`w < 0` its boundary three-manifold is the lens space `L(-w, 1)`. -/
def oneVertexPlumbing (w : ℤ) : PlumbingGraph (Fin 1) where
  toSimpleGraph := ⊥
  decidableAdj := inferInstance
  weight := fun _ => w

/-- Every vertex of the one-vertex plumbing has the specified framing. -/
@[simp]
theorem oneVertexPlumbing_weight (w : ℤ) (i : Fin 1) :
    (oneVertexPlumbing w).weight i = w := by
  simp [oneVertexPlumbing]

/-- The one-vertex plumbing has no graph edges. -/
@[simp]
theorem oneVertexPlumbing_toSimpleGraph (w : ℤ) :
    (oneVertexPlumbing w).toSimpleGraph = ⊥ := by
  simp [oneVertexPlumbing]

/-- The intersection matrix of a one-vertex plumbing is its framing. -/
@[simp]
theorem oneVertexPlumbing_intersectionMatrix (w : ℤ) :
    (oneVertexPlumbing w).intersectionMatrix = !![w] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [oneVertexPlumbing]

/-- A one-vertex plumbing with negative framing is negative definite. -/
theorem isNegativeDefinite_oneVertexPlumbing {w : ℤ} (hw : w < 0) :
    (oneVertexPlumbing w).IsNegativeDefinite := by
  refine PlumbingGraph.isNegativeDefinite_of_degree_lt_neg_weight _ fun i => ?_
  have hdeg : (oneVertexPlumbing w).toSimpleGraph.degree i = 0 := by
    unfold oneVertexPlumbing
    exact SimpleGraph.bot_degree i
  rw [hdeg, oneVertexPlumbing_weight]
  omega

/-- The lattice homology of the one-vertex plumbing with negative framing `w` is, in every
spin^c structure, a free `𝔽₂[U]`-module of rank one: exactly one `U`-tower, agreeing with
the lens-space computation of Ozsváth–Szabó,
[arXiv:math/0203265](https://arxiv.org/abs/math/0203265). -/
noncomputable def coefficientEquivOneVertexPlumbingLatticeHomology {w : ℤ} (hw : w < 0)
    (k : (oneVertexPlumbing w).characteristicVectors) :
    PlumbingCoefficient ≃ₗ[PlumbingCoefficient] (oneVertexPlumbing w).latticeHomology k :=
  let h := isNegativeDefinite_oneVertexPlumbing hw
  let e := (oneVertexPlumbing w).exists_cycle_latticeAugmentation_eq_one k
  PlumbingGraph.coefficientEquivLatticeHomologyOfUnique _ k h e.choose e.choose_spec.1
    e.choose_spec.2

/-- The `Nat.card` of the characteristic orbits of the one-vertex plumbing with framing `w` is
`|w|`. For `w = -p < 0` these are the `p` spin-c structures of the lens space `L(p, 1)`. For
`w = 0` the value `0` reflects that there are infinitely many orbits (see
`PlumbingGraph.finite_characteristicOrbits_iff`), matching the infinite `H₁(S¹ × S²)`. -/
theorem natCard_characteristicOrbits_oneVertexPlumbing (w : ℤ) :
    Nat.card (oneVertexPlumbing w).characteristicOrbits = w.natAbs := by
  rw [PlumbingGraph.natCard_characteristicOrbits, oneVertexPlumbing_intersectionMatrix,
    Matrix.det_fin_one_of]

/-- The rational square `k²` of a covector `k` on the one-vertex plumbing with framing `w` is
`k₀² / w`, where `k₀ = k 0` is the single integer entry of `k`. -/
theorem oneVertexPlumbing_covectorSquare (w : ℤ) (k : Fin 1 → ℤ) :
    (oneVertexPlumbing w).covectorSquare k = (k 0 : ℚ) ^ 2 / w := by
  rw [PlumbingGraph.covectorSquare_eq_div_det, oneVertexPlumbing_intersectionMatrix,
    Matrix.adjugate_fin_one, Matrix.one_mulVec, Matrix.det_fin_one_of]
  simp [dotProduct, sq]

/-- On the one-vertex plumbing with framing `-p`, the lattice point `n E` has the characteristic
weight `χ_k(n E) = (p n² - k₀ n) / 2` for a characteristic covector `k`, where `k₀ = k 0`. -/
theorem two_mul_characteristicWeight_oneVertexPlumbing {p : ℤ}
    (k : (oneVertexPlumbing (-p)).characteristicVectors) (n : ℤ) :
    2 * (oneVertexPlumbing (-p)).characteristicWeight k (fun _ => n) = p * n ^ 2 - k.val 0 * n := by
  rw [PlumbingGraph.two_mul_characteristicWeight, PlumbingGraph.characteristicWeightNumerator_def,
    PlumbingGraph.intersectionForm_apply, oneVertexPlumbing_intersectionMatrix]
  simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_fin_one]
  ring

/-- On the one-vertex plumbing with framing `-p`, the characteristic weight of a characteristic
covector `k` with `|k₀| ≤ p`, where `k₀ = k 0`, is nonnegative:
`2 χ_k(x) = p x₀² - k₀ x₀ ≥ 0`, where `x₀ = x 0`. -/
theorem characteristicWeight_oneVertexPlumbing_nonneg {p : ℤ}
    (k : (oneVertexPlumbing (-p)).characteristicVectors) (hk : |k.val 0| ≤ p) (x : Fin 1 → ℤ) :
    0 ≤ (oneVertexPlumbing (-p)).characteristicWeight k x := by
  have h2 := (oneVertexPlumbing (-p)).two_mul_characteristicWeight k x
  rw [PlumbingGraph.characteristicWeightNumerator_def, PlumbingGraph.intersectionForm_apply,
    oneVertexPlumbing_intersectionMatrix] at h2
  simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_fin_one] at h2
  -- `k₀ x₀ ≤ p |x₀| ≤ p x₀²`, since `|k₀| ≤ p` and `|x₀| ≤ x₀²` for an integer `x₀`.
  have hkx : k.val 0 * x 0 ≤ p * |x 0| := by
    calc k.val 0 * x 0 ≤ |k.val 0 * x 0| := le_abs_self _
      _ = |k.val 0| * |x 0| := abs_mul _ _
      _ ≤ p * |x 0| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have hx : |x 0| ≤ x 0 ^ 2 := Int.abs_eq_natAbs (x 0) ▸ Int.natAbs_le_self_sq (x 0)
  have hp : 0 ≤ p := (abs_nonneg _).trans hk
  nlinarith [mul_le_mul_of_nonneg_left hx hp]

/-- **The lattice correction term of a one-vertex plumbing.** For framing `-p` with `p > 0` and a
characteristic covector `k` whose single entry `k₀ = k 0` satisfies `|k₀| ≤ p`, the minimum of the
characteristic weight is `0`, and the lattice correction term `(k² + 1) / 4 - 2 m_k`, with `k²` the
rational square, is `(p - k₀²) / (4 p)`. -/
theorem oneVertexPlumbing_latticeCorrectionTerm {p : ℤ} (hp : 0 < p)
    (k : (oneVertexPlumbing (-p)).characteristicVectors) (hk : |k.val 0| ≤ p) :
    (oneVertexPlumbing (-p)).latticeCorrectionTerm k = (p - (k.val 0 : ℚ) ^ 2) / (4 * p) := by
  have hm : (oneVertexPlumbing (-p)).sInfCharacteristicWeight k = 0 := by
    refine le_antisymm ?_ ((oneVertexPlumbing (-p)).le_sInfCharacteristicWeight k
      (characteristicWeight_oneVertexPlumbing_nonneg k hk))
    simpa using (oneVertexPlumbing (-p)).sInfCharacteristicWeight_le
      (isNegativeDefinite_oneVertexPlumbing (neg_lt_zero.2 hp)) k 0
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [PlumbingGraph.latticeCorrectionTerm_def, hm, oneVertexPlumbing_covectorSquare,
    Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- The covector `1` is characteristic on the `(-1)`-framed vertex. -/
theorem isCharacteristicVector_oneVertexPlumbing_neg_one_one :
    (oneVertexPlumbing (-1)).IsCharacteristicVector (fun _ => 1) :=
  ((oneVertexPlumbing (-1)).isCharacteristicVector_iff _).2 fun _ => by
    rw [oneVertexPlumbing_weight]
    decide

/-- For the covector `1` on the `(-1)`-framed vertex the weight of the generator `E` is
`χ(E) = -(1 + E · E) / 2 = 0`. -/
theorem characteristicWeight_oneVertexPlumbing_neg_one_single :
    (oneVertexPlumbing (-1)).characteristicWeight
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (Pi.single 0 1) = 0 := by
  simp [PlumbingGraph.characteristicWeight_single, oneVertexPlumbing_weight]

/-- For the covector `1` on the `(-1)`-framed vertex the lattice point `E` has weight `0`, in the
form of the constant family `fun _ => 1`. -/
theorem characteristicWeight_oneVertexPlumbing_neg_one_one_one :
    (oneVertexPlumbing (-1)).characteristicWeight
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) = 0 := by
  simpa only [Subsingleton.pi_single_eq] using characteristicWeight_oneVertexPlumbing_neg_one_single

/-- For the covector `1` on the `(-1)`-framed vertex the lattice point `0` has weight `0`, in the
form of the constant family `fun _ => 0`. -/
theorem characteristicWeight_oneVertexPlumbing_neg_one_one_zero :
    (oneVertexPlumbing (-1)).characteristicWeight
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 0) = 0 :=
  (oneVertexPlumbing (-1)).characteristicWeight_zero _

/-- For the covector `1` on the `(-1)`-framed vertex the weight of the lattice point `n E` is
`χ(n E) = -(n + (n E) · (n E)) / 2 = n (n - 1) / 2`. -/
theorem two_mul_characteristicWeight_oneVertexPlumbing_neg_one_one (n : ℤ) :
    2 * (oneVertexPlumbing (-1)).characteristicWeight
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => n) =
        n * (n - 1) := by
  rw [two_mul_characteristicWeight_oneVertexPlumbing]
  ring

/-- For the covector `1` on the `(-1)`-framed vertex the weight `χ(n E) = n (n - 1) / 2` of every
lattice point is nonnegative. -/
theorem characteristicWeight_oneVertexPlumbing_neg_one_one_nonneg (n : ℤ) :
    0 ≤ (oneVertexPlumbing (-1)).characteristicWeight
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => n) :=
  characteristicWeight_oneVertexPlumbing_nonneg _ (by simp) _

/-- For the covector `1` on the `(-1)`-framed vertex the weight increases by `n` from the lattice
point `n E` to `(n + 1) E`. -/
theorem characteristicWeight_oneVertexPlumbing_neg_one_one_add_one (n : ℤ) :
    (oneVertexPlumbing (-1)).characteristicWeight
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => n + 1) =
      (oneVertexPlumbing (-1)).characteristicWeight
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => n) + n := by
  linarith [two_mul_characteristicWeight_oneVertexPlumbing_neg_one_one n,
    two_mul_characteristicWeight_oneVertexPlumbing_neg_one_one (n + 1)]

/-- **The `(-1)`-framed vertex.** The boundary of the `(-1)`-framed one-vertex plumbing is the
three-sphere, and every characteristic covector has lattice correction term `0`. -/
theorem oneVertexPlumbing_neg_one_latticeCorrectionTerm
    (k : (oneVertexPlumbing (-1)).characteristicVectors) :
    (oneVertexPlumbing (-1)).latticeCorrectionTerm k = 0 := by
  -- `k` is odd, so it is spin^c equivalent to the covector `1`.
  obtain ⟨m, hm⟩ : ∃ m, k.val 0 = 2 * m + 1 := by
    have := (((oneVertexPlumbing (-1)).isCharacteristicVector_iff k.val).1 k.property 0).symm
    rw [oneVertexPlumbing_weight, Int.ModEq] at this
    exact ⟨k.val 0 / 2, by omega⟩
  have hk : (oneVertexPlumbing (-1)).IsSpinCEquivalent
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ k := by
    refine ((oneVertexPlumbing (-1)).isSpinCEquivalent_iff _ _).2 ⟨fun _ => -m, ?_⟩
    ext v
    obtain rfl := Subsingleton.elim v 0
    simp only [PlumbingGraph.addTwoMulVec_val, hm, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      oneVertexPlumbing_intersectionMatrix, Matrix.of_apply, Matrix.cons_val_fin_one]
    ring
  have h := isNegativeDefinite_oneVertexPlumbing (w := -1) (by norm_num)
  rw [h.latticeCorrectionTerm_eq_of_isSpinCEquivalent hk,
    oneVertexPlumbing_latticeCorrectionTerm one_pos _ (by simp)]
  norm_num

end TauCeti
