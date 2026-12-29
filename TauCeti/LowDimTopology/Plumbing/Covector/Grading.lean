/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.LowDimTopology.Plumbing.Covector.Cube
public import TauCeti.LowDimTopology.Plumbing.Covector.Square
public import TauCeti.LowDimTopology.Plumbing.Maslov.Basic
public import TauCeti.LowDimTopology.Plumbing.Tower
import Mathlib.Algebra.Order.Archimedean.Basic
import TauCeti.LowDimTopology.Plumbing.Cube.Face.Translation
import TauCeti.LowDimTopology.Plumbing.E8
import TauCeti.LowDimTopology.Plumbing.OneVertex

/-!
# The absolute grading of the lattice complex on characteristic covectors

Let `P` be a plumbing graph with vertex set `V` whose intersection form `Q` is nonsingular, as it
is for a negative-definite plumbing, so that every integral covector `K` has the rational square
`K² = K · Q⁻¹ K` (`TauCeti.PlumbingGraph.covectorSquare`). Let `σ` be the signature of `Q`. The
lattice complex on characteristic covectors (`TauCeti.PlumbingGraph.covectorDifferential`) is
generated over `𝔽₂[U]` by the pairs `[K, E]` of a characteristic covector `K` and a finite set `E`
of vertices. Its **absolute grading** is

`gr(U ^ j [K, E]) = 2 g(K, E) + |E| + (K² - 3 σ - 2 |V|) / 4 - 2 j`,

where `g(K, E) = min_{I ⊆ E} (K(E_I) + E_I · E_I) / 2` is minus the characteristic weight of the
cube of the lattice based at the origin with directions `E`
(`TauCeti.PlumbingGraph.covectorGrading`). It takes rational values, and `U` lowers it by two.
This is the normalization of Ozsváth–Stipsicz–Szabó, in which `σ` and `|V|` are the signature and
the second Betti number of the plumbed four-manifold. On a negative-definite plumbing `σ = -|V|`
(`TauCeti.PlumbingGraph.isNegativeDefinite_iff_signature_eq_neg_card`), so the last constant is
`(K² + |V|) / 4` (`TauCeti.PlumbingGraph.IsNegativeDefinite.covectorGrading_eq`).

**The differential has degree `-1`.** The lower face `U ^ (A_v - g) [K, E ∖ v]` of `[K, E]` keeps
the covector, and its exponent is the drop of the cube weight. For the upper face
`U ^ (B_v - g) [K + 2 v*, E ∖ v]` the covector changes, and two corrections cancel: the square
drops, `(K + 2 v*)² = K² - 8 χ_K(E_v)`
(`TauCeti.PlumbingGraph.covectorSquare_add_two_mulVec_eq_sub`), while the weights of the cubes
for `K + 2 v*` are those for `K` translated by `E_v`, minus `χ_K(E_v)`. Both facts are packaged
by the comparison with Némethi's complex: the cube `(x, E)` of the complex of `k` is sent to the
generator `[k + 2 Q x, E]` (`TauCeti.PlumbingGraph.toCovectorChain`), and the absolute grading of
`U ^ j [k + 2 Q x, E]` is the relative Maslov degree of `U ^ j (x, E)`
(`TauCeti.PlumbingCube.maslovDegree`) plus the constant `(k² - 3 σ - 2 |V|) / 4`
(`TauCeti.PlumbingGraph.covectorGrading_toCovectorCube`). So the comparison map shifts the grading
by a constant, and the differential on covectors, the image of Némethi's differential of degree
`-1`, is homogeneous of degree `-1`
(`TauCeti.PlumbingGraph.covectorDifferential_isHomogeneous`). This is the rational normalization
that `TauCeti.LowDimTopology.Plumbing.Maslov.Basic` omits: through the comparison it fixes an
absolute rational lift of the relative grading of Némethi's complex of `k`, independent of the
representative `k` of its orbit.

**Finitely many monomials above each grading.** On a negative-definite plumbing `K² ≤ 0`, the
cube weight is at least the weight `0` of the origin and `|E| ≤ |V|`, so a lower bound on the
grading bounds `K²` from below and `j` from above. Since only finitely many integral covectors have
square above a given bound, only finitely many monomials `U ^ j [K, E]` have grading at least `p`
(`IsNegativeDefinite.finite_setOfPred_le_covectorGrading`). This is what makes each graded piece of
the complex finite-dimensional over `𝔽₂` (`IsNegativeDefinite.finite_covectorChainGrading_piece`).
The grading descends to the finitely supported lattice homology `ker ∂ ⧸ im ∂`
(`TauCeti.PlumbingGraph.covectorHomologyGrading`), whose graded pieces are then finite-dimensional
too (`IsNegativeDefinite.finite_covectorHomologyGrading_piece`).

**The top of the tower.** On a negative-definite plumbing, the augmentation
`TauCeti.PlumbingGraph.latticeAugmentation` of Némethi's complex of `k` vanishes on boundaries, so
a cycle on which it does not vanish spans a free `𝔽₂[U]`-tower in lattice homology, as `𝔽₂[U]` has
no zero divisors. The augmentation only sees the monomials `U ^ j (x, ∅)`, of absolute grading
`(k² + |V|) / 4 - 2 χ_k(x) - 2 j`. So a homogeneous cycle with nonzero augmentation has absolute
grading at most `(k² + |V|) / 4 - 2 m_k`, with `m_k = min χ_k`, and a lattice point of minimal
weight attains this bound. Hence the lattice correction term
`TauCeti.PlumbingGraph.latticeCorrectionTerm` is the greatest absolute grading of a homogeneous
cycle with nonzero augmentation
(`isGreatest_latticeCorrectionTerm_setOf_latticeAugmentation_ne_zero`, in the namespace
`TauCeti.PlumbingGraph.IsNegativeDefinite`): the grading of the top of the tower detected by the
augmentation. Whether every class of lattice homology that is not `U`-torsion has nonzero
augmentation is not addressed here.

## Main definitions

* `TauCeti.PlumbingGraph.covectorGrading`: the absolute grading `gr(U ^ j [K, E])`.
* `TauCeti.PlumbingGraph.covectorChainGrading`: the resulting internal grading of the chains over
  `𝔽₂`, by rational degrees.
* `TauCeti.PlumbingGraph.covectorHomologyGrading`: the induced absolute grading of the finitely
  supported lattice homology.

## Main results

* `TauCeti.PlumbingGraph.IsNegativeDefinite.covectorGrading_eq`: on a negative-definite plumbing
  the constant of the absolute grading is `(K² + |V|) / 4`.
* `TauCeti.PlumbingGraph.covectorGrading_toCovectorCube`: under the comparison with Némethi's
  complex of `k`, the absolute grading is the relative Maslov degree plus
  `(k² - 3 σ - 2 |V|) / 4`.
* `TauCeti.PlumbingGraph.exists_intCast_eq_covectorGrading_sub_covectorGrading`: on the generators
  of one characteristic orbit the absolute grading is integral up to a constant.
* `TauCeti.PlumbingGraph.covectorDifferential_isHomogeneous`: the differential is homogeneous of
  degree `-1`.
* `TauCeti.PlumbingGraph.covectorGrading_add_of_coeff_ne_zero`: each term of the differential
  lowers the absolute grading by one.
* `TauCeti.PlumbingGraph.IsNegativeDefinite.finite_setOfPred_le_covectorGrading`: on a
  negative-definite plumbing, finitely many monomials have grading at least `p`.
* `TauCeti.PlumbingGraph.IsNegativeDefinite.finite_covectorChainGrading_piece`: on a
  negative-definite plumbing, the graded pieces are finite-dimensional over `𝔽₂`.
* `TauCeti.PlumbingGraph.IsNegativeDefinite.finite_covectorHomologyGrading_piece`: on a
  negative-definite plumbing, the graded pieces of the finitely supported lattice homology are
  finite-dimensional over `𝔽₂`.
* `TauCeti.PlumbingGraph.covectorGrading_le_latticeCorrectionTerm_add_card`:
  `gr(U ^ j [K, E]) ≤ d + |E|` for the lattice correction term `d` of `K`.
* `IsNegativeDefinite.isGreatest_latticeCorrectionTerm_setOf_latticeAugmentation_ne_zero`, in the
  namespace `TauCeti.PlumbingGraph`: the lattice correction term is the greatest absolute grading
  of a homogeneous cycle of Némethi's complex with nonzero augmentation.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *A spectral sequence on lattice homology*,
  [arXiv:1206.1654](https://arxiv.org/abs/1206.1654), §3, equation (3.4) (the grading of
  `U ^ j [K, E]`).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Knots in lattice homology*,
  [arXiv:1208.2617](https://arxiv.org/abs/1208.2617), §2.3 (the same grading on a
  negative-definite plumbing, with the constant `(K² + |V|) / 4`).
* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §2.2 and §3.3 (the normalization
  `(k² + |V|) / 4 - 2 m_k`).
-/

public section

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

/-! ### The absolute grading of a monomial -/

/-- The **absolute grading** of the monomial `U ^ j [K, E]` of the lattice complex on
characteristic covectors: `|E| - 2 w - 2 j + (K² - 3 σ - 2 |V|) / 4`, where `w` is the
characteristic weight for `K` of the cube based at the origin with directions `E`, so that `-w` is
the minimal weight `g(K, E)` of Ozsváth–Stipsicz–Szabó, `K²` is the rational square
`covectorSquare`, and `σ` is the signature of the intersection form. On a negative-definite plumbing
the constant is `(K² + |V|) / 4` (`IsNegativeDefinite.covectorGrading_eq`). When the intersection
form is singular, `covectorSquare` takes its junk value `0`. -/
noncomputable def covectorGrading (C : P.CovectorCube) (j : ℕ) : ℚ :=
  (C.directions.card : ℚ) - 2 * P.characteristicCubeWeight C.covector 0 C.directions - 2 * j +
    (P.covectorSquare C.covector.val - 3 * (P.intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature -
      2 * Fintype.card V) / 4

/-- The absolute grading is `|E| - 2 w - 2 j + (K² - 3 σ - 2 |V|) / 4`. -/
theorem covectorGrading_def (C : P.CovectorCube) (j : ℕ) :
    P.covectorGrading C j =
      (C.directions.card : ℚ) - 2 * P.characteristicCubeWeight C.covector 0 C.directions -
        2 * j + (P.covectorSquare C.covector.val -
          3 * (P.intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature - 2 * Fintype.card V) / 4 :=
  (rfl)

variable {P} in
/-- **The absolute grading on a negative-definite plumbing** is
`|E| - 2 w - 2 j + (K² + |V|) / 4`, since the signature of the intersection form is `-|V|`. -/
theorem IsNegativeDefinite.covectorGrading_eq (h : P.IsNegativeDefinite) (C : P.CovectorCube)
    (j : ℕ) :
    P.covectorGrading C j =
      (C.directions.card : ℚ) - 2 * P.characteristicCubeWeight C.covector 0 C.directions -
        2 * j + (P.covectorSquare C.covector.val + Fintype.card V) / 4 := by
  rw [covectorGrading_def, P.isNegativeDefinite_iff_signature_eq_neg_card.1 h]
  push_cast
  ring

/-- The absolute grading of `U ^ j [K, E]` is the relative Maslov degree of `U ^ j (0, E)` in
Némethi's complex of `K`, plus `(K² - 3 σ - 2 |V|) / 4`. -/
theorem covectorGrading_eq_maslovDegree_add (C : P.CovectorCube) (j : ℕ) :
    P.covectorGrading C j =
      PlumbingCube.maslovDegree P C.covector ⟨0, C.directions⟩ j +
        (P.covectorSquare C.covector.val -
          3 * (P.intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature -
          2 * Fintype.card V) / 4 := by
  simp [covectorGrading_def, PlumbingCube.maslovDegree_def, PlumbingCube.characteristicWeight_mk]

/-- Multiplication by `U` lowers the absolute grading by two. -/
@[simp]
theorem covectorGrading_succ (C : P.CovectorCube) (j : ℕ) :
    P.covectorGrading C (j + 1) = P.covectorGrading C j - 2 := by
  simp only [covectorGrading_def, Nat.cast_add, Nat.cast_one]
  ring

/-- A generator `[K, ∅]` with no directions has absolute grading `(K² - 3 σ - 2 |V|) / 4`, and
`U ^ j [K, ∅]` has grading `(K² - 3 σ - 2 |V|) / 4 - 2 j`. -/
@[simp]
theorem covectorGrading_mk_empty (K : P.characteristicVectors) (j : ℕ) :
    P.covectorGrading ⟨K, ∅⟩ j =
      (P.covectorSquare K.val - 3 * (P.intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature -
        2 * Fintype.card V) / 4 - 2 * j := by
  simp only [covectorGrading_def, Finset.card_empty, Nat.cast_zero, characteristicCubeWeight_empty,
    characteristicWeight_zero, Int.cast_zero]
  ring

variable {P} in
/-- **The absolute grading through the comparison with Némethi's complex.** For a nonsingular
intersection form, the generator `[k + 2 Q x, E]` attached to the cube `(x, E)` of Némethi's
complex of `k` has, with the coefficient `U ^ j`, the absolute grading
`maslovDegree (x, E) j + (k² - 3 σ - 2 |V|) / 4`. -/
theorem covectorGrading_toCovectorCube (hQ : P.intersectionMatrix.det ≠ 0)
    (k : P.characteristicVectors) (C : PlumbingCube V) (j : ℕ) :
    P.covectorGrading (P.toCovectorCube k C) j =
      PlumbingCube.maslovDegree P k C j +
        (P.covectorSquare k.val - 3 * (P.intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature -
          2 * Fintype.card V) / 4 := by
  obtain ⟨x, E⟩ := C
  have hweight := P.characteristicCubeWeight_addTwoMulVec_eq_sub k x 0 E
  rw [zero_add] at hweight
  rw [toCovectorCube_mk, covectorGrading_def, PlumbingCube.maslovDegree_def,
    PlumbingCube.characteristicWeight_mk, PlumbingCube.dimension_mk, hweight,
    addTwoMulVec_val, P.covectorSquare_add_two_mulVec_eq_sub hQ]
  push_cast
  ring

variable {P} in
/-- **The absolute grading is integral on each characteristic orbit.** For a nonsingular
intersection form, the absolute gradings of `U ^ j [K, E]` and `U ^ j' [K', E']` differ by an
integer whenever `K` and `K'` lie in the same characteristic orbit: both generators come from
Némethi's complex of `K`, where the grading is an integral Maslov degree shifted by the same
constant `(K² - 3 σ - 2 |V|) / 4` (`covectorGrading_toCovectorCube`). So on the summand of one
spin^c structure the absolute grading is a rational lift of an integral relative grading. -/
theorem exists_intCast_eq_covectorGrading_sub_covectorGrading
    (hQ : P.intersectionMatrix.det ≠ 0) {C C' : P.CovectorCube}
    (h : P.characteristicOrbit C.covector = P.characteristicOrbit C'.covector) (j j' : ℕ) :
    ∃ m : ℤ, (m : ℚ) = P.covectorGrading C j - P.covectorGrading C' j' := by
  obtain ⟨K, E⟩ := C
  obtain ⟨K', E'⟩ := C'
  obtain ⟨x, rfl⟩ := (P.isSpinCEquivalent_iff K K').mp ((P.characteristicOrbit_eq_iff K K').mp h)
  have hC := covectorGrading_toCovectorCube hQ K ⟨0, E⟩ j
  have hC' := covectorGrading_toCovectorCube hQ K ⟨x, E'⟩ j'
  rw [toCovectorCube_zero] at hC
  rw [toCovectorCube_mk] at hC'
  exact ⟨PlumbingCube.maslovDegree P K ⟨0, E⟩ j - PlumbingCube.maslovDegree P K ⟨x, E'⟩ j',
    by rw [hC, hC']; push_cast; ring⟩

/-! ### The graded chain module -/

/-- The internal grading of the chains on characteristic covectors over the coefficient field
`𝔽₂`, by the rational absolute grading: the monomial `U ^ j [K, E]` lies in degree
`covectorGrading [K, E] j`. -/
noncomputable def covectorChainGrading : InternalGrading (ZMod 2) P.CovectorChain ℚ :=
  monomialGrading (ZMod 2) P.covectorGrading

/-- The grading of the chains on characteristic covectors is the monomial grading by the absolute
grading `covectorGrading`. -/
theorem covectorChainGrading_def :
    P.covectorChainGrading = monomialGrading (ZMod 2) P.covectorGrading :=
  (rfl)

/-- A chain is homogeneous of degree `p` precisely when each monomial `U ^ j [K, E]` with a nonzero
coefficient has absolute grading `p`. -/
@[simp]
theorem mem_covectorChainGrading_piece_iff {p : ℚ} {c : P.CovectorChain} :
    c ∈ P.covectorChainGrading.piece p ↔
      ∀ C j, (c C).coeff j ≠ 0 → P.covectorGrading C j = p := by
  rw [covectorChainGrading, monomialGrading_piece, mem_monomialGradedPiece_iff]

/-- A single monomial `a U ^ j [K, E]` is homogeneous of its absolute grading. -/
theorem single_monomial_mem_covectorChainGrading_piece (C : P.CovectorCube) (j : ℕ)
    (a : ZMod 2) :
    Finsupp.single C (Polynomial.monomial j a) ∈
      P.covectorChainGrading.piece (P.covectorGrading C j) := by
  rw [covectorChainGrading, monomialGrading_piece]
  exact single_monomial_mem_monomialGradedPiece C j a

/-- Multiplication by `U` lowers the absolute grading by two. -/
theorem X_smul_mem_covectorChainGrading_piece {p : ℚ} {c : P.CovectorChain}
    (hc : c ∈ P.covectorChainGrading.piece p) :
    (Polynomial.X : PlumbingCoefficient) • c ∈ P.covectorChainGrading.piece (p - 2) := by
  rw [covectorChainGrading, monomialGrading_piece] at hc ⊢
  exact X_smul_mem_monomialGradedPiece P.covectorGrading_succ hc

variable {P}

/-- For a nonsingular intersection form, the comparison map from Némethi's complex of `k` sends
chains of relative Maslov degree `p` to chains of absolute grading
`p + (k² - 3 σ - 2 |V|) / 4`. -/
theorem toCovectorChain_mem_covectorChainGrading_piece (hQ : P.intersectionMatrix.det ≠ 0)
    (k : P.characteristicVectors) {p : ℤ} {c : PlumbingChain V}
    (hc : c ∈ (P.latticeChainMaslovGrading k).piece p) :
    P.toCovectorChain k c ∈
      P.covectorChainGrading.piece (p + (P.covectorSquare k.val -
        3 * (P.intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature - 2 * Fintype.card V) / 4) := by
  rw [mem_latticeChainMaslovGrading_piece_iff] at hc
  refine map_mem_of_forall_single_monomial_mem (P.toCovectorChain k).toAddMonoidHom _
    (deg := fun C j => (PlumbingCube.maslovDegree P k C j : ℚ) +
      (P.covectorSquare k.val - 3 * (P.intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature -
        2 * Fintype.card V) / 4) (fun C j a => ?_)
    fun C j hj => by rw [hc C j hj]
  rw [LinearMap.toAddMonoidHom_coe, toCovectorChain_single, ← covectorGrading_toCovectorCube hQ]
  exact P.single_monomial_mem_covectorChainGrading_piece _ j a

/-- The differential of a single monomial `a U ^ j [K, E]` is homogeneous of absolute grading one
less. It is the image of the differential of `a U ^ j (0, E)` in Némethi's complex of `K`. -/
theorem covectorDifferential_single_monomial_mem_covectorChainGrading_piece
    (hQ : P.intersectionMatrix.det ≠ 0) (C : P.CovectorCube) (j : ℕ) (a : ZMod 2) :
    P.covectorDifferential (Finsupp.single C (Polynomial.monomial j a)) ∈
      P.covectorChainGrading.piece (P.covectorGrading C j - 1) := by
  obtain ⟨K, E⟩ := C
  have hsingle : Finsupp.single (⟨K, E⟩ : P.CovectorCube) (Polynomial.monomial j a) =
      P.toCovectorChain K (Finsupp.single ⟨0, E⟩ (Polynomial.monomial j a)) := by
    rw [toCovectorChain_single, toCovectorCube_zero]
  have hdeg : P.covectorGrading ⟨K, E⟩ j - 1 =
      ((PlumbingCube.maslovDegree P K ⟨0, E⟩ j - 1 : ℤ) : ℚ) +
        (P.covectorSquare K.val - 3 * (P.intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature -
          2 * Fintype.card V) / 4 := by
    rw [covectorGrading_eq_maslovDegree_add]
    push_cast
    ring
  rw [hsingle, covectorDifferential_toCovectorChain, hdeg]
  exact toCovectorChain_mem_covectorChainGrading_piece hQ K
    (P.latticeDifferential_single_monomial_mem_maslov_piece K _ j a)

/-- **Each term of the differential lowers the absolute grading by one.** For a nonsingular
intersection form, if the coefficient of `D` in the differential of `C` has a nonzero term `U ^ j`,
then `U ^ (k + j) D` has absolute grading one less than `U ^ k C`. -/
theorem covectorGrading_add_of_coeff_ne_zero (hQ : P.intersectionMatrix.det ≠ 0)
    {C D : P.CovectorCube} {j : ℕ} (hj : (P.covectorDifferentialOnGenerator C D).coeff j ≠ 0)
    (k : ℕ) : P.covectorGrading D (k + j) = P.covectorGrading C k - 1 := by
  refine ((mem_covectorChainGrading_piece_iff (P := P)).mp
    (covectorDifferential_single_monomial_mem_covectorChainGrading_piece hQ C k 1)) D (k + j) ?_
  simpa [covectorDifferential_single, add_comm k j, Polynomial.coeff_monomial_mul] using hj

/-- For a nonsingular intersection form, the differential lowers the absolute grading by one on
homogeneous chains. -/
theorem covectorDifferential_mem_covectorChainGrading_piece (hQ : P.intersectionMatrix.det ≠ 0)
    {p : ℚ} {c : P.CovectorChain} (hc : c ∈ P.covectorChainGrading.piece p) :
    P.covectorDifferential c ∈ P.covectorChainGrading.piece (p - 1) := by
  rw [mem_covectorChainGrading_piece_iff] at hc
  exact map_mem_of_forall_single_monomial_mem P.covectorDifferential.toAddMonoidHom _
    (deg := fun C j => P.covectorGrading C j - 1)
    (covectorDifferential_single_monomial_mem_covectorChainGrading_piece hQ)
    fun C j hj => by rw [hc C j hj]

/-- **The differential has degree `-1`.** For a nonsingular intersection form, the differential of
the lattice complex on characteristic covectors is homogeneous of degree `-1` for the absolute
grading. -/
theorem covectorDifferential_isHomogeneous (hQ : P.intersectionMatrix.det ≠ 0) :
    LinearMap.IsHomogeneous P.covectorDifferential P.covectorChainGrading.piece
      P.covectorChainGrading.piece (-1) := by
  rw [LinearMap.isHomogeneous_def]
  intro p c hc
  simpa only [sub_eq_add_neg] using covectorDifferential_mem_covectorChainGrading_piece hQ hc

/-! ### Finitely many monomials above each grading -/

/-- **Finitely many monomials lie above each grading.** On a negative-definite plumbing, only
finitely many monomials `U ^ j [K, E]` have absolute grading at least `p`. -/
theorem IsNegativeDefinite.finite_setOfPred_le_covectorGrading (h : P.IsNegativeDefinite) (p : ℚ) :
    {Cj : P.CovectorCube × ℕ | p ≤ P.covectorGrading Cj.1 Cj.2}.Finite := by
  -- Since `|E| ≤ |V|`, the cube weight is at least the weight `0` of the origin and `K² ≤ 0`,
  -- the grading `|E| - 2 w - 2 j + (K² + |V|) / 4` bounds both `K²` from below and `j` from above.
  obtain ⟨N, hN⟩ := exists_nat_gt ((5 * Fintype.card V / 4 - p) / 2 : ℚ)
  let g : P.CovectorCube × ℕ → ((V → ℤ) × Finset V) × ℕ :=
    fun Cj => ((Cj.1.covector.val, Cj.1.directions), Cj.2)
  have hg : Function.Injective g := by
    rintro ⟨⟨⟨K, hK⟩, E⟩, j⟩ ⟨⟨⟨K', hK'⟩, E'⟩, j'⟩ hKEj
    simp only [g, Prod.mk.injEq] at hKEj
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hKEj
    rfl
  refine ((((h.finite_setOfPred_le_covectorSquare (4 * p - 5 * Fintype.card V)).prod
    Set.finite_univ).prod (Set.finite_Iio N)).preimage hg.injOn).subset ?_
  rintro ⟨C, j⟩ hCj
  simp only [Set.mem_ofPred_eq, h.covectorGrading_eq] at hCj
  have hE : (C.directions.card : ℚ) ≤ Fintype.card V := by
    exact_mod_cast C.directions.card_le_univ
  have hw : (0 : ℚ) ≤ P.characteristicCubeWeight C.covector 0 C.directions := by
    exact_mod_cast (P.characteristicWeight_zero _).symm.trans_le
      (P.characteristicWeight_le_characteristicCubeWeight_base _ 0 _)
  have hK := h.covectorSquare_nonpos C.covector.val
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true,
    Set.mem_Iio, g]
  exact ⟨by linarith [(Nat.cast_nonneg j : (0 : ℚ) ≤ j)],
    by exact_mod_cast (by linarith : (j : ℚ) < N)⟩

/-- On a negative-definite plumbing only finitely many monomials `U ^ j [K, E]` have a given
absolute grading. -/
theorem IsNegativeDefinite.finite_setOfPred_covectorGrading_eq (h : P.IsNegativeDefinite)
    (p : ℚ) : {Cj : P.CovectorCube × ℕ | P.covectorGrading Cj.1 Cj.2 = p}.Finite :=
  (h.finite_setOfPred_le_covectorGrading p).subset fun _ hCj => hCj.symm.le

/-- **The graded pieces are finite-dimensional.** On a negative-definite plumbing, the homogeneous
finitely supported chains of each absolute grading form a finite-dimensional `𝔽₂`-vector space. -/
theorem IsNegativeDefinite.finite_covectorChainGrading_piece (h : P.IsNegativeDefinite) (p : ℚ) :
    Module.Finite (ZMod 2) (P.covectorChainGrading.piece p) := by
  rw [covectorChainGrading_def, monomialGrading_piece]
  exact finite_monomialGradedPiece (h.finite_setOfPred_covectorGrading_eq p)

/-! ### The graded finitely supported homology -/

/-- The absolute grading of the finitely supported lattice homology `ker ∂ ⧸ im ∂` over `𝔽₂[U]`,
for a nonsingular intersection form: its degree-`p` piece consists of the classes of the
homogeneous cycles of grading `p` (`mem_covectorHomologyGrading_piece_iff`). -/
noncomputable def covectorHomologyGrading (hQ : P.intersectionMatrix.det ≠ 0) :
    InternalGrading (ZMod 2) (P.covectorDifferential.homology P.covectorDifferential_comp_self) ℚ :=
  P.covectorChainGrading.homology (covectorDifferential_isHomogeneous hQ)
    P.covectorDifferential_comp_self

/-- A class of finitely supported lattice homology has degree `p` exactly when it is the class of
a homogeneous cycle of grading `p`. -/
theorem mem_covectorHomologyGrading_piece_iff (hQ : P.intersectionMatrix.det ≠ 0) {p : ℚ}
    {y : P.covectorDifferential.homology P.covectorDifferential_comp_self} :
    y ∈ (covectorHomologyGrading hQ).piece p ↔
      ∃ z : LinearMap.ker P.covectorDifferential, (z : P.CovectorChain) ∈
        P.covectorChainGrading.piece p ∧ P.covectorDifferential.homologyπ _ z = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- **The graded pieces of the finitely supported lattice homology are finite-dimensional** on a
negative-definite plumbing, since the graded pieces of its chains are. -/
theorem IsNegativeDefinite.finite_covectorHomologyGrading_piece (h : P.IsNegativeDefinite)
    (p : ℚ) :
    Module.Finite (ZMod 2)
      ((covectorHomologyGrading h.det_intersectionMatrix_ne_zero).piece p) := by
  have := h.finite_covectorChainGrading_piece p
  have : Finite (P.covectorChainGrading.piece p) := Module.finite_of_finite (ZMod 2)
  exact InternalGrading.finite_homology_piece _ _ _ p

/-! ### The top of the tower -/

/-- **The grading is bounded by the lattice correction term.** The monomial `U ^ j [K, E]` has
absolute grading at most `d + |E|`, where `d` is the lattice correction term
`(K² + |V|) / 4 - 2 m_K` of `K`. In particular the generators `U ^ j [K, ∅]` have grading at most
`d`. No definiteness is needed: the signature is at least `-|V|`, so the constant
`(K² - 3 σ - 2 |V|) / 4` of the grading is at most `(K² + |V|) / 4`. -/
theorem covectorGrading_le_latticeCorrectionTerm_add_card (C : P.CovectorCube) (j : ℕ) :
    P.covectorGrading C j ≤ P.latticeCorrectionTerm C.covector + C.directions.card := by
  have hw : P.sInfCharacteristicWeight C.covector ≤
      P.characteristicCubeWeight C.covector 0 C.directions :=
    (P.sInfCharacteristicWeight_nonpos _).trans <| (P.characteristicWeight_zero _).symm.trans_le
      (P.characteristicWeight_le_characteristicCubeWeight_base _ 0 _)
  have hw' : (P.sInfCharacteristicWeight C.covector : ℚ) ≤
      P.characteristicCubeWeight C.covector 0 C.directions := by
    exact_mod_cast hw
  have hσ : -(Fintype.card V : ℚ) ≤ (P.intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature := by
    exact_mod_cast (abs_le.1 (Matrix.abs_signature_le_card _)).1
  rw [covectorGrading_def, latticeCorrectionTerm_def]
  linarith [(Nat.cast_nonneg j : (0 : ℚ) ≤ j)]

/-- A homogeneous chain of Némethi's complex with nonzero augmentation has relative Maslov degree
at most `-2 m_k`, where `m_k` is the minimum of the characteristic weight `χ_k`: the augmentation
only sees the monomials `U ^ j (x, ∅)`, whose degree is `-2 χ_k(x) - 2 j`. -/
theorem IsNegativeDefinite.le_neg_two_mul_sInfCharacteristicWeight
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) {p : ℤ} {c : PlumbingChain V}
    (hc : c ∈ (P.latticeChainMaslovGrading k).piece p) (haug : P.latticeAugmentation k c ≠ 0) :
    p ≤ -2 * P.sInfCharacteristicWeight k := by
  classical
  rw [mem_latticeChainMaslovGrading_piece_iff] at hc
  nth_rw 1 [← c.sum_single] at haug
  rw [Finsupp.sum, map_sum] at haug
  obtain ⟨C, hCc, hCaug⟩ := Finset.exists_ne_zero_of_sum_ne_zero haug
  rw [latticeAugmentation_single] at hCaug
  have hdir : C.directions = ∅ := by
    by_contra hne
    rw [P.latticeAugmentationCoefficient_of_directions_ne_empty k hne, mul_zero] at hCaug
    exact hCaug rfl
  obtain ⟨j, hj⟩ := Polynomial.nonempty_support_iff.mpr (Finsupp.mem_support_iff.mp hCc)
  replace hj := Polynomial.mem_support_iff.mp hj
  obtain ⟨x, E⟩ := C
  simp only at hdir
  subst hdir
  rw [← hc _ j hj, PlumbingCube.maslovDegree_mk_empty]
  have := P.sInfCharacteristicWeight_le h k x
  omega

/-- **The lattice correction term is the top of the tower.** On a negative-definite plumbing, the
lattice correction term `(k² + |V|) / 4 - 2 m_k` is the greatest absolute grading
`p + (k² + |V|) / 4` of a cycle of Némethi's complex of `k` that is homogeneous of relative Maslov
degree `p` and has nonzero augmentation. A lattice point of minimal weight attains it.
By `covectorGrading_toCovectorCube`, and since the signature of the intersection form is `-|V|`,
`p + (k² + |V|) / 4` is the absolute grading of the image of such a cycle in the lattice complex on
characteristic covectors. -/
theorem IsNegativeDefinite.isGreatest_latticeCorrectionTerm_setOf_latticeAugmentation_ne_zero
    (h : P.IsNegativeDefinite) (k : P.characteristicVectors) :
    IsGreatest
      {q : ℚ | ∃ (p : ℤ) (c : PlumbingChain V), c ∈ (P.latticeChainMaslovGrading k).piece p ∧
        P.latticeDifferential k c = 0 ∧ P.latticeAugmentation k c ≠ 0 ∧
        q = p + (P.covectorSquare k.val + Fintype.card V) / 4}
      (P.latticeCorrectionTerm k) := by
  constructor
  · obtain ⟨x, hx⟩ := P.exists_characteristicWeight_eq_sInfCharacteristicWeight k
    refine ⟨PlumbingCube.maslovDegree P k ⟨x, ∅⟩ 0,
      Finsupp.single ⟨x, ∅⟩ (Polynomial.monomial 0 1),
      P.single_monomial_mem_latticeChainMaslovGrading_piece k _ 0 1, ?_, ?_, ?_⟩
    · rw [latticeDifferential_single,
        P.latticeDifferentialOnGenerator_eq_zero_of_directions_eq_empty k rfl, smul_zero]
    · rw [latticeAugmentation_single,
        P.latticeAugmentationCoefficient_of_directions_eq_empty k rfl, hx]
      simp
    · rw [PlumbingCube.maslovDegree_mk_empty, hx, latticeCorrectionTerm_def]
      push_cast
      ring
  · rintro q ⟨p, c, hc, -, haug, rfl⟩
    have hp : (p : ℚ) ≤ -2 * P.sInfCharacteristicWeight k := by
      exact_mod_cast h.le_neg_two_mul_sInfCharacteristicWeight k hc haug
    rw [latticeCorrectionTerm_def]
    linarith

end PlumbingGraph

/-! ### Examples -/

/-- On the `E₈` plumbing the canonical characteristic covector is `0`, and the generator `[0, ∅]`
has absolute grading `(0 + 8) / 4 = 2`, its lattice correction term. -/
example :
    e8Plumbing.covectorGrading
        ⟨⟨e8Plumbing.canonicalCharacteristic,
          e8Plumbing.isCharacteristicVector_canonicalCharacteristic⟩, ∅⟩ 0 = 2 := by
  rw [PlumbingGraph.covectorGrading_mk_empty,
    e8Plumbing.isNegativeDefinite_iff_signature_eq_neg_card.1 e8Plumbing_isNegativeDefinite]
  simp only [e8Plumbing.canonicalCharacteristic_eq_zero_of_weight_eq_neg_two e8Plumbing_weight,
    PlumbingGraph.covectorSquare_zero, Fintype.card_fin]
  norm_num

/-- On the vertex with framing `-1`, the generator `[K, ∅]` with `K(v) = 2 m + 1` has absolute
grading `(1 - (2 m + 1)²) / 4 = -m (m + 1)`: the two generators `[±1, ∅]` have grading `0`, the
lattice correction term of the three-sphere, and the others lie lower. -/
example (K : (oneVertexPlumbing (-1)).characteristicVectors) :
    (oneVertexPlumbing (-1)).covectorGrading ⟨K, ∅⟩ 0 = (1 - (K.val 0 : ℚ) ^ 2) / 4 := by
  rw [PlumbingGraph.covectorGrading_mk_empty, oneVertexPlumbing_covectorSquare,
    (oneVertexPlumbing (-1)).isNegativeDefinite_iff_signature_eq_neg_card.1
      (isNegativeDefinite_oneVertexPlumbing (by norm_num)), Fintype.card_fin]
  push_cast
  ring

/-- On the vertex with framing `1`, whose intersection form is positive definite of signature `1`,
the generator `[K, ∅]` has absolute grading `(K(v)² - 5) / 4`: the two generators `[±1, ∅]` have
grading `-1`. -/
example (K : (oneVertexPlumbing 1).characteristicVectors) :
    (oneVertexPlumbing 1).covectorGrading ⟨K, ∅⟩ 0 = ((K.val 0 : ℚ) ^ 2 - 5) / 4 := by
  have hσ : ((oneVertexPlumbing 1).intersectionMatrix.map (Int.cast : ℤ → ℚ)).signature = 1 := by
    have h : (oneVertexPlumbing 1).intersectionMatrix.map (Int.cast : ℤ → ℚ) =
        Matrix.diagonal fun _ => 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp
    rw [h, Matrix.signature_diagonal]
    simp
  rw [PlumbingGraph.covectorGrading_mk_empty, oneVertexPlumbing_covectorSquare, hσ,
    Fintype.card_fin]
  push_cast
  ring

end TauCeti
