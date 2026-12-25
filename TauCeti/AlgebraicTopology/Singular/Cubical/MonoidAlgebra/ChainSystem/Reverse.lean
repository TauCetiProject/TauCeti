/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Transpose
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ContinuationChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Reverse
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Reverse

/-!
# Reversed chain systems and transposed cocycles

Let `S` be a twisting chain system (`TauCeti.TwistingChainSystem`) on spaces `M x y` indexed by a
finite set `P` graded by `ind`, with composition maps `ι x z y : M x z × M z y → M x y`. In Morse
theory `M x y` is the compactified space of trajectories of `f` from `x` to `y`. The trajectories of
`-f` from `y` to `x` are the same broken trajectories read backwards, so the spaces of `-f` are the
spaces `M x y` with the indices exchanged, the grading `-ind`, and the composition maps `ι` with the
two factors exchanged.

The **reversed chain system** (`TauCeti.TwistingChainSystem.reverse`) lives on these reversed
spaces. Its chain from `y` to `x` is

`sᵀ y x = -(-1) ^ (k choose 2) • reverse (s x y)`,  `k = ind x - ind y`,

where `reverse` is the signed reversal of the coordinates of the cubes
(`TauCeti.cubicalChainSumReverse`, the direct sum of `TauCeti.NormalizedCubicalChain.reverse`). The
signed reversal is a chain map and reverses the pairings `f_* (a × b)` of chains with the Koszul
sign (`TauCeti.cubicalChainSumReverse_cubicalChainSumPairing`), and the sign
`-(-1) ^ (k choose 2)` is the sign of the transpose of a twisting cocycle
(`TauCeti.TwistingCocycle.transpose`): it turns the twisting equation of `s x y` into that of
`sᵀ y x`.

Let `q x y : M x y → G` be evaluation maps into a topological monoid, multiplicative along the
composition maps, and `φ : G → G'` a continuous anti-homomorphism, such as the reversal of Moore
loops. Then the evaluations `φ ∘ q x y` of the reversed spaces are multiplicative along the
reversed composition maps, and the twisting cocycle of the reversed system is the transpose of the
twisting cocycle of `S`, carried from the graded opposite of `C^□_*(G; R)` to `C^□_*(G'; R)` by `φ`
(`TauCeti.TwistingChainSystem.twistingCocycle_reverse`):

`sᵀ.twistingCocycle (φ ∘ q) = (s.twistingCocycle q)ᵀ.map φ`.

For the Barraud–Cornea cocycles this says that the cocycle of `-f` is the transposed cocycle of `f`
read through the reversal of loops, the identification behind the cochain side of Poincaré duality
for DG Morse homology.

The reversed chains represent the same relative classes as the chains of `S`, up to the sign
`-(-1) ^ (k choose 2)`: the signed reversal of a chain representing a class of the relative
homology `H(M x y, A x y)` represents the same class
(`TauCeti.IsRepresentingChain.cubicalChainSumReverse`, from
`TopPair.IsCubicalRepresentative.reverse`), so if the chain of `S` from `x` to `y` represents `μ`,
the chain of the reversed system from `y` to `x` represents `-(-1) ^ (k choose 2) • μ`
(`TauCeti.TwistingChainSystem.isRepresentingChain_reverse_chain`).

Continuation and parametrized chain systems reverse in the same way, against their direction. A
homotopy from `f₀` to `f₁` has continuation trajectory spaces `N x y` from the critical points `x`
of `f₀` to the critical points `y` of `f₁`; read backwards, they are the continuation trajectory
spaces of the reversed homotopy from `-f₁` to `-f₀`. For a continuation chain system `T` from `S`
to `S'` (`TauCeti.ContinuationChainSystem`), the chains

`νᵀ y x = (-1) ^ (k choose 2) • reverse (ν x y)`,  `k = ind x - indQ y`,

form a continuation chain system from the reversed system of `S'` to that of `S`
(`TauCeti.ContinuationChainSystem.reverse`), for the composition maps with the two factors
exchanged, and parametrized chain systems between continuation chain systems
(`TauCeti.ParametrizedChainSystem`) reverse with the same sign
(`TauCeti.ParametrizedChainSystem.reverse`) to parametrized chain systems between the reversed
ones. The sign carries no extra `-1`, as for the transposes of continuation and parametrized
cocycles (`TauCeti.ContinuationCocycle.transpose`, `TauCeti.ParametrizedCocycle.transpose`), and
the cocycles of push-forwards of the reversed systems are these transposes read through `φ`
(`TauCeti.ContinuationChainSystem.continuationCocycle_reverse_ν`,
`TauCeti.ParametrizedChainSystem.parametrizedCocycle_reverse_h`). The continuation maps and
homotopies of these transposes, with coefficients in a left module, are the maps on the cochain side
(`TauCeti.ContinuationCocycle.continuationMap_transpose_single_apply`,
`TauCeti.ParametrizedCocycle.homotopyMap_transpose_single_apply`).

## Main definitions

* `TauCeti.TwistingChainSystem.reverse`: the reversed twisting chain system on the spaces
  `M x y` indexed in the opposite order.
* `TauCeti.ContinuationChainSystem.reverse`: the reversed continuation chain system, from the
  reversed target system to the reversed source system.
* `TauCeti.ParametrizedChainSystem.reverse`: the reversed parametrized chain system, between the
  reversed continuation chain systems.

## Main results

* `TauCeti.cubicalChainSumReverse_cubicalChainSumPairing`: the signed reversal reverses pairings
  with the Koszul sign.
* `TauCeti.TwistingChainSystem.reverse_reverse_chain`: reversing twice gives back the chains.
* `TauCeti.TwistingChainSystem.twistingCocycle_reverse`: the twisting cocycle of the reversed
  system is the transposed cocycle, read through an anti-homomorphism.
* `TauCeti.TwistingChainSystem.isRepresentingChain_reverse_chain`: a reversed chain represents the
  class of the original chain, times the sign of the reversed system.
* `TauCeti.ContinuationChainSystem.reverse_reverse_chain`,
  `TauCeti.ParametrizedChainSystem.reverse_reverse_chain`: reversing twice gives back the chains.
* `TauCeti.ContinuationChainSystem.continuationCocycle_reverse_ν`: the continuation cocycle of the
  reversed continuation chain system is the transposed cocycle, read through an anti-homomorphism.
* `TauCeti.ParametrizedChainSystem.parametrizedCocycle_reverse_h`: the same for parametrized
  cocycles.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3, 6 and 9.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definitions 1.10 and 1.11.
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain InternalGrading

/-! ### Reversing pairings -/

section Pairing

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type*} [CommRing R]

/-- **The signed reversal reverses pairings** with the Koszul sign: for `a` of cohomological degree
`i` and `b` of cohomological degree `j`, the reversal of the pairing `f_* (a × b)` is
`(-1) ^ (i * j)` times the pairing of the reversals taken in the opposite order, along `f` composed
with the exchange of the factors. -/
theorem cubicalChainSumReverse_cubicalChainSumPairing {Z : Type*} [TopologicalSpace Z]
    (f : C(X × Y, Z)) {i j : ℤ} {a : normalizedCubicalChainAlgebra X R}
    {b : normalizedCubicalChainAlgebra Y R} (ha : a ∈ cubicalChainGrading X R i)
    (hb : b ∈ cubicalChainGrading Y R j) :
    cubicalChainSumReverse Z R (cubicalChainSumPairing R f a b) =
      (i * j).negOnePow • cubicalChainSumPairing R (f.comp ContinuousMap.prodSwap)
        (cubicalChainSumReverse Y R b) (cubicalChainSumReverse X R a) := by
  rcases (mem_cubicalChainGrading_iff X R).1 ha with rfl | ⟨p, c, hp, rfl⟩
  · simp
  rcases (mem_cubicalChainGrading_iff Y R).1 hb with rfl | ⟨q, d, hq, rfl⟩
  · simp
  obtain rfl : i = -p := by omega
  obtain rfl : j = -q := by omega
  -- `reverse_crossProduct` exchanges the factors along `Homeomorph.prodComm`.
  have hswap : ContinuousMap.prodSwap = (Homeomorph.prodComm Y X).toContinuousMap :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [cubicalChainSumPairing_lof_lof, cubicalChainSumReverse_lof, cubicalChainSumReverse_lof,
    cubicalChainSumReverse_lof, cubicalChainSumPairing_lof_lof, ← map_reverse,
    reverse_crossProduct, map_smul, map_map, hswap, map_cast, map_smul, cubicalChainLof_cast]
  -- The sign: `(-1) ^ (p * q)` in `R` is `(-p * -q).negOnePow`.
  simp [Units.smul_def, ← Int.cast_smul_eq_zsmul R, Int.natAbs_mul]

/-- **Reversing a pairing with the reversal signs.** For `a` of cohomological degree `j - i + c`
and `b` of cohomological degree `k - j + e`, the reversal of the pairing `f_* (a × b)` with the
sign `(-1) ^ ((i - k) choose 2)` is the pairing of the reversals of `b` and `a` with the signs
`(-1) ^ ((j - k) choose 2)` and `(-1) ^ ((i - j) choose 2)`, up to
`(-1) ^ (c e + c (j - k) + e (i - j))`. Since
`(u + v choose 2) = (u choose 2) + (v choose 2) + u v`, the reversal signs absorb the Koszul sign of
`cubicalChainSumReverse_cubicalChainSumPairing`, up to the degree offsets `c` and `e`. -/
private theorem negOnePow_smul_cubicalChainSumReverse_cubicalChainSumPairing (f : C(X × Y, Z))
    {i j k c e : ℤ} {a : normalizedCubicalChainAlgebra X R}
    {b : normalizedCubicalChainAlgebra Y R} (ha : a ∈ cubicalChainGrading X R (j - i + c))
    (hb : b ∈ cubicalChainGrading Y R (k - j + e)) :
    (quadraticExponent (i - k)).negOnePow •
        cubicalChainSumReverse Z R (cubicalChainSumPairing R f a b) =
      (c * e + c * (j - k) + e * (i - j)).negOnePow •
        cubicalChainSumPairing R (f.comp ContinuousMap.prodSwap)
          ((quadraticExponent (j - k)).negOnePow • cubicalChainSumReverse Y R b)
          ((quadraticExponent (i - j)).negOnePow • cubicalChainSumReverse X R a) := by
  rw [cubicalChainSumReverse_cubicalChainSumPairing f ha hb]
  simp only [map_zsmul_unit, LinearMap.smul_apply, smul_smul]
  congr 1
  rw [show i - k = (i - j) + (j - k) by ring, quadraticExponent_add]
  simp only [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨(i - j) * (j - k) - e * (i - j) - c * (j - k), by ring⟩

end Pairing

/-! ### The reversed twisting chain system -/

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {R : Type*}
  [CommRing R]

namespace TwistingChainSystem

/-- **The reversed twisting chain system.** For a twisting chain system `S` on the spaces `M x y`
with the composition maps `ι`, graded by `ind`, the chains
`-(-1) ^ ((ind x - ind y) choose 2) • reverse (s x y)` of the spaces `M x y`, indexed by `(y, x)`,
form a twisting chain system for the grading `-ind` and the composition maps
`(v, u) ↦ ι x z y (u, v)`. For the compactified trajectory spaces of a Morse function `f`, these
are the trajectory spaces of `-f`. -/
def reverse (S : TwistingChainSystem ind ι R) :
    TwistingChainSystem (M := fun y x ↦ M x y) (fun x ↦ -ind x)
      (fun y z x ↦ (ι x z y).comp ContinuousMap.prodSwap) R where
  chain y x := -((quadraticExponent (ind x - ind y)).negOnePow •
    cubicalChainSumReverse (M x y) R (S.chain x y))
  mem_graded y x := by
    refine neg_mem (Submodule.smul_of_tower_mem _ _ (cubicalChainSumReverse_mem ?_))
    convert S.mem_graded x y using 2
    ring
  twisting y x := by
    -- Expand the left side by the twisting equation of `s x y`, read through the reversal.
    rw [map_neg, map_zsmul_unit, cubicalChainDifferential_cubicalChainSumReverse, S.twisting,
      twistingChainSum_def, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
      twistingChainSum_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    -- Both summands through `z` are signs times the reversed pairing; compare the signs.
    rw [map_zsmul_unit, smul_comm, negOnePow_smul_cubicalChainSumReverse_cubicalChainSumPairing
      (ι x z y) (S.mem_graded x z) (S.mem_graded z y)]
    simp only [map_neg, LinearMap.neg_apply, neg_neg, smul_smul]
    rw [← Units.neg_smul]
    congr 1
    -- The remaining signs have linear exponents of the same parity.
    simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_iff, Int.even_iff]
    omega

/-- The chains of the reversed chain system. -/
@[simp]
theorem reverse_chain (S : TwistingChainSystem ind ι R) (y x : P) :
    S.reverse.chain y x = -((quadraticExponent (ind x - ind y)).negOnePow •
      cubicalChainSumReverse (M x y) R (S.chain x y)) :=
  (rfl)

/-- **The `0`-chains of the reversed system** at a pair of consecutive indices are those of `S` with
the opposite sign: a `0`-cube is its own reversal, and the sign `-(-1) ^ (1 choose 2)` is `-1`. -/
theorem reverse_chain_zero (S : TwistingChainSystem ind ι R) {x y : P} (hxy : ind x = ind y + 1) :
    S.reverse.chain y x 0 = -S.chain x y 0 := by
  -- `DirectSum` has no `neg_apply` lemma: the component of `-a` is computed by the linear
  -- projection `DirectSum.component`.
  rw [reverse_chain, hxy, add_sub_cancel_left, quadraticExponent_one, Int.negOnePow_zero, one_smul,
    DirectSum.apply_eq_component R, map_neg, ← DirectSum.apply_eq_component,
    cubicalChainSumReverse_apply, NormalizedCubicalChain.reverse_zero, LinearMap.id_apply]

/-- **Reversing twice gives back the chains**: the two signs and the two reversals cancel. -/
theorem reverse_reverse_chain (S : TwistingChainSystem ind ι R) (x y : P) :
    S.reverse.reverse.chain x y = S.chain x y := by
  rw [reverse_chain, reverse_chain, show -ind y - -ind x = ind x - ind y by ring]
  simp [smul_smul]

variable {G G' : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [Monoid G']
  [TopologicalSpace G'] [ContinuousMul G'] {q : ∀ x y, C(M x y, G)}

/-- **The twisting cocycle of the reversed chain system is the transposed cocycle.** Let
`q x y : M x y → G` be evaluation maps into a topological monoid, multiplicative along the
composition maps, and `φ : G → G'` a continuous anti-homomorphism. The evaluations `φ ∘ q x y` of
the reversed spaces are multiplicative along the reversed composition maps, and the twisting
cocycle of the reversed system for them is the transpose of the twisting cocycle of `S`, carried
from the graded opposite of `C^□_*(G; R)` to `C^□_*(G'; R)` by `φ`. -/
theorem twistingCocycle_reverse (S : TwistingChainSystem ind ι R)
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v)
    (φ : G →ₜ* G'ᵐᵒᵖ) :
    S.reverse.twistingCocycle (fun y x ↦ φ.unopContinuousMap.comp (q x y))
        (fun y z x v u ↦ by simp [hq, MulOpposite.unop_mul]) =
      (TwistingCocycle.transpose (G := cubicalChainInternalGrading G R)
        (S.twistingCocycle q hq)).map (cubicalChainOpReverseDGAlgHom R φ) := by
  refine TwistingCocycle.ext fun y x ↦ ?_
  simp only [twistingCocycle_m, TwistingCocycle.map_m, TwistingCocycle.transpose_m,
    reverse_chain, map_neg, map_zsmul_unit, cubicalChainOpReverseDGAlgHom_op,
    unop_cubicalChainReverseDGAlgHom, cubicalChainSumMap_comp, LinearMap.comp_apply,
    cubicalChainSumMap_cubicalChainSumReverse]

end TwistingChainSystem

/-! ### Represented classes -/

section Representing

universe u

variable {R : Type u} [CommRing R]

/-- **The classes represented by a reversed twisting chain system.** If the chain of `S` from `x`
to `y` represents the class `μ` of the relative homology of `(M x y, A)`, then the chain of the
reversed system from `y` to `x`, a chain of the same space, represents `-(-1) ^ (k choose 2) • μ`
with `k = ind x - ind y`, the sign of `TauCeti.TwistingChainSystem.reverse`. -/
theorem TwistingChainSystem.isRepresentingChain_reverse_chain {M : P → P → TopCat.{u}}
    {ι : ∀ x y z, C(M x y × M y z, M x z)} (S : TwistingChainSystem ind ι R) {x y : P}
    {A : Set (M x y)} {n : ℕ} {μ : ((TopPair.ofSubset A).cubicalChainComplex R).homology n}
    (h : IsRepresentingChain (S.chain x y) μ) :
    IsRepresentingChain (S.reverse.chain y x)
      (-((quadraticExponent (ind x - ind y)).negOnePow • μ)) := by
  rw [reverse_chain, Units.smul_def, Units.smul_def, ← neg_smul, ← neg_smul,
    ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R]
  exact h.cubicalChainSumReverse.smul _

end Representing

/-! ### Reversed continuation and parametrized chain systems -/

variable {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type*}
  [∀ x y, TopologicalSpace (M' x y)] {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
  {S : TwistingChainSystem ind ι R} {S' : TwistingChainSystem indQ ι' R}

namespace ContinuationChainSystem

variable {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)]
  {κ : ∀ x y z, C(M x y × N y z, N x z)} {κ' : ∀ x y z, C(N x y × M' y z, N x z)}

/-- **The reversed continuation chain system.** For a continuation chain system `T` from `S` to
`S'` on the spaces `N x y`, the chains `(-1) ^ ((ind x - indQ y) choose 2) • reverse (ν x y)` of
the spaces `N x y`, indexed by `(y, x)`, form a continuation chain system from the reversed system
of `S'` to the reversed system of `S`, for the composition maps `(v, u) ↦ κ' x w y (u, v)` and
`(u, v) ↦ κ x w y (v, u)`. For the continuation trajectory spaces of a homotopy from `f₀` to `f₁`,
these are the continuation trajectory spaces of the reversed homotopy from `-f₁` to `-f₀`. -/
def reverse (T : ContinuationChainSystem κ κ' S S') :
    ContinuationChainSystem (N := fun y x ↦ N x y)
      (fun y w x ↦ (κ' x w y).comp ContinuousMap.prodSwap)
      (fun y w x ↦ (κ x w y).comp ContinuousMap.prodSwap) S'.reverse S.reverse where
  chain y x := (quadraticExponent (ind x - indQ y)).negOnePow •
    cubicalChainSumReverse (N x y) R (T.chain x y)
  mem_graded y x := by
    refine Submodule.smul_of_tower_mem _ _ (cubicalChainSumReverse_mem ?_)
    convert T.mem_graded x y using 2
    ring
  continuation y x := by
    -- Expand the left side by the continuation equation of `ν x y`, read through the reversal.
    rw [map_zsmul_unit, cubicalChainDifferential_cubicalChainSumReverse, T.continuation,
      continuationChainSum_def, continuationChainSum_def, map_add, smul_add]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_) <;>
      simp only [map_sum, Finset.smul_sum] <;> refine Finset.sum_congr rfl fun z _ ↦ ?_
    · -- The summand through `z : Q`, from `κ'_* (ν x z × s' z y)`.
      rw [map_zsmul_unit, smul_comm, negOnePow_smul_cubicalChainSumReverse_cubicalChainSumPairing
        (κ' x z y) (c := 0) (by rw [add_zero]; exact T.mem_graded x z) (S'.mem_graded z y)]
      simp only [TwistingChainSystem.reverse_chain, map_neg, LinearMap.neg_apply, smul_smul,
        ← Int.negOnePow_add]
      -- The remaining sign is `-1`.
      rw [Int.negOnePow_odd _ (by rw [Int.odd_iff]; omega), Units.neg_smul, one_smul]
    · -- The summand through `z : P`, from `κ_* (s x z × ν z y)`.
      rw [negOnePow_smul_cubicalChainSumReverse_cubicalChainSumPairing (κ x z y) (e := 0)
        (S.mem_graded x z) (by rw [add_zero]; exact T.mem_graded z y)]
      simp only [TwistingChainSystem.reverse_chain, map_neg, smul_neg]
      rw [← Units.neg_smul]
      congr 1
      -- The remaining signs have linear exponents of the same parity.
      simp only [← Int.negOnePow_succ, Int.negOnePow_eq_iff, Int.even_iff]
      omega

/-- The chains of the reversed continuation chain system. -/
@[simp]
theorem reverse_chain (T : ContinuationChainSystem κ κ' S S') (y : Q) (x : P) :
    T.reverse.chain y x = (quadraticExponent (ind x - indQ y)).negOnePow •
      cubicalChainSumReverse (N x y) R (T.chain x y) :=
  (rfl)

/-- **Reversing a continuation chain system twice gives back the chains**: the two signs and the
two reversals cancel. -/
theorem reverse_reverse_chain (T : ContinuationChainSystem κ κ' S S') (x : P) (y : Q) :
    T.reverse.reverse.chain x y = T.chain x y := by
  rw [reverse_chain, reverse_chain, show -indQ y - -ind x = ind x - indQ y by ring]
  simp [smul_smul]

variable {G G' : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [Monoid G']
  [TopologicalSpace G'] [ContinuousMul G'] {q : ∀ x y, C(M x y, G)} {q' : ∀ x y, C(M' x y, G)}
  {r : ∀ x y, C(N x y, G)}

/-- **The continuation cocycle of the reversed continuation chain system is the transposed
cocycle.** Let `q`, `q'` and `r` be evaluation maps into a topological monoid, multiplicative for
all the composition maps, and `φ : G → G'` a continuous anti-homomorphism. The evaluations
`φ ∘ q`, `φ ∘ q'` and `φ ∘ r` of the reversed spaces are multiplicative for the reversed
composition maps, and the entries of the continuation cocycle of the reversed continuation chain
system for them are those of the transpose of the continuation cocycle of `T`, carried from the
graded opposite of `C^□_*(G; R)` to `C^□_*(G'; R)` by `φ`. Its source and target are the twisting
cocycles of the reversed systems of `S'` and `S`, which are the transposed cocycles read through
`φ` by `TauCeti.TwistingChainSystem.twistingCocycle_reverse`. -/
theorem continuationCocycle_reverse_ν (T : ContinuationChainSystem κ κ' S S')
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v)
    (hq' : ∀ x z y (u : M' x z) (v : M' z y), q' x y (ι' x z y (u, v)) = q' x z u * q' z y v)
    (hκ : ∀ x z y (u : M x z) (v : N z y), r x y (κ x z y (u, v)) = q x z u * r z y v)
    (hκ' : ∀ x z y (u : N x z) (v : M' z y), r x y (κ' x z y (u, v)) = r x z u * q' z y v)
    (φ : G →ₜ* G'ᵐᵒᵖ) (y : Q) (x : P) :
    (T.reverse.continuationCocycle (q := fun y z ↦ φ.unopContinuousMap.comp (q' z y))
        (q' := fun w x ↦ φ.unopContinuousMap.comp (q x w))
        (fun y x ↦ φ.unopContinuousMap.comp (r x y))
        (fun y z x v u ↦ by simp [hq', MulOpposite.unop_mul])
        (fun w z x v u ↦ by simp [hq, MulOpposite.unop_mul])
        (fun y w x v u ↦ by simp [hκ', MulOpposite.unop_mul])
        (fun y w x u v ↦ by simp [hκ, MulOpposite.unop_mul])).ν y x =
      ((ContinuationCocycle.transpose (G := cubicalChainInternalGrading G R)
        (T.continuationCocycle r hq hq' hκ hκ')).map
          (cubicalChainOpReverseDGAlgHom R φ)).ν y x := by
  simp only [continuationCocycle_ν, ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν,
    reverse_chain, map_zsmul_unit, cubicalChainOpReverseDGAlgHom_op,
    unop_cubicalChainReverseDGAlgHom, cubicalChainSumMap_comp, LinearMap.comp_apply,
    cubicalChainSumMap_cubicalChainSumReverse]

end ContinuationChainSystem

namespace ParametrizedChainSystem

variable {N₀ N₁ H : P → Q → Type*} [∀ x y, TopologicalSpace (N₀ x y)]
  [∀ x y, TopologicalSpace (N₁ x y)] [∀ x y, TopologicalSpace (H x y)]
  {κ₀ : ∀ x y z, C(M x y × N₀ y z, N₀ x z)} {κ₀' : ∀ x y z, C(N₀ x y × M' y z, N₀ x z)}
  {κ₁ : ∀ x y z, C(M x y × N₁ y z, N₁ x z)} {κ₁' : ∀ x y z, C(N₁ x y × M' y z, N₁ x z)}
  {κH : ∀ x y z, C(M x y × H y z, H x z)} {κH' : ∀ x y z, C(H x y × M' y z, H x z)}
  {j₀ : ∀ x y, C(N₀ x y, H x y)} {j₁ : ∀ x y, C(N₁ x y, H x y)}
  {T₀ : ContinuationChainSystem κ₀ κ₀' S S'} {T₁ : ContinuationChainSystem κ₁ κ₁' S S'}

/-- **The reversed parametrized chain system.** For a parametrized chain system `η` between the
continuation chain systems `T₀` and `T₁` on the spaces `H x y`, the chains
`(-1) ^ ((ind x - indQ y) choose 2) • reverse (h x y)` of the spaces `H x y`, indexed by `(y, x)`,
form a parametrized chain system between the reversed continuation chain systems of `T₀` and
`T₁`, for the reversed composition maps and the same inclusions `j₀` and `j₁`. For the trajectory
spaces of a one-parameter family of homotopies, these are the trajectory spaces of the reversed
family of reversed homotopies. -/
def reverse (η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁) :
    ParametrizedChainSystem (H := fun y x ↦ H x y)
      (fun y w x ↦ (κH' x w y).comp ContinuousMap.prodSwap)
      (fun y w x ↦ (κH x w y).comp ContinuousMap.prodSwap) (fun y x ↦ j₀ x y) (fun y x ↦ j₁ x y)
      T₀.reverse T₁.reverse where
  chain y x := (quadraticExponent (ind x - indQ y)).negOnePow •
    cubicalChainSumReverse (H x y) R (η.chain x y)
  mem_graded y x := by
    refine Submodule.smul_of_tower_mem _ _ (cubicalChainSumReverse_mem ?_)
    convert η.mem_graded x y using 2
    ring
  parametrized y x := by
    -- Expand the left side by the parametrized equation of `h x y`, read through the reversal.
    rw [map_zsmul_unit, cubicalChainDifferential_cubicalChainSumReverse, η.parametrized,
      parametrizedChainSum_def, parametrizedChainSum_def]
    simp only [map_add, map_sub, smul_add, smul_sub]
    refine (add_right_comm _ _ _).trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
    · -- The difference of the reversed continuation chains matches on the nose.
      simp only [ContinuationChainSystem.reverse_chain, map_zsmul_unit,
        cubicalChainSumMap_cubicalChainSumReverse]
    all_goals simp only [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    · -- The summand through `z : Q`, from `κH'_* (h x z × s' z y)`.
      rw [map_zsmul_unit, smul_comm, negOnePow_smul_cubicalChainSumReverse_cubicalChainSumPairing
        (κH' x z y) (η.mem_graded x z) (S'.mem_graded z y)]
      simp only [TwistingChainSystem.reverse_chain, map_neg, LinearMap.neg_apply, smul_neg,
        smul_smul]
      rw [← Units.neg_smul]
      congr 1
      -- The remaining signs have linear exponents of the same parity.
      simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_iff, Int.even_iff]
      omega
    · -- The summand through `z : P`, from `κH_* (s x z × h z y)`.
      rw [map_zsmul_unit, smul_comm, negOnePow_smul_cubicalChainSumReverse_cubicalChainSumPairing
        (κH x z y) (S.mem_graded x z) (η.mem_graded z y)]
      simp only [TwistingChainSystem.reverse_chain, map_neg, smul_neg, smul_smul]
      rw [← Units.neg_smul]
      congr 1
      -- The remaining signs have linear exponents of the same parity.
      simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_iff, Int.even_iff]
      omega

/-- The chains of the reversed parametrized chain system. -/
@[simp]
theorem reverse_chain (η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁) (y : Q) (x : P) :
    η.reverse.chain y x = (quadraticExponent (ind x - indQ y)).negOnePow •
      cubicalChainSumReverse (H x y) R (η.chain x y) :=
  (rfl)

/-- **Reversing a parametrized chain system twice gives back the chains**: the two signs and the
two reversals cancel. -/
theorem reverse_reverse_chain (η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁) (x : P) (y : Q) :
    η.reverse.reverse.chain x y = η.chain x y := by
  rw [reverse_chain, reverse_chain, show -indQ y - -ind x = ind x - indQ y by ring]
  simp [smul_smul]

variable {G G' : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [Monoid G']
  [TopologicalSpace G'] [ContinuousMul G'] {q : ∀ x y, C(M x y, G)} {q' : ∀ x y, C(M' x y, G)}
  {r₀ : ∀ x y, C(N₀ x y, G)} {r₁ : ∀ x y, C(N₁ x y, G)} {rH : ∀ x y, C(H x y, G)}

/-- **The parametrized cocycle of the reversed parametrized chain system is the transposed
cocycle.** Let `q`, `q'`, `r₀`, `r₁` and `rH` be evaluation maps into a topological monoid,
multiplicative for all the composition maps and compatible with the inclusions, and `φ : G → G'` a
continuous anti-homomorphism. The entries of the parametrized cocycle of the reversed parametrized
chain system for the evaluations `φ ∘ q'`, `φ ∘ q`, `φ ∘ r₀`, `φ ∘ r₁` and `φ ∘ rH` are those of
the transpose of the parametrized cocycle of `η`, carried from the graded opposite of
`C^□_*(G; R)` to `C^□_*(G'; R)` by `φ`. The continuation cocycles it joins are those of
`TauCeti.ContinuationChainSystem.continuationCocycle_reverse_ν`. -/
theorem parametrizedCocycle_reverse_h (η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁)
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v)
    (hq' : ∀ x z y (u : M' x z) (v : M' z y), q' x y (ι' x z y (u, v)) = q' x z u * q' z y v)
    (hκ₀ : ∀ x z y (u : M x z) (v : N₀ z y), r₀ x y (κ₀ x z y (u, v)) = q x z u * r₀ z y v)
    (hκ₀' : ∀ x z y (u : N₀ x z) (v : M' z y), r₀ x y (κ₀' x z y (u, v)) = r₀ x z u * q' z y v)
    (hκ₁ : ∀ x z y (u : M x z) (v : N₁ z y), r₁ x y (κ₁ x z y (u, v)) = q x z u * r₁ z y v)
    (hκ₁' : ∀ x z y (u : N₁ x z) (v : M' z y), r₁ x y (κ₁' x z y (u, v)) = r₁ x z u * q' z y v)
    (hj₀ : ∀ x y, (rH x y).comp (j₀ x y) = r₀ x y) (hj₁ : ∀ x y, (rH x y).comp (j₁ x y) = r₁ x y)
    (hκH : ∀ x z y (u : M x z) (v : H z y), rH x y (κH x z y (u, v)) = q x z u * rH z y v)
    (hκH' : ∀ x z y (u : H x z) (v : M' z y), rH x y (κH' x z y (u, v)) = rH x z u * q' z y v)
    (φ : G →ₜ* G'ᵐᵒᵖ) (y : Q) (x : P) :
    (η.reverse.parametrizedCocycle (q := fun y z ↦ φ.unopContinuousMap.comp (q' z y))
        (q' := fun w x ↦ φ.unopContinuousMap.comp (q x w))
        (r₀ := fun y x ↦ φ.unopContinuousMap.comp (r₀ x y))
        (r₁ := fun y x ↦ φ.unopContinuousMap.comp (r₁ x y))
        (fun y x ↦ φ.unopContinuousMap.comp (rH x y))
        (fun y z x v u ↦ by simp [hq', MulOpposite.unop_mul])
        (fun w z x v u ↦ by simp [hq, MulOpposite.unop_mul])
        (fun y w x v u ↦ by simp [hκ₀', MulOpposite.unop_mul])
        (fun y w x u v ↦ by simp [hκ₀, MulOpposite.unop_mul])
        (fun y w x v u ↦ by simp [hκ₁', MulOpposite.unop_mul])
        (fun y w x u v ↦ by simp [hκ₁, MulOpposite.unop_mul])
        (fun y x ↦ by rw [ContinuousMap.comp_assoc, hj₀])
        (fun y x ↦ by rw [ContinuousMap.comp_assoc, hj₁])
        (fun y w x v u ↦ by simp [hκH', MulOpposite.unop_mul])
        (fun y w x u v ↦ by simp [hκH, MulOpposite.unop_mul])).h y x =
      ((ParametrizedCocycle.transpose (G := cubicalChainInternalGrading G R)
        (η.parametrizedCocycle rH hq hq' hκ₀ hκ₀' hκ₁ hκ₁' hj₀ hj₁ hκH hκH')).map
          (cubicalChainOpReverseDGAlgHom R φ)).h y x := by
  simp only [parametrizedCocycle_h, ParametrizedCocycle.map_h, ParametrizedCocycle.transpose_h,
    reverse_chain, map_zsmul_unit, cubicalChainOpReverseDGAlgHom_op,
    unop_cubicalChainReverseDGAlgHom, cubicalChainSumMap_comp, LinearMap.comp_apply,
    cubicalChainSumMap_cubicalChainSumReverse]

end ParametrizedChainSystem

end TauCeti
