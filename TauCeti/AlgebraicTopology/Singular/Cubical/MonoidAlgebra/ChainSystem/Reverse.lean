/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Transpose
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Reverse
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Reverse
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.TwistingChainSystem

/-!
# Reversed twisting chain systems and transposed cocycles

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

## Main definitions

* `TauCeti.TwistingChainSystem.reverse`: the reversed twisting chain system on the spaces
  `M x y` indexed in the opposite order.

## Main results

* `TauCeti.cubicalChainSumReverse_cubicalChainSumPairing`: the signed reversal reverses pairings
  with the Koszul sign.
* `TauCeti.TwistingChainSystem.reverse_reverse_chain`: reversing twice gives back the chains.
* `TauCeti.TwistingChainSystem.twistingCocycle_reverse`: the twisting cocycle of the reversed
  system is the transposed cocycle, read through an anti-homomorphism.
* `TauCeti.IsRepresentingChain.cubicalChainSumReverse`: the signed reversal of a chain
  representing a relative class represents the same class.
* `TauCeti.TwistingChainSystem.isRepresentingChain_reverse_chain`: a reversed chain represents the
  class of the original chain, times the sign of the reversed system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 9.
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
    rw [map_zsmul_unit, cubicalChainSumReverse_cubicalChainSumPairing (ι x z y)
      (S.mem_graded x z) (S.mem_graded z y)]
    simp only [map_zsmul_unit, LinearMap.smul_apply, smul_smul, ← Units.neg_smul]
    congr 1
    rw [show ind x - ind y = (ind x - ind z) + (ind z - ind y) by ring,
      show -ind y - -ind z = ind z - ind y by ring,
      show ind z - ind x + 1 = 1 - (ind x - ind z) by ring,
      show ind y - ind z + 1 = 1 - (ind z - ind y) by ring]
    -- With `a = ind x - ind z` and `b = ind z - ind y`, the exponents of the two sides differ by
    -- an even number.
    generalize ind x - ind z = a, ind z - ind y = b
    rw [neg_mul_neg, ← neg_one_mul, ← Int.negOnePow_one]
    simp only [← Int.negOnePow_add, quadraticExponent_add, Int.negOnePow_eq_iff]
    exact ⟨a * b - b + 1, by ring⟩

/-- The chains of the reversed chain system. -/
@[simp]
theorem reverse_chain (S : TwistingChainSystem ind ι R) (y x : P) :
    S.reverse.chain y x = -((quadraticExponent (ind x - ind y)).negOnePow •
      cubicalChainSumReverse (M x y) R (S.chain x y)) :=
  (rfl)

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

variable {k : Type u} [CommRing k]

/-- **The signed reversal of a representing chain represents the same class.** If an element `a`
of the algebra of normalized cubical chains of `X` represents the class `μ` of the relative
homology `Hₙ(X, A)`, so does its signed reversal. -/
theorem IsRepresentingChain.cubicalChainSumReverse {X : TopCat.{u}} {A : Set X} {n : ℕ}
    {a : normalizedCubicalChainAlgebra X k}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n} (ha : IsRepresentingChain a μ) :
    IsRepresentingChain (TauCeti.cubicalChainSumReverse X k a) μ := by
  obtain ⟨c, rfl, hc⟩ := (isRepresentingChain_iff _ _).1 ha
  exact (isRepresentingChain_iff _ _).2 ⟨_, (cubicalChainSumReverse_lof c).symm, hc.reverse⟩

/-- **The classes represented by a reversed twisting chain system.** If the chain of `S` from `x`
to `y` represents the class `μ` of the relative homology of `(M x y, A)`, then the chain of the
reversed system from `y` to `x`, a chain of the same space, represents `-(-1) ^ (k choose 2) • μ`
with `k = ind x - ind y`, the sign of `TauCeti.TwistingChainSystem.reverse`. -/
theorem TwistingChainSystem.isRepresentingChain_reverse_chain {M : P → P → TopCat.{u}}
    {ι : ∀ x y z, C(M x y × M y z, M x z)} (S : TwistingChainSystem ind ι k) {x y : P}
    {A : Set (M x y)} {n : ℕ} {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n}
    (h : IsRepresentingChain (S.chain x y) μ) :
    IsRepresentingChain (S.reverse.chain y x)
      (-((quadraticExponent (ind x - ind y)).negOnePow • μ)) := by
  obtain ⟨c, hc, hcμ⟩ := (isRepresentingChain_iff _ _).1 h
  refine (isRepresentingChain_iff _ _).2 ⟨-(((quadraticExponent (ind x - ind y)).negOnePow : ℤ) •
    NormalizedCubicalChain.reverse _ k n c), ?_, ?_⟩
  · rw [reverse_chain, ← hc, cubicalChainSumReverse_lof, map_neg, map_zsmul, Units.smul_def]
  · rw [Units.smul_def]
    exact (hcμ.reverse.zsmul _).neg

end Representing

end TauCeti
