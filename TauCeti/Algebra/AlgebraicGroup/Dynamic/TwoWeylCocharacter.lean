/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
public import TauCeti.Algebra.Lie.Filtration.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth

/-!
# Dynamic subgroups of the cocharacter `2ρ^∨`

Let `P` be a root datum with character lattice `M` and a base `b`, and let
`π : H →ₐc[R] R[Multiplicative M]` present a homomorphism `T → G = Spec H` from the split torus
`T = D(M)` with character lattice `M`, for instance a chosen split maximal torus. Through `π`, the
sum of the positive coroots `RootPairing.twoWeylCocharacter P b` becomes the cocharacter
`λ = 2ρ^∨` of `G`.

Its adjoint weights are read off from the `T`-weights, `⟨α, 2ρ^∨⟩ = 2 ht(α)` on the roots: the
root space `𝔤_α` has weight `2 ht(α)` for `2ρ^∨`, so `Ad(2ρ^∨(u))` multiplies a root vector of `α`
by `u ^ (2 ht(α))`. In particular the root space of every positive root lies in the Lie algebra of
the dynamic unipotent subgroup `U_G(λ)`, with no further hypothesis. If moreover every nontrivial
`T`-weight of the adjoint representation is a root of `P`, as for the diagonal torus of `GL_n` with
its diagonal root datum, then `2ρ^∨` grades the Lie algebra by twice the height, and the three
dynamic Lie algebras are determined by the base:

```text
Lie U_G(2ρ^∨) = ⊕_{α > 0} 𝔤_α,   Lie Z_G(2ρ^∨) = 𝔤_0,   Lie P_G(2ρ^∨) = 𝔤_0 ⊕ ⊕_{α > 0} 𝔤_α.
```

Here `𝔤_0` is the trivial weight space, the weight space `Derivation.adjointWeightSpace π 1` of the
trivial character. These are statements about Lie algebras only. None of them needs a field,
smoothness or reductivity. The second one holds for every cocharacter that pairs to a nonzero
integer with every root
(`BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule_of_pairing_ne_zero`). For a
smooth connected group `G` over a field, it gives an equality of groups: the centralizer of `2ρ^∨`
is the centralizer of `T`.

For a split maximal torus `T` the closed subgroup `P_G(2ρ^∨)` is called
`TauCeti.SplitMaximalTorus.borelOfBase`. This file shows only that it contains `T` and commutes with
base change. It is a Borel subgroup if `G` is reductive and has a system of root groups
(`TauCeti.SplitMaximalTorus.RootGroups.isBorelOver_borelOfBase`).

## Main declarations

* `BialgHom.adjointWeightSpace_root_le_adjointWeightSpace_cocharacter_twoWeylCocharacter`: the root
  space `𝔤_α` has weight `2 ht(α)` for `2ρ^∨`.
* `BialgHom.adjointWeightSpace_cocharacter_twoWeylCocharacter`: the weight spaces of `2ρ^∨` are
  sums of root spaces of a fixed height.
* `BialgHom.map_adjointWeightSpace_root_le_lieSubalgebra_unipotent_twoWeylCocharacter`: a
  positive root space lies in `Lie U_G(2ρ^∨)`.
* `BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_twoWeylCocharacter_toSubmodule`:
  `Lie U_G(2ρ^∨)` is the sum of the positive root spaces.
* `BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_twoWeylCocharacter_toSubmodule`:
  `Lie P_G(2ρ^∨)` is the trivial weight space plus the positive root spaces.
* `BialgHom.leviDefiningHopfIdeal_cocharacter_twoWeylCocharacter_eq_centralizerHopfIdeal`: the
  centralizer of `2ρ^∨` in a smooth connected group over a field is the centralizer of `T`.
* `BialgHom.adjointWeightSpace_eq_bot_of_nontrivialAdjointWeights_subset_of_odd_pairing` and
  `BialgHom.adjointWeightSpace_eq_bot_of_rootSpan_eq_top_of_odd_pairing`: odd weights
  of `2ρ^∨` do not occur when all nontrivial adjoint weights are roots, nor when the roots span the
  character lattice. The variants ending in `of_pairing_eq_neg_one` are for the weight `-1`.
* `BialgHom.comap_lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_twoWeylCocharacter`: over
  a domain of characteristic zero, if the roots span the character lattice, `Lie U_G(2ρ^∨)` is layer
  `2` of the filtration by the eigenvalues of `ad 2ρ^∨`.
* `TauCeti.SplitMaximalTorus.borelOfBase`: the closed subgroup `P_G(2ρ^∨)` for a split maximal torus
  and a base.
* `TauCeti.SplitMaximalTorus.baseChangeHopfIdeal_borelOfBase`: it commutes with base change.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 21.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open RootPairing TauCeti

namespace BialgHom

universe u v w x

section Tangent

variable {R : Type u} {H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative M))
  [Finite ι] {P : RootDatum ι M N} (b : P.Base)

/-- **The cocharacter `2ρ^∨` acts on a root space with weight twice the height of the root.** The
root space `𝔤_α` lies in the weight space of `2ρ^∨` of weight `2 ht(α)`; on points, `Ad(2ρ^∨(u))`
multiplies a root vector of `α` by `u ^ (2 ht(α))`. -/
theorem adjointWeightSpace_root_le_adjointWeightSpace_cocharacter_twoWeylCocharacter (i : ι) :
    Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i)) ≤
      Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          (π.cocharacter (P.twoWeylCocharacter b)))
        (Multiplicative.ofAdd (2 * b.height i)) := by
  rw [adjointWeightSpace_cocharacter]
  exact le_iSup₂_of_le
    (f := fun χ (_ : DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) =
      2 * b.height i) ↦ Derivation.adjointWeightSpace π χ) _
    (P.pairing_ofAdd_root_twoWeylCocharacter b i) le_rfl

/-- **A positive root space lies in the Lie algebra of the dynamic unipotent subgroup of
`2ρ^∨`.** The root `α` pairs to `2 ht(α) > 0` with `2ρ^∨`. -/
theorem map_adjointWeightSpace_root_le_lieSubalgebra_unipotent_twoWeylCocharacter {i : ι}
    (hi : i ∈ posRoots P b) :
    (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap ≤
      ((π.cocharacter (P.twoWeylCocharacter b)).unipotentDefiningHopfIdeal.lieSubalgebra
        (B := R)).toSubmodule := by
  rw [lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule]
  exact Submodule.map_mono (le_iSup₂_of_le
    (f := fun χ (_ : 0 < DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b)) ↦
      Derivation.adjointWeightSpace π χ) _
    (P.pairing_ofAdd_root_twoWeylCocharacter_pos b hi) le_rfl)

variable {π}
variable (hroots : Derivation.nontrivialAdjointWeights π ⊆
  Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
include hroots

/-- **The cocharacter `2ρ^∨` grades the Lie algebra by twice the height**, when every nontrivial
adjoint weight is a root: its weight space of weight `n` is the sum of the root spaces of the roots
`i` with `2 * b.height i = n`, together with the trivial weight space when `n = 0`. In particular
it vanishes for odd `n`. -/
theorem adjointWeightSpace_cocharacter_twoWeylCocharacter (n : ℤ) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          (π.cocharacter (P.twoWeylCocharacter b)))
        (Multiplicative.ofAdd n) =
      (⨆ _ : n = 0, Derivation.adjointWeightSpace π 1) ⊔
        ⨆ (i) (_ : 2 * b.height i = n),
          Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i)) := by
  rw [adjointWeightSpace_cocharacter, Derivation.iSup_adjointWeightSpace_eq_sup_iSup π hroots,
    DiagonalizableGroup.pairing_one_left]
  simp_rw [P.pairing_ofAdd_root_twoWeylCocharacter b, eq_comm (a := (0 : ℤ))]

/-- **The Lie algebra of the dynamic unipotent subgroup of `2ρ^∨` is the sum of the positive root
spaces**, when every nontrivial adjoint weight is a root. -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_twoWeylCocharacter_toSubmodule :
    ((π.cocharacter (P.twoWeylCocharacter b)).unipotentDefiningHopfIdeal.lieSubalgebra
        (B := R)).toSubmodule =
      (⨆ i ∈ posRoots P b, Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  rw [lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule,
    Derivation.iSup_adjointWeightSpace_eq_sup_iSup π hroots, DiagonalizableGroup.pairing_one_left]
  simp_rw [P.pairing_ofAdd_root_twoWeylCocharacter_pos_iff b, lt_irrefl, iSup_false,
    bot_sup_eq]

/-- **The Lie algebra of the dynamic parabolic subgroup of `2ρ^∨` is the trivial weight space plus
the positive root spaces**, when every nontrivial adjoint weight is a root. -/
theorem lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_twoWeylCocharacter_toSubmodule :
    ((Cocharacter.parabolicDefiningHopfIdeal
        (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := R)).toSubmodule =
      (Derivation.adjointWeightSpace π 1 ⊔
        ⨆ i ∈ posRoots P b, Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  rw [lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule,
    Derivation.iSup_adjointWeightSpace_eq_sup_iSup π hroots, DiagonalizableGroup.pairing_one_left]
  simp_rw [P.pairing_ofAdd_root_twoWeylCocharacter_nonneg_iff b, le_refl, iSup_true]

end Tangent

/-! ### The odd weights of `2ρ^∨` -/

section OddWeight

variable {R : Type u} {H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative M))
  [Finite ι] {P : RootDatum ι M N} (b : P.Base)

variable {π b} in
/-- If every nontrivial adjoint weight is a root, then the weight space of a character whose
pairing with `2ρ^∨` is odd vanishes: roots pair evenly with `2ρ^∨`. -/
theorem adjointWeightSpace_eq_bot_of_nontrivialAdjointWeights_subset_of_odd_pairing
    (hroots : Derivation.nontrivialAdjointWeights π ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i)) {χ : Multiplicative M}
    (hχ : Odd (DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b))) :
    Derivation.adjointWeightSpace π χ = ⊥ := by
  refine Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights ?_ fun h ↦ ?_
  · rintro rfl
    simp at hχ
  · obtain ⟨i, rfl⟩ := hroots h
    rw [P.pairing_ofAdd_root_twoWeylCocharacter] at hχ
    exact Int.not_odd_iff_even.mpr (even_two_mul _) hχ

variable {π b} in
/-- If every nontrivial adjoint weight is a root, then no adjoint weight pairs to `-1` with
`2ρ^∨`. -/
theorem adjointWeightSpace_eq_bot_of_nontrivialAdjointWeights_subset_of_pairing_eq_neg_one
    (hroots : Derivation.nontrivialAdjointWeights π ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i)) (χ : Multiplicative M)
    (hχ : DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1) :
    Derivation.adjointWeightSpace π χ = ⊥ :=
  adjointWeightSpace_eq_bot_of_nontrivialAdjointWeights_subset_of_odd_pairing hroots
    (hχ ▸ odd_neg_one)

variable {b} in
/-- If the roots span the character lattice, then the weight space of a character whose pairing
with `2ρ^∨` is odd vanishes: there is no such character, because `2ρ^∨` pairs evenly with the root
lattice. -/
theorem adjointWeightSpace_eq_bot_of_rootSpan_eq_top_of_odd_pairing
    (hspan : P.rootSpan ℤ = ⊤) {χ : Multiplicative M}
    (hχ : Odd (DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b))) :
    Derivation.adjointWeightSpace π χ = ⊥ := by
  have h := P.even_pairing_ofAdd_twoWeylCocharacter_of_mem_rootSpan b
    (hspan ▸ Submodule.mem_top (x := χ.toAdd))
  rw [ofAdd_toAdd] at h
  exact absurd h (Int.not_even_iff_odd.mpr hχ)

variable {b} in
/-- If the roots span the character lattice, then no adjoint weight pairs to `-1` with `2ρ^∨`. -/
theorem adjointWeightSpace_eq_bot_of_rootSpan_eq_top_of_pairing_eq_neg_one
    (hspan : P.rootSpan ℤ = ⊤) (χ : Multiplicative M)
    (hχ : DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1) :
    Derivation.adjointWeightSpace π χ = ⊥ :=
  π.adjointWeightSpace_eq_bot_of_rootSpan_eq_top_of_odd_pairing hspan (hχ ▸ odd_neg_one)

/-- **The Lie algebra of the dynamic unipotent subgroup of `2ρ^∨` in terms of eigenvalues**: over a
domain of characteristic zero, if the roots span the character lattice, then it is the sum of the
eigenspaces of `ad 2ρ^∨` at the integers `≥ 2`. The eigenvalue `1` does not occur, because `2ρ^∨`
pairs evenly with all characters. -/
theorem comap_lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_twoWeylCocharacter
    [IsDomain R] [CharZero R] (hspan : P.rootSpan ℤ = ⊤) :
    ((π.cocharacter (P.twoWeylCocharacter b)).unipotentDefiningHopfIdeal.lieSubalgebra
        (B := R)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap =
        (LieFiltration.ofEigenspaceAd R ((Derivation.cotangentDualLieEquiv (R := R) (H := H)).symm
          (derivationComp (B := R) (π.cocharacter (P.twoWeylCocharacter b))
            ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)))).layer 2 := by
  rw [lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule,
    Submodule.comap_map_eq_of_injective (LinearEquiv.injective _),
    LieFiltration.ofEigenspaceAd_layer]
  simp only [← adjointWeightSpace_cocharacter_eq_eigenspace]
  refine le_antisymm (iSup₂_le fun n hn ↦ ?_)
    (iSup₂_le fun n hn ↦ le_iSup₂_of_le n (by omega) le_rfl)
  obtain rfl | hn := (Int.add_one_le_of_lt hn).eq_or_lt
  · rw [adjointWeightSpace_cocharacter]
    refine iSup₂_le fun χ hχ ↦ ?_
    rw [π.adjointWeightSpace_eq_bot_of_rootSpan_eq_top_of_odd_pairing (b := b) hspan
      (by rw [hχ]; decide)]
    exact bot_le
  · exact le_iSup₂_of_le n (by omega) le_rfl

end OddWeight

/-! ### The centralizer of `2ρ^∨` -/

section Centralizer

variable {k H M : Type u} {ι : Type v} {N : Type x} [Field k] [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup M]
  [AddCommGroup N] {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} (b : P.Base)

/-- **The centralizer of `2ρ^∨` is the centralizer of the whole torus**, for a smooth connected
group over a field all of whose nontrivial adjoint weights are roots: no root pairs to `0`
with `2ρ^∨`. -/
theorem leviDefiningHopfIdeal_cocharacter_twoWeylCocharacter_eq_centralizerHopfIdeal
    (hroots : Derivation.nontrivialAdjointWeights π ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i)) :
    Cocharacter.leviDefiningHopfIdeal (π.cocharacter (P.twoWeylCocharacter b)) =
      centralizerHopfIdeal π := by
  refine leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal fun χ hχ ↦ ?_
  obtain ⟨i, rfl⟩ := hroots hχ
  exact P.pairing_ofAdd_root_twoWeylCocharacter_ne_zero b i

end Centralizer

end BialgHom

/-! ### The closed subgroup of a base -/

namespace TauCeti.SplitMaximalTorus

open Cocharacter

universe u

variable {r : ℕ} {ι Y : Type*} [AddCommGroup Y] {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] (T : SplitMaximalTorus R H r)
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} [Finite ι] (b : P.Base)

/-- **The closed subgroup of a base.** Let `P` be a root datum on the character lattice of the split
maximal torus `T`, and let `b` be a base of `P`. This is the ideal of the dynamic parabolic subgroup
`P(2ρ^∨)`, where `2ρ^∨` is the sum of the positive coroots. If `G` is reductive and has a system of
root groups for `T` and `P`, it is a Borel subgroup
(`TauCeti.SplitMaximalTorus.RootGroups.isBorelOver_borelOfBase`), and over a nonzero ring its
positive roots are those of `b`. -/
noncomputable def borelOfBase : HopfIdeal R H :=
  parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter (P.twoWeylCocharacter b))

/-- The closed subgroup of a base is the dynamic parabolic subgroup of `2ρ^∨`. -/
theorem borelOfBase_def : T.borelOfBase b =
    parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter (P.twoWeylCocharacter b)) :=
  (rfl)

/-- The points of the closed subgroup of a base are the dynamic parabolic subgroup of `2ρ^∨`. -/
@[simp]
theorem quotientPointsSubgroup_borelOfBase {A : Type*} [CommRing A] [Algebra R A] :
    CommHopfAlgCat.quotientPointsSubgroup H (T.borelOfBase b) (.of R A) =
      parabolic A (T.coordinateMap.hom.cocharacter (P.twoWeylCocharacter b)) := by
  rw [borelOfBase_def, quotientPointsSubgroup_parabolicDefiningHopfIdeal]

/-- The closed subgroup of a base contains the torus. -/
theorem borelOfBase_le_definingIdeal : T.borelOfBase b ≤ T.definingIdeal :=
  (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal _)

/-- **The closed subgroup of a base commutes with base change.** -/
@[simp]
theorem baseChangeHopfIdeal_borelOfBase (S : Type u) [CommRing S] [Algebra R S] :
    CommHopfAlgCat.baseChangeHopfIdeal (K := S) (T.borelOfBase b) =
      (T.baseChange S).borelOfBase b := by
  rw [borelOfBase_def, borelOfBase_def, baseChangeHopfIdeal_parabolicDefiningHopfIdeal_cocharacter]

end TauCeti.SplitMaximalTorus
