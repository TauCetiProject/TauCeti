/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Standard
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Graph.Automorphism
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism.Based

/-!
# Graph–Frobenius Steinberg endomorphisms are based

Let `G` be the simply connected Chevalley group of a valid Dynkin type, `σ` a symmetry of its
diagram with graph automorphism `γ_σ` (`TauCeti.DynkinType.chevalleyGraphAut`), and `Frob_q` the
`q = p ^ k`-th power Frobenius map. The Steinberg endomorphisms of the untwisted groups and of the
twisted groups `²Aₙ`, `²Dₙ`, `³D₄` and `²E₆` are the composites `F = γ_σ ∘ Frob_q`. This file
places them in the theory of standard and based endomorphisms of
`TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Standard`.

The graph automorphism acts on the torus through the character map `(diagramAut σ)⁻¹.weightMap`,
which is injective, and sends the root subgroup `X_α` onto `X_{ρ α}`, where `ρ` is the permutation
`TauCeti.DynkinType.diagramRootPerm` of the roots induced by `σ`; since `ρ` permutes the positive
roots, `γ_σ` is based over every commutative ring. Over a perfect ring of characteristic `p` the
Frobenius is based too, so `F` is based, with character map `q • (diagramAut σ)⁻¹.weightMap`, the
composite of the character maps of the two factors. Over a perfect infinite field of
characteristic `p` with divisible units, such as an algebraic closure of a finite field, the
invariants that the theory of standard endomorphisms attaches to `F` are therefore explicit: the
root permutation is `ρ`, the scaling unit at `α` is the Chevalley sign `ε_α = ±1` of `σ`, and the
field endomorphism is `x ↦ x ^ q`, so that `F (x_α(u)) = x_{ρ α}(ε_α u ^ q)`.

Finally, some positive power of `F` is a Frobenius: if `n` is the order of `σ` then
`F ^ n = Frob_{q ^ n}`, which is the group-level form of
`TauCeti.ValidLieTypeIndex.exists_pow_datumSteinberg_eq_smulId` for these maps.

## Main results

* `TauCeti.DynkinType.map_range_rootSubgroupPoints_chevalleyGraphAut`: `γ_σ (X_α) = X_{ρ α}`.
* `TauCeti.DynkinType.isBased_chevalleyGraphAut`: the graph automorphism is based.
* `TauCeti.DynkinType.ChevalleyDatum.IsStandard.characterMap_chevalleyGraphAut`,
  `TauCeti.DynkinType.ChevalleyDatum.IsStandard.rootPerm_chevalleyGraphAut`,
  `TauCeti.DynkinType.ChevalleyDatum.IsStandard.rootUnit_chevalleyGraphAut` and
  `TauCeti.DynkinType.ChevalleyDatum.IsStandard.fieldEnd_chevalleyGraphAut`: its invariants.
  With the corresponding `simp` lemmas for the Frobenius and for composites in
  `TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Standard`, `simp` computes the invariants
  of `F`, as the examples at the end of this file check.
* `TauCeti.DynkinType.isCharacterMap_chevalleyGraphAut_comp_frobenius`: `F` acts on the torus
  through `q • (diagramAut σ)⁻¹.weightMap`.
* `TauCeti.DynkinType.isBased_chevalleyGraphAut_comp_frobenius`: over a perfect ring, `F` is based.
* `TauCeti.DynkinType.exists_pow_chevalleyGraphAut_comp_frobenius_eq_frobenius`: some positive
  power of `F` is the Frobenius `Frob_{p ^ (k * n)}`.

## References

* R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. **80** (1968),
  §11; *Lectures on Chevalley Groups*, Chapter 10, Theorems 28–29, and Chapter 11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*,
  §§1.15–1.17.
-/

public section

open Multiplicative

namespace TauCeti.DynkinType

universe v

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)

/-! ## The graph automorphism is based -/

section CommRing

variable (A : Type v) [CommRing A]

/-- **The graph automorphism maps root subgroups onto root subgroups**: `γ_σ` carries the root
subgroup `X_α` onto `X_{ρ α}`, where `ρ` is the permutation of the roots induced by `σ`. -/
@[simp] theorem map_range_rootSubgroupPoints_chevalleyGraphAut (α : Fin t.numRoots) :
    ((t.scChevalleyDatum ht).rootSubgroupPoints α A).range.map
        (t.chevalleyGraphAut ht hσ A : (t.scChevalleyDatum ht).points A →* _) =
      ((t.scChevalleyDatum ht).rootSubgroupPoints (t.diagramRootPerm ht hσ α) A).range :=
  (t.scChevalleyDatum ht).map_range_rootSubgroupPoints_of_comp_eq
    (f := AddMonoidHom.mulLeft ((t.chevalleyDiagramSign ht hσ α : ℤ) : A))
    (Units.map (Int.castRingHom A).toMonoidHom
      (t.chevalleyDiagramSign ht hσ α)).mulLeft_bijective.surjective
    fun u => t.chevalleyGraphAut_rootSubgroupPoints ht hσ α A (ofAdd u)

/-- The graph automorphism is standard: it acts on the torus through the injective character map
`(diagramAut σ)⁻¹.weightMap` and carries each root subgroup onto a root subgroup. -/
@[simp] theorem isStandard_chevalleyGraphAut :
    (t.scChevalleyDatum ht).IsStandard
      (t.chevalleyGraphAut ht hσ A : (t.scChevalleyDatum ht).points A →* _) :=
  ((t.scChevalleyDatum ht).isStandard_def _).mpr
    ⟨⟨(t.diagramAut ht hσ)⁻¹.toHom.weightMap,
      fun _ _ h => (t.diagramAut ht hσ)⁻¹.weightEquiv.injective h,
      t.isCharacterMap_chevalleyGraphAut ht hσ A⟩,
    fun α => ⟨_, t.map_range_rootSubgroupPoints_chevalleyGraphAut ht hσ A α⟩⟩

/-- **The graph automorphism is based**: it is standard and carries each positive root subgroup
onto a positive root subgroup. -/
@[simp] theorem isBased_chevalleyGraphAut :
    (t.scChevalleyDatum ht).IsBased
      (t.chevalleyGraphAut ht hσ A : (t.scChevalleyDatum ht).points A →* _) :=
  ((t.scChevalleyDatum ht).isBased_def _).mpr ⟨t.isStandard_chevalleyGraphAut ht hσ A,
    fun α hα => ⟨_, (diagramRootPerm_mem_posRoots_iff ht hσ).mpr hα,
      t.map_range_rootSubgroupPoints_chevalleyGraphAut ht hσ A α⟩⟩

end CommRing

/-! ## The graph–Frobenius map is based -/

section Frobenius

variable (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]

/-- **The graph–Frobenius map acts on the torus through `q • (diagramAut σ)⁻¹.weightMap`**, for
`q = p ^ k`, the composite of the character maps of its two factors. -/
theorem isCharacterMap_chevalleyGraphAut_comp_frobenius :
    IsCharacterMap ((t.scChevalleyDatum ht).torusPoints A)
      ((t.chevalleyGraphAut ht hσ A : _ →* _).comp ((t.scChevalleyDatum ht).frobenius p k A))
      ((p ^ k : ℕ) • (t.diagramAut ht hσ)⁻¹.toHom.weightMap) := by
  have h := (t.isCharacterMap_chevalleyGraphAut ht hσ A).comp
    ((t.scChevalleyDatum ht).isCharacterMap_frobenius p k A)
  rwa [smul_mul_assoc, one_mul] at h

/-- **The graph–Frobenius map is based** over a perfect ring of characteristic `p`. -/
@[simp] theorem isBased_chevalleyGraphAut_comp_frobenius [PerfectRing A p] :
    (t.scChevalleyDatum ht).IsBased
      ((t.chevalleyGraphAut ht hσ A : _ →* _).comp ((t.scChevalleyDatum ht).frobenius p k A)) :=
  (t.isBased_chevalleyGraphAut ht hσ A).comp ((t.scChevalleyDatum ht).isBased_frobenius p k)

/-- The graph–Frobenius map is standard over a perfect ring of characteristic `p`. -/
@[simp] theorem isStandard_chevalleyGraphAut_comp_frobenius [PerfectRing A p] :
    (t.scChevalleyDatum ht).IsStandard
      ((t.chevalleyGraphAut ht hσ A : _ →* _).comp ((t.scChevalleyDatum ht).frobenius p k A)) :=
  (t.isBased_chevalleyGraphAut_comp_frobenius ht hσ p k A).isStandard

/-- **Some positive power of the graph–Frobenius map is a Frobenius**: the `n`-th power of
`γ_σ ∘ Frob_{p ^ k}`, for `n` the order of `σ`, is `Frob_{p ^ (k * n)}`. -/
-- The `show` types the composite in `Monoid.End`, whose powers are iterates, as in
-- `TauCeti.DynkinType.chevalleyGraphAut_comp_frobenius_pow`.
theorem exists_pow_chevalleyGraphAut_comp_frobenius_eq_frobenius :
    ∃ n, 0 < n ∧
      (show _root_.Monoid.End ((t.scChevalleyDatum ht).points A) from
          (t.chevalleyGraphAut ht hσ A : (t.scChevalleyDatum ht).points A →* _).comp
            ((t.scChevalleyDatum ht).frobenius p k A)) ^ n =
        (t.scChevalleyDatum ht).frobenius p (k * n) A :=
  ⟨orderOf σ, orderOf_pos σ,
    t.chevalleyGraphAut_comp_frobenius_pow ht hσ p k A (pow_orderOf_eq_one σ)⟩

end Frobenius

/-! ## The invariants over an infinite field -/

namespace ChevalleyDatum

section Field

variable {K : Type v} [Field K] [Infinite K]

/-- The character map of the graph automorphism is `(diagramAut σ)⁻¹.weightMap`. -/
@[simp] theorem IsStandard.characterMap_chevalleyGraphAut :
    (t.isStandard_chevalleyGraphAut ht hσ K).characterMap =
      (t.diagramAut ht hσ)⁻¹.toHom.weightMap :=
  (t.isStandard_chevalleyGraphAut ht hσ K).characterMap_eq_of_isCharacterMap
    (t.isCharacterMap_chevalleyGraphAut ht hσ K)

/-- The root permutation of the graph automorphism is the permutation of the roots induced by
`σ`. -/
@[simp] theorem IsStandard.rootPerm_chevalleyGraphAut :
    (t.isStandard_chevalleyGraphAut ht hσ K).rootPerm = t.diagramRootPerm ht hσ :=
  Equiv.ext fun α => (t.isStandard_chevalleyGraphAut ht hσ K).rootPerm_eq_of_map_range
    (t.map_range_rootSubgroupPoints_chevalleyGraphAut ht hσ K α)

/-- The additive root-parameter map of the graph automorphism at `α` is multiplication by the
Chevalley sign `ε_α` of `σ`. -/
@[simp] theorem IsStandard.rootParamHom_chevalleyGraphAut (α : Fin t.numRoots) :
    (t.isStandard_chevalleyGraphAut ht hσ K).rootParamHom α =
      AddMonoidHom.mulLeft ((t.chevalleyDiagramSign ht hσ α : ℤ) : K) :=
  (t.isStandard_chevalleyGraphAut ht hσ K).rootParamHom_eq_of_map_rootSubgroupPoints fun u => by
    simp

variable [IsRootableBy Kˣ ℕ]

/-- The scaling unit of the graph automorphism at `α` is the Chevalley sign `ε_α` of `σ`. -/
@[simp] theorem IsStandard.rootUnit_chevalleyGraphAut (α : Fin t.numRoots) :
    (t.isStandard_chevalleyGraphAut ht hσ K).rootUnit α =
      Units.map (Int.castRingHom K).toMonoidHom (t.chevalleyDiagramSign ht hσ α) :=
  ((t.isStandard_chevalleyGraphAut ht hσ K).eq_of_map_rootSubgroupPoints
    (β := t.diagramRootPerm ht hσ α) (g := RingHom.id K) fun u => by
      simp).2.1.symm

/-- The field endomorphism of the graph automorphism is the identity. -/
@[simp] theorem IsStandard.fieldEnd_chevalleyGraphAut (α : Fin t.numRoots) :
    (t.isStandard_chevalleyGraphAut ht hσ K).fieldEnd α = RingHom.id K :=
  ((t.isStandard_chevalleyGraphAut ht hσ K).eq_of_map_rootSubgroupPoints
    (β := t.diagramRootPerm ht hσ α)
    (c := Units.map (Int.castRingHom K).toMonoidHom (t.chevalleyDiagramSign ht hσ α))
    (g := RingHom.id K) fun u => by
      simp).2.2.symm

/-! The invariants of the graph–Frobenius map follow by `simp` from those of its two factors. -/

example (p k : ℕ) [ExpChar K p] [PerfectRing K p] :
    (t.isStandard_chevalleyGraphAut_comp_frobenius ht hσ p k K).rootPerm =
      t.diagramRootPerm ht hσ := by
  simp

example (p k : ℕ) [ExpChar K p] [PerfectRing K p] :
    (t.isStandard_chevalleyGraphAut_comp_frobenius ht hσ p k K).characterMap =
      (p ^ k : ℕ) • (t.diagramAut ht hσ)⁻¹.toHom.weightMap := by
  simp

example (p k : ℕ) [ExpChar K p] [PerfectRing K p] (α : Fin t.numRoots) :
    (t.isStandard_chevalleyGraphAut_comp_frobenius ht hσ p k K).rootUnit α =
      Units.map (Int.castRingHom K).toMonoidHom (t.chevalleyDiagramSign ht hσ α) := by
  simp

example (p k : ℕ) [ExpChar K p] [PerfectRing K p] (α : Fin t.numRoots) :
    (t.isStandard_chevalleyGraphAut_comp_frobenius ht hσ p k K).fieldEnd α =
      iterateFrobenius K p k := by
  simp

end Field

end ChevalleyDatum

end TauCeti.DynkinType
