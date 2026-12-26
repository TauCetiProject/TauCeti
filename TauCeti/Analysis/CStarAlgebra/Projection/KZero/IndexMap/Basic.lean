/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Analysis.CStarAlgebra.Unitary.Lift
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Polar
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# The index map of an extension

Let `0 → J → A → Q → 0` be an extension of C⋆-algebras, possibly without unit: an injective star
homomorphism `ι : J → A` and a surjective star homomorphism `π : A → Q` with
`Function.Exact ι π`, that is with image `ker π`. This file constructs the index map
`δ₁ : K₁(Q) → K₀(J)` (`TauCeti.UnitizationKOne.indexMap`). As for half-exactness of `K₀`, only `A`
and `Q` need to be C⋆-algebras: `J` may be any complex star algebra, since only its image
`ι(J) = ker π` enters.

Every class of `K₁(Q)` is the class of a unitary matrix `u` over the unitization `Q⁺`. Although `u`
need not lift to a unitary over `A⁺`, the unitary `diag(u, u⋆)` lifts to a unitary `W` over `A⁺`
(`Unitary.exists_mem_unitary_matrix_map_eq_fromBlocks`). The projection `W diag(1, 0) W⋆` lifts the
scalar projection `diag(1, 0)`, so it is the image of a projection `e` over `J⁺`
(`TauCeti.UnitizationKOne.exists_isStarProjection_map_eq`), and the index of `u` is
`[e] - [1ₙ] ∈ K₀(J)` (`TauCeti.UnitizationKOne.unitaryIndex`). Two lifts `W` and `W'` differ by the
unitary `W' W⋆`, which lifts `1` and so is the image of a unitary `Z` over `J⁺`; then the projection
of `W'` is `Z e Z⋆`. So the index does not depend on the lift. It is additive on block sums,
invariant under relabelling and under homotopy, and it vanishes on unitaries that lift; hence it
only depends on the class of `u` in `K₁(Q)`, and it defines a homomorphism.

## Main definitions

* `TauCeti.UnitizationKOne.unitaryIndex`: the index `[e] - [1ₙ] ∈ K₀(J)` of a unitary matrix `u`
  over `Q⁺`.
* `TauCeti.UnitizationKOne.indexMap`: the index map `δ₁ : K₁(Q) → K₀(J)`.

## Main results

* `TauCeti.UnitizationKOne.exists_isStarProjection_map_eq_of_map_eq_map_algebraMap`: a projection
  over `A⁺` congruent to a scalar matrix modulo `J` is the image of a projection over `J⁺`.
* `TauCeti.UnitizationKOne.coe_unitaryIndex_eq`: the index may be computed from any unitary lift of
  `diag(u, u⋆)`.
* `TauCeti.UnitizationKOne.unitaryIndex_fromBlocks`, `TauCeti.UnitizationKOne.unitaryIndex_reindex`,
  `TauCeti.UnitizationKOne.unitaryIndex_eq_of_joined`: additivity, invariance under relabelling and
  homotopy invariance.
* `TauCeti.UnitizationKOne.unitaryIndex_eq_of_mk_eq_mk`: the index only depends on the class in
  `K₁(Q)`, and `TauCeti.UnitizationKOne.indexMap_eq` computes `δ₁` on a unitary representative,
  `TauCeti.UnitizationKOne.indexMap_mk_toUnits_reindex` on a unitary indexed by any finite type.
* `TauCeti.UnitizationKOne.map_comp_indexMap_eq_zero`,
  `TauCeti.UnitizationKOne.indexMap_comp_map_eq_zero`: the composites `K₁(Q) → K₀(J) → K₀(A)` and
  `K₁(A) → K₁(Q) → K₀(J)` vanish.
* `TauCeti.UnitizationKOne.indexMap_comp_map`: the index map is natural for morphisms of
  extensions.
* `TauCeti.UnitizationKOne.coe_unitaryIndex_eq_of_map_eq_one_sub`: if `u` lifts to a partial
  isometry `v`, its index is `[1 - v⋆v] - [1 - vv⋆]`.

## Implementation notes

Unitary lifts and projections replace the invertible lifts and idempotents of Blackadar's
definition: since `W` is unitary, `W diag(1, 0) W⋆` is already a projection. A unitary matrix enters
as a matrix together with a proof that it is unitary, so that the index of explicit matrices such
as `fromBlocks u 0 0 v` and `reindex σ σ u` is stated without coercions.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Section 9.1.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Definition 8.3.1 and 8.3.2.
-/

public section

open Matrix Algebra

namespace TauCeti

namespace UnitizationKOne

section Lift

variable {J A Q : Type*} [NonUnitalSemiring J] [StarRing J] [Module ℂ J] [IsScalarTower ℂ J J]
  [SMulCommClass ℂ J J] [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A] [NonUnitalRing Q] [StarRing Q] [Module ℂ Q]
  [IsScalarTower ℂ Q Q] [SMulCommClass ℂ Q Q] [StarModule ℂ Q] {ι : J →⋆ₙₐ[ℂ] A}
  {π : A →⋆ₙₐ[ℂ] Q} {n : Type*} [Fintype n] [DecidableEq n]

/-- If a unitary `W` over `A⁺` lifts `diag(u, v)`, then `u` is unitary. -/
theorem mem_unitary_of_map_starMap_eq_fromBlocks {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ A)} (hW : W ∈ unitary _)
    {u : Matrix n n (Unitization ℂ Q)} {v : Matrix m m (Unitization ℂ Q)}
    (hWu : W.map (Unitization.starMap π) = fromBlocks u 0 0 v) : u ∈ unitary _ :=
  (fromBlocks_zero_zero_mem_unitary_iff.1 (hWu ▸ Matrix.map_mem_unitary
    (Unitization.starMap π : Unitization ℂ A →+* Unitization ℂ Q)
    (map_star (Unitization.starMap π)) hW)).1

omit [StarModule ℂ A] in
/-- If `W` lifts `diag(u, v)` for a unitary `u`, then `W diag(1, 0) W⋆` lifts `diag(1, 0)`. -/
theorem map_mul_fromBlocks_mul_star {m : Type*} [Fintype m] {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) {v : Matrix m m (Unitization ℂ Q)}
    {W : Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ A)}
    (hWu : W.map (Unitization.starMap π) = fromBlocks u 0 0 v) :
    (W * fromBlocks 1 0 0 0 * star W).map (Unitization.starMap π) = fromBlocks 1 0 0 0 := by
  rw [Matrix.map_mul, Matrix.map_mul, star_map, hWu]
  simp [star_fromBlocks, fromBlocks_map, fromBlocks_multiply, Unitary.mul_star_self_of_mem hu]

omit [DecidableEq n] in
/-- **Projections congruent to scalars modulo `J`.** A projection over `A⁺` whose image over `Q⁺`
is a scalar matrix is the image of a projection over `J⁺`. -/
theorem exists_isStarProjection_map_eq_of_map_eq_map_algebraMap (hι : Function.Injective ι)
    (h : Function.Exact ι π) {p : Matrix n n (Unitization ℂ A)} (hp : IsStarProjection p)
    {N : Matrix n n ℂ}
    (hpN : p.map (Unitization.starMap π) = N.map (algebraMap ℂ (Unitization ℂ Q))) :
    ∃ f : Matrix n n (Unitization ℂ J), IsStarProjection f ∧
      f.map (Unitization.starMap ι) = p :=
  hp.exists_isStarProjection_matrix_map_eq (Unitization.starMap_injective hι)
    (mem_range_starMap_of_map_starMap_eq_map_algebraMap (fun _ ↦ (h _).1) hpN)

omit [DecidableEq n] in
/-- A projection over `A⁺` that vanishes modulo `J` is the image of a projection over `J⁺`; for
instance the defect projections `1 - v⋆v` and `1 - vv⋆` of a partial isometry `v` over `A⁺`
lifting a unitary over `Q⁺`. -/
theorem exists_isStarProjection_map_eq_of_map_eq_zero (hι : Function.Injective ι)
    (h : Function.Exact ι π) {p : Matrix n n (Unitization ℂ A)} (hp : IsStarProjection p)
    (hpπ : p.map (Unitization.starMap π) = 0) :
    ∃ f : Matrix n n (Unitization ℂ J), IsStarProjection f ∧
      f.map (Unitization.starMap ι) = p :=
  exists_isStarProjection_map_eq_of_map_eq_map_algebraMap hι h hp (N := 0)
    (by rw [hpπ, Matrix.map_zero _ (map_zero _)])

/-- **The projection of the index.** If `W` is a unitary over `A⁺` lifting `diag(u, u⋆)`, then
`W diag(1, 0) W⋆` is the image of a projection over `J⁺`, since it lifts the scalar projection
`diag(1, 0)`. -/
theorem exists_isStarProjection_map_eq (hι : Function.Injective ι) (h : Function.Exact ι π)
    {u : Matrix n n (Unitization ℂ Q)} {W : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)}
    (hW : W ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)))
    (hWu : W.map (Unitization.starMap π) = fromBlocks u 0 0 (star u)) :
    ∃ e : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ J), IsStarProjection e ∧
      e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W := by
  -- `W diag(1, 0) W⋆` is a projection lifting the scalar matrix `diag(1, 0)`.
  refine exists_isStarProjection_map_eq_of_map_eq_map_algebraMap hι h
    (IsStarProjection.fromBlocks_one_zero.isMurrayVonNeumannEquivalent_mul_mul_star
      hW).isStarProjection_right (N := fromBlocks 1 0 0 0) ?_
  rw [map_mul_fromBlocks_mul_star (mem_unitary_of_map_starMap_eq_fromBlocks hW hWu) hWu]
  simp [fromBlocks_map]

variable [StarModule ℂ J] in
/-- Two unitary lifts of `diag(u, u⋆)` give Murray–von Neumann equivalent projections over `J⁺`:
`W' W⋆` lifts the identity, so it is the image of a unitary `Z` over `J⁺`, and `e' = Z e Z⋆`. -/
private theorem isMurrayVonNeumannEquivalent_of_lift (hι : Function.Injective ι)
    (h : Function.Exact ι π) {u : Matrix n n (Unitization ℂ Q)}
    {W W' : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)} (hW : W ∈ unitary _)
    (hW' : W' ∈ unitary _) (hWu : W.map (Unitization.starMap π) = fromBlocks u 0 0 (star u))
    (hW'u : W'.map (Unitization.starMap π) = fromBlocks u 0 0 (star u))
    {e e' : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ J)}
    (heW : e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W)
    (he'W : e'.map (Unitization.starMap ι) = W' * fromBlocks 1 0 0 0 * star W') :
    IsMurrayVonNeumannEquivalent e e' := by
  have hX : (W' * star W).map (Unitization.starMap π) = 1 := by
    rw [Matrix.map_mul, hW'u, ← hWu, ← Matrix.map_mul, Unitary.mul_star_self_of_mem hW,
      Matrix.map_one _ (map_zero _) (map_one _)]
  choose z hz using mem_range_starMap_of_map_starMap_eq_map_algebraMap (fun _ ↦ (h _).1)
    (N := 1) (by rw [hX, Matrix.map_one _ (map_zero _) (map_one _)])
  have hinj := Matrix.map_injective (m := n ⊕ n) (n := n ⊕ n) (Unitization.starMap_injective hι)
  -- `e` is a projection, as `ι⁺` is injective and `W diag(1, 0) W⋆` is one.
  obtain ⟨e₀, he₀, he₀W⟩ := exists_isStarProjection_map_eq hι h hW hWu
  have he : IsStarProjection e := hinj (heW.trans he₀W.symm) ▸ he₀
  have hZ : (Matrix.of z).map (Unitization.starMap ι) = W' * star W :=
    Matrix.ext fun i j ↦ by rw [Matrix.map_apply, Matrix.of_apply, hz]
  -- `Z` is unitary, as `ι⁺` is injective and `W' W⋆` is unitary.
  have hWW : W' * star W ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)) :=
    mul_mem hW' (Unitary.star_mem hW)
  have hZu : Matrix.of z ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ J)) := by
    rw [Unitary.mem_iff]
    constructor <;> apply hinj <;> dsimp only <;>
      rw [Matrix.map_mul, star_map, hZ, Matrix.map_one _ (map_zero _) (map_one _)]
    exacts [Unitary.star_mul_self_of_mem hWW, Unitary.mul_star_self_of_mem hWW]
  have he' : e' = Matrix.of z * e * star (Matrix.of z) := by
    apply hinj
    dsimp only
    rw [he'W, Matrix.map_mul, Matrix.map_mul, star_map, hZ, heW, star_mul, star_star]
    simp only [mul_assoc]
    rw [← mul_assoc (star W) W, Unitary.star_mul_self_of_mem hW, one_mul,
      ← mul_assoc (star W) W, Unitary.star_mul_self_of_mem hW, one_mul]
  rw [he']
  exact he.isMurrayVonNeumannEquivalent_mul_mul_star hZu

variable [StarModule ℂ J] in
/-- The scalar part of the projection `e` is `diag(1, 0)`, so `[e] - [1ₙ]` lies in `K₀(J)`. -/
private theorem sub_mem_unitizationKZero {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q)))
    {W : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)}
    (hWu : W.map (Unitization.starMap π) = fromBlocks u 0 0 (star u))
    {e : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ J)} (he : IsStarProjection e)
    (heW : e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W) :
    GrothendieckAddGroup.of (ProjectionMonoid.mk e he) -
      GrothendieckAddGroup.of (ProjectionMonoid.mk (1 : Matrix n n (Unitization ℂ J)) (.one _)) ∈
        UnitizationKZero ℂ J := by
  -- The augmentation of `J⁺` factors through `ι⁺` and `π⁺`.
  have hfst : e.map (Unitization.fstStarAlgHom ℂ J) = fromBlocks 1 0 0 0 := by
    have hfst' : ⇑(Unitization.fstStarAlgHom ℂ J) = ⇑(Unitization.fstStarAlgHom ℂ Q) ∘
        ⇑(Unitization.starMap π) ∘ ⇑(Unitization.starMap ι) := by
      ext x
      simp
    rw [hfst', ← Matrix.map_map, ← Matrix.map_map, heW, map_mul_fromBlocks_mul_star hu hWu]
    simp [fromBlocks_map]
  rw [UnitizationKZero.mem_iff, map_sub, sub_eq_zero, UnitizationKZero.augmentation_def,
    ProjectionKZero.map_of_mk, ProjectionKZero.map_of_mk]
  congr 1
  rw [ProjectionMonoid.mk_eq_mk_iff, NonUnitalStarRingHom.coe_ofClass, hfst,
    Matrix.map_one _ (map_zero _) (map_one _)]
  exact (IsStarProjection.one _).isMurrayVonNeumannEquivalent_fromBlocks_zero.symm

omit [StarModule ℂ A] in
/-- The defect `1 - v⋆v` of a lift `v` of a unitary over `Q⁺` vanishes modulo `J`. -/
private theorem map_one_sub_star_mul_self {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) {v : Matrix n n (Unitization ℂ A)}
    (hvu : v.map (Unitization.starMap π) = u) :
    (1 - star v * v).map (Unitization.starMap π) = 0 := by
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, star_map, hvu,
    Matrix.map_one _ (map_zero _) (map_one _), Unitary.star_mul_self_of_mem hu, sub_self]

omit [StarModule ℂ A] in
/-- For a lift `v` over `A⁺` of a unitary `u` over `Q⁺`, the dilation
`[[v, 1 - vv⋆], [1 - v⋆v, v⋆]]` lifts `diag(u, u⋆)`: both defects vanish modulo `J`. -/
private theorem map_fromBlocks_one_sub_eq {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) {v : Matrix n n (Unitization ℂ A)}
    (hvu : v.map (Unitization.starMap π) = u) :
    (fromBlocks v (1 - v * star v) (1 - star v * v) (star v)).map (Unitization.starMap π) =
      fromBlocks u 0 0 (star u) := by
  have hu' := map_one_sub_star_mul_self (Unitary.star_mem hu) (v := star v)
    (by rw [star_map, hvu])
  rw [star_star] at hu'
  rw [fromBlocks_map, hu', map_one_sub_star_mul_self hu hvu, star_map, hvu]

end Lift

section Index

variable {J A Q : Type*} [NonUnitalSemiring J] [StarRing J] [Module ℂ J] [IsScalarTower ℂ J J]
  [SMulCommClass ℂ J J] [StarModule ℂ J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q]
  {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} {n : Type*} [Fintype n] [DecidableEq n]

omit [StarModule ℂ J] in
/-- A unitary `u` has the data defining its index: a unitary lift `W` of `diag(u, u⋆)` and a
projection `e` over `J⁺` with image `W diag(1, 0) W⋆`. -/
private theorem exists_lift (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) :
    ∃ e : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ J), IsStarProjection e ∧
      ∃ W ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)),
        W.map (Unitization.starMap π) = fromBlocks u 0 0 (star u) ∧
          e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W := by
  obtain ⟨W, hW, hWu⟩ := Unitary.exists_mem_unitary_matrix_map_eq_fromBlocks
    (Unitization.starMap π) (Unitization.starMap_surjective hπ) hu
  obtain ⟨e, he, heW⟩ := exists_isStarProjection_map_eq hι h hW hWu
  exact ⟨e, he, W, hW, hWu, heW⟩

/-- **The index is well defined.** Some class of `K₀(J)` is `[e] - [1ₙ]` for every unitary lift `W`
over `A⁺` of `diag(u, u⋆)` and every projection `e` over `J⁺` with `ι⁺(e) = W diag(1, 0) W⋆`: such
lifts exist, and two of them give Murray–von Neumann equivalent projections. -/
private theorem exists_unitaryIndex (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) :
    ∃ x : UnitizationKZero ℂ J, ∀ W ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)),
      W.map (Unitization.starMap π) = fromBlocks u 0 0 (star u) →
        ∀ (e : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ J)) (he : IsStarProjection e),
          e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W →
            (x : ProjectionKZero (Unitization ℂ J)) =
              GrothendieckAddGroup.of (ProjectionMonoid.mk e he) -
                GrothendieckAddGroup.of
                  (ProjectionMonoid.mk (1 : Matrix n n (Unitization ℂ J)) (.one _)) := by
  obtain ⟨e₀, he₀, W₀, hW₀, hW₀u, he₀W₀⟩ := exists_lift hι hπ h hu
  refine ⟨⟨_, sub_mem_unitizationKZero hu hW₀u he₀ he₀W₀⟩, fun W hW hWu e he heW ↦ ?_⟩
  rw [AddSubgroup.coe_mk, (ProjectionMonoid.mk_eq_mk_iff he₀ he).2
    (isMurrayVonNeumannEquivalent_of_lift hι h hW₀ hW hW₀u hWu he₀W₀ heW)]

variable (ι π) in
/-- **The index of a unitary.** For a unitary matrix `u` over `Q⁺`, the class `[e] - [1ₙ]` in
`K₀(J)`, where `e` is a projection over `J⁺` with `ι⁺(e) = W diag(1, 0) W⋆` for a unitary lift `W`
over `A⁺` of `diag(u, u⋆)`. It does not depend on these choices
(`TauCeti.UnitizationKOne.coe_unitaryIndex_eq`). -/
noncomputable def unitaryIndex (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (u : Matrix n n (Unitization ℂ Q))
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) : UnitizationKZero ℂ J :=
  (exists_unitaryIndex hι hπ h hu).choose

/-- **The index does not depend on the lift.** For any unitary lift `W` over `A⁺` of `diag(u, u⋆)`
and the projection `e` over `J⁺` with image `W diag(1, 0) W⋆`
(`TauCeti.UnitizationKOne.exists_isStarProjection_map_eq`), the index of `u` is `[e] - [1ₙ]`. -/
theorem coe_unitaryIndex_eq (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q)))
    {W : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)}
    (hW : W ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)))
    (hWu : W.map (Unitization.starMap π) = fromBlocks u 0 0 (star u))
    {e : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ J)} (he : IsStarProjection e)
    (heW : e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W) :
    (unitaryIndex ι π hι hπ h u hu : ProjectionKZero (Unitization ℂ J)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk e he) -
        GrothendieckAddGroup.of
          (ProjectionMonoid.mk (1 : Matrix n n (Unitization ℂ J)) (.one _)) := by
  rw [unitaryIndex]
  exact (exists_unitaryIndex hι hπ h hu).choose_spec W hW hWu e he heW

/-- **Relabelling.** The index of a unitary does not depend on how its rows and columns are
labelled. -/
theorem unitaryIndex_reindex (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {m : Type*} [Fintype m] [DecidableEq m] (σ : n ≃ m)
    {u : Matrix n n (Unitization ℂ Q)} (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) :
    unitaryIndex ι π hι hπ h (reindex σ σ u) (submatrix_equiv_mem_unitary.2 hu) =
      unitaryIndex ι π hι hπ h u hu := by
  obtain ⟨e, he, W, hW, hWu, heW⟩ := exists_lift hι hπ h hu
  set τ := Equiv.sumCongr σ σ
  have hτ : ⇑τ.symm = Sum.map σ.symm σ.symm :=
    funext fun x ↦ by simp only [τ, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
  have hW' : reindex τ τ W ∈ unitary _ := submatrix_equiv_mem_unitary.2 hW
  have hWu' : (reindex τ τ W).map (Unitization.starMap π) =
      fromBlocks (reindex σ σ u) 0 0 (star (reindex σ σ u)) := by
    rw [reindex_apply, ← submatrix_map, hWu, hτ, fromBlocks_submatrix_sumMap]
    simp
  have hD : reindex τ τ (fromBlocks (1 : Matrix n n (Unitization ℂ A)) 0 0 0) =
      fromBlocks 1 0 0 0 := by
    rw [reindex_apply, hτ, fromBlocks_submatrix_sumMap]
    simp [submatrix_one_equiv]
  have heW' : (reindex τ τ e).map (Unitization.starMap ι) =
      reindex τ τ W * fromBlocks 1 0 0 0 * star (reindex τ τ W) := by
    rw [← hD, reindex_apply, ← submatrix_map, heW]
    simp only [reindex_apply, star_submatrix, submatrix_mul_equiv]
  have hu' : reindex σ σ u ∈ unitary (Matrix m m (Unitization ℂ Q)) :=
    submatrix_equiv_mem_unitary.2 hu
  apply Subtype.ext
  rw [coe_unitaryIndex_eq hι hπ h hu' hW' hWu'
      (he.isMurrayVonNeumannEquivalent_reindex τ).isStarProjection_right heW',
    coe_unitaryIndex_eq hι hπ h hu hW hWu he heW, ProjectionMonoid.mk_reindex he τ,
    ProjectionMonoid.mk_one (m := m), ProjectionMonoid.mk_one (m := n), Fintype.card_congr σ]

/-- **Additivity.** The index of the block-diagonal unitary `diag(u, v)` is the sum of the
indices of `u` and `v`. -/
theorem unitaryIndex_fromBlocks (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {m : Type*} [Fintype m] [DecidableEq m]
    {u : Matrix n n (Unitization ℂ Q)} (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q)))
    {v : Matrix m m (Unitization ℂ Q)} (hv : v ∈ unitary (Matrix m m (Unitization ℂ Q))) :
    unitaryIndex ι π hι hπ h (fromBlocks u 0 0 v)
        (fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hu, hv⟩) =
      unitaryIndex ι π hι hπ h u hu + unitaryIndex ι π hι hπ h v hv := by
  obtain ⟨e, he, W, hW, hWu, heW⟩ := exists_lift hι hπ h hu
  obtain ⟨f, hf, V, hV, hVv, hfV⟩ := exists_lift hι hπ h hv
  set τ := Equiv.sumSumSumComm n n m m
  -- `diag(W, V)`, regrouped, lifts `diag(diag(u, v), diag(u⋆, v⋆))`.
  have hX : reindex τ τ (fromBlocks W 0 0 V) ∈ unitary _ :=
    (reindex_fromBlocks_zero_zero_mem_unitary_iff τ).2 ⟨hW, hV⟩
  have huv : fromBlocks u 0 0 v ∈ unitary (Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ Q)) :=
    fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hu, hv⟩
  have hXu : (reindex τ τ (fromBlocks W 0 0 V)).map (Unitization.starMap π) =
      fromBlocks (fromBlocks u 0 0 v) 0 0 (star (fromBlocks u 0 0 v)) := by
    rw [reindex_apply, ← submatrix_map, fromBlocks_map, hWu, hVv, Matrix.map_zero _ (map_zero _),
      Matrix.map_zero _ (map_zero _), ← reindex_apply, reindex_sumSumSumComm_fromBlocks,
      star_fromBlocks]
    simp
  have hD : (fromBlocks (1 : Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ A)) 0 0 0) =
      reindex τ τ (fromBlocks (fromBlocks 1 0 0 0) 0 0 (fromBlocks 1 0 0 0)) := by
    rw [reindex_sumSumSumComm_fromBlocks, fromBlocks_one]
    simp
  have hef := he.fromBlocks_zero₁₂_zero₂₁ hf
  have hefX : (reindex τ τ (fromBlocks e 0 0 f)).map (Unitization.starMap ι) =
      reindex τ τ (fromBlocks W 0 0 V) * fromBlocks 1 0 0 0 *
        star (reindex τ τ (fromBlocks W 0 0 V)) := by
    rw [hD]
    simp only [reindex_apply, ← submatrix_map, star_submatrix, submatrix_mul_equiv]
    rw [star_fromBlocks, fromBlocks_map, heW, hfV, Matrix.map_zero _ (map_zero _),
      Matrix.map_zero _ (map_zero _)]
    congr 1
    simp [fromBlocks_multiply]
  apply Subtype.ext
  rw [AddSubgroup.coe_add, coe_unitaryIndex_eq hι hπ h huv hX hXu
      (hef.isMurrayVonNeumannEquivalent_reindex τ).isStarProjection_right hefX,
    coe_unitaryIndex_eq hι hπ h hu hW hWu he heW, coe_unitaryIndex_eq hι hπ h hv hV hVv hf hfV,
    ProjectionMonoid.mk_reindex hef τ, ProjectionMonoid.mk_fromBlocks he hf,
    ProjectionMonoid.mk_one (m := n ⊕ m), ProjectionMonoid.mk_one (m := n),
    ProjectionMonoid.mk_one (m := m), Fintype.card_sum, add_nsmul, map_add, map_add]
  abel

/-- **Unitaries that lift.** The index of a unitary over `Q⁺` that lifts to a unitary over `A⁺`
vanishes: `diag(v, v⋆)` is then a lift of `diag(u, u⋆)` fixing `diag(1, 0)`. -/
theorem unitaryIndex_eq_zero_of_map_eq (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) {v : Matrix n n (Unitization ℂ A)}
    (hv : v ∈ unitary (Matrix n n (Unitization ℂ A)))
    (hvu : v.map (Unitization.starMap π) = u) :
    unitaryIndex ι π hι hπ h u hu = 0 := by
  have hW : fromBlocks v 0 0 (star v) ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)) :=
    fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hv, Unitary.star_mem hv⟩
  have hWu : (fromBlocks v 0 0 (star v)).map (Unitization.starMap π) =
      fromBlocks u 0 0 (star u) := by
    rw [fromBlocks_map, star_map, hvu, Matrix.map_zero _ (map_zero _)]
  have heW : (fromBlocks (1 : Matrix n n (Unitization ℂ J)) 0 0 0).map (Unitization.starMap ι) =
      fromBlocks v 0 0 (star v) * fromBlocks 1 0 0 0 * star (fromBlocks v 0 0 (star v)) := by
    simp [star_fromBlocks, fromBlocks_map, fromBlocks_multiply, Unitary.mul_star_self_of_mem hv]
  apply Subtype.ext
  rw [coe_unitaryIndex_eq hι hπ h hu hW hWu .fromBlocks_one_zero heW,
    ProjectionMonoid.mk_fromBlocks_zero (IsStarProjection.one _), sub_self, ZeroMemClass.coe_zero]

/-- The index of the identity vanishes. -/
@[simp]
theorem unitaryIndex_one (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    unitaryIndex ι π hι hπ h (1 : Matrix n n (Unitization ℂ Q)) (one_mem _) = 0 :=
  unitaryIndex_eq_zero_of_map_eq hι hπ h _ (one_mem _) (Matrix.map_one _ (map_zero _) (map_one _))

/-- **Homotopy invariance.** Unitaries over `Q⁺` joined by a path of unitaries have the same
index. If `W` lifts `diag(u, u⋆)`, then `W diag(V₁, V₂)` lifts `diag(v, v⋆)` for unitary lifts
`V₁` of `u⋆v` and `V₂` of `uv⋆`, which exist since these are joined to `1`, and conjugation by
`diag(V₁, V₂)` fixes `diag(1, 0)`. -/
theorem unitaryIndex_eq_of_joined (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {u v : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q)))
    (hv : v ∈ unitary (Matrix n n (Unitization ℂ Q)))
    (huv : Joined (⟨u, hu⟩ : unitary (Matrix n n (Unitization ℂ Q))) ⟨v, hv⟩) :
    unitaryIndex ι π hι hπ h u hu = unitaryIndex ι π hι hπ h v hv := by
  obtain ⟨e, he, W, hW, hWu, heW⟩ := exists_lift hι hπ h hu
  -- `u⋆v` and `uv⋆` are joined to `1`, so they lift to unitaries over `A⁺`.
  have h₁ : star (⟨u, hu⟩ : unitary (Matrix n n (Unitization ℂ Q))) * ⟨v, hv⟩ ∈
      pathComponent 1 := by
    rw [mem_pathComponent_iff]
    simpa using huv.map (continuous_const.mul continuous_id :
      Continuous fun w : unitary (Matrix n n (Unitization ℂ Q)) ↦ star ⟨u, hu⟩ * w)
  have h₂ : (⟨u, hu⟩ : unitary (Matrix n n (Unitization ℂ Q))) * star ⟨v, hv⟩ ∈
      pathComponent 1 := by
    rw [mem_pathComponent_iff]
    simpa using huv.map (continuous_const.mul continuous_star :
      Continuous fun w : unitary (Matrix n n (Unitization ℂ Q)) ↦ ⟨u, hu⟩ * star w)
  obtain ⟨V₁, hV₁, hV₁w⟩ := Unitary.exists_mem_unitary_matrix_map_eq_of_mem_pathComponentOne
    (Unitization.starMap π) (Unitization.starMap_surjective hπ) h₁
  obtain ⟨V₂, hV₂, hV₂w⟩ := Unitary.exists_mem_unitary_matrix_map_eq_of_mem_pathComponentOne
    (Unitization.starMap π) (Unitization.starMap_surjective hπ) h₂
  have hV : fromBlocks V₁ 0 0 V₂ ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)) :=
    fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hV₁, hV₂⟩
  have hWv : (W * fromBlocks V₁ 0 0 V₂).map (Unitization.starMap π) =
      fromBlocks v 0 0 (star v) := by
    rw [Matrix.map_mul, hWu, fromBlocks_map, hV₁w, hV₂w, Matrix.map_zero _ (map_zero _),
      fromBlocks_multiply]
    simp [← mul_assoc, Unitary.mul_star_self_of_mem hu, Unitary.star_mul_self_of_mem hu]
  have hVD : fromBlocks V₁ 0 0 V₂ * fromBlocks 1 0 0 0 * star (fromBlocks V₁ 0 0 V₂) =
      (fromBlocks 1 0 0 0 : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)) := by
    simp [star_fromBlocks, fromBlocks_multiply, Unitary.mul_star_self_of_mem hV₁]
  have heW' : e.map (Unitization.starMap ι) =
      W * fromBlocks V₁ 0 0 V₂ * fromBlocks 1 0 0 0 * star (W * fromBlocks V₁ 0 0 V₂) := by
    rw [heW, star_mul]
    conv_lhs => rw [← hVD]
    simp only [mul_assoc]
  apply Subtype.ext
  rw [coe_unitaryIndex_eq hι hπ h hu hW hWu he heW,
    coe_unitaryIndex_eq hι hπ h hv (mul_mem hW hV) hWv he heW']

/-- **Stabilization.** The index is unchanged by stabilization `u ↦ u ⊕ 1`. -/
private theorem unitaryIndex_stabilizeGL (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) {k l : ℕ} (hkl : k ≤ l)
    {u : GL (Fin k) (Unitization ℂ Q)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) ∈ unitary _) :
    unitaryIndex ι π hι hπ h (stabilizeGL _ hkl u : Matrix (Fin l) (Fin l) (Unitization ℂ Q))
        (coe_stabilizeGL_mem_unitary hkl hu) =
      unitaryIndex ι π hι hπ h (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) hu := by
  have h1 : (1 : Matrix (Fin (l - k)) (Fin (l - k)) (Unitization ℂ Q)) ∈ unitary _ := one_mem _
  -- The stabilization is `u ⊕ 1`, relabelled along `Fin k ⊕ Fin (l - k) ≃ Fin l`.
  have hs : (stabilizeGL _ hkl u : Matrix (Fin l) (Fin l) (Unitization ℂ Q)) =
      reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkl)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkl)))
        (fromBlocks (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) 0 0 1) := by
    rw [stabilizeGL_apply, Equiv.coe_reindexGL, coe_fromBlocksGL, ← reindex_apply]
    simp
  simp only [hs]
  rw [unitaryIndex_reindex hι hπ h _ (fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hu, h1⟩),
    unitaryIndex_fromBlocks hι hπ h hu h1, unitaryIndex_one, add_zero]

/-- **The index only depends on the `K₁`-class.** Unitaries over `Q⁺` with the same class in
`π₀ GL_∞(Q⁺)`, and so in `K₁(Q)`, have the same index. -/
theorem unitaryIndex_eq_of_mk_eq_mk (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {k l : ℕ} {u : GL (Fin k) (Unitization ℂ Q)}
    {v : GL (Fin l) (Unitization ℂ Q)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) ∈ unitary _)
    (hv : (v : Matrix (Fin l) (Fin l) (Unitization ℂ Q)) ∈ unitary _)
    (huv : StableComponentGroup.mk _ k u = StableComponentGroup.mk _ l v) :
    unitaryIndex ι π hι hπ h (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) hu =
      unitaryIndex ι π hι hπ h (v : Matrix (Fin l) (Fin l) (Unitization ℂ Q)) hv := by
  -- Stabilize both to size `k + l`, where equal classes are joined by a path of unitaries.
  have hu' := coe_stabilizeGL_mem_unitary (Nat.le_add_right k l) hu
  have hv' := coe_stabilizeGL_mem_unitary (Nat.le_add_left l k) hv
  rw [← unitaryIndex_stabilizeGL hι hπ h (Nat.le_add_right k l) hu,
    ← unitaryIndex_stabilizeGL hι hπ h (Nat.le_add_left l k) hv]
  obtain ⟨m, hm, γ, hγ⟩ := (StableComponentGroup.mk_eq_mk_iff_exists_path_unitary hu' hv').1
    (by rw [StableComponentGroup.mk_stabilizeGL, StableComponentGroup.mk_stabilizeGL, huv])
  rw [← unitaryIndex_stabilizeGL hι hπ h hm hu', ← unitaryIndex_stabilizeGL hι hπ h hm hv']
  refine unitaryIndex_eq_of_joined hι hπ h _ _
    ⟨⟨⟨fun t ↦ ⟨(γ t : Matrix (Fin m) (Fin m) (Unitization ℂ Q)), hγ t⟩, ?_⟩, ?_, ?_⟩⟩
  · exact (Units.continuous_val.comp γ.continuous).subtype_mk _
  · exact Subtype.ext (congrArg Units.val γ.source)
  · exact Subtype.ext (congrArg Units.val γ.target)

/-- The index of a block sum of unitaries is the sum of their indices. -/
private theorem unitaryIndex_blockSumGL (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) {k l : ℕ}
    {u : GL (Fin k) (Unitization ℂ Q)} {v : GL (Fin l) (Unitization ℂ Q)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) ∈ unitary _)
    (hv : (v : Matrix (Fin l) (Fin l) (Unitization ℂ Q)) ∈ unitary _) :
    unitaryIndex ι π hι hπ h
        (blockSumGL _ (u, v) : Matrix (Fin (k + l)) (Fin (k + l)) (Unitization ℂ Q))
        (coe_blockSumGL_mem_unitary hu hv) =
      unitaryIndex ι π hι hπ h (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) hu +
        unitaryIndex ι π hι hπ h (v : Matrix (Fin l) (Fin l) (Unitization ℂ Q)) hv := by
  simp only [coe_blockSumGL]
  rw [unitaryIndex_reindex hι hπ h _ (fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hu, hv⟩),
    unitaryIndex_fromBlocks hι hπ h hu hv]

variable (ι π) in
/-- The index of the chosen unitary representative of a class of `π₀ GL_∞(Q⁺)`. -/
private noncomputable def indexFun (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (x : StableComponentGroup (Unitization ℂ Q)) :
    UnitizationKZero ℂ J :=
  unitaryIndex ι π hι hπ h _
    (StableComponentGroup.exists_mem_unitary_mk_eq x).choose_spec.choose_spec.1

/-- `indexFun` computes the index of any unitary representative. -/
private theorem indexFun_eq (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {x : StableComponentGroup (Unitization ℂ Q)} {k : ℕ}
    {u : GL (Fin k) (Unitization ℂ Q)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) ∈ unitary _)
    (hx : StableComponentGroup.mk _ k u = x) :
    indexFun ι π hι hπ h x =
      unitaryIndex ι π hι hπ h (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) hu :=
  unitaryIndex_eq_of_mk_eq_mk hι hπ h _ hu
    ((StableComponentGroup.exists_mem_unitary_mk_eq x).choose_spec.choose_spec.2.trans hx.symm)

variable (ι π) in
/-- **The index map** `δ₁ : K₁(Q) → K₀(J)` of an extension `0 → J → A → Q → 0`: the class of a
unitary `u` over `Q⁺` goes to its index `[e] - [1ₙ]`, where `ι⁺(e) = W diag(1, 0) W⋆` for a
unitary lift `W` over `A⁺` of `diag(u, u⋆)` (`TauCeti.UnitizationKOne.unitaryIndex`). -/
noncomputable def indexMap (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) : Additive (UnitizationKOne ℂ Q) →+ UnitizationKZero ℂ J where
  toFun x := indexFun ι π hι hπ h x.toMul
  map_zero' := by
    have h1 : ((1 : GL (Fin 0) (Unitization ℂ Q)) : Matrix (Fin 0) (Fin 0) (Unitization ℂ Q)) ∈
        unitary _ := by
      rw [Units.val_one]
      exact one_mem _
    rw [indexFun_eq hι hπ h h1 (by rw [map_one, toMul_zero, OneMemClass.coe_one])]
    exact unitaryIndex_one hι hπ h
  map_add' x y := by
    obtain ⟨k, u, hu, hux⟩ := StableComponentGroup.exists_mem_unitary_mk_eq
      (x.toMul : StableComponentGroup (Unitization ℂ Q))
    obtain ⟨l, v, hv, hvy⟩ := StableComponentGroup.exists_mem_unitary_mk_eq
      (y.toMul : StableComponentGroup (Unitization ℂ Q))
    rw [indexFun_eq hι hπ h (coe_blockSumGL_mem_unitary (u := (u, v)) hu hv) (by rw [toMul_add,
        Subgroup.coe_mul, StableComponentGroup.mk_blockSumGL, hux, hvy]),
      indexFun_eq hι hπ h hu hux, indexFun_eq hι hπ h hv hvy,
      unitaryIndex_blockSumGL hι hπ h hu hv]

/-- **The index map on a unitary representative.** If the class `x` of `K₁(Q)` is the class of a
unitary matrix `u` over `Q⁺`, then `δ₁ x` is the index of `u`. -/
theorem indexMap_eq (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {x : Additive (UnitizationKOne ℂ Q)} {k : ℕ}
    {u : GL (Fin k) (Unitization ℂ Q)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) ∈ unitary _)
    (hx : (x.toMul : StableComponentGroup (Unitization ℂ Q)) = StableComponentGroup.mk _ k u) :
    indexMap ι π hι hπ h x =
      unitaryIndex ι π hι hπ h (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) hu :=
  indexFun_eq hι hπ h hu hx.symm

/-- **The index map on a unitary of any size.** For a unitary matrix `u` over `Q⁺` indexed by any
finite type `n` and a relabelling `σ : n ≃ Fin k`, the index map sends the class of `u`, relabelled
by `σ`, to the index of `u`. -/
theorem indexMap_mk_toUnits_reindex (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {k : ℕ} (σ : n ≃ Fin k) {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) :
    indexMap ι π hι hπ h (Additive.ofMul (UnitizationKOne.equivStableComponentGroup.symm
        (StableComponentGroup.mk _ k (Unitary.toUnits ⟨reindex σ σ u,
          submatrix_equiv_mem_unitary.2 hu⟩)))) =
      unitaryIndex ι π hι hπ h u hu := by
  rw [indexMap_eq hι hπ h (u := Unitary.toUnits ⟨reindex σ σ u, submatrix_equiv_mem_unitary.2 hu⟩)
    (submatrix_equiv_mem_unitary.2 hu)
    (by rw [toMul_ofMul, UnitizationKOne.coe_equivStableComponentGroup_symm_apply])]
  exact unitaryIndex_reindex hι hπ h σ hu

/-- For a star homomorphism `ψ : B → Q`, the index map sends the image under `K₁(ψ)` of the class of
a unitary `u` over `B⁺` to the index of the unitary `ψ⁺(u)`. -/
private theorem indexMap_toAdditive_map (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {B : Type*} [NonUnitalCStarAlgebra B] (ψ : B →⋆ₙₐ[ℂ] Q)
    {x : Additive (UnitizationKOne ℂ B)} {k : ℕ} {u : GL (Fin k) (Unitization ℂ B)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ B)) ∈ unitary _)
    (hux : StableComponentGroup.mk _ k u = x.toMul) :
    indexMap ι π hι hπ h (MonoidHom.toAdditive (UnitizationKOne.map ψ) x) =
      unitaryIndex ι π hι hπ h ((u : Matrix (Fin k) (Fin k) (Unitization ℂ B)).map
        (Unitization.starMap ψ)) (Matrix.map_mem_unitary
          (Unitization.starMap ψ : Unitization ℂ B →+* Unitization ℂ Q)
          (map_star (Unitization.starMap ψ)) hu) := by
  -- The image of `u` in `GLₖ(Q⁺)` is a unitary representative of the image of `x`.
  let φ : Unitization ℂ B →+* Unitization ℂ Q := (Unitization.starMap ψ :)
  have hv : ((Units.map φ.mapMatrix.toMonoidHom u : GL (Fin k) (Unitization ℂ Q)) :
      Matrix (Fin k) (Fin k) (Unitization ℂ Q)) =
        (u : Matrix (Fin k) (Fin k) (Unitization ℂ B)).map (Unitization.starMap ψ) := by
    simp [φ]
  have hvu : ((Units.map φ.mapMatrix.toMonoidHom u : GL (Fin k) (Unitization ℂ Q)) :
      Matrix (Fin k) (Fin k) (Unitization ℂ Q)) ∈ unitary _ := by
    rw [hv]
    exact Matrix.map_mem_unitary φ (map_star (Unitization.starMap ψ)) hu
  rw [indexMap_eq hι hπ h hvu (by rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    UnitizationKOne.coe_map, ← hux, StableComponentGroup.map_mk])]
  simp only [hv]

/-- The index of a unitary dies in `K₀(A)`: `ι⁺(e) = W diag(1, 0) W⋆` is unitarily equivalent to
`diag(1, 0)` over `A⁺`. -/
theorem map_unitaryIndex_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) :
    UnitizationKZero.map ι (unitaryIndex ι π hι hπ h u hu) = 0 := by
  obtain ⟨e, he, W, hW, hWu, heW⟩ := exists_lift hι hπ h hu
  apply Subtype.ext
  rw [UnitizationKZero.coe_map, coe_unitaryIndex_eq hι hπ h hu hW hWu he heW, map_sub,
    ProjectionKZero.map_of_mk, ProjectionKZero.map_of_mk, ZeroMemClass.coe_zero, sub_eq_zero]
  congr 1
  rw [ProjectionMonoid.mk_eq_mk_iff, NonUnitalStarRingHom.coe_ofClass, heW,
    Matrix.map_one _ (map_zero _) (map_one _)]
  exact (IsStarProjection.fromBlocks_one_zero.isMurrayVonNeumannEquivalent_mul_mul_star
    hW).symm.trans (IsStarProjection.one _).isMurrayVonNeumannEquivalent_fromBlocks_zero.symm

/-- **`K₀(ι) ∘ δ₁ = 0`.** The index map followed by the map `K₀(J) → K₀(A)` is zero. -/
theorem map_comp_indexMap_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (UnitizationKZero.map ι).comp (indexMap ι π hι hπ h) = 0 := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨k, u, hu, hux⟩ := StableComponentGroup.exists_mem_unitary_mk_eq
    (x.toMul : StableComponentGroup (Unitization ℂ Q))
  rw [AddMonoidHom.comp_apply, indexMap_eq hι hπ h hu hux.symm, map_unitaryIndex_eq_zero,
    zero_apply]

/-- **`δ₁ ∘ K₁(π) = 0`.** The map `K₁(A) → K₁(Q)` followed by the index map is zero: the image of
a unitary over `A⁺` lifts to it. -/
theorem indexMap_comp_map_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (indexMap ι π hι hπ h).comp (MonoidHom.toAdditive (UnitizationKOne.map π)) = 0 := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨k, u, hu, hux⟩ := StableComponentGroup.exists_mem_unitary_mk_eq
    (x.toMul : StableComponentGroup (Unitization ℂ A))
  -- The image of `x` is the class of `π⁺(u)`, which lifts to the unitary `u`.
  rw [AddMonoidHom.comp_apply, zero_apply, indexMap_toAdditive_map hι hπ h π hu hux]
  exact unitaryIndex_eq_zero_of_map_eq hι hπ h _ hu rfl

/-- **The partial isometry formula.** If a unitary `u` over `Q⁺` lifts to `v` over `A⁺` whose
defects `1 - v⋆v` and `1 - vv⋆` are the images of projections `f` and `f'` over `J⁺`, then the index
of `u` is `[f] - [f']`, that is `[1 - v⋆v] - [1 - vv⋆]`. Such a `v` is a partial isometry, and for a
partial isometry lift the defects vanish modulo `J`, so that `f` and `f'` exist
(`TauCeti.UnitizationKOne.exists_isStarProjection_map_eq_of_map_eq_zero`). The unitary dilation
`[[v, 1 - vv⋆], [1 - v⋆v, v⋆]]` of `v` (`IsStarPartialIsometry.fromBlocks_mem_unitary`) lifts
`diag(u, u⋆)` and conjugates `diag(1, 0)` to `diag(vv⋆, 1 - v⋆v)`. -/
theorem coe_unitaryIndex_eq_of_map_eq_one_sub (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) {u : Matrix n n (Unitization ℂ Q)}
    (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))) {v : Matrix n n (Unitization ℂ A)}
    (hvu : v.map (Unitization.starMap π) = u) {f f' : Matrix n n (Unitization ℂ J)}
    (hf : IsStarProjection f) (hf' : IsStarProjection f')
    (hfv : f.map (Unitization.starMap ι) = 1 - star v * v)
    (hf'v : f'.map (Unitization.starMap ι) = 1 - v * star v) :
    (unitaryIndex ι π hι hπ h u hu : ProjectionKZero (Unitization ℂ J)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk f hf) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk f' hf') := by
  -- `v⋆v = 1 - ι⁺(f)` is a projection, so `v` is a partial isometry.
  have hv : IsStarPartialIsometry v := by
    -- Mathlib's proof that the star of `Mₙ(A⁺)` is proper needs a star order on `A⁺`: we use the
    -- spectral order of the C⋆-algebra `A⁺`.
    let _ := CStarAlgebra.spectralOrder (Unitization ℂ A)
    let _ := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
    exact .of_star_mul_self_eq (hfv ▸ hf.matrix_map (Unitization.starMap ι)).one_sub
      (sub_sub_cancel _ _).symm
  -- The unitary dilation of `v` lifts `diag(u, u⋆)` and conjugates `diag(1, 0)` to
  -- `diag(vv⋆, 1 - v⋆v)`.
  obtain ⟨W, hW, hWu, hP⟩ : ∃ W ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)),
      W.map (Unitization.starMap π) = fromBlocks u 0 0 (star u) ∧
        W * fromBlocks 1 0 0 0 * star W = fromBlocks (v * star v) 0 0 (1 - star v * v) :=
    ⟨_, hv.fromBlocks_mem_unitary, map_fromBlocks_one_sub_eq hu hvu,
      hv.fromBlocks_mul_fromBlocks_mul_star⟩
  -- The final projection `vv⋆` lifts `uu⋆ = 1`, so it is the image of a projection `g` over `J⁺`.
  have hvv : (v * star v).map (Unitization.starMap π) = 1 := by
    rw [Matrix.map_mul, star_map, hvu, Unitary.mul_star_self_of_mem hu]
  obtain ⟨g, hg, hgv⟩ := exists_isStarProjection_map_eq_of_map_eq_map_algebraMap hι h
    hv.isStarProjection_mul_star_self (N := 1)
    (by rw [hvv, Matrix.map_one _ (map_zero _) (map_one _)])
  -- `g` and `f'` are orthogonal with sum `1`, so `[g] + [f'] = [1ₙ]`.
  have hinj := Matrix.map_injective (m := n) (n := n) (Unitization.starMap_injective hι)
  have hgf' : g * f' = 0 := hinj <| by
    dsimp only
    rw [Matrix.map_mul, hgv, hf'v, Matrix.map_zero _ (map_zero _), mul_sub, mul_one, ← mul_assoc,
      hv.mul_star_mul_self, sub_self]
  have h1 : ProjectionMonoid.mk (1 : Matrix n n (Unitization ℂ J)) (.one _) =
      ProjectionMonoid.mk g hg + ProjectionMonoid.mk f' hf' := by
    rw [← ProjectionMonoid.mk_add_of_mul_eq_zero hg hf' hgf']
    congr 1
    refine hinj ?_
    dsimp only
    rw [Matrix.map_add _ (map_add _), hgv, hf'v, Matrix.map_one _ (map_zero _) (map_one _),
      add_sub_cancel]
  have heW : (fromBlocks g 0 0 f).map (Unitization.starMap ι) =
      W * fromBlocks 1 0 0 0 * star W := by
    rw [hP, fromBlocks_map, hgv, hfv, Matrix.map_zero _ (map_zero _)]
  rw [coe_unitaryIndex_eq hι hπ h hu hW hWu (hg.fromBlocks_zero₁₂_zero₂₁ hf) heW,
    ProjectionMonoid.mk_fromBlocks hg hf, h1, map_add, map_add]
  abel

section Naturality

variable {J' A' Q' : Type*} [NonUnitalSemiring J'] [StarRing J'] [Module ℂ J']
  [IsScalarTower ℂ J' J'] [SMulCommClass ℂ J' J'] [StarModule ℂ J'] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra Q'] {ι' : J' →⋆ₙₐ[ℂ] A'} {π' : A' →⋆ₙₐ[ℂ] Q'}
  {α : J →⋆ₙₐ[ℂ] J'} {β : A →⋆ₙₐ[ℂ] A'} {γ : Q →⋆ₙₐ[ℂ] Q'}

/-- **Naturality of the index.** For a morphism of extensions, given by star homomorphisms
`α : J → J'`, `β : A → A'` and `γ : Q → Q'` with `β ∘ ι = ι' ∘ α` and `π' ∘ β = γ ∘ π`, the map
`K₀(α)` sends the index of `u` to the index of `γ⁺(u)`: `β⁺` maps a unitary lift of `diag(u, u⋆)`
to one of `diag(γ⁺(u), γ⁺(u)⋆)`, and `α⁺` maps the projection of the index to the projection for
the image. -/
theorem map_unitaryIndex (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (hι' : Function.Injective ι') (hπ' : Function.Surjective π')
    (h' : Function.Exact ι' π') (hαβ : β.comp ι = ι'.comp α) (hβγ : π'.comp β = γ.comp π)
    {u : Matrix n n (Unitization ℂ Q)} (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q)))
    (hu' : u.map (Unitization.starMap γ) ∈ unitary (Matrix n n (Unitization ℂ Q'))) :
    UnitizationKZero.map α (unitaryIndex ι π hι hπ h u hu) =
      unitaryIndex ι' π' hι' hπ' h' (u.map (Unitization.starMap γ)) hu' := by
  obtain ⟨e, he, W, hW, hWu, heW⟩ := exists_lift hι hπ h hu
  have hW' : W.map (Unitization.starMap β) ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A')) :=
    Matrix.map_mem_unitary (Unitization.starMap β : Unitization ℂ A →+* Unitization ℂ A')
      (map_star (Unitization.starMap β)) hW
  have hW'u : (W.map (Unitization.starMap β)).map (Unitization.starMap π') =
      fromBlocks (u.map (Unitization.starMap γ)) 0 0 (star (u.map (Unitization.starMap γ))) := by
    rw [Matrix.map_map, Unitization.starMap_comp_starMap_of_comp_eq hβγ, ← Matrix.map_map, hWu,
      fromBlocks_map, star_map, Matrix.map_zero _ (map_zero _)]
  have he'W : (e.map (Unitization.starMap α)).map (Unitization.starMap ι') =
      W.map (Unitization.starMap β) * fromBlocks 1 0 0 0 *
        star (W.map (Unitization.starMap β)) := by
    rw [Matrix.map_map, ← Unitization.starMap_comp_starMap_of_comp_eq hαβ, ← Matrix.map_map, heW,
      Matrix.map_mul, Matrix.map_mul, star_map, fromBlocks_map,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
  apply Subtype.ext
  rw [UnitizationKZero.coe_map, coe_unitaryIndex_eq hι hπ h hu hW hWu he heW,
    coe_unitaryIndex_eq hι' hπ' h' hu' hW' hW'u (he.matrix_map _) he'W, map_sub,
    ProjectionKZero.map_of_mk, ProjectionKZero.map_of_mk]
  simp only [NonUnitalStarRingHom.coe_ofClass, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Naturality of the index map.** A morphism of extensions, given by star homomorphisms
`α : J → J'`, `β : A → A'` and `γ : Q → Q'` with `β ∘ ι = ι' ∘ α` and `π' ∘ β = γ ∘ π`, intertwines
the index maps: `δ₁' ∘ K₁(γ) = K₀(α) ∘ δ₁`. -/
theorem indexMap_comp_map (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (hι' : Function.Injective ι') (hπ' : Function.Surjective π')
    (h' : Function.Exact ι' π') (hαβ : β.comp ι = ι'.comp α) (hβγ : π'.comp β = γ.comp π) :
    (indexMap ι' π' hι' hπ' h').comp (MonoidHom.toAdditive (UnitizationKOne.map γ)) =
      (UnitizationKZero.map α).comp (indexMap ι π hι hπ h) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨k, u, hu, hux⟩ := StableComponentGroup.exists_mem_unitary_mk_eq
    (x.toMul : StableComponentGroup (Unitization ℂ Q))
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    indexMap_toAdditive_map hι' hπ' h' γ hu hux, indexMap_eq hι hπ h hu hux.symm]
  exact (map_unitaryIndex hι hπ h hι' hπ' h' hαβ hβγ hu _).symm

end Naturality

end Index

end UnitizationKOne

end TauCeti
