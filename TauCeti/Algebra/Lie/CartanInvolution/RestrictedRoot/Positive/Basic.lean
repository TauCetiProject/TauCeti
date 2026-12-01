/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
public import Mathlib.Algebra.Lie.Engel

/-!
# Positive restricted root spaces and positive restricted root systems

Let `𝔞` be a submodule of a Lie algebra `L` over an ordered ring and `H₀ ∈ 𝔞`. The restricted
roots `λ` with `λ(H₀) > 0` form the positive restricted roots `Σ⁺(H₀)`
(`Submodule.positiveRestrictedRoots 𝔞 H₀`), and the sum of their restricted root spaces is

`𝔫 = ⊕_{λ ∈ Σ⁺} 𝔤_λ` (`Submodule.positiveRestrictedRootSpace 𝔞 H₀`, equal to
`⨆ μ ∈ 𝔞.positiveRestrictedRoots H₀, 𝔞.restrictedRootSpace μ` by
`Submodule.positiveRestrictedRootSpace_eq_iSup_positiveRestrictedRoots`).

A subset `S ⊆ 𝔞*` is a positive restricted root system (`Submodule.IsPositiveRestrictedRootSystem`)
if it equals `𝔞.positiveRestrictedRoots H₀` for some regular `H₀ ∈ 𝔞`. Over a linearly ordered
ring with `𝔞 ⊆ 𝔭`, `S` is closed under sums in `Σ`, disjoint from `-S`, partitions `Σ` as
`S ∪ (-S)`, and satisfies `2 * S.ncard = 𝔞.restrictedRoots.ncard`. Existence and the bijection with
bases of `Σ_indiv` are in `TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive.System`.

Since `[𝔤_λ, 𝔤_μ] ⊆ 𝔤_{λ + μ}` and `λ(H₀) > 0`, `μ(H₀) ≥ 0` give `(λ + μ)(H₀) > 0`, the space `𝔫` is
a Lie subalgebra (`Submodule.positiveRestrictedRootSubalgebra`), normalized by `𝔞` and by the
centralizer `𝔤_0` of `𝔞`. If `L` is Noetherian, each `ad x`, `x ∈ 𝔫`, strictly raises the value at
`H₀` of the restricted roots involved, which takes finitely many values, so a power of `ad x` kills
`𝔫` and `𝔫` is a nilpotent Lie algebra. If moreover the restricted root spaces span `L`, `ad x` is
nilpotent on `L`, and by Engel's theorem `𝔫` acts nilpotently on `L`. For an automorphism `θ`
with `𝔞 ⊆ 𝔭`, `θ` maps `𝔫` onto the negative counterpart `𝔫⁻ = positiveRestrictedRootSpace 𝔞 (-H₀)`,
and `𝔤_0 + 𝔫` meets `𝔫⁻` trivially.

For a Cartan involution of a real Lie algebra and an abelian `𝔞 ⊆ 𝔭` these hypotheses hold. For
`𝔞` maximal abelian and `H₀` regular, `𝔫` is the Lie algebra of the nilpotent factor `N` of the
Iwasawa decomposition `G = KAN` of a real semisimple Lie group, and an ideal of the minimal
parabolic subalgebra `𝔤_0 ⊕ 𝔫 = 𝔪 ⊕ 𝔞 ⊕ 𝔫`. The Lie algebra decompositions `𝔤₀ = 𝔫⁻ ⊕ 𝔤_0 ⊕ 𝔫`
and `𝔤₀ = 𝔨 ⊕ 𝔞 ⊕ 𝔫` are in `TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Iwasawa`.

## Main definitions

* `Submodule.positiveRestrictedRoots`: the positive restricted roots `{λ ∈ Σ | 0 < λ(H₀)}`
  associated to `H₀ ∈ 𝔞`.
* `Submodule.IsPositiveRestrictedRootSystem`: predicate that `S ⊆ Σ` arises from some regular
  element `H₀ ∈ 𝔞`.
* `Submodule.positiveRestrictedRootSpace`: the sum `𝔫` of the restricted root spaces of the
  restricted roots positive at `H₀`.
* `Submodule.positiveRestrictedRootSubalgebra`: `𝔫` as a Lie subalgebra.

## Main results

* `Submodule.positiveRestrictedRootSpace_eq_iSup_positiveRestrictedRoots`:
  `𝔫 = ⨆ μ ∈ 𝔞.positiveRestrictedRoots H₀, 𝔞.restrictedRootSpace μ`.
* `Submodule.positiveRestrictedRoots_union_neg`,
  `Submodule.IsPositiveRestrictedRootSystem.union_neg`,
  `Submodule.IsPositiveRestrictedRootSystem.two_mul_ncard`: partition `Σ = S ∪ (-S)` and
  cardinality identity `2 * S.ncard = 𝔞.restrictedRoots.ncard`.
* `Submodule.positiveRestrictedRootSpace_le_iff`: `𝔫 ≤ N` exactly when `𝔤_λ ≤ N` for every `λ`
  with `λ(H₀) > 0`; `Submodule.apply_mem_of_mem_positiveRestrictedRootSpace` is its form for the
  image of `𝔫` under a linear map.
* `Submodule.lie_mem_positiveRestrictedRootSpace`: `[𝔫, 𝔫] ⊆ 𝔫`.
* `Submodule.lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace`: `[𝔤_μ, 𝔫] ⊆ 𝔫` for
  `μ(H₀) ≥ 0`, in particular for `μ = 0`.
* `Submodule.lie_mem_positiveRestrictedRootSpace_of_mem`: `[𝔞, 𝔫] ⊆ 𝔫`.
* `Submodule.disjoint_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace`: `𝔤_0 + 𝔫` and
  `𝔫⁻` are independent; `Submodule.disjoint_restrictedRootSpace_zero_positiveRestrictedRootSpace`
  and `Submodule.disjoint_positiveRestrictedRootSpace`: `𝔤_0 ∩ 𝔫 = 0`, and `𝔞 ∩ 𝔫 = 0` for abelian
  `𝔞`.
* `LieEquiv.map_positiveRestrictedRootSpace`: `θ 𝔫 = 𝔫⁻` for `𝔞 ⊆ 𝔭`.
* `Submodule.lieRing_isNilpotent_positiveRestrictedRootSubalgebra`: `𝔫` is a nilpotent Lie
  algebra if `L` is torsion-free and Noetherian over a linearly ordered commutative ring;
  `LieEquiv.IsCartanInvolution.lieRing_isNilpotent_positiveRestrictedRootSubalgebra` is its form
  for a Lie algebra with a Cartan involution.
* `Submodule.isNilpotent_ad_of_mem_positiveRestrictedRootSpace`,
  `Submodule.lieModule_isNilpotent_positiveRestrictedRootSubalgebra`: if moreover the restricted
  root spaces span `L`, `ad x` is nilpotent for `x ∈ 𝔫` and `𝔫` acts nilpotently on `L`.
* `LieEquiv.IsCartanInvolution.lieModule_isNilpotent_positiveRestrictedRootSubalgebra`: the same
  for a Cartan involution of a real Lie algebra and an abelian `𝔞 ⊆ 𝔭`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, Proposition 6.40 and
  the definition of `𝔫` before Proposition 6.43; §5.
-/

public section

open LieAlgebra Module

namespace Submodule

section Positive

variable {R L : Type*} [CommRing R] [LT R] [LieRing L] [LieAlgebra R L]

/-- The **positive restricted roots** defined by `H₀ ∈ 𝔞`: those restricted roots `λ ∈ Σ`
with `0 < λ(H₀)`. -/
def positiveRestrictedRoots (𝔞 : Submodule R L) (H₀ : 𝔞) : Set (Dual R 𝔞) :=
  {μ ∈ 𝔞.restrictedRoots | 0 < μ H₀}

/-- Predicate that a subset `S ⊆ 𝔞*` is the system of **positive restricted roots** cut out by
some regular element `H₀ ∈ 𝔞`. -/
def IsPositiveRestrictedRootSystem (𝔞 : Submodule R L) (S : Set (Dual R 𝔞)) : Prop :=
  ∃ H₀ : 𝔞,
    (∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) ∧ S = 𝔞.positiveRestrictedRoots H₀

variable {𝔞 : Submodule R L} {H₀ : 𝔞} {μ : Dual R 𝔞}

@[simp]
theorem mem_positiveRestrictedRoots :
    μ ∈ 𝔞.positiveRestrictedRoots H₀ ↔ μ ∈ 𝔞.restrictedRoots ∧ 0 < μ H₀ :=
  Iff.rfl

/-- Every positive restricted root is a restricted root. -/
theorem positiveRestrictedRoots_subset :
    𝔞.positiveRestrictedRoots H₀ ⊆ 𝔞.restrictedRoots :=
  fun _ h ↦ h.left

/-- A positive restricted root pairs positively with `H₀`. -/
theorem pos_of_mem_positiveRestrictedRoots (hμ : μ ∈ 𝔞.positiveRestrictedRoots H₀) :
    0 < μ H₀ :=
  hμ.right

/-- Every positive restricted root is nonzero. -/
theorem ne_zero_of_mem_positiveRestrictedRoots (hμ : μ ∈ 𝔞.positiveRestrictedRoots H₀) :
    μ ≠ 0 :=
  (mem_restrictedRoots.mp hμ.left).left

/-- If `R` is a domain and `L` is torsion-free and Noetherian over `R`, there are finitely many
positive restricted roots. -/
theorem finite_positiveRestrictedRoots [IsDomain R] [IsTorsionFree R L] [IsNoetherian R L] :
    (𝔞.positiveRestrictedRoots H₀).Finite :=
  finite_restrictedRoots.subset positiveRestrictedRoots_subset

/-- The zero subspace has no positive restricted roots. -/
@[simp]
theorem positiveRestrictedRoots_bot (H : (⊥ : Submodule R L)) :
    (⊥ : Submodule R L).positiveRestrictedRoots H = ∅ := by
  simp [positiveRestrictedRoots]

theorem isPositiveRestrictedRootSystem_iff {S : Set (Dual R 𝔞)} :
    𝔞.IsPositiveRestrictedRootSystem S ↔
      ∃ H₀ : 𝔞,
        (∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) ∧
          S = 𝔞.positiveRestrictedRoots H₀ :=
  Iff.rfl

/-- Every member of a positive restricted root system is a restricted root. -/
theorem IsPositiveRestrictedRootSystem.subset {S : Set (Dual R 𝔞)}
    (hS : 𝔞.IsPositiveRestrictedRootSystem S) :
    S ⊆ 𝔞.restrictedRoots := by
  obtain ⟨_, _, rfl⟩ := hS
  exact positiveRestrictedRoots_subset

/-- A positive restricted root system is finite under domain, torsion-free, and Noetherian
hypotheses. -/
theorem IsPositiveRestrictedRootSystem.finite [IsDomain R] [IsTorsionFree R L] [IsNoetherian R L]
    {S : Set (Dual R 𝔞)} (hS : 𝔞.IsPositiveRestrictedRootSystem S) : S.Finite :=
  finite_restrictedRoots.subset hS.subset

end Positive

section Preorder

variable {R L : Type*} [CommRing R] [Preorder R] [LieRing L] [LieAlgebra R L]
  {𝔞 : Submodule R L} {H₀ : 𝔞} {μ : Dual R 𝔞} {x y : L}

/-- The positive restricted root space `𝔫 = ⊕_{λ ∈ Σ⁺} 𝔤_λ` of a submodule `𝔞` and `H₀ ∈ 𝔞`: the
sum of the restricted root spaces `𝔤_λ` of the restricted roots `λ` with `λ(H₀) > 0`. -/
def positiveRestrictedRootSpace (𝔞 : Submodule R L) (H₀ : 𝔞) : Submodule R L :=
  ⨆ (μ ∈ 𝔞.restrictedRoots) (_ : 0 < μ H₀), 𝔞.restrictedRootSpace μ

/-- `𝔫` is the supremum of the restricted root spaces indexed by
`𝔞.positiveRestrictedRoots H₀`. -/
theorem positiveRestrictedRootSpace_eq_iSup_positiveRestrictedRoots :
    𝔞.positiveRestrictedRootSpace H₀ =
      ⨆ μ ∈ 𝔞.positiveRestrictedRoots H₀, 𝔞.restrictedRootSpace μ := by
  simp only [positiveRestrictedRootSpace, positiveRestrictedRoots, Set.mem_ofPred_eq, iSup_and]

/-- `𝔫` is the sum of the restricted root spaces of all functionals positive at `H₀`: those that
are not restricted roots contribute `0`. -/
theorem positiveRestrictedRootSpace_eq_iSup :
    𝔞.positiveRestrictedRootSpace H₀ =
      ⨆ (μ : Dual R 𝔞) (_ : 0 < μ H₀), 𝔞.restrictedRootSpace μ := by
  refine le_antisymm (iSup₂_le fun μ _ ↦ iSup_le fun h ↦ le_iSup₂_of_le μ h le_rfl)
    (iSup₂_le fun μ h ↦ ?_)
  by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
  · exact hbot.le.trans bot_le
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ h
  exact le_iSup₂_of_le μ (mem_restrictedRoots.mpr ⟨hμ, hbot⟩) (le_iSup_of_le h le_rfl)

/-- `𝔫` contains the restricted root space of every functional positive at `H₀`. -/
theorem restrictedRootSpace_le_positiveRestrictedRootSpace (h : 0 < μ H₀) :
    𝔞.restrictedRootSpace μ ≤ 𝔞.positiveRestrictedRootSpace H₀ := by
  rw [positiveRestrictedRootSpace_eq_iSup]
  exact le_iSup₂_of_le μ h le_rfl

/-- `𝔫` lies in a submodule `N` exactly when `N` contains the restricted root space of every
functional positive at `H₀`. -/
theorem positiveRestrictedRootSpace_le_iff {N : Submodule R L} :
    𝔞.positiveRestrictedRootSpace H₀ ≤ N ↔
      ∀ μ : Dual R 𝔞, 0 < μ H₀ → 𝔞.restrictedRootSpace μ ≤ N := by
  rw [positiveRestrictedRootSpace_eq_iSup]
  exact iSup₂_le_iff

/-- A linear map sends `𝔫` into a submodule `N` when it sends the restricted root space of every
functional positive at `H₀` into `N`. -/
theorem apply_mem_of_mem_positiveRestrictedRootSpace {M : Type*} [AddCommGroup M] [Module R M]
    {N : Submodule R M} (f : L →ₗ[R] M)
    (hf : ∀ μ : Dual R 𝔞, 0 < μ H₀ → ∀ z ∈ 𝔞.restrictedRootSpace μ, f z ∈ N)
    (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) : f y ∈ N :=
  mem_comap.mp <| positiveRestrictedRootSpace_le_iff.mpr
    (fun μ hμ z hz ↦ mem_comap.mpr (hf μ hμ z hz)) hy

/-- **`𝔞` normalizes `𝔫`**: `[x, y] ∈ 𝔫` for `x ∈ 𝔞` and `y ∈ 𝔫`. -/
theorem lie_mem_positiveRestrictedRootSpace_of_mem (hx : x ∈ 𝔞)
    (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) :
    ⁅x, y⁆ ∈ 𝔞.positiveRestrictedRootSpace H₀ := by
  rw [← ad_apply R]
  refine apply_mem_of_mem_positiveRestrictedRootSpace _ (fun μ hμ z hz ↦ ?_) hy
  rw [ad_apply, mem_restrictedRootSpace.mp hz ⟨x, hx⟩]
  exact smul_mem _ _ (restrictedRootSpace_le_positiveRestrictedRootSpace hμ hz)

/-- The zero subspace has `𝔫 = 0`: it has no restricted roots. -/
@[simp]
theorem positiveRestrictedRootSpace_bot (H₀ : (⊥ : Submodule R L)) :
    (⊥ : Submodule R L).positiveRestrictedRootSpace H₀ = ⊥ := by
  simp [positiveRestrictedRootSpace]

/-- `𝔤_0` and `𝔫` are independent. -/
theorem disjoint_restrictedRootSpace_zero_positiveRestrictedRootSpace [IsDomain R]
    [IsTorsionFree R L] :
    Disjoint (𝔞.restrictedRootSpace 0) (𝔞.positiveRestrictedRootSpace H₀) := by
  refine (iSupIndep_restrictedRootSpace.disjoint_biSup (y := {μ | 0 < μ H₀})
    (by simp)).mono_right ?_
  exact positiveRestrictedRootSpace_le_iff.mpr fun μ hμ ↦ le_biSup _ hμ

/-- An abelian submodule `𝔞` and `𝔫` are independent. -/
theorem disjoint_positiveRestrictedRootSpace [IsDomain R] [IsTorsionFree R L]
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) : Disjoint 𝔞 (𝔞.positiveRestrictedRootSpace H₀) :=
  disjoint_restrictedRootSpace_zero_positiveRestrictedRootSpace.mono_left
    (le_restrictedRootSpace_zero hab)

end Preorder

section OrderedRing

variable {R L : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] [LieRing L]
  [LieAlgebra R L] {𝔞 : Submodule R L} {H₀ : 𝔞} {μ : Dual R 𝔞} {x y : L}

/-- **`[𝔤_μ, 𝔫] ⊆ 𝔫` for `μ(H₀) ≥ 0`**: the bracket raises the value at `H₀`. -/
theorem lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace (hμ : 0 ≤ μ H₀)
    (hx : x ∈ 𝔞.restrictedRootSpace μ) (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) :
    ⁅x, y⁆ ∈ 𝔞.positiveRestrictedRootSpace H₀ := by
  rw [← ad_apply R]
  refine apply_mem_of_mem_positiveRestrictedRootSpace _ (fun ν hν z hz ↦ ?_) hy
  rw [ad_apply]
  refine restrictedRootSpace_le_positiveRestrictedRootSpace ?_ (lie_mem_restrictedRootSpace hx hz)
  rw [LinearMap.add_apply]
  exact add_pos_of_nonneg_of_pos hμ hν

/-- **The centralizer `𝔤_0` of `𝔞` normalizes `𝔫`.** -/
theorem lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace_zero
    (hx : x ∈ 𝔞.restrictedRootSpace 0) (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) :
    ⁅x, y⁆ ∈ 𝔞.positiveRestrictedRootSpace H₀ :=
  lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace le_rfl hx hy

/-- **`𝔫` is closed under the bracket.** -/
theorem lie_mem_positiveRestrictedRootSpace (hx : x ∈ 𝔞.positiveRestrictedRootSpace H₀)
    (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) : ⁅x, y⁆ ∈ 𝔞.positiveRestrictedRootSpace H₀ := by
  rw [← lie_skew, neg_mem_iff, ← ad_apply R]
  refine apply_mem_of_mem_positiveRestrictedRootSpace _ (fun μ hμ z hz ↦ ?_) hx
  rw [ad_apply, ← lie_skew, neg_mem_iff]
  exact lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace hμ.le hz hy

variable (𝔞 H₀) in
/-- The positive restricted root space `𝔫 = ⊕_{λ ∈ Σ⁺} 𝔤_λ` as a Lie subalgebra. -/
def positiveRestrictedRootSubalgebra : LieSubalgebra R L where
  toSubmodule := 𝔞.positiveRestrictedRootSpace H₀
  lie_mem' := lie_mem_positiveRestrictedRootSpace

@[simp]
theorem toSubmodule_positiveRestrictedRootSubalgebra :
    (𝔞.positiveRestrictedRootSubalgebra H₀).toSubmodule = 𝔞.positiveRestrictedRootSpace H₀ :=
  SetLike.ext fun _ ↦ Iff.rfl

@[simp]
theorem mem_positiveRestrictedRootSubalgebra :
    x ∈ 𝔞.positiveRestrictedRootSubalgebra H₀ ↔ x ∈ 𝔞.positiveRestrictedRootSpace H₀ :=
  Iff.rfl

/-- `𝔫⁻ = positiveRestrictedRootSpace 𝔞 (-H₀)` is the sum of the restricted root spaces of the
functionals negative at `H₀`. -/
theorem positiveRestrictedRootSpace_neg_le_iff {N : Submodule R L} :
    𝔞.positiveRestrictedRootSpace (-H₀) ≤ N ↔
      ∀ μ : Dual R 𝔞, μ H₀ < 0 → 𝔞.restrictedRootSpace μ ≤ N := by
  simp only [positiveRestrictedRootSpace_le_iff, map_neg, neg_pos]

/-- **`𝔤_0 + 𝔫` and `𝔫⁻` are independent**: the restricted root spaces of functionals with
`λ(H₀) ≥ 0` and with `λ(H₀) < 0` are independent. -/
theorem disjoint_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace [IsDomain R]
    [IsTorsionFree R L] :
    Disjoint (𝔞.restrictedRootSpace 0 ⊔ 𝔞.positiveRestrictedRootSpace H₀)
      (𝔞.positiveRestrictedRootSpace (-H₀)) := by
  refine (iSupIndep_restrictedRootSpace.disjoint_biSup_biSup
    (s := {μ | 0 ≤ μ H₀}) (t := {μ | μ H₀ < 0})
    (Set.disjoint_left.mpr fun μ h h' ↦ not_lt_of_ge h h')).mono
    (sup_le (le_biSup _ (by simp))
      (positiveRestrictedRootSpace_le_iff.mpr fun μ hμ ↦ le_biSup _ hμ.le))
    (positiveRestrictedRootSpace_neg_le_iff.mpr fun μ hμ ↦ le_biSup _ hμ)

end OrderedRing

/-! ### Nilpotence of `𝔫` -/

section LinearOrderedRing

variable {K L : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {𝔞 : Submodule K L} {H₀ : 𝔞} {ν : Dual K 𝔞} {x z : L}

/-- `ad x`, `x ∈ 𝔫`, carries `𝔤_ν` into the sum of the restricted root spaces of the functionals
whose value at `H₀` exceeds `ν(H₀)`. -/
private theorem lie_mem_iSup_lt_of_mem_positiveRestrictedRootSpace
    (hx : x ∈ 𝔞.positiveRestrictedRootSpace H₀) (hz : z ∈ 𝔞.restrictedRootSpace ν) :
    ⁅x, z⁆ ∈ ⨆ (μ : Dual K 𝔞) (_ : ν H₀ < μ H₀), 𝔞.restrictedRootSpace μ := by
  rw [← lie_skew, neg_mem_iff, ← ad_apply K]
  refine apply_mem_of_mem_positiveRestrictedRootSpace _ (fun μ hμ y hy ↦ ?_) hx
  have hlt : ν H₀ < (ν + μ) H₀ := by
    rw [LinearMap.add_apply]
    exact lt_add_of_pos_right _ hμ
  rw [ad_apply]
  exact mem_iSup_of_mem (ν + μ) (mem_iSup_of_mem hlt (lie_mem_restrictedRootSpace hz hy))

/-- `ad x`, `x ∈ 𝔫`, has a power killing the sum of the restricted root spaces of the functionals
whose value at `H₀` exceeds `t`. -/
private theorem exists_iSup_lt_le_ker_ad_pow [IsTorsionFree K L] [IsNoetherian K L]
    (hx : x ∈ 𝔞.positiveRestrictedRootSpace H₀) (t : K) :
    ∃ n : ℕ, ⨆ (μ : Dual K 𝔞) (_ : t < μ H₀), 𝔞.restrictedRootSpace μ ≤
      LinearMap.ker ((ad K L x) ^ n) := by
  have hfin : {μ : Dual K 𝔞 | 𝔞.restrictedRootSpace μ ≠ ⊥}.Finite :=
    finite_ne_bot_of_iSupIndep iSupIndep_restrictedRootSpace
  set F := hfin.toFinset
  -- By induction on the number of nonzero restricted root spaces with value `> t` at `H₀`, a power
  -- of `ad x` bounded by that number kills their sum.
  have key (n : ℕ) : ∀ t : K, (F.filter (t < · H₀)).card ≤ n →
      ⨆ (μ : Dual K 𝔞) (_ : t < μ H₀), 𝔞.restrictedRootSpace μ ≤
        LinearMap.ker ((ad K L x) ^ n) := by
    induction n with
    | zero =>
      intro t ht
      refine iSup₂_le fun μ hμ ↦ ?_
      by_contra hbot
      have hmem : μ ∈ F.filter (t < · H₀) := by
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, F]
        exact ⟨fun h ↦ hbot (h.le.trans bot_le), hμ⟩
      exact (Finset.card_pos.mpr ⟨μ, hmem⟩).ne' (Nat.le_zero.mp ht)
    | succ n ih =>
      intro t ht
      refine iSup₂_le fun μ hμ ↦ ?_
      by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
      · exact hbot.le.trans bot_le
      intro z hz
      have hsub : F.filter (μ H₀ < · H₀) ⊂ F.filter (t < · H₀) := by
        refine (Finset.ssubset_iff_of_subset fun ν h ↦ ?_).mpr ⟨μ, ?_, ?_⟩
        · simp only [Finset.mem_filter] at h ⊢
          exact ⟨h.1, hμ.trans h.2⟩
        · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, F]
          exact ⟨hbot, hμ⟩
        · simp
      have hz' := ih (μ H₀) (by have := Finset.card_lt_card hsub; omega)
        (lie_mem_iSup_lt_of_mem_positiveRestrictedRootSpace hx hz)
      rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, ad_apply]
      exact LinearMap.mem_ker.mp hz'
  exact ⟨_, key _ t le_rfl⟩

/-- **`ad x` is nilpotent for `x ∈ 𝔫`.** If the restricted root spaces of `𝔞` span a torsion-free
Noetherian Lie algebra `L` over a linearly ordered commutative ring, then `ad x` is nilpotent for
every `x` in the positive restricted root space `𝔫`. -/
theorem isNilpotent_ad_of_mem_positiveRestrictedRootSpace [IsTorsionFree K L] [IsNoetherian K L]
    (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
    (hx : x ∈ 𝔞.positiveRestrictedRootSpace H₀) : IsNilpotent (ad K L x) := by
  have hfin : {μ : Dual K 𝔞 | 𝔞.restrictedRootSpace μ ≠ ⊥}.Finite :=
    finite_ne_bot_of_iSupIndep iSupIndep_restrictedRootSpace
  -- Take `t` below the value at `H₀` of every functional with nonzero restricted root space.
  obtain ⟨b, hb⟩ := (hfin.image fun μ ↦ μ H₀).bddBelow
  obtain ⟨n, hn⟩ := exists_iSup_lt_le_ker_ad_pow hx (b - 1)
  refine ⟨n, LinearMap.ext fun y ↦ ?_⟩
  rw [LinearMap.zero_apply, ← LinearMap.mem_ker]
  refine hn ?_
  refine (hspan.symm.le.trans (iSup_le fun μ ↦ ?_)) mem_top
  by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
  · exact hbot.le.trans bot_le
  exact le_iSup₂_of_le μ ((sub_one_lt b).trans_le (hb ⟨μ, hbot, rfl⟩)) le_rfl

/-- **`𝔫` acts nilpotently on `L`.** If the restricted root spaces of `𝔞` span a torsion-free
Noetherian Lie algebra `L` over a linearly ordered commutative ring, the positive restricted root
subalgebra acts nilpotently on `L` by Engel's theorem. -/
theorem lieModule_isNilpotent_positiveRestrictedRootSubalgebra [IsTorsionFree K L]
    [IsNoetherian K L] (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤) :
    LieModule.IsNilpotent (𝔞.positiveRestrictedRootSubalgebra H₀) L := by
  refine (LieModule.isNilpotent_iff_forall' (R := K)).mpr fun x ↦ ?_
  convert isNilpotent_ad_of_mem_positiveRestrictedRootSpace (K := K) hspan x.property using 1
  ext y
  simp

/-- **`𝔫` is a nilpotent Lie algebra.** For a torsion-free Noetherian Lie algebra `L` over a
linearly ordered commutative ring, the positive restricted root subalgebra is nilpotent: for
`x ∈ 𝔫`, a power of `ad x` kills `𝔫`. -/
theorem lieRing_isNilpotent_positiveRestrictedRootSubalgebra [IsTorsionFree K L]
    [IsNoetherian K L] : LieRing.IsNilpotent (𝔞.positiveRestrictedRootSubalgebra H₀) := by
  refine (LieAlgebra.isNilpotent_iff_forall (R := K)).mpr fun x ↦ ?_
  obtain ⟨n, hn⟩ := exists_iSup_lt_le_ker_ad_pow x.property 0
  rw [← positiveRestrictedRootSpace_eq_iSup] at hn
  refine ⟨n, LinearMap.ext fun y ↦ Subtype.ext ?_⟩
  have h := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute
    ((𝔞.positiveRestrictedRootSubalgebra H₀).ad_comp_incl_eq x) n) y
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl] at h
  rw [LinearMap.mem_ker.mp (hn y.property)] at h
  rw [← h, LinearMap.zero_apply, ZeroMemClass.coe_zero]

end LinearOrderedRing

section Ordered

variable {R L : Type*} [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] [LieRing L]
  [LieAlgebra R L] {𝔞 : Submodule R L} {H₀ : 𝔞} {μ ν : Dual R 𝔞}

/-- Positive restricted roots are closed under sums that remain restricted roots. -/
theorem add_mem_positiveRestrictedRoots (hμ : μ ∈ 𝔞.positiveRestrictedRoots H₀)
    (hν : ν ∈ 𝔞.positiveRestrictedRoots H₀) (hadd : μ + ν ∈ 𝔞.restrictedRoots) :
    μ + ν ∈ 𝔞.positiveRestrictedRoots H₀ :=
  ⟨hadd, by simpa only [LinearMap.add_apply] using add_pos hμ.right hν.right⟩

/-- A positive restricted root system is closed under sums that remain restricted roots. -/
theorem IsPositiveRestrictedRootSystem.add_mem {S : Set (Dual R 𝔞)}
    (hS : 𝔞.IsPositiveRestrictedRootSystem S) (hμ : μ ∈ S) (hν : ν ∈ S)
    (hadd : μ + ν ∈ 𝔞.restrictedRoots) : μ + ν ∈ S := by
  obtain ⟨_, _, rfl⟩ := hS
  exact add_mem_positiveRestrictedRoots hμ hν hadd

/-- No positive restricted root system contains both `λ` and `-λ`. -/
theorem neg_notMem_positiveRestrictedRoots_of_mem
    (hμ : μ ∈ 𝔞.positiveRestrictedRoots H₀) :
    -μ ∉ 𝔞.positiveRestrictedRoots H₀ := by
  intro hneg
  exact hμ.right.not_gt (by simpa only [LinearMap.neg_apply, neg_pos] using hneg.right)

/-- A positive restricted root system cannot contain both `λ` and `-λ`. -/
theorem IsPositiveRestrictedRootSystem.neg_notMem_of_mem {S : Set (Dual R 𝔞)}
    (hS : 𝔞.IsPositiveRestrictedRootSystem S) (hμ : μ ∈ S) : -μ ∉ S := by
  obtain ⟨_, _, rfl⟩ := hS
  exact neg_notMem_positiveRestrictedRoots_of_mem hμ

/-- `Σ⁺(H₀)` and `-Σ⁺(H₀)` are disjoint. -/
theorem disjoint_positiveRestrictedRoots_neg :
    Disjoint (𝔞.positiveRestrictedRoots H₀)
      (Neg.neg '' 𝔞.positiveRestrictedRoots H₀) := by
  rw [Set.disjoint_left]
  rintro μ hμ ⟨ν, hν, rfl⟩
  exact neg_notMem_positiveRestrictedRoots_of_mem hν hμ

/-- A positive restricted root system is disjoint from its negative. -/
theorem IsPositiveRestrictedRootSystem.disjoint_neg {S : Set (Dual R 𝔞)}
    (hS : 𝔞.IsPositiveRestrictedRootSystem S) : Disjoint S (Neg.neg '' S) := by
  obtain ⟨_, _, rfl⟩ := hS
  exact disjoint_positiveRestrictedRoots_neg

end Ordered

section LinearOrdered

variable {R L : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [LieRing L]
  [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L} {𝔞 : Submodule R L}

/-- For a regular `H₀ ∈ 𝔞` and `λ ∈ Σ`, `-λ ∈ Σ⁺(H₀)` iff
`λ ∉ Σ⁺(H₀)`. -/
theorem neg_mem_positiveRestrictedRoots_iff_notMem (h𝔞 : 𝔞 ≤ θ.cartanP) {H₀ : 𝔞}
    (hreg : ∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) {μ : Dual R 𝔞}
    (hμ : μ ∈ 𝔞.restrictedRoots) :
    -μ ∈ 𝔞.positiveRestrictedRoots H₀ ↔ μ ∉ 𝔞.positiveRestrictedRoots H₀ := by
  have hneg : -μ ∈ 𝔞.restrictedRoots := (LieEquiv.neg_mem_restrictedRoots_iff h𝔞).mpr hμ
  simp only [mem_positiveRestrictedRoots, hμ, hneg, true_and, LinearMap.neg_apply, neg_pos]
  exact ⟨fun h hpos ↦ hpos.not_gt h, fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hreg μ hμ)⟩

/-- For any positive restricted root system `S` and `λ ∈ Σ`, `-λ ∈ S` iff `λ ∉ S`. -/
theorem IsPositiveRestrictedRootSystem.neg_mem_iff_notMem (h𝔞 : 𝔞 ≤ θ.cartanP)
    {S : Set (Dual R 𝔞)} (hS : 𝔞.IsPositiveRestrictedRootSystem S) {μ : Dual R 𝔞}
    (hμ : μ ∈ 𝔞.restrictedRoots) :
    -μ ∈ S ↔ μ ∉ S := by
  obtain ⟨H₀, hreg, rfl⟩ := hS
  exact neg_mem_positiveRestrictedRoots_iff_notMem h𝔞 hreg hμ

/-- For any positive restricted root system `S` and `λ ∈ Σ`, either `λ ∈ S` or
`-λ ∈ S`. -/
theorem IsPositiveRestrictedRootSystem.mem_or_neg_mem (h𝔞 : 𝔞 ≤ θ.cartanP)
    {S : Set (Dual R 𝔞)} (hS : 𝔞.IsPositiveRestrictedRootSystem S) {μ : Dual R 𝔞}
    (hμ : μ ∈ 𝔞.restrictedRoots) :
    μ ∈ S ∨ -μ ∈ S := by
  rw [hS.neg_mem_iff_notMem h𝔞 hμ]
  exact em _

/-- For a regular `H₀ ∈ 𝔞`, `Σ⁺(H₀) ∪ (-Σ⁺(H₀)) = Σ`. -/
theorem positiveRestrictedRoots_union_neg (h𝔞 : 𝔞 ≤ θ.cartanP) {H₀ : 𝔞}
    (hreg : ∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) :
    𝔞.positiveRestrictedRoots H₀ ∪ Neg.neg '' 𝔞.positiveRestrictedRoots H₀ =
      𝔞.restrictedRoots := by
  ext μ
  constructor
  · rintro (hμ | ⟨ν, hν, rfl⟩)
    · exact hμ.left
    · exact (LieEquiv.neg_mem_restrictedRoots_iff h𝔞).mpr hν.left
  · intro hμ
    by_cases hpos : μ ∈ 𝔞.positiveRestrictedRoots H₀
    · exact Or.inl hpos
    · refine Or.inr ⟨-μ, ?_, neg_neg μ⟩
      exact (neg_mem_positiveRestrictedRoots_iff_notMem h𝔞 hreg hμ).mpr hpos

/-- Every positive restricted root system partitions `Σ` as `S ∪ (-S)`. -/
theorem IsPositiveRestrictedRootSystem.union_neg (h𝔞 : 𝔞 ≤ θ.cartanP)
    {S : Set (Dual R 𝔞)} (hS : 𝔞.IsPositiveRestrictedRootSystem S) :
    S ∪ Neg.neg '' S = 𝔞.restrictedRoots := by
  obtain ⟨H₀, hreg, rfl⟩ := hS
  exact positiveRestrictedRoots_union_neg h𝔞 hreg

/-- `Set.ncard` identity `2 * S.ncard = 𝔞.restrictedRoots.ncard`: when `𝔞.restrictedRoots` is
finite, half the restricted roots belong to `S`. -/
theorem IsPositiveRestrictedRootSystem.two_mul_ncard (h𝔞 : 𝔞 ≤ θ.cartanP)
    {S : Set (Dual R 𝔞)} (hS : 𝔞.IsPositiveRestrictedRootSystem S) :
    2 * S.ncard = 𝔞.restrictedRoots.ncard := by
  by_cases hfin : S.Finite
  · have hneg_fin : (Neg.neg '' S).Finite := hfin.image _
    have hcard : (Neg.neg '' S).ncard = S.ncard :=
      Set.ncard_image_of_injective S neg_injective
    calc
      2 * S.ncard = S.ncard + S.ncard := two_mul _
      _ = S.ncard + (Neg.neg '' S).ncard := by rw [hcard]
      _ = (S ∪ Neg.neg '' S).ncard := (Set.ncard_union_eq hS.disjoint_neg hfin hneg_fin).symm
      _ = 𝔞.restrictedRoots.ncard := by rw [hS.union_neg h𝔞]
  · have hinf : S.Infinite := hfin
    have hinf' : 𝔞.restrictedRoots.Infinite := hinf.mono hS.subset
    rw [hinf.ncard, hinf'.ncard, mul_zero]

end LinearOrdered

end Submodule

namespace LieEquiv

open Submodule

variable {R L : Type*} [CommRing R] [Preorder R] [LieRing L] [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L}
  {𝔞 : Submodule R L}

/-- **`θ 𝔫 = 𝔫⁻`.** For `𝔞 ⊆ 𝔭`, an automorphism `θ` maps the positive restricted root space of
`H₀` onto that of `-H₀`, the sum of the restricted root spaces of the functionals negative at
`H₀`. -/
theorem map_positiveRestrictedRootSpace (h𝔞 : 𝔞 ≤ θ.cartanP) (H₀ : 𝔞) :
    (𝔞.positiveRestrictedRootSpace H₀).map (θ : L →ₗ[R] L) =
      𝔞.positiveRestrictedRootSpace (-H₀) := by
  simp only [positiveRestrictedRootSpace_eq_iSup, Submodule.map_iSup, map_restrictedRootSpace h𝔞]
  refine le_antisymm (iSup₂_le fun μ h ↦ le_iSup₂_of_le (-μ) (by simpa using h) le_rfl)
    (iSup₂_le fun μ h ↦ le_iSup₂_of_le (-μ) (by simpa using h) (by rw [neg_neg]))

end LieEquiv

namespace LieEquiv.IsCartanInvolution

open Submodule

section Real

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- **`𝔫` acts nilpotently.** For a Cartan involution `θ` of a real Lie algebra and an abelian
subspace `𝔞` of `𝔭`, the positive restricted root subalgebra of any `H₀ ∈ 𝔞` acts nilpotently on
the Lie algebra. -/
theorem lieModule_isNilpotent_positiveRestrictedRootSubalgebra (hθ : θ.IsCartanInvolution)
    (h𝔞 : 𝔞 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) (H₀ : 𝔞) :
    LieModule.IsNilpotent (𝔞.positiveRestrictedRootSubalgebra H₀) L :=
  have := hθ.finiteDimensional
  Submodule.lieModule_isNilpotent_positiveRestrictedRootSubalgebra
    (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab)

end Real

section LinearOrderedField

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} {𝔞 : Submodule K L}

/-- **`𝔫` is a nilpotent Lie algebra.** For a Cartan involution `θ` of a Lie algebra over a
linearly ordered field and any subspace `𝔞`, the positive restricted root subalgebra of any
`H₀ ∈ 𝔞` is nilpotent. -/
theorem lieRing_isNilpotent_positiveRestrictedRootSubalgebra (hθ : θ.IsCartanInvolution)
    (H₀ : 𝔞) : LieRing.IsNilpotent (𝔞.positiveRestrictedRootSubalgebra H₀) :=
  have := hθ.finiteDimensional
  Submodule.lieRing_isNilpotent_positiveRestrictedRootSubalgebra

end LinearOrderedField

end LieEquiv.IsCartanInvolution
