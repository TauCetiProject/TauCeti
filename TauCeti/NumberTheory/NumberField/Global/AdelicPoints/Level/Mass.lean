/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Orbit.FiberMass
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Center
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Arithmetic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Quotient
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Covering
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.ProperAction

/-!
# The mass of a fibre of a level map

Let `G = Spec H` be an affine group over `K`, let `U` be a level in `G(𝔸_{K,f})` and let `K_∞` be a
subgroup of `G(K_∞)`. A point `q = [x]` of the level quotient `X_U = G(K)\G(𝔸_K)/K_∞U` has a
**rational stabilizer**

`A_x = G(K) ∩ x K_∞U x⁻¹`,

the stabilizer of the coset `x K_∞U` in `G(K)`. Another representative of `q` has a conjugate
rational stabilizer, so the order `|A_q|` depends on `q` only. When these groups are trivial, for
instance at a neat level, the level map `X_{U'} → X_U` for `U' ≤ U` has fibres with `[U : U']`
points (`TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_levelMap`). In general this count fails
and the points have to be weighted by their stabilizers:

`∑_{p ↦ q} 1 / |A_p| = [U : U'] / |A_q|`.

For example, let `G = SL₂` over `ℚ`, `K_∞ = SO(2)`, `U = SL₂(ℤ̂)` and let `U'` be the kernel of
reduction modulo `2`, of index `6` in `U`. Over the class of the point `i` of the upper half plane,
where `|A_q| = 4`, there are three points, each with stabilizer `{±1}`, and `3 · 1/2 = 6/4`.

Here the elements `±1` are counted although they act trivially. To leave them out, let `Z` be the
centre of `G` and replace `A_x` by `Γ_x = A_x / (Z(K) ∩ K_∞U)`. The subgroup `Z(K) ∩ K_∞U` of `A_x`
depends on the level, and this contributes a factor to the formula:

`∑_{p ↦ q} 1 / |Γ_p| = [U : U'] / (|Γ_q| · [Z(K) ∩ K_∞U : Z(K) ∩ K_∞U'])`.

In the example this reads `3 · 1 = 6 / (2 · 1)`, since `-1` lies in `U'`. The group `Γ_q` can be
finite when `A_q` is not: for a torus `G = Z` and `K_∞ = G(K_∞)`, the group `A_q` is the arithmetic
group `G(K) ∩ U`, often infinite, and `Γ_q` is trivial.

Both formulas are proved for every subgroup `K_∞` and all levels `U' ≤ U` with `[U : U']` finite.
The index is finite when `U` is compact and `U'` is open
(`Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact`). An infinite group counts as having order `0`,
and `0⁻¹ = 0`. If `A_q` is infinite, then so is `A_p` for every `p` above `q`, and both sides of the
first formula are `0`.

## Main definitions

* `TauCeti.AdelicPoints.LevelQuotient.stabilizerCard q`: the order `|A_q|` of the rational
  stabilizer of a representative of `q`, or `0` if it is infinite.
* `TauCeti.AdelicPoints.LevelQuotient.stabilizerIndex N q`: the order of the rational stabilizer
  modulo a normal subgroup `N` of `G(K)`, that is, the index `[A_q : N ∩ A_q]`. For `N = Z(K)` it is
  `|Γ_q|`.

## Main results

* `TauCeti.AdelicPoints.LevelQuotient.finsum_mem_inv_stabilizerCard_preimage_levelMap`: the mass
  formula for the full rational stabilizers.
* `TauCeti.AdelicPoints.LevelQuotient.finsum_mem_inv_stabilizerIndex_center_preimage_levelMap`: the
  mass formula modulo the centre, a case of
  `TauCeti.AdelicPoints.LevelQuotient.finsum_mem_inv_stabilizerIndex_preimage_levelMap` for
  any normal subgroup of `G(K)` which is central in `G(𝔸_K)`.
* `TauCeti.AdelicPoints.LevelQuotient.stabilizerCard_ne_zero`,
  `TauCeti.AdelicPoints.LevelQuotient.stabilizerCard_eq_one`: over a number field the rational
  stabilizers are finite when `U` and `K_∞ ∩ G(𝔸_K)^1` are compact, and trivial when moreover the
  arithmetic groups of the level are torsion free.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 57–58,
  for the level quotients at small level.
-/

public section

open IsDedekindDomain NumberField MulAction TauCeti.CommHopfAlgCat

universe u

namespace TauCeti.AdelicPoints

section General

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  {U U' : Subgroup (FiniteAdelicPoints R K H)} {Kinf Kinf' : Subgroup (InfinitePoints K H)}

/-- **Central rational points fix all cosets or none**: a subgroup `N` of `G(K)` which is central in
`G(𝔸_K)` meets the rational stabilizer of every coset `x L` in the same subgroup `N ∩ L`. -/
theorem inf_stabilizer_quotientGroup_mk {N : Subgroup (WithConv (H →ₐ[K] K))}
    (hN : N ≤ (Subgroup.center (AdelicPoints R K H)).comap (diagonal R K H))
    (L : Subgroup (AdelicPoints R K H)) (x : AdelicPoints R K H) :
    N ⊓ stabilizer (WithConv (H →ₐ[K] K)) (x : AdelicPoints R K H ⧸ L) =
      N ⊓ L.comap (diagonal R K H) := by
  ext γ
  rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_stabilizer_quotientGroup_mk_iff, Subgroup.mem_comap]
  refine and_congr_right fun hγ ↦ ?_
  rw [mul_assoc, ← Subgroup.mem_center_iff.1 (hN hγ) x, inv_mul_cancel_left]

namespace LevelQuotient

/-! ### The orders of the rational stabilizers -/

/-- **The order of the rational stabilizer** `A_x = G(K) ∩ x K_∞U x⁻¹` of a point `q = [x]` of the
level quotient. It does not depend on the representative `x`, and it is `0` when `A_x` is
infinite. -/
noncomputable def stabilizerCard (q : LevelQuotient U Kinf) : ℕ :=
  cardStabilizerOnOrbit (orbitRelQuotientHomeomorph U Kinf q)

/-- At the class of `x`, `stabilizerCard` is the order of the stabilizer of `x K_∞U` in `G(K)`. -/
@[simp]
theorem stabilizerCard_mk (x : AdelicPoints R K H) :
    stabilizerCard (mk U Kinf x) = Nat.card (stabilizer (WithConv (H →ₐ[K] K))
      (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf)) := by
  rw [stabilizerCard, orbitRelQuotientHomeomorph_mk]
  exact cardStabilizerOnOrbit_mk _

/-- **The order of the rational stabilizer modulo a normal subgroup** `N` of `G(K)`: the index
`[A_x : N ∩ A_x]` for a point `q = [x]` of the level quotient. It does not depend on the
representative `x`, and it is `0` when it is infinite. For `N = Z(K)` it is the order of
`A_x / (Z(K) ∩ K_∞U)`. -/
noncomputable def stabilizerIndex (N : Subgroup (WithConv (H →ₐ[K] K))) [N.Normal]
    (q : LevelQuotient U Kinf) : ℕ :=
  relIndexStabilizerOnOrbit N (orbitRelQuotientHomeomorph U Kinf q)

/-- At the class of `x`, `stabilizerIndex N` is the index of `N ∩ A_x` in the stabilizer `A_x` of
`x K_∞U` in `G(K)`. -/
@[simp]
theorem stabilizerIndex_mk (N : Subgroup (WithConv (H →ₐ[K] K))) [N.Normal]
    (x : AdelicPoints R K H) :
    stabilizerIndex N (mk U Kinf x) = N.relIndex (stabilizer (WithConv (H →ₐ[K] K))
      (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf)) := by
  rw [stabilizerIndex, orbitRelQuotientHomeomorph_mk]
  exact relIndexStabilizerOnOrbit_mk N _

/-- Modulo the trivial subgroup, `stabilizerIndex` is the order of the rational stabilizer. -/
@[simp]
theorem stabilizerIndex_bot (q : LevelQuotient U Kinf) :
    stabilizerIndex ⊥ q = stabilizerCard q :=
  relIndexStabilizerOnOrbit_bot _

/-- If `N` is central in `G(𝔸_K)`, then `stabilizerIndex N` is the order of the quotient group
`A_x / (N ∩ K_∞U)`. -/
theorem stabilizerIndex_mk_eq_natCard_quotient {N : Subgroup (WithConv (H →ₐ[K] K))} [N.Normal]
    (hN : N ≤ (Subgroup.center (AdelicPoints R K H)).comap (diagonal R K H))
    (x : AdelicPoints R K H) :
    stabilizerIndex N (mk U Kinf x) =
      Nat.card (stabilizer (WithConv (H →ₐ[K] K)) (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf) ⧸
        (N ⊓ (levelSubgroup U Kinf).comap (diagonal R K H)).subgroupOf (stabilizer _ _)) := by
  rw [stabilizerIndex_mk, ← inf_stabilizer_quotientGroup_mk hN _ x, ← Subgroup.inf_relIndex_right]
  -- The relative index is by definition the cardinality of this quotient.
  rfl

/-- The order of the rational stabilizer modulo `N` divides the order of the rational stabilizer. In
particular it is nonzero when the rational stabilizer is finite. -/
theorem stabilizerIndex_dvd_stabilizerCard (N : Subgroup (WithConv (H →ₐ[K] K))) [N.Normal]
    (q : LevelQuotient U Kinf) : stabilizerIndex N q ∣ stabilizerCard q :=
  relIndexStabilizerOnOrbit_dvd_cardStabilizerOnOrbit N _

/-- If `N` is central in `G(𝔸_K)`, the order of the rational stabilizer is its order modulo `N`
times the order of `N ∩ K_∞U`, at every point of the level quotient. -/
theorem stabilizerIndex_mul_natCard {N : Subgroup (WithConv (H →ₐ[K] K))} [N.Normal]
    (hN : N ≤ (Subgroup.center (AdelicPoints R K H)).comap (diagonal R K H))
    (q : LevelQuotient U Kinf) :
    stabilizerIndex N q * Nat.card (N ⊓ (levelSubgroup U Kinf).comap (diagonal R K H) :
      Subgroup (WithConv (H →ₐ[K] K))) = stabilizerCard q := by
  obtain ⟨x, rfl⟩ := mk_surjective U Kinf q
  rw [stabilizerIndex_mk, stabilizerCard_mk, ← inf_stabilizer_quotientGroup_mk hN _ x,
    Subgroup.relIndex_mul_card]

/-- The order of the rational stabilizer at a point of `X_{U'}` divides the order at its image
under the level map. -/
theorem stabilizerCard_dvd_stabilizerCard_levelMap (hU : U' ≤ U) (hK : Kinf' ≤ Kinf)
    (p : LevelQuotient U' Kinf') : stabilizerCard p ∣ stabilizerCard (levelMap hU hK p) := by
  obtain ⟨x, rfl⟩ := mk_surjective U' Kinf' p
  rw [levelMap_mk, stabilizerCard_mk, stabilizerCard_mk]
  refine Subgroup.card_dvd_of_le fun γ hγ ↦ ?_
  rw [mem_stabilizer_quotientGroup_mk_iff] at hγ ⊢
  exact levelSubgroup_mono hU hK hγ

/-- Hecke translations preserve the orders of the rational stabilizers modulo `N`. -/
@[simp]
theorem stabilizerIndex_translate (N : Subgroup (WithConv (H →ₐ[K] K))) [N.Normal]
    (g : FiniteAdelicPoints R K H) (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U)
    (p : LevelQuotient U' Kinf) :
    stabilizerIndex N (translate g hg p) = stabilizerIndex N p := by
  obtain ⟨x, rfl⟩ := mk_surjective U' Kinf p
  rw [translate_mk, stabilizerIndex_mk, stabilizerIndex_mk]
  congr 1
  ext γ
  rw [mem_stabilizer_quotientGroup_mk_iff, mem_stabilizer_quotientGroup_mk_iff]
  simp [hg, mul_assoc]

/-- Hecke translations preserve the orders of the rational stabilizers. -/
@[simp]
theorem stabilizerCard_translate (g : FiniteAdelicPoints R K H)
    (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U) (p : LevelQuotient U' Kinf) :
    stabilizerCard (translate g hg p) = stabilizerCard p := by
  rw [← stabilizerIndex_bot, stabilizerIndex_translate, stabilizerIndex_bot]

/-! ### The mass formulas -/

/-- The cosets of `K_∞U'` in a coset of `K_∞U` are `[U : U']` in number. -/
private theorem ncard_preimage_quotientMapOfLE_levelSubgroup (h : U' ≤ U)
    (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf) :
    (Subgroup.quotientMapOfLEMulActionHom (WithConv (H →ₐ[K] K))
      (levelSubgroup_mono h (le_refl Kinf)) ⁻¹' {x}).ncard = U'.relIndex U := by
  rw [← relIndex_levelSubgroup U U' Kinf,
    ← Subgroup.card_fiber_quotientMapOfLE (levelSubgroup_mono h le_rfl) x,
    Subgroup.coe_quotientMapOfLEMulActionHom, ← Nat.card_coe_set_eq]
  -- The fibre as a set and as a subtype have the same elements by definition.
  rfl

/-- **The mass of a fibre of a level map, modulo a central subgroup.** Let `U' ≤ U` be levels with
`[U : U']` finite and let `N` be a subgroup of `G(K)` which is central in `G(𝔸_K)`. The points `p`
of `X_{U'}` above a point `q` of `X_U`, weighted by the inverses of the orders of their rational
stabilizers modulo `N`, have mass
`[U : U'] / ([A_q : N ∩ A_q] · [N ∩ K_∞U : N ∩ K_∞U'])`. -/
theorem finsum_mem_inv_stabilizerIndex_preimage_levelMap
    {N : Subgroup (WithConv (H →ₐ[K] K))} [N.Normal]
    (hN : N ≤ (Subgroup.center (AdelicPoints R K H)).comap (diagonal R K H))
    (h : U' ≤ U) [U'.IsFiniteRelIndex U] (q : LevelQuotient U Kinf) :
    ∑ᶠ p ∈ levelMap h (le_refl Kinf) ⁻¹' {q}, (stabilizerIndex N p : ℚ)⁻¹ =
      U'.relIndex U / (stabilizerIndex N q *
        (N ⊓ (levelSubgroup U' Kinf).comap (diagonal R K H)).relIndex
          (N ⊓ (levelSubgroup U Kinf).comap (diagonal R K H))) := by
  obtain ⟨x, rfl⟩ := mk_surjective U Kinf q
  have hL := levelSubgroup_mono h (le_refl Kinf)
  let π := Subgroup.quotientMapOfLEMulActionHom (WithConv (H →ₐ[K] K)) hL
  let x₀ : AdelicPoints R K H ⧸ levelSubgroup U Kinf := x
  let A := stabilizer (WithConv (H →ₐ[K] K)) x₀
  let M := N ⊓ (levelSubgroup U' Kinf).comap (diagonal R K H)
  have hcard : (π ⁻¹' {x₀}).ncard = U'.relIndex U :=
    ncard_preimage_quotientMapOfLE_levelSubgroup h x₀
  -- `N ∩ K_∞U'` has index `[A_q : N ∩ A_q] [N ∩ K_∞U : N ∩ K_∞U']` in `A_q`.
  have hindex : M.relIndex A = stabilizerIndex N (mk U Kinf x) *
      M.relIndex (N ⊓ (levelSubgroup U Kinf).comap (diagonal R K H)) := by
    rw [stabilizerIndex_mk, mul_comm, ← inf_stabilizer_quotientGroup_mk hN _ x,
      ← Subgroup.inf_relIndex_right N, Subgroup.relIndex_mul_relIndex _ _ _ _ inf_le_right]
    rw [inf_stabilizer_quotientGroup_mk hN]
    exact inf_le_inf_left N (Subgroup.comap_mono hL)
  rw [← Nat.cast_mul, ← hindex, ← hcard,
    ← finsum_mem_inv_relIndexStabilizerOnOrbit_preimage_orbitRelQuotientMap N π
      (Set.finite_of_ncard_ne_zero (hcard ▸ Subgroup.relIndex_ne_zero))
      (QuotientGroup.mk_surjective.forall.2 fun y _ ↦ inf_stabilizer_quotientGroup_mk hN _ y)]
  refine finsum_mem_eq_of_bijOn (orbitRelQuotientHomeomorph U' Kinf) ?_ fun _ _ ↦ rfl
  refine (orbitRelQuotientHomeomorph U' Kinf).toEquiv.bijOn fun p ↦ ?_
  rw [levelMap_eq_comp_orbitRelQuotientMap]
  simp [π, x₀, Homeomorph.symm_apply_eq]

/-- **The mass of a fibre of a level map.** Let `U' ≤ U` be levels with `[U : U']` finite. The
points `p` of `X_{U'}` above a point `q` of `X_U`, weighted by the inverses of the orders of their
rational stabilizers `A_p`, have mass `[U : U'] / |A_q|`. -/
theorem finsum_mem_inv_stabilizerCard_preimage_levelMap (h : U' ≤ U) [U'.IsFiniteRelIndex U]
    (q : LevelQuotient U Kinf) :
    ∑ᶠ p ∈ levelMap h (le_refl Kinf) ⁻¹' {q}, (stabilizerCard p : ℚ)⁻¹ =
      U'.relIndex U / stabilizerCard q := by
  simpa using finsum_mem_inv_stabilizerIndex_preimage_levelMap (N := ⊥) bot_le h q

end LevelQuotient

end General

namespace LevelQuotient

/-- **The mass of a fibre of a level map, modulo the centre.** Let `Z` be the centre of `G` and let
`U' ≤ U` be levels with `[U : U']` finite. For a point `q = [x]` let `Γ_q` be the quotient of the
rational stabilizer `G(K) ∩ x K_∞U x⁻¹` by `Z(K) ∩ K_∞U`. Then
`∑_{p ↦ q} 1 / |Γ_p| = [U : U'] / (|Γ_q| · [Z(K) ∩ K_∞U : Z(K) ∩ K_∞U'])`. -/
theorem finsum_mem_inv_stabilizerIndex_center_preimage_levelMap {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {H : _root_.CommHopfAlgCat.{u} K} {U U' : Subgroup (FiniteAdelicPoints R K H)}
    {Kinf : Subgroup (InfinitePoints K H)} (h : U' ≤ U) [U'.IsFiniteRelIndex U]
    (q : LevelQuotient U Kinf) :
    ∑ᶠ p ∈ levelMap h (le_refl Kinf) ⁻¹' {q},
        (stabilizerIndex (centerPointsSubgroup H (CommAlgCat.of K K)) p : ℚ)⁻¹ =
      U'.relIndex U / (stabilizerIndex (centerPointsSubgroup H (CommAlgCat.of K K)) q *
        (centerPointsSubgroup H (CommAlgCat.of K K) ⊓
          (levelSubgroup U' Kinf).comap (diagonal R K H)).relIndex
            (centerPointsSubgroup H (CommAlgCat.of K K) ⊓
              (levelSubgroup U Kinf).comap (diagonal R K H))) :=
  finsum_mem_inv_stabilizerIndex_preimage_levelMap
    (centerPointsSubgroup_le_comap_diagonal_center R K H) h q

/-! ### Finite and trivial rational stabilizers -/

section NumberField

variable {K H : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H]
  {U : Subgroup (FiniteAdelicPoints (𝓞 K) K H)} {Kinf : Subgroup (InfinitePoints K H)}

/-- If `U` and `K_∞ ∩ G(𝔸_K)^1` are compact, the rational stabilizers are finite. -/
theorem stabilizerCard_ne_zero (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) (q : LevelQuotient U Kinf) : stabilizerCard q ≠ 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective U Kinf q
  have := finite_stabilizer_quotientGroup_mk_levelSubgroup hU hK x
  rw [stabilizerCard_mk]
  exact Nat.card_pos.ne'

/-- If `U` and `K_∞ ∩ G(𝔸_K)^1` are compact and the arithmetic groups `Γ_{x,U}` are torsion free,
for instance at a neat level, the rational stabilizers are trivial. -/
theorem stabilizerCard_eq_one (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) (q : LevelQuotient U Kinf) : stabilizerCard q = 1 := by
  obtain ⟨x, rfl⟩ := mk_surjective U Kinf q
  rw [stabilizerCard_mk, stabilizer_quotientGroup_mk_levelSubgroup_eq_bot (htf _) hU hK,
    Subgroup.card_bot]

end NumberField

end LevelQuotient

end TauCeti.AdelicPoints
