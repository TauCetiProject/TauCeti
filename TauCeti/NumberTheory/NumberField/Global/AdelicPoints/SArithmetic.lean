/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Away.Level
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Arithmetic
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Commensurable
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# `S`-arithmetic subgroups and independence of the integral model

Let `R` be a Dedekind domain with fraction field `K` and compact local integers `𝒪_v`, for instance
the ring of integers of a number field, let `G = Spec H` be an affine group over `K`, and let `S`
be a set of height one primes of `R`. A subgroup `Γ` of `G(K)` is `S`-arithmetic
(`TauCeti.AdelicPoints.IsSArithmetic`) when it is commensurable with the group `𝓗(𝒪_{K,S})` of
global integral points of some integral model of `G` away from a subset of `S`. Over a number field
the infinite places are understood to lie in `S`, so the arithmetic subgroups are the
`∅`-arithmetic ones.

The condition does not depend on the model. For a model `M`, the group `M.globalPoints S` is the
group of rational points in the compact open subgroup `M.awayLevel S` of `G(𝔸_{K,f}^S)`. Two
compact open subgroups are commensurable, so the global integral points of any two models are
commensurable for the same `S`. For the same reason the rational points in any compact open
subgroup `W` of `G(𝔸_{K,f}^S)` form an `S`-arithmetic subgroup, and an arbitrary subgroup is
`S`-arithmetic exactly when it is commensurable with the one cut out by `W`. In particular the
groups `Γ_{x,U} = G(K) ∩ x U x⁻¹` of `TauCeti.AdelicPoints.levelArithmetic` for compact open levels
`U` are arithmetic. A noncongruence subgroup of finite index in `SL₂(ℤ)`, if one is given, is
arithmetic but is not of the form `Γ_{x,U}` for any open `U`; see the examples file.

The set `S` is fixed throughout: enlarging `S` usually changes the commensurability class.

## Main declarations

* `TauCeti.AdelicPoints.IsSArithmetic`: the `S`-arithmetic subgroups of `G(K)`.
* `TauCeti.AdelicPoints.exists_isSArithmetic`: a group of finite type has `S`-arithmetic subgroups.
* `TauCeti.IntegralModel.SIntegerModel.commensurable_globalPoints`: the global integral points of
  two models are commensurable.
* `TauCeti.AdelicPoints.isSArithmetic_iff_commensurable_globalPoints`: independence of the model.
* `Subgroup.Commensurable.isSArithmetic_iff`: commensurability preserves `S`-arithmeticity.
* `TauCeti.AdelicPoints.IsSArithmetic.commensurable`: any two `S`-arithmetic subgroups are
  commensurable.
* `TauCeti.AdelicPoints.isSArithmetic_comap_finiteAwayDiagonal`,
  `TauCeti.AdelicPoints.isSArithmetic_iff_commensurable_comap_finiteAwayDiagonal`: the subgroups
  cut out by compact open subgroups of `G(𝔸_{K,f}^S)`.
* `TauCeti.AdelicPoints.IsSArithmetic.commensurator_eq_top`: every rational point commensurates
  every `S`-arithmetic subgroup.
* `TauCeti.AdelicPoints.isSArithmetic_empty_levelArithmetic`: the groups `Γ_{x,U}` of compact open
  levels are arithmetic.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.4(3), p. 5.
* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3, p. 33 and
  §4, pp. 42–43, Proposition 4.1.
* V. Platonov and A. Rapinchuk, *Algebraic groups and number theory*, §4.4, pp. 205–206.
-/

public section

open IsDedekindDomain
open Subgroup (Commensurable)
open TauCeti.IntegralModel (SIntegerModel)

namespace TauCeti

universe u

open AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} {Γ Γ' : Subgroup (WithConv (H →ₐ[K] K))}

namespace AdelicPoints

/-- A subgroup `Γ` of the rational points `G(K)` of an affine group `G = Spec H` is
**`S`-arithmetic** if it is commensurable with the group of `S`-integral points of some integral
model of `G` away from a set `S₀ ⊆ S` of places. Over a number field, with the infinite places
understood to lie in `S`, the arithmetic subgroups are those with `S = ∅`. The choice of model does
not matter: see `TauCeti.AdelicPoints.isSArithmetic_iff_commensurable_globalPoints`. -/
def IsSArithmetic (S : Set (HeightOneSpectrum R)) (Γ : Subgroup (WithConv (H →ₐ[K] K))) : Prop :=
  ∃ (S₀ : Set (HeightOneSpectrum R)) (hS : S₀ ⊆ S) (M : SIntegerModel R K H S₀),
    Γ.Commensurable (M.globalPoints S hS)

/-- Unfolding lemma for `AdelicPoints.IsSArithmetic`. -/
theorem isSArithmetic_def :
    IsSArithmetic S Γ ↔ ∃ (S₀ : Set (HeightOneSpectrum R)) (hS : S₀ ⊆ S)
      (M : SIntegerModel R K H S₀), Γ.Commensurable (M.globalPoints S hS) :=
  Iff.rfl

/-- A subgroup commensurable with an `S`-arithmetic subgroup is `S`-arithmetic. -/
theorem IsSArithmetic.of_commensurable (hΓ : IsSArithmetic S Γ) (h : Γ'.Commensurable Γ) :
    IsSArithmetic S Γ' :=
  let ⟨S₀, hS, M, hM⟩ := hΓ
  ⟨S₀, hS, M, h.trans hM⟩

/-- **Commensurability preserves `S`-arithmeticity.** -/
theorem _root_.Subgroup.Commensurable.isSArithmetic_iff (h : Γ.Commensurable Γ') :
    IsSArithmetic S Γ ↔ IsSArithmetic S Γ' :=
  ⟨fun hΓ ↦ hΓ.of_commensurable h.symm, fun hΓ' ↦ hΓ'.of_commensurable h⟩

/-- A subgroup of finite index in an `S`-arithmetic subgroup is `S`-arithmetic. -/
theorem IsSArithmetic.of_le (hΓ : IsSArithmetic S Γ) (hle : Γ' ≤ Γ) [Γ'.IsFiniteRelIndex Γ] :
    IsSArithmetic S Γ' :=
  hΓ.of_commensurable ⟨inferInstance, Subgroup.isFiniteRelIndex_of_le_left _ hle⟩

/-- An affine group with an `S`-arithmetic subgroup is of finite type. -/
theorem IsSArithmetic.finiteType (hΓ : IsSArithmetic S Γ) : Algebra.FiniteType K H :=
  let ⟨_, _, M, _⟩ := hΓ
  M.finiteType

end AdelicPoints

namespace IntegralModel.SIntegerModel

variable {S₀ S₁ : Set (HeightOneSpectrum R)}

/-- The `S`-integral points of an integral model form an `S`-arithmetic subgroup. -/
theorem isSArithmetic_globalPoints (M : SIntegerModel R K H S₀) (h : S₀ ⊆ S) :
    IsSArithmetic S (M.globalPoints S h) :=
  ⟨S₀, h, M, .refl _⟩

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

/-- The `S`-integral points of a model are commensurable with the rational points in any compact
open subgroup of `G(𝔸_{K,f}^S)`. -/
theorem commensurable_globalPoints_comap_finiteAwayDiagonal (M : SIntegerModel R K H S₀)
    (h : S₀ ⊆ S) {W : Subgroup (FiniteAwayPoints R K H S)}
    (hWc : IsCompact (W : Set (FiniteAwayPoints R K H S)))
    (hWo : IsOpen (W : Set (FiniteAwayPoints R K H S))) :
    (M.globalPoints S h).Commensurable (W.comap (finiteAwayDiagonal R K H S)) := by
  rw [← M.comap_finiteAwayDiagonal_awayLevel h]
  exact (Commensurable.of_isCompact_of_isOpen (M.isCompact_awayLevel h) (M.isOpen_awayLevel h)
    hWc hWo).comap _

/-- **Independence of the integral model.** For integral models `M` and `N` of the same affine
group, away from sets of places `S₀` and `S₁` contained in `S`, the groups of `S`-integral points
of `M` and of `N` are commensurable. The set `S` is the same on both sides and need not be
enlarged. -/
theorem commensurable_globalPoints (M : SIntegerModel R K H S₀) (N : SIntegerModel R K H S₁)
    (h₀ : S₀ ⊆ S) (h₁ : S₁ ⊆ S) :
    (M.globalPoints S h₀).Commensurable (N.globalPoints S h₁) := by
  rw [← N.comap_finiteAwayDiagonal_awayLevel h₁]
  exact M.commensurable_globalPoints_comap_finiteAwayDiagonal h₀ (N.isCompact_awayLevel h₁)
    (N.isOpen_awayLevel h₁)

end IntegralModel.SIntegerModel

namespace AdelicPoints

variable (K H) in
/-- An affine group of finite type has an `S`-arithmetic subgroup, for every `S`: the integral
points of an integral model. -/
theorem exists_isSArithmetic [Algebra.FiniteType K H] (S : Set (HeightOneSpectrum R)) :
    ∃ Γ : Subgroup (WithConv (H →ₐ[K] K)), IsSArithmetic S Γ :=
  let ⟨M⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) S
  ⟨M.globalPoints S subset_rfl, M.isSArithmetic_globalPoints subset_rfl⟩

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

/-- **`S`-arithmeticity can be tested on any one model.** -/
theorem isSArithmetic_iff_commensurable_globalPoints {S₀ : Set (HeightOneSpectrum R)}
    (M : SIntegerModel R K H S₀) (h : S₀ ⊆ S) :
    IsSArithmetic S Γ ↔ Γ.Commensurable (M.globalPoints S h) :=
  ⟨fun ⟨_, h₁, N, hN⟩ ↦ hN.trans (N.commensurable_globalPoints M h₁ h), fun hΓ ↦ ⟨_, h, M, hΓ⟩⟩

/-- Any two `S`-arithmetic subgroups are commensurable. -/
theorem IsSArithmetic.commensurable (hΓ : IsSArithmetic S Γ) (hΓ' : IsSArithmetic S Γ') :
    Γ.Commensurable Γ' :=
  let ⟨_, h, M, hM⟩ := hΓ
  hM.trans ((isSArithmetic_iff_commensurable_globalPoints M h).1 hΓ').symm

/-- **The rational points in a compact open subgroup of `G(𝔸_{K,f}^S)` are `S`-arithmetic.** For a
compact open subgroup `W` of the points of `G` over the finite adeles away from `S`, the group
`Γ_W = G(K) ∩ W` is `S`-arithmetic. -/
theorem isSArithmetic_comap_finiteAwayDiagonal [Algebra.FiniteType K H]
    {W : Subgroup (FiniteAwayPoints R K H S)}
    (hWc : IsCompact (W : Set (FiniteAwayPoints R K H S)))
    (hWo : IsOpen (W : Set (FiniteAwayPoints R K H S))) :
    IsSArithmetic S (W.comap (finiteAwayDiagonal R K H S)) := by
  obtain ⟨M⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) S
  exact ⟨S, subset_rfl, M,
    (M.commensurable_globalPoints_comap_finiteAwayDiagonal subset_rfl hWc hWo).symm⟩

/-- **`S`-arithmeticity can be tested on any one compact open subgroup** `W` of `G(𝔸_{K,f}^S)`: a
subgroup of `G(K)` is `S`-arithmetic exactly when it is commensurable with `Γ_W = G(K) ∩ W`. -/
theorem isSArithmetic_iff_commensurable_comap_finiteAwayDiagonal [Algebra.FiniteType K H]
    {W : Subgroup (FiniteAwayPoints R K H S)}
    (hWc : IsCompact (W : Set (FiniteAwayPoints R K H S)))
    (hWo : IsOpen (W : Set (FiniteAwayPoints R K H S))) :
    IsSArithmetic S Γ ↔ Γ.Commensurable (W.comap (finiteAwayDiagonal R K H S)) :=
  ⟨fun hΓ ↦ hΓ.commensurable (isSArithmetic_comap_finiteAwayDiagonal hWc hWo),
    fun h ↦ (isSArithmetic_comap_finiteAwayDiagonal hWc hWo).of_commensurable h⟩

/-- Every `S`-arithmetic subgroup is commensurable with the rational points in some compact open
subgroup of `G(𝔸_{K,f}^S)`. -/
theorem IsSArithmetic.exists_commensurable_comap_finiteAwayDiagonal (hΓ : IsSArithmetic S Γ) :
    ∃ W : Subgroup (FiniteAwayPoints R K H S), IsCompact (W : Set (FiniteAwayPoints R K H S)) ∧
      IsOpen (W : Set (FiniteAwayPoints R K H S)) ∧
      Γ.Commensurable (W.comap (finiteAwayDiagonal R K H S)) :=
  let ⟨_, h, M, hM⟩ := hΓ
  ⟨M.awayLevel S h, M.isCompact_awayLevel h, M.isOpen_awayLevel h,
    by rwa [M.comap_finiteAwayDiagonal_awayLevel h]⟩

/-- **Every rational point commensurates every `S`-arithmetic subgroup.** -/
theorem IsSArithmetic.commensurator_eq_top (hΓ : IsSArithmetic S Γ) :
    Commensurable.commensurator Γ = ⊤ := by
  obtain ⟨W, hWc, hWo, hW⟩ := hΓ.exists_commensurable_comap_finiteAwayDiagonal
  rw [hW.eq, eq_top_iff]
  refine le_trans ?_ (Commensurable.comap_commensurator_le (finiteAwayDiagonal R K H S) W)
  rw [Commensurable.commensurator_eq_top_of_isCompact_of_isOpen hWc hWo, Subgroup.comap_top]

/-- A conjugate of an `S`-arithmetic subgroup by a rational point is `S`-arithmetic. -/
theorem IsSArithmetic.map_conj (hΓ : IsSArithmetic S Γ) (g : WithConv (H →ₐ[K] K)) :
    IsSArithmetic S
      (Γ.map (MulAut.conj g : WithConv (H →ₐ[K] K) →* WithConv (H →ₐ[K] K))) := by
  rw [TauCeti.map_conj_eq_conj_smul]
  exact hΓ.of_commensurable <|
    (Commensurable.commensurator_mem_iff Γ g).1 (hΓ.commensurator_eq_top ▸ Subgroup.mem_top g)

/-- **The groups of compact open levels are arithmetic.** For a compact open subgroup
`U` of `G(𝔸_{K,f})` and a finite adelic point `x`, the group `Γ_{x,U} = G(K) ∩ x U x⁻¹` is
`∅`-arithmetic. -/
theorem isSArithmetic_empty_levelArithmetic [Algebra.FiniteType K H] (x : FiniteAdelicPoints R K H)
    {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    IsSArithmetic (∅ : Set (HeightOneSpectrum R)) (levelArithmetic x U) := by
  obtain ⟨M⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  have he : (∅ : Set (HeightOneSpectrum R)) ⊆ ∅ := subset_rfl
  let e := finiteAwayContinuousMulEquiv R K H (S := ∅) Set.finite_empty
  -- The integral points of `M`, as a compact open subgroup `V` of `G(𝔸_{K,f})`.
  let V : Subgroup (FiniteAdelicPoints R K H) :=
    (M.awayLevel ∅ he).comap (finiteAwayProjection R K H ∅)
  have hVo : IsOpen (V : Set (FiniteAdelicPoints R K H)) :=
    (M.isOpen_awayLevel he).preimage continuous_finiteAwayProjection
  have hVc : IsCompact (V : Set (FiniteAdelicPoints R K H)) := by
    have hV : (V : Set (FiniteAdelicPoints R K H)) =
        e ⁻¹' (Set.univ ×ˢ (M.awayLevel ∅ he : Set (FiniteAwayPoints R K H ∅))) := by
      ext y
      simp [V, e]
    rw [hV]
    exact e.toHomeomorph.isCompact_preimage.2
      (Set.subsingleton_univ.isCompact.prod (M.isCompact_awayLevel he))
  have hV : levelArithmetic 1 V = M.globalPoints ∅ he := by
    rw [levelArithmetic_one, ← M.comap_finiteAwayDiagonal_awayLevel he]
    ext g
    simp [V]
  exact ⟨∅, he, M, hV ▸ commensurable_levelArithmetic x 1 hUc hUo hVc hVo⟩

end AdelicPoints

end TauCeti
