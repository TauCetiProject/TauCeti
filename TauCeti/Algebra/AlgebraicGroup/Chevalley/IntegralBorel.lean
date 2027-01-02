/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coroot
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Positive
import TauCeti.Algebra.Group.Units.Basic

/-!
# Torus and Borel points of a Chevalley group with integral entries

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ`, torus `T`, positive unipotent subgroup
`U` and `B = U T`, and let `f : O → A` be a homomorphism of commutative rings, for instance the
inclusion of a valuation ring in its fraction field. This file shows for injective `f` that the
elements of `T(A)` that come from `𝒢(O)` come from `T(O)`, and the elements of `B(A)` that come from
`𝒢(O)` come from `B(O)`.

For `U(A)` this is `TauCeti.DynkinType.ChevalleyDatum.positivePoints_inf_range_map`. The values of
the weights at the torus part of an element of `B(A)` are its diagonal entries, and the weights span
the character lattice of `T`.

Let `K` be a localization of `O`. By the root elements, a homomorphism from `B(K)` that is trivial
on the elements from `𝒢(O)` is trivial on `U(K)`, so it factors through the torus.

It follows that the sets `U(A) z 𝒢(O)`, for `z ∈ T(A)`, are indexed by `T(A) / T(O)`. When `A` is
a valued field with valuation ring `O`, these are the cells of the Iwasawa decomposition.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.range_torusPoints_inf_range_map`: `T(A) ∩ 𝒢(O) = T(O)`.
* `TauCeti.DynkinType.ChevalleyDatum.borelSubgroup_inf_range_map`: `B(A) ∩ 𝒢(O) = B(O)`.
* `TauCeti.DynkinType.ChevalleyDatum.map_eq_one_of_mem_positivePoints`: a homomorphism from `B(K)`
  that is trivial on the elements from `𝒢(O)` is trivial on `U(K)`.
* `TauCeti.DynkinType.ChevalleyDatum.exists_mul_torusPoints_mul_map_eq_iff`: `T(s')` lies in
  `U(A) T(s) 𝒢(O)` exactly when `s` and `s'` differ by units of `O`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3 and Chapter 8.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  Corollaire 7.3.2, p. 165.
-/

public section

open Multiplicative

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
  {O : Type w} [CommRing O] {f : O →+* A}

/-- Conjugation by `T(s)⁻¹` carries the inverse of a positive point to a positive point. -/
private theorem inv_mul_inv_mul_mem_positivePoints {u : D.points A} (hu : u ∈ D.positivePoints A)
    (s : Fin t.rank → Aˣ) :
    (D.torusPoints A s)⁻¹ * u⁻¹ * D.torusPoints A s ∈ D.positivePoints A := by
  simpa using (Subgroup.mem_normalizer_iff.mp (D.range_torusPoints_le_normalizer_positivePoints A
    (inv_mem ⟨s, rfl⟩)) u⁻¹).mp (inv_mem hu)

/-- If `u T(s)`, with `u ∈ U(A)`, comes from a point over `O`, then the coordinates of `s` come from
units of `O`. -/
private theorem exists_units_of_mul_torusPoints_mem_range (hf : Function.Injective f)
    {u : D.points A} (hu : u ∈ D.positivePoints A) {s : Fin t.rank → Aˣ}
    (h : u * D.torusPoints A s ∈
      ((D.pointsPresentation O).map (D.pointsPresentation A) f).range) :
    ∃ r : Fin t.rank → Oˣ, (fun i ↦ Units.map f.toMonoidHom (r i)) = s := by
  have hchar {u : D.points A} (hu : u ∈ D.positivePoints A) {s : Fin t.rank → Aˣ}
      (h : u * D.torusPoints A s ∈
        ((D.pointsPresentation O).map (D.pointsPresentation A) f).range) (j : Fin D.dim) :
      (torusCharacter s (D.coordinateWeight j) : A) ∈ Set.range f := by
    obtain ⟨k, hk⟩ := h
    rw [← D.coe_mul_torusPoints_apply_self A (t.weightDegree ht)
        (fun _ hγ ↦ t.weightDegree_root_pos ht hγ) ((D.positivePoints_def A).le hu), ← hk,
      GeneralLinear.IntegralPointsPresentation.coe_map_apply]
    exact ⟨_, rfl⟩
  -- The inverse of `u T(s)` is `u' T(s⁻¹)` with `u' = T(s)⁻¹ u⁻¹ T(s) ∈ U(A)`.
  have h' := hchar (D.inv_mul_inv_mul_mem_positivePoints hu s) (s := s⁻¹)
    (by simpa [map_inv] using inv_mem h)
  have hmem (i : Fin t.rank) : s i ∈ (Units.map f.toMonoidHom).range :=
    apply_mem_of_span_eq_top_of_torusCharacter_mem D.span_range_coordinateWeight_eq_top
      (fun j ↦ exists_units_map_eq_of_mem_range hf (hchar hu h j)
        (by simpa [torusCharacter_inv] using h' j)) i
  choose r hr using hmem
  exact ⟨r, funext hr⟩

/-- **`T(A) ∩ 𝒢(O) = T(O)`** for an injective ring homomorphism `f : O →+* A`: a torus point over
`A` that comes from a point over `O` comes from a torus point over `O`. -/
theorem range_torusPoints_inf_range_map (hf : Function.Injective f) :
    (D.torusPoints A).range ⊓ ((D.pointsPresentation O).map (D.pointsPresentation A) f).range =
      (D.torusPoints O).range.map ((D.pointsPresentation O).map (D.pointsPresentation A) f) := by
  refine le_antisymm ?_ (le_inf ?_ (Subgroup.map_le_range _ _))
  · rintro _ ⟨⟨s, rfl⟩, hs⟩
    obtain ⟨r, rfl⟩ := D.exists_units_of_mul_torusPoints_mem_range hf (one_mem _)
      (by rwa [one_mul])
    exact ⟨_, ⟨r, rfl⟩, D.map_torusPoints f r⟩
  · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨_, (D.map_torusPoints f r).symm⟩

/-- **`B(A) ∩ 𝒢(O) = B(O)`** for an injective ring homomorphism `f : O →+* A`: an element of `B(A)`
that comes from a point over `O` comes from an element of `B(O)`. -/
theorem borelSubgroup_inf_range_map (hf : Function.Injective f) :
    D.borelSubgroup A ⊓ ((D.pointsPresentation O).map (D.pointsPresentation A) f).range =
      (D.borelSubgroup O).map ((D.pointsPresentation O).map (D.pointsPresentation A) f) := by
  refine le_antisymm ?_ (le_inf (D.map_borelSubgroup_le O f) (Subgroup.map_le_range _ _))
  rintro g ⟨hB, hg⟩
  obtain ⟨u, hu, s, rfl⟩ := (D.mem_borelSubgroup_iff A).mp hB
  obtain ⟨r, rfl⟩ := D.exists_units_of_mul_torusPoints_mem_range hf hu hg
  rw [← D.map_torusPoints] at hg ⊢
  have hu' := (D.positivePoints_inf_range_map f).le
    ⟨hu, (Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.mpr ⟨_, rfl⟩)).mp hg⟩
  exact mul_mem (Subgroup.map_mono (D.positivePoints_le_borelSubgroup O) hu')
    (Subgroup.mem_map_of_mem _ (D.range_torusPoints_le_borelSubgroup O ⟨r, rfl⟩))

/-- The torus parameter of an element of `B(A)` that comes from a point over `O` has coordinates
that come from units of `O`, for an injective ring homomorphism `f : O →+* A`. -/
theorem exists_units_eq_borelTorusParameter (hf : Function.Injective f) {b : D.borelSubgroup A}
    (hb : (b : D.points A) ∈ ((D.pointsPresentation O).map (D.pointsPresentation A) f).range) :
    ∃ r : Fin t.rank → Oˣ,
      D.borelTorusParameter A b = fun i ↦ Units.map f.toMonoidHom (r i) := by
  obtain ⟨u, hu, h⟩ := D.borelTorusParameter_eq_iff.mp (rfl : D.borelTorusParameter A b = _)
  obtain ⟨r, hr⟩ := D.exists_units_of_mul_torusPoints_mem_range hf hu (h ▸ hb)
  exact ⟨r, hr.symm⟩

/-- Let `ϖ` be the image in `Aˣ` of a nonunit of `O`, for an injective ring homomorphism
`f : O →+* A`. If `T(ϖ ^ l) u`, with `u ∈ U(A)`, comes from a point over `O`, then `l = 0`. -/
theorem eq_zero_of_torusPoints_zpow_mul_mem_range (hf : Function.Injective f) {ϖ : Aˣ} {ϖ' : O}
    (hϖ : ¬IsUnit ϖ') (h : f ϖ' = ϖ) {l : Fin t.rank → ℤ} {u : D.points A}
    (hu : u ∈ D.positivePoints A) (hmem : D.torusPoints A (fun i ↦ ϖ ^ l i) * u ∈
      ((D.pointsPresentation O).map (D.pointsPresentation A) f).range) : l = 0 := by
  have hconj := (Subgroup.mem_normalizer_iff.mp (D.range_torusPoints_le_normalizer_positivePoints A
    ⟨fun i ↦ ϖ ^ l i, rfl⟩) u).mp hu
  obtain ⟨r, hr⟩ := D.exists_units_of_mul_torusPoints_mem_range hf hconj
    (by rwa [inv_mul_cancel_right])
  have key {k : ℕ} {w : Oˣ} (hw : Units.map f.toMonoidHom w = ϖ ^ k) : k = 0 := by
    by_contra hk
    exact hϖ ((isUnit_pow_iff hk).mp ⟨w, hf (by simpa [h] using congrArg Units.val hw)⟩)
  funext i
  obtain ⟨k, hk | hk⟩ := (l i).eq_nat_or_neg
  · have hk₀ := key (k := k) (w := r i) (by rw [congrFun hr i, hk, zpow_natCast])
    simp [hk, hk₀]
  · have hk₀ := key (k := k) (w := (r i)⁻¹)
      (by rw [map_inv, congrFun hr i, hk, _root_.zpow_neg, inv_inv, zpow_natCast])
    simp [hk, hk₀]

/-- **A homomorphism from `B(K)` that is trivial on the elements from `𝒢(R)` is trivial on `U(K)`**,
for a localization `K` of `R`. -/
theorem map_eq_one_of_mem_positivePoints {R K M : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (S : Submonoid R) [IsLocalization S K] [Monoid M] {φ : D.borelSubgroup K →* M}
    (hφ : ∀ b : D.borelSubgroup K, (b : D.points K) ∈
      ((D.pointsPresentation R).map (D.pointsPresentation K) (algebraMap R K)).range → φ b = 1)
    {b : D.borelSubgroup K} (hb : (b : D.points K) ∈ D.positivePoints K) : φ b = 1 := by
  suffices h : D.positivePoints K ≤ φ.ker.map (D.borelSubgroup K).subtype by
    obtain ⟨c, hc, hcb⟩ := h hb
    obtain rfl : c = b := Subtype.ext hcb
    exact hc
  refine D.positivePoints_le_iff.mpr fun γ hγ a ↦ ?_
  have hmem (a) : D.rootSubgroupPoints γ K a ∈ D.borelSubgroup K :=
    D.positivePoints_le_borelSubgroup K (D.rootSubgroupPoints_mem_positivePoints K hγ a)
  refine ⟨⟨_, hmem a⟩, ?_, rfl⟩
  -- the coroot of `γ` at a denominator `y` of the parameter conjugates the root element into one
  -- over `R`, as `γ` has the value `y ^ 2` there
  obtain ⟨x, y, hxy⟩ := IsLocalization.exists_mk'_eq S a.toAdd
  let d := D.borelTorusPoints K (D.corootParameter γ K (IsLocalization.map_units K y).unit)
  have hd : d * ⟨_, hmem a⟩ * d⁻¹ ∈ φ.ker := by
    refine MonoidHom.mem_ker.mpr (hφ _ ⟨D.rootSubgroupPoints γ R (ofAdd (y * x)), ?_⟩)
    rw [map_rootSubgroupPoints, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      coe_borelTorusPoints, ← ofAdd_toAdd a, D.torusPoints_conj_rootSubgroupPoints,
      torusCharacter_corootParameter_coordinateRoot, RootPairing.pairing_same, ← hxy]
    congr 2
    rw [toAdd_ofAdd, map_mul, zpow_ofNat, pow_two, Units.val_mul, IsUnit.unit_spec, mul_assoc,
      IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
  simpa [mul_assoc] using φ.normal_ker.conj_mem _ hd d⁻¹

/-- **The torus part of the Iwasawa decomposition is unique up to `T(O)`.** For an injective ring
homomorphism `f : O →+* A`, the point `T(s')` lies in `U(A) T(s) 𝒢(O)` exactly when `s'` is the
product of `s` and the image of a family of units of `O`. -/
theorem exists_mul_torusPoints_mul_map_eq_iff (hf : Function.Injective f)
    {s s' : Fin t.rank → Aˣ} :
    (∃ u ∈ D.positivePoints A, ∃ k : D.points O, u * D.torusPoints A s *
        (D.pointsPresentation O).map (D.pointsPresentation A) f k = D.torusPoints A s') ↔
      ∃ r : Fin t.rank → Oˣ, s' = s * fun i ↦ Units.map f.toMonoidHom (r i) := by
  constructor
  · rintro ⟨u, hu, k, h⟩
    -- `k = T(s)⁻¹ u⁻¹ T(s')` is `(T(s)⁻¹ u⁻¹ T(s)) T(s⁻¹ s')`.
    obtain ⟨r, hr⟩ := D.exists_units_of_mul_torusPoints_mem_range hf
      (D.inv_mul_inv_mul_mem_positivePoints hu s) (s := s⁻¹ * s')
      ⟨k, by rw [map_mul, map_inv, ← h]; group⟩
    exact ⟨r, by rw [hr, mul_inv_cancel_left]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨1, one_mem _, D.torusPoints O r, by rw [one_mul, map_torusPoints, map_mul]⟩

end TauCeti.DynkinType.ChevalleyDatum
