/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
import TauCeti.Algebra.AlgebraicGroup.Chevalley.OrderedProduct
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Blocks
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Subsystem
import TauCeti.Algebra.Group.Units.Basic

/-!
# Borel points of a Chevalley group with integral entries

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ`, torus `T`, positive unipotent subgroup
`U` and `B = U T`, and let `f : O → A` be a homomorphism of commutative rings, for instance the
inclusion of a valuation ring in its fraction field. This file determines which elements of `U(A)`
and `B(A)` come from `𝒢(O)`: they come from `U(O)` and, for injective `f`, from `B(O)`.

The root coordinates of an element of `U(A)` are integral polynomials in its matrix entries. The
values of the weights at the torus part of an element of `B(A)` are its diagonal entries, and the
weights span the character lattice of `T`.

It follows that the sets `U(A) z 𝒢(O)`, for `z ∈ T(A)`, are indexed by `T(A) / T(O)`. When `A` is
a valued field with valuation ring `O`, these are the cells of the Iwasawa decomposition.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mem_map_positivePoints_of_forall_apply_mem`: an element of
  `U(A)` with matrix entries in the image of `O` comes from `U(O)`.
* `TauCeti.DynkinType.ChevalleyDatum.positivePoints_inf_range_map`: `U(A) ∩ 𝒢(O) = U(O)`.
* `TauCeti.DynkinType.ChevalleyDatum.borelSubgroup_inf_range_map`: `B(A) ∩ 𝒢(O) = B(O)`.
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

/-- A positive point over `A` whose matrix entries all come from `O` is the image of a positive
point over `O`. The homomorphism `f : O →+* A` need not be injective. -/
theorem mem_map_positivePoints_of_forall_apply_mem {g : D.points A} (hg : g ∈ D.positivePoints A)
    (h : ∀ r s, ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A) r s ∈ f.range) :
    g ∈ (D.positivePoints O).map ((D.pointsPresentation O).map (D.pointsPresentation A) f) := by
  classical
  let l := (posRoots (t.rationalRootSystem ht) (t.rationalBase ht)).toFinset.toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hlP (γ) : γ ∈ l ↔ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by simp [l]
  rw [positivePoints_def] at hg
  obtain ⟨x, rfl⟩ := (D.mem_subsystemPoints_iff_exists_list_prod_of_degree (t.weightDegree ht)
    (fun _ ↦ t.weightDegree_root_pos_iff ht) hl hlP).mp hg
  -- The root coordinates are integral polynomials in the matrix entries, which come from `O`.
  have hmem : ∀ γ ∈ l, x γ ∈ f.toIntAlgHom.range := by
    refine D.parameters_mem_of_list_prod_rootSubgroupPoints_mem hl (t.weightDegree ht)
      (fun γ hγ ↦ t.weightDegree_root_pos ht ((hlP γ).mp hγ)) _ x fun r s ↦ ?_
    obtain ⟨o, ho⟩ := h r s
    exact ⟨o, by simpa [← Units.coeHom_apply, map_list_prod, Function.comp_def] using ho⟩
  choose! y hy using hmem
  refine ⟨(l.map fun γ ↦ D.rootSubgroupPoints γ O (ofAdd (y γ))).prod, ?_, ?_⟩
  · refine list_prod_mem fun g hg ↦ ?_
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hg
    exact D.rootSubgroupPoints_mem_positivePoints O ((hlP γ).mp hγ) _
  · rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun γ hγ ↦ ?_)
    rw [Function.comp_apply, map_rootSubgroupPoints, toAdd_ofAdd]
    exact congrArg _ (congrArg ofAdd (hy γ hγ))

/-- **`U(A) ∩ 𝒢(O) = U(O)`**: a positive point over `A` that comes from a point over `O` comes from
a positive point over `O`. -/
theorem positivePoints_inf_range_map (f : O →+* A) :
    D.positivePoints A ⊓ ((D.pointsPresentation O).map (D.pointsPresentation A) f).range =
      (D.positivePoints O).map ((D.pointsPresentation O).map (D.pointsPresentation A) f) := by
  refine le_antisymm ?_ (le_inf (D.map_positivePoints_le f) (Subgroup.map_le_range _ _))
  rintro _ ⟨hg, k, rfl⟩
  refine D.mem_map_positivePoints_of_forall_apply_mem hg fun r s ↦ ?_
  rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply]
  exact ⟨_, rfl⟩

/-- The diagonal entries of `u T(s)`, for `u ∈ U(A)`, are the values of the weights at `s`. -/
private theorem coe_mul_torusPoints_apply_self {u : D.points A} (hu : u ∈ D.positivePoints A)
    (s : Fin t.rank → Aˣ) (j : Fin D.dim) :
    (((u * D.torusPoints A s : D.points A) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A) j j = torusCharacter s (D.coordinateWeight j) := by
  rw [Subgroup.coe_mul, coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
    Units.val_mul, Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.mul_diagonal,
    D.coe_apply_eq_one_apply_of_mem_positivePoints_of_weight_eq A hu rfl, Matrix.one_apply_eq,
    one_mul]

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
    rw [← D.coe_mul_torusPoints_apply_self hu, ← hk,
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
