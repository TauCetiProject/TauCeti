/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Normalizer
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Algebra.Lie.Weights.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Lie.Engel
import TauCeti.Algebra.Lie.Faithful
import TauCeti.Algebra.Lie.Subalgebra.Normalizer
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.LinearAlgebra.Eigenspace.RootsFactor

/-!
# Nilpotently acting subalgebras and the orthogonal of their normalizer

Let `L` be a Lie algebra over a field of characteristic zero, and let `V` be a finite-dimensional
representation with nondegenerate trace form `B x y = tr (x y)`, on which every element of `L` is
triangularizable, for instance over an algebraically closed field. If `U` is a subalgebra acting on
`V` by nilpotent endomorphisms, then `U` is orthogonal to its normalizer `N(U)`. If `U` is maximal
with this property then equality holds:

`U = N(U)^⊥` and `N(U) = U^⊥`.

So `N(U)` contains its orthogonal and `U` is the set of elements orthogonal to all of `N(U)`. For a
reductive `L` this means that `N(U)` is a parabolic subalgebra, in which `U` is the largest ideal
acting nilpotently on `V`; the nilradical of `N(U)` as an abstract Lie algebra contains also the
center of `L`. The result holds also for subalgebras maximal among those stable under a set of
automorphisms of `L`, if these automorphisms preserve the trace form.

## Proof

Let `W = N(U) ∩ N(U)^⊥`. This is an ideal of `N(U)` and it contains `U`.

* The elements of `W` act nilpotently. Let `x ∈ W` and let `y ∈ End V` be a replica of `x`, which
  means that `ad y` is a polynomial in `ad x`. Then `ad y` preserves `L`, and it agrees on `L` with
  `ad z` for the element `z ∈ L` representing `w ↦ tr (y w)`. Also `z` normalizes `U`. Hence
  `tr (x y) = B x z = 0`, and `x` is nilpotent by the replica criterion
  `LinearMap.isNilpotent_of_forall_aeval_ad_eq_trace_mul_eq_zero`.
* By maximality `W = U`. An element `x ∈ N(U)^⊥` therefore lies in `U` as soon as it normalizes `U`.
  Since `U` acts nilpotently on `L`, and `N(U)^⊥` is stable under `U`, an induction along the upper
  central series gives `N(U)^⊥ = U`.

## Main results

* `TauCeti.traceForm_eq_zero_of_mem_normalizer_of_isNilpotent`: a nilpotently acting subalgebra is
  orthogonal to its normalizer.
* `isNilpotent_toEnd_of_mem_normalizer_of_forall_traceForm_eq_zero`, in the namespace
  `LinearMap.BilinForm.Nondegenerate`: an element of `N(U) ∩ N(U)^⊥` acts nilpotently, if the
  characteristic polynomial of its action splits.
* `exists_le_mem_iff_forall_mem_normalizer`, in the same namespace: every
  nilpotently acting subalgebra stable under a set of automorphisms preserving the trace form is
  contained in one, again stable, with `U = N(U)^⊥` and `N(U) = U^⊥`.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VIII, §10, for subalgebras of nilpotent
  elements and parabolic subalgebras.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §4.3.
-/

public section

open LieAlgebra LieModule Module Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If `V` is a nilpotent module over a subalgebra `U` of `L`, then `U` is orthogonal to its
normalizer for the trace form of `V`, over a reduced ring. -/
theorem TauCeti.traceForm_eq_zero_of_mem_normalizer_of_isNilpotent {R L V : Type*} [CommRing R]
    [IsReduced R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V] [LieRingModule L V]
    [LieModule R L V] {U : LieSubalgebra R L} [LieModule.IsNilpotent U V] {x y : L} (hx : x ∈ U)
    (hy : y ∈ U.normalizer) : traceForm R L V x y = 0 := by
  let I : LieIdeal R U.normalizer := U.idealOfLeNormalizer le_rfl
  -- As an ideal of its normalizer, `U` acts on `V` by the same endomorphisms: by definition, both
  -- actions are restrictions of that of `L`.
  have hr : (toEnd R I V).range = (toEnd R U V).range := by
    ext f
    simp only [LieHom.mem_range]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z, (U.mem_idealOfLeNormalizer le_rfl).mp z.property⟩, hz⟩,
      fun ⟨z, hz⟩ ↦ ⟨⟨⟨z, U.le_normalizer z.property⟩,
        (U.mem_idealOfLeNormalizer le_rfl).mpr z.property⟩, hz⟩⟩
  have : LieModule.IsNilpotent I V := by
    rw [← isNilpotent_range_toEnd_iff (R := R), hr, isNilpotent_range_toEnd_iff]
    infer_instance
  have h := traceForm_eq_zero_of_mem_lieIdeal_of_isNilpotent (M := V) (I := I)
    (x := ⟨x, U.le_normalizer hx⟩) ((U.mem_idealOfLeNormalizer le_rfl).mpr hx) ⟨y, hy⟩
  rwa [traceForm_lieSubalgebra_mk_left] at h

namespace LinearMap.BilinForm.Nondegenerate

open TauCeti

variable {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]
  [LieRingModule L V] [LieModule k L V]

/-- Let `V` be a finite-dimensional representation of `L` with nondegenerate trace form, over a
field of characteristic zero. An element `x` of the normalizer `N(U)` of a subalgebra `U` which is
orthogonal to `N(U)` acts nilpotently on `V`, if the characteristic polynomial of its action
splits. -/
theorem isNilpotent_toEnd_of_mem_normalizer_of_forall_traceForm_eq_zero
    [CharZero k] [FiniteDimensional k V] (hB : (traceForm k L V).Nondegenerate)
    (U : LieSubalgebra k L) {x : L} (hx : x ∈ U.normalizer) (hs : (toEnd k L V x).charpoly.Splits)
    (h : ∀ y ∈ U.normalizer, traceForm k L V x y = 0) : IsNilpotent (toEnd k L V x) := by
  have := hB.isFaithful_of_traceForm
  have : FiniteDimensional k L := finite_of_isFaithful k L V
  let ρ := toEnd k L V
  refine LinearMap.isNilpotent_of_forall_aeval_ad_eq_trace_mul_eq_zero _ hs fun y ⟨q, hq⟩ ↦ ?_
  -- `ad y` preserves every subspace of `L` that `ad x` preserves.
  have hstab (W : Submodule k L) (hW : ∀ w ∈ W, ⁅x, w⁆ ∈ W) (w : L) (hw : w ∈ W) :
      ⁅y, ρ w⁆ ∈ W.map (ρ : L →ₗ[k] End k V) := by
    rw [← ad_apply k, ← hq]
    refine q.aeval_apply_smul_mem_of_le_comap (Submodule.mem_map_of_mem hw) _ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⁅x, v⁆, hW v hv, LieHom.map_lie ρ x v⟩
  -- The component `z` of `y` in `L`, for the trace form.
  obtain ⟨z, hz⟩ : ∃ z : L, ∀ w, traceForm k L V z w = LinearMap.trace k V (y * ρ w) := by
    let f : Dual k L := LinearMap.trace k V ∘ₗ LinearMap.mulLeft k y ∘ₗ (ρ : L →ₗ[k] End k V)
    obtain ⟨z, hz⟩ := ((traceForm k L V).toDual hB).surjective f
    refine ⟨z, fun w ↦ ?_⟩
    rw [← LinearMap.BilinForm.toDual_def hB, hz]
    simp only [f, LinearMap.comp_apply, LieHom.coe_toLinearMap, LinearMap.mulLeft_apply]
  have hzy (w : L) : ρ ⁅z, w⁆ = ⁅y, ρ w⁆ := by
    obtain ⟨v, -, hv⟩ := hstab ⊤ (fun _ _ ↦ Submodule.mem_top) w Submodule.mem_top
    rw [LieHom.coe_toLinearMap] at hv
    have hB_eq (u : L) : traceForm k L V ⁅z, w⁆ u = traceForm k L V v u := by
      rw [traceForm_apply_lie_apply, hz, LieHom.map_lie, ← LinearMap.trace_lie_mul_eq, ← hv,
        traceForm_apply_apply, End.mul_eq_comp]
    have hzv : ⁅z, w⁆ = v := sub_eq_zero.mp (hB.1 _ fun u ↦ by
      rw [map_sub, LinearMap.sub_apply, hB_eq, sub_self])
    rw [← hv, hzv]
  have hzU : z ∈ U.normalizer := by
    refine (LieSubalgebra.mem_normalizer_iff _ _).mpr fun u hu ↦ ?_
    obtain ⟨v, hv, hvu⟩ := hstab U.toSubmodule
      (fun w hw ↦ (LieSubalgebra.mem_normalizer_iff _ _).mp hx w hw) u hu
    rwa [← IsFaithful.injective_toEnd (R := k) (M := V) (hvu.trans (hzy u).symm)]
  rw [LinearMap.trace_mul_comm, ← hz, traceForm_comm]
  exact h z hzU

/-- Let `U` be a nilpotently acting subalgebra which contains `N(U) ∩ N(U)^⊥`. Then `U` contains
`N(U)^⊥`. -/
private theorem mem_of_forall_traceForm_eq_zero (U : LieSubalgebra k L)
    (hU : ∀ x ∈ U, IsNilpotent (toEnd k L V x)) (hB : (traceForm k L V).Nondegenerate)
    (h : ∀ x ∈ U.normalizer, (∀ y ∈ U.normalizer, traceForm k L V x y = 0) → x ∈ U) {x : L}
    (hx : ∀ y ∈ U.normalizer, traceForm k L V x y = 0) : x ∈ U := by
  have := hB.isFaithful_of_traceForm
  have : FiniteDimensional k L := by
    by_cases hV : FiniteDimensional k V
    · exact finite_of_isFaithful k L V
    · have := hB.subsingleton_of_traceForm_of_not_finite hV
      infer_instance
  have hn : LieModule.IsNilpotent U L := by
    refine (isNilpotent_iff_forall' (R := k)).mpr fun u ↦ ?_
    rw [LieSubalgebra.toEnd_eq, ← ad_eq_toEnd]
    exact isNilpotent_ad_of_isNilpotent_toEnd V (hU u u.property)
  obtain ⟨m, hm⟩ := (isNilpotent_iff_exists_ucs_eq_top k).mp hn
  suffices key : ∀ i, ∀ z ∈ (U.toLieSubmodule).ucs i,
      (∀ y ∈ U.normalizer, traceForm k L V z y = 0) → z ∈ U by
    exact key m x (LieSubmodule.ucs_mono m bot_le (by rw [hm]; trivial)) hx
  intro i
  induction i with
  | zero =>
    intro z hz _
    rwa [LieSubmodule.ucs_zero, LieSubalgebra.mem_toLieSubmodule] at hz
  | succ i ih =>
    intro z hz hzN
    refine h z ((LieSubalgebra.mem_normalizer_iff' _ _).mpr fun u hu ↦ ?_) hzN
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hz
    have hzu := hz ⟨u, hu⟩
    rw [LieSubalgebra.coe_bracket_of_module] at hzu
    refine ih _ hzu fun y hy ↦ ?_
    rw [← lie_skew, map_neg, LinearMap.neg_apply, traceForm_apply_lie_apply,
      hzN _ (U.normalizer.lie_mem (U.le_normalizer hu) hy), neg_zero]

/-- **Maximal nilpotently acting subalgebras.** Let `V` be a representation of `L` with
nondegenerate trace form `B` over a field of characteristic zero, and suppose that every element of
`L` is triangularizable on `V`, for instance that the field is algebraically closed. Let `A` be a
set of automorphisms of `L` which preserve `B`, for instance automorphisms implemented on `V`
(`LinearEquiv.traceForm_apply_apply_of_forall_lie_eq`). Then every nilpotently acting subalgebra
`U₀` stable under `A` is contained in a nilpotently acting subalgebra `U` stable under `A` such that
`U = N(U)^⊥` and `N(U) = U^⊥`. -/
theorem exists_le_mem_iff_forall_mem_normalizer
    [CharZero k] [IsTriangularizable k L V] (hB : (traceForm k L V).Nondegenerate)
    {A : Set (L ≃ₗ⁅k⁆ L)}
    (hA : ∀ φ ∈ A, ∀ x y, traceForm k L V (φ x) (φ y) = traceForm k L V x y)
    {U₀ : LieSubalgebra k L} (hU₀ : ∀ x ∈ U₀, IsNilpotent (toEnd k L V x))
    (hAU₀ : ∀ φ ∈ A, ∀ x ∈ U₀, φ x ∈ U₀) :
    ∃ U : LieSubalgebra k L, U₀ ≤ U ∧ (∀ x ∈ U, IsNilpotent (toEnd k L V x)) ∧
      (∀ φ ∈ A, ∀ x ∈ U, φ x ∈ U) ∧
      (∀ x, x ∈ U ↔ ∀ y ∈ U.normalizer, traceForm k L V x y = 0) ∧
      ∀ x, x ∈ U.normalizer ↔ ∀ y ∈ U, traceForm k L V x y = 0 := by
  by_cases hV : FiniteDimensional k V; swap
  · -- All traces are zero by convention, so `L = 0`.
    have := hB.subsingleton_of_traceForm_of_not_finite hV
    refine ⟨U₀, le_rfl, hU₀, hAU₀, fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp [Subsingleton.elim x 0]
  have := hB.isFaithful_of_traceForm
  have : FiniteDimensional k L := finite_of_isFaithful k L V
  obtain ⟨U, hU, hmax⟩ := exists_maximal_ge_of_wellFoundedGT (α := LieSubalgebra k L)
    (fun U ↦ (∀ x ∈ U, IsNilpotent (toEnd k L V x)) ∧ ∀ φ ∈ A, ∀ x ∈ U, φ x ∈ U) U₀ ⟨hU₀, hAU₀⟩
  obtain ⟨hUn, hUA⟩ := hmax.prop
  have hUV : LieModule.IsNilpotent U V :=
    (isNilpotent_iff_forall' (R := k)).mpr fun u ↦ U.toEnd_eq (M := V) ▸ hUn u u.property
  have hNmap (φ) (hφ : φ ∈ A) := LieSubalgebra.map_normalizer_eq_self_of_forall_mem (hUA φ hφ)
  let S := U.normalizer.toSubmodule ⊓ (traceForm k L V).orthogonal U.normalizer.toSubmodule
  have hS {x : L} : x ∈ S ↔ x ∈ U.normalizer ∧ ∀ y ∈ U.normalizer, traceForm k L V x y = 0 := by
    simp only [S, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff,
      LieSubalgebra.mem_toSubmodule, traceForm_comm k L V x]
  have hSlie {x y : L} (hx : x ∈ S) (hy : y ∈ S) : ⁅x, y⁆ ∈ S := by
    rw [hS] at hx hy ⊢
    refine ⟨U.normalizer.lie_mem hx.1 hy.1, fun z hz ↦ ?_⟩
    rw [traceForm_apply_lie_apply]
    exact hx.2 _ (U.normalizer.lie_mem hy.1 hz)
  let W : LieSubalgebra k L := ⟨S, hSlie⟩
  have hW {x : L} : x ∈ W ↔ x ∈ U.normalizer ∧ ∀ y ∈ U.normalizer, traceForm k L V x y = 0 :=
    (LieSubalgebra.mem_mk_iff' S hSlie).trans hS
  have hWU : W ≤ U := hmax.le_of_ge
    ⟨fun x hx ↦ hB.isNilpotent_toEnd_of_mem_normalizer_of_forall_traceForm_eq_zero U
        (hW.mp hx).1 (End.iSup_maxGenEigenspace_eq_top_iff_splits_charpoly.mp
          (IsTriangularizable.maxGenEigenspace_eq_top x)) (hW.mp hx).2,
      fun φ hφ x hx ↦ hW.mpr ⟨hNmap φ hφ ▸ (LieSubalgebra.mem_map ..).mpr ⟨x, (hW.mp hx).1, rfl⟩,
        fun y hy ↦ by
          obtain ⟨z, hz, rfl⟩ := (LieSubalgebra.mem_map ..).mp ((hNmap φ hφ).ge hy)
          exact (hA φ hφ x z).trans ((hW.mp hx).2 z hz)⟩⟩
    fun x hx ↦ hW.mpr ⟨U.le_normalizer hx, fun y ↦
      traceForm_eq_zero_of_mem_normalizer_of_isNilpotent hx⟩
  have h₁ (x) : x ∈ U ↔ ∀ y ∈ U.normalizer, traceForm k L V x y = 0 :=
    ⟨fun hx y ↦ traceForm_eq_zero_of_mem_normalizer_of_isNilpotent hx,
      mem_of_forall_traceForm_eq_zero U hUn hB fun x hx hx' ↦ hWU (hW.mpr ⟨hx, hx'⟩)⟩
  refine ⟨U, hU, hUn, hUA, h₁, fun x ↦ ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [traceForm_comm]
    exact (h₁ y).mp hy x hx
  · have hUo : (traceForm k L V).orthogonal U.normalizer.toSubmodule = U.toSubmodule := by
      ext y
      simp only [LinearMap.BilinForm.mem_orthogonal_iff,
        LieSubalgebra.mem_toSubmodule, h₁, traceForm_comm k L V y]
    rw [← LieSubalgebra.mem_toSubmodule, ← LinearMap.BilinForm.orthogonal_orthogonal hB
      (traceForm_isSymm k L V).isRefl U.normalizer.toSubmodule, hUo,
      LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    rw [traceForm_comm]
    exact hx y hy

end LinearMap.BilinForm.Nondegenerate
