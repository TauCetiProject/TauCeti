/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Normalizer
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Lie.Faithful
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Nilpotently acting subalgebras and the orthogonal of their normalizer

Let `L` be a Lie algebra over an algebraically closed field of characteristic zero, and let `V` be a
finite-dimensional representation with nondegenerate trace form
`B x y = tr (x y)`. If `U` is a subalgebra acting on `V` by nilpotent endomorphisms, then `U` is
orthogonal to its normalizer `N(U)`. If `U` is maximal with this property then equality holds:

`U = N(U)^⊥` and `N(U) = U^⊥`.

So `N(U)` contains its orthogonal and `U` is the set of elements orthogonal to all of `N(U)`, which
for a reductive `L` means that `N(U)` is a parabolic subalgebra with nilradical `U`. The result
holds also for subalgebras maximal among those stable under a set of automorphisms of `L`, if each
of these automorphisms is implemented by a linear automorphism of `V`.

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

* `TauCeti.traceForm_eq_zero_of_mem_normalizer`: a nilpotently acting subalgebra is orthogonal to
  its normalizer.
* `TauCeti.isNilpotent_toEnd_of_mem_normalizer`: an element of `N(U) ∩ N(U)^⊥` acts nilpotently.
* `TauCeti.exists_le_mem_iff_forall_mem_normalizer_traceForm_eq_zero`: every nilpotently acting
  subalgebra stable under a set of automorphisms is contained in one, again stable, with
  `U = N(U)^⊥` and `N(U) = U^⊥`.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VIII, §10, for subalgebras of nilpotent
  elements and parabolic subalgebras.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §4.3.
-/

public section

open LieAlgebra LieModule Module Polynomial

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section Field

variable {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]
  [LieRingModule L V] [LieModule k L V]

/-- A representation with nondegenerate trace form is faithful. -/
theorem isFaithful_of_nondegenerate_traceForm (hB : (traceForm k L V).Nondegenerate) :
    IsFaithful k L V where
  injective_toEnd := (injective_iff_map_eq_zero _).mpr fun x hx ↦ hB.1 x fun y ↦ by
    rw [traceForm_apply_apply, hx, LinearMap.zero_comp, map_zero]

/-- Let `V` have nondegenerate trace form. An element of the normalizer `N(U)` of a subalgebra `U`
which is orthogonal to `N(U)` acts nilpotently on `V`. -/
theorem isNilpotent_toEnd_of_mem_normalizer [CharZero k] [IsAlgClosed k] [FiniteDimensional k V]
    (hB : (traceForm k L V).Nondegenerate)
    (U : LieSubalgebra k L) {x : L} (hx : x ∈ U.normalizer)
    (h : ∀ y ∈ U.normalizer, traceForm k L V x y = 0) : IsNilpotent (toEnd k L V x) := by
  have := isFaithful_of_nondegenerate_traceForm hB
  have : FiniteDimensional k L := finite_of_isFaithful k L V
  let ρ := toEnd k L V
  refine LinearMap.isNilpotent_of_forall_aeval_ad_eq_trace_mul_eq_zero fun y ⟨q, hq⟩ ↦ ?_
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
    exact ⟨z, fun w ↦ LinearMap.congr_fun hz w⟩
  have hzy (w : L) : ρ ⁅z, w⁆ = ⁅y, ρ w⁆ := by
    obtain ⟨v, -, hv⟩ := hstab ⊤ (fun _ _ ↦ Submodule.mem_top) w Submodule.mem_top
    replace hv : ρ v = ⁅y, ρ w⁆ := hv
    rw [← hv, sub_eq_zero.mp (hB.1 (⁅z, w⁆ - v) fun u ↦ ?_)]
    have h₁ : traceForm k L V v u = LinearMap.trace k V (ρ v * ρ u) := traceForm_apply_apply ..
    rw [map_sub, LinearMap.sub_apply, traceForm_apply_lie_apply, hz, h₁, hv, LieHom.map_lie,
      Ring.lie_def, Ring.lie_def, mul_sub, sub_mul, map_sub, map_sub, mul_assoc (ρ w),
      LinearMap.trace_mul_comm k (ρ w)]
    simp only [mul_assoc, sub_self]
  have hzU : z ∈ U.normalizer := by
    refine (LieSubalgebra.mem_normalizer_iff _ _).mpr fun u hu ↦ ?_
    obtain ⟨v, hv, hvu⟩ := hstab U.toSubmodule
      (fun w hw ↦ (LieSubalgebra.mem_normalizer_iff _ _).mp hx w hw) u hu
    rwa [← IsFaithful.injective_toEnd (R := k) (M := V) (hvu.trans (hzy u).symm)]
  rw [LinearMap.trace_mul_comm, ← hz, traceForm_comm]
  exact h z hzU

/-- A subalgebra acting nilpotently on `V` is orthogonal to its normalizer for the trace form. -/
theorem traceForm_eq_zero_of_mem_normalizer {U : LieSubalgebra k L}
    (hU : ∀ x ∈ U, IsNilpotent (toEnd k L V x)) {x y : L} (hx : x ∈ U) (hy : y ∈ U.normalizer) :
    traceForm k L V x y = 0 := by
  by_cases hV : Module.Finite k V; swap
  · rw [traceForm_apply_apply, LinearMap.trace_eq_zero_of_not_finite hV, LinearMap.zero_apply]
  let I : LieIdeal k U.normalizer :=
    { U.toSubmodule.comap U.normalizer.toSubmodule.subtype with
      lie_mem := fun {z _} hm ↦ LieSubalgebra.ideal_in_normalizer z.property hm }
  exact traceForm_eq_zero_of_mem_lieIdeal (M := V) (I := I) (x := ⟨x, U.le_normalizer hx⟩)
    (fun z hz ↦ hU z hz) hx ⟨y, hy⟩

/-- Let `U` be a nilpotently acting subalgebra which contains `N(U) ∩ N(U)^⊥`. Then `U` contains
`N(U)^⊥`. -/
private theorem mem_of_forall_traceForm_eq_zero [FiniteDimensional k L] (U : LieSubalgebra k L)
    (hU : ∀ x ∈ U, IsNilpotent (toEnd k L V x)) (hB : (traceForm k L V).Nondegenerate)
    (h : ∀ x ∈ U.normalizer, (∀ y ∈ U.normalizer, traceForm k L V x y = 0) → x ∈ U) {x : L}
    (hx : ∀ y ∈ U.normalizer, traceForm k L V x y = 0) : x ∈ U := by
  have := isFaithful_of_nondegenerate_traceForm hB
  have hn : LieModule.IsNilpotent U L := by
    refine (isNilpotent_iff_forall' (R := k)).mpr fun u ↦ ?_
    exact isNilpotent_ad_of_isNilpotent_toEnd V (hU u u.property)
  obtain ⟨m, hm⟩ := (isNilpotent_iff_exists_ucs_eq_top k).mp hn
  suffices key : ∀ i, ∀ z ∈ (U.toLieSubmodule).ucs i,
      (∀ y ∈ U.normalizer, traceForm k L V z y = 0) → z ∈ U by
    exact key m x (LieSubmodule.ucs_mono m bot_le (by rw [hm]; trivial)) hx
  intro i
  induction i with
  | zero => exact fun z hz _ ↦ hz
  | succ i ih =>
    intro z hz hzN
    refine h z ((LieSubalgebra.mem_normalizer_iff' _ _).mpr fun u hu ↦ ?_) hzN
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hz
    refine ih _ (hz ⟨u, hu⟩) fun y hy ↦ ?_
    rw [← lie_skew, map_neg, LinearMap.neg_apply, traceForm_apply_lie_apply,
      hzN _ (U.normalizer.lie_mem (U.le_normalizer hu) hy), neg_zero]

/-- **Maximal nilpotently acting subalgebras.** Let `V` be a finite-dimensional representation of
`L` with nondegenerate trace form `B`, over an algebraically closed field of characteristic zero.
Let `A` be a set of automorphisms `φ` of `L`, each implemented by an automorphism `g` of `V`, so
that `φ x • g v = g (x • v)`. Then every nilpotently acting subalgebra `U₀` stable under `A` is
contained in a nilpotently acting subalgebra `U` stable under `A` such that `U = N(U)^⊥` and
`N(U) = U^⊥`. -/
theorem exists_le_mem_iff_forall_mem_normalizer_traceForm_eq_zero [CharZero k] [IsAlgClosed k]
    [FiniteDimensional k V] (hB : (traceForm k L V).Nondegenerate)
    {A : Set (L ≃ₗ⁅k⁆ L)} (hA : ∀ φ ∈ A, ∃ g : V ≃ₗ[k] V, ∀ x v, ⁅φ x, g v⁆ = g ⁅x, v⁆)
    {U₀ : LieSubalgebra k L} (hU₀ : ∀ x ∈ U₀, IsNilpotent (toEnd k L V x))
    (hAU₀ : ∀ φ ∈ A, ∀ x ∈ U₀, φ x ∈ U₀) :
    ∃ U : LieSubalgebra k L, U₀ ≤ U ∧ (∀ x ∈ U, IsNilpotent (toEnd k L V x)) ∧
      (∀ φ ∈ A, ∀ x ∈ U, φ x ∈ U) ∧
      (∀ x, x ∈ U ↔ ∀ y ∈ U.normalizer, traceForm k L V x y = 0) ∧
      ∀ x, x ∈ U.normalizer ↔ ∀ y ∈ U, traceForm k L V x y = 0 := by
  have := isFaithful_of_nondegenerate_traceForm hB
  have : FiniteDimensional k L := finite_of_isFaithful k L V
  obtain ⟨U, hU, hmax⟩ := exists_maximal_ge_of_wellFoundedGT (α := LieSubalgebra k L)
    (fun U ↦ (∀ x ∈ U, IsNilpotent (toEnd k L V x)) ∧ ∀ φ ∈ A, ∀ x ∈ U, φ x ∈ U) U₀ ⟨hU₀, hAU₀⟩
  obtain ⟨hUn, hUA⟩ := hmax.prop
  have hBA (φ) (hφ : φ ∈ A) (x y : L) : traceForm k L V (φ x) (φ y) = traceForm k L V x y := by
    obtain ⟨g, hg⟩ := hA φ hφ
    exact traceForm_apply_apply_of_forall_lie_eq g hg x y
  have hmem (φ : L ≃ₗ⁅k⁆ L) {W : Submodule k L} (h : ∀ x ∈ W, φ x ∈ W) {x : L} (hx : x ∈ W) :
      ∃ y ∈ W, φ y = x :=
    Submodule.mem_map.mp ((φ.toLinearEquiv.map_eq_self_of_map_le
      (Submodule.map_le_iff_le_comap.mpr h)).ge hx)
  have hNA (φ) (hφ : φ ∈ A) (x) (hx : x ∈ U.normalizer) : φ x ∈ U.normalizer := by
    refine (LieSubalgebra.mem_normalizer_iff _ _).mpr fun u hu ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hmem (W := U.toSubmodule) φ (hUA φ hφ) hu
    rw [← LieEquiv.map_lie]
    exact hUA φ hφ _ (LieSubalgebra.ideal_in_normalizer hx hv)
  let W : LieSubalgebra k L :=
    { U.normalizer.toSubmodule ⊓ (traceForm k L V).orthogonal U.normalizer.toSubmodule with
      lie_mem' := fun {x y} hx hy ↦ ⟨U.normalizer.lie_mem hx.1 hy.1, fun z hz ↦ by
        rw [← traceForm_apply_lie_apply]
        exact hy.2 _ (U.normalizer.lie_mem hz hx.1)⟩ }
  have hW {x : L} : x ∈ W ↔ x ∈ U.normalizer ∧ ∀ y ∈ U.normalizer, traceForm k L V x y = 0 := by
    refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    rw [traceForm_comm]
  have hWU : W ≤ U := hmax.le_of_ge
    ⟨fun x hx ↦ isNilpotent_toEnd_of_mem_normalizer hB U (hW.mp hx).1 (hW.mp hx).2,
      fun φ hφ x hx ↦ hW.mpr ⟨hNA φ hφ x (hW.mp hx).1, fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := hmem (W := U.normalizer.toSubmodule) φ (hNA φ hφ) hy
        rw [hBA φ hφ]
        exact (hW.mp hx).2 z hz⟩⟩
    fun x hx ↦ hW.mpr ⟨U.le_normalizer hx, fun y ↦ traceForm_eq_zero_of_mem_normalizer hUn hx⟩
  have h₁ (x) : x ∈ U ↔ ∀ y ∈ U.normalizer, traceForm k L V x y = 0 :=
    ⟨fun hx y ↦ traceForm_eq_zero_of_mem_normalizer hUn hx,
      mem_of_forall_traceForm_eq_zero U hUn hB fun x hx hx' ↦ hWU (hW.mpr ⟨hx, hx'⟩)⟩
  refine ⟨U, hU, hUn, hUA, h₁, fun x ↦ ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [traceForm_comm]
    exact (h₁ y).mp hy x hx
  · have hUo : (traceForm k L V).orthogonal U.normalizer.toSubmodule = U.toSubmodule := by
      ext y
      simp only [LinearMap.BilinForm.mem_orthogonal_iff,
        LieSubalgebra.mem_toSubmodule, h₁, traceForm_comm k L V y]
    rw [← LieSubalgebra.mem_toSubmodule, ← LinearMap.BilinForm.orthogonal_orthogonal hB
      (traceForm_isSymm k L V).isRefl U.normalizer.toSubmodule, hUo]
    intro y hy
    rw [traceForm_comm]
    exact hx y hy

end Field

end TauCeti
