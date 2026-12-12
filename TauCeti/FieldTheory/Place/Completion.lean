/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Completion
public import TauCeti.FieldTheory.Place.Basic

import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Completions and weak approximation at places of a field

A place `v` determines a uniform structure on `K`. Its topology already determines `v`.
We use the completion at `v.rep` as a model of the completion `v.Completion`. This gives
a norm for doing analysis, but the norm depends on the choice of representative.

For any `h : mk a ha = v`, the proof `(mk_eq_iff.mp h).symm` of `v.rep.IsEquiv a` gives
the comparison `(mk_eq_iff.mp h).symm.completionEquiv : v.Completion ≃A[K] a.Completion`
and `(mk_eq_iff.mp h).symm.existsUnique_extension` extends `a` to `v.Completion`.
The dense embedding is the algebra map, with `AbsoluteValue.Completion.denseRange_algebraMap`
and `AbsoluteValue.Completion.isUniformEmbedding_algebraMap` applied to `v.rep`.

* `TauCeti.Field.Place.Completion.map` extends field homomorphisms to completions at
  compatible places. It is a closed embedding even when the norms do not agree on `K`.
* `TauCeti.Field.Place.denseRange_pi` is the Artin–Whaples weak approximation theorem.
  The passage from Mathlib's `AbsoluteValue.denseRange_algebraMap_pi` to completions follows
  `NumberField.InfiniteAdeleRing.denseRange_algebraMap`.
* At a nonarchimedean place, `TauCeti.Field.Place.closure_image_valuationSubring`
  identifies the closure of the valuation ring with the valuation ring of the completion.
  Reduction induces `TauCeti.Field.Place.residueFieldEquivCompletion` on residue fields.

## References

* E. Artin and G. Whaples, *Axiomatic characterization of fields by the product formula
  for valuations*, Bull. Amer. Math. Soc. 51 (1945), 469–492, §1.
* J. W. S. Cassels, *Global fields*, in Cassels–Fröhlich, Algebraic Number Theory, §6.
-/

public section

namespace TauCeti.Field.Place

open AbsoluteValue.Completion

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- The uniform structure on `K` associated to a place. Use `let := v.uniformSpace`
to work locally with this uniformity. -/
noncomputable abbrev uniformSpace (v : Place K) : UniformSpace K :=
  v.rep.uniformSpace

/-- Every representative of the place gives the same uniform structure. -/
@[simp]
theorem uniformSpace_mk (a : AbsoluteValue K ℝ) (ha : a.IsNontrivial) :
    (mk a ha).uniformSpace = a.uniformSpace :=
  (isEquiv_rep_mk a ha).uniformSpace_eq

/-- Two places are equal exactly when they give the same uniform structure. -/
@[simp]
theorem uniformSpace_inj {v w : Place K} : v.uniformSpace = w.uniformSpace ↔ v = w :=
  AbsoluteValue.isEquiv_iff_uniformSpace_eq.symm.trans eq_iff_isEquiv_rep.symm

/-- The topology on the field determines the place. -/
@[simp]
theorem toTopologicalSpace_inj {v w : Place K} :
    v.uniformSpace.toTopologicalSpace = w.uniformSpace.toTopologicalSpace ↔ v = w :=
  AbsoluteValue.isEquiv_iff_toTopologicalSpace_eq.symm.trans eq_iff_isEquiv_rep.symm

/-- The completion of `K` at `v`, modelled by the completion for its chosen representative.
Its algebra map has dense image and its norm restricts to `v.rep` on `K`. -/
abbrev Completion (v : Place K) : Type _ := v.rep.Completion

namespace Completion

variable {v : Place K} {w : Place L} {u : Place M}

/-- Extension of a field homomorphism to the completions when the target place restricts
to the source place. The comparison changes the representative on the source to the
pullback of the target representative, so that `AbsoluteValue.Completion.lift` applies. -/
noncomputable def map (σ : K →+* L) {hσ : (w.rep.comp σ.injective).IsNontrivial}
    (h : w.comap σ hσ = v) : v.Completion →+* w.Completion :=
  let e := (comap_eq_iff.mp h).symm.completionEquiv
  (lift ((algebraMap L w.Completion).comp σ)
    (v := w.rep.comp σ.injective)
    (by simp [AbsoluteValue.comp_apply])).comp
      e.toAlgEquiv.toRingEquiv.toRingHom

variable {σ : K →+* L} {hσ : (w.rep.comp σ.injective).IsNontrivial} (h : w.comap σ hσ = v)

/-- The map on completions acts by `σ` on the dense subfield. -/
@[simp]
theorem map_algebraMap (x : K) :
    map σ h (algebraMap K v.Completion x) = algebraMap L w.Completion (σ x) := by
  simp [map, AlgHomClass.commutes]

/-- The map on completions is a uniform embedding. -/
theorem isUniformEmbedding_map : IsUniformEmbedding (map σ h) := by
  unfold map
  exact (isometry_lift _ _).isUniformEmbedding.comp
    (comap_eq_iff.mp h).symm.completionEquiv.isUniformEmbedding

@[fun_prop]
theorem continuous_map : Continuous (map σ h) :=
  (isUniformEmbedding_map h).isEmbedding.continuous

/-- A continuous map agreeing with `σ` on the dense subfield is its extension. -/
theorem eq_map_of_continuous {f : v.Completion → w.Completion} (hf : Continuous f)
    (hK : ∀ x, f (algebraMap K v.Completion x) = algebraMap L w.Completion (σ x)) :
    f = map σ h :=
  (denseRange_algebraMap v.rep).equalizer hf (continuous_map h)
    (funext fun x ↦ (hK x).trans (map_algebraMap h x).symm)

@[simp]
theorem map_id (v : Place K) :
    map (RingHom.id K) (v.comap_id v.isNontrivial_rep) = RingHom.id v.Completion :=
  DFunLike.ext' (eq_map_of_continuous (v.comap_id v.isNontrivial_rep) continuous_id
    fun _ ↦ rfl).symm

/-- Extension commutes with composition of field homomorphisms. -/
@[simp]
theorem map_map {τ : L →+* M} {hτ : (u.rep.comp τ.injective).IsNontrivial}
    (h' : u.comap τ hτ = w) (x : v.Completion) :
    map τ h' (map σ h x) = map (τ.comp σ)
      (hσ := (isNontrivial_comp_comp_iff h' σ).mpr hσ)
      (by subst w; rw [← comap_comap _ _ _ hτ hσ]; exact h) x := by
  exact congrFun (eq_map_of_continuous _ ((continuous_map h').comp (continuous_map h))
    (by simp)) x

end Completion

/-- **Weak approximation.** The diagonal image of the field is dense in a finite product
of its completions at distinct places. -/
theorem denseRange_pi {ι : Type*} [Finite ι] (v : ι → Place K) (hv : Function.Injective v) :
    DenseRange fun x : K ↦ fun i ↦ algebraMap K (v i).Completion x := by
  have hd := AbsoluteValue.denseRange_algebraMap_pi (v := fun i ↦ (v i).rep)
    (fun i ↦ (v i).isNontrivial_rep) (fun _ _ hij he ↦ hij (hv (eq_iff_isEquiv_rep.mpr he)))
  simp_rw [algebraMap_def]
  exact (DenseRange.piMap fun i ↦ denseRange_coe (v i).rep).comp hd
    (.piMap fun i ↦ continuous_coe (v i).rep)

/-- Given any representatives of finitely many distinct places, one element can be made
arbitrarily close to one at the distinguished place and to zero at all the others. -/
theorem exists_apply_sub_one_lt_and_forall_ne_lt {ι : Type*} [Finite ι] (v : ι → Place K)
    (hv : Function.Injective v) {a : ι → AbsoluteValue K ℝ}
    (ha : ∀ i, (v i).rep.IsEquiv (a i)) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, a i (x - 1) < ε ∧ ∀ j ≠ i, a j x < ε := by
  classical
  let := Fintype.ofFinite ι
  have hd := (DenseRange.piMap fun j ↦ (ha j).completionEquiv.surjective.denseRange).comp
    (denseRange_pi v hv) (.piMap fun j ↦ (ha j).completionEquiv.continuous)
  obtain ⟨x, hx⟩ := hd.exists_dist_lt (Pi.single i 1) hε
  have h := (dist_pi_lt_iff hε).mp hx
  refine ⟨x, ?_, fun j hj ↦ ?_⟩
  · simpa only [Pi.single_eq_same, Function.comp_apply, Pi.map_apply, AlgHomClass.commutes,
      dist_comm, dist_eq_norm, ← map_one (algebraMap K (a i).Completion), ← map_sub,
      AbsoluteValue.Completion.norm_algebraMap] using h i
  · simpa [Pi.single_eq_of_ne hj, AlgHomClass.commutes] using h j

/-! ### The valuation ring and residue field of a nonarchimedean completion -/

open IsLocalRing

variable {v : Place K} (hv : ¬ v.IsArchimedean)

include hv in
/-- At a nonarchimedean place the completion is ultrametric. -/
theorem isUltrametricDist_completion : IsUltrametricDist v.Completion :=
  (not_not.mp (isArchimedean_iff.not.mp hv)).isUltrametricDist_completion

/-- The valuation subring of the completion at a nonarchimedean place, consisting of the
elements of norm at most one. -/
noncomputable def completionValuationSubring (v : Place K) (hv : ¬ v.IsArchimedean) :
    ValuationSubring v.Completion :=
  have := isUltrametricDist_completion hv
  (NormedField.toAbsoluteValue v.Completion).valuationSubring
    (NormedField.isNonarchimedean_toAbsoluteValue _)

/-- Membership in the completed valuation ring is detected by the norm. -/
@[simp]
theorem mem_completionValuationSubring_iff {x : v.Completion} :
    x ∈ v.completionValuationSubring hv ↔ ‖x‖ ≤ 1 := by
  rw [completionValuationSubring, AbsoluteValue.mem_valuationSubring_iff]
  exact Iff.rfl

/-- The maximal ideal of the completed valuation ring is the open unit ball. -/
theorem mem_maximalIdeal_completionValuationSubring_iff {x : v.completionValuationSubring hv} :
    x ∈ maximalIdeal (v.completionValuationSubring hv) ↔ ‖(x : v.Completion)‖ < 1 := by
  exact AbsoluteValue.mem_maximalIdeal_valuationSubring_iff _

/-- The valuation ring of the completion is open and closed. -/
theorem isClopen_completionValuationSubring :
    IsClopen (v.completionValuationSubring hv : Set v.Completion) := by
  have := isUltrametricDist_completion hv
  have he : (v.completionValuationSubring hv : Set v.Completion) = Metric.closedBall 0 1 := by
    ext x
    simp [Metric.mem_closedBall]
  rw [he]
  exact IsUltrametricDist.isClopen_closedBall _ one_ne_zero

/-- Pulling the completed valuation ring back to `K` recovers the original valuation ring. -/
@[simp]
theorem comap_completionValuationSubring :
    (v.completionValuationSubring hv).comap (algebraMap K v.Completion) =
      v.valuationSubring hv := by
  ext x
  simp [ValuationSubring.mem_comap, mem_valuationSubring_iff]

/-- The completed valuation ring is the closure of the image of the valuation ring of `K`. -/
theorem closure_image_valuationSubring :
    closure (algebraMap K v.Completion '' (v.valuationSubring hv : Set K)) =
      (v.completionValuationSubring hv : Set v.Completion) := by
  have hc := isClopen_completionValuationSubring hv
  rw [← comap_completionValuationSubring hv, ValuationSubring.coe_comap]
  exact Set.Subset.antisymm (closure_minimal (Set.image_preimage_subset _ _) hc.isClosed)
    ((denseRange_algebraMap v.rep).subset_closure_image_preimage_of_isOpen hc.isOpen)

/-- The canonical embedding of valuation rings induced by completion. -/
noncomputable def valuationSubringMap :
    v.valuationSubring hv →+* v.completionValuationSubring hv :=
  (algebraMap K v.Completion).restrict _ _ fun _ hx ↦
    ValuationSubring.mem_comap.mp (by rwa [comap_completionValuationSubring])

@[simp]
theorem coe_valuationSubringMap (x : v.valuationSubring hv) :
    (valuationSubringMap hv x : v.Completion) = algebraMap K v.Completion (x : K) :=
  RingHom.coe_restrict_apply _ _ _ _ _

instance : IsLocalHom (valuationSubringMap hv) :=
  ValuationSubring.isLocalHom_restrict _ _ (comap_completionValuationSubring hv).symm

/-- Completion induces a bijection on residue fields. In particular, no discreteness
or finiteness assumption on the place is needed. -/
theorem bijective_residueField_map :
    Function.Bijective (ResidueField.map (valuationSubringMap hv)) := by
  refine ⟨(ResidueField.map _).injective, fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := residue_surjective z
  have hy := y.property
  rw [← SetLike.mem_coe, ← closure_image_valuationSubring hv] at hy
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := Metric.mem_closure_iff.mp hy 1 one_pos
  refine ⟨residue _ ⟨x, hx⟩, ?_⟩
  rw [ResidueField.map_residue, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    mem_maximalIdeal_completionValuationSubring_iff]
  simpa [dist_eq_norm] using hxy

/-- The canonical identification of residue fields before and after completion. -/
noncomputable def residueFieldEquivCompletion :
    ResidueField (v.valuationSubring hv) ≃+* ResidueField (v.completionValuationSubring hv) :=
  RingEquiv.ofBijective _ (bijective_residueField_map hv)

@[simp]
theorem residueFieldEquivCompletion_apply (z : ResidueField (v.valuationSubring hv)) :
    residueFieldEquivCompletion hv z = ResidueField.map (valuationSubringMap hv) z :=
  (rfl)

end TauCeti.Field.Place
