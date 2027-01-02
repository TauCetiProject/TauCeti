/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.Box

/-!
# The projections of the adele ring onto the completions

Let `K` be a number field with adele ring `𝔸_K = K_∞ × 𝔸_{K,f}`. For a finite place `v` of `K`,
the projection `𝔸_K → K_v`, `a ↦ a_v`, reading off the `v`-component of the finite part of an
adele, is a continuous `K`-algebra homomorphism (`NumberField.AdeleRing.proj`). It is the
projection `FiniteAdeleRing.proj` of the finite adele ring composed with the projection onto the
finite part. For an infinite place `w`, the projection `𝔸_K → K_w` reading off the `w`-component of
the infinite part is `NumberField.AdeleRing.infiniteProj`.

## Main definitions and results

* `NumberField.AdeleRing.proj`: the projection `𝔸_K → K_v` as a continuous `K`-algebra
  homomorphism.
* `NumberField.AdeleRing.proj_apply`: it reads off the `v`-component of the finite part.
* `NumberField.AdeleRing.infiniteProj`: the projection `𝔸_K → K_w` at an infinite place `w` as a
  continuous `K`-algebra homomorphism.
* `NumberField.AdeleRing.infiniteProj_apply`: it reads off the `w`-component of the infinite part.
* `NumberField.AdeleRing.proj_surjective`, `NumberField.AdeleRing.infiniteProj_surjective`: both
  projections are surjective.
* `NumberField.AdeleRing.single`, `NumberField.AdeleRing.infiniteSingle`: the adele with a given
  component at one finite or infinite place and `0` elsewhere, as a continuous `K`-linear map.
* `NumberField.AdeleRing.exists_box_subset_of_mem_nhds`: a neighbourhood of an adele contains a
  product of neighbourhoods of its components that are the local integers at almost all places.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology

namespace NumberField.AdeleRing

variable (K : Type*) [Field K] [NumberField K]

/-- **The projection onto the completion at a finite place**: the continuous `K`-algebra
homomorphism `𝔸_K → K_v`, `a ↦ a_v`, reading off the `v`-component of the finite part of an
adele. -/
def proj (v : HeightOneSpectrum (𝓞 K)) : 𝔸[K] →A[K] v.adicCompletion K :=
  (FiniteAdeleRing.proj K v).comp
    (ContinuousAlgHom.snd K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

/-- **The projection onto the completion at an infinite place**: the continuous `K`-algebra
homomorphism `𝔸_K → K_w`, `a ↦ a_w`, reading off the `w`-component of the infinite part of an
adele. -/
def infiniteProj (w : InfinitePlace K) : 𝔸[K] →A[K] w.Completion :=
  (⟨Pi.evalAlgHom K (fun w : InfinitePlace K ↦ w.Completion) w, continuous_apply w⟩ :
    InfiniteAdeleRing K →A[K] w.Completion).comp
    (ContinuousAlgHom.fst K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

variable {K}

/-- The projection onto the completion at `v` reads off the `v`-component of the finite part. -/
@[simp]
theorem proj_apply (v : HeightOneSpectrum (𝓞 K)) (a : 𝔸[K]) : proj K v a = a.2 v := by
  rw [proj, ContinuousAlgHom.comp_apply, FiniteAdeleRing.proj_apply, ContinuousAlgHom.coe_snd']

/-- The projection onto the completion at `w` reads off the `w`-component of the infinite part. -/
@[simp]
theorem infiniteProj_apply (w : InfinitePlace K) (a : 𝔸[K]) : infiniteProj K w a = a.1 w := (rfl)

/-- The projection of the adele ring onto the completion at a finite place is surjective. -/
theorem proj_surjective (v : HeightOneSpectrum (𝓞 K)) : Function.Surjective (proj K v) :=
  -- The adele ring is by definition the product of the infinite and the finite adele rings.
  (FiniteAdeleRing.proj_surjective v).comp Prod.snd_surjective

/-- The projection of the adele ring onto the completion at an infinite place is surjective. -/
theorem infiniteProj_surjective (w : InfinitePlace K) : Function.Surjective (infiniteProj K w) :=
  -- The adele ring is by definition the product of the infinite and the finite adele rings, and the
  -- infinite adele ring is the product of the completions.
  (Function.surjective_eval w).comp Prod.fst_surjective

/-! ### Adeles supported at one place -/

variable (K) in
/-- The adele with component `x` at the finite place `v` and `0` at every other place, as a
continuous `K`-linear map in `x`. -/
def single (v : HeightOneSpectrum (𝓞 K)) : v.adicCompletion K →L[K] 𝔸[K] :=
  (ContinuousLinearMap.inr K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).comp
    (FiniteAdeleRing.single K v)

variable (K) in
/-- The adele with component `x` at the infinite place `w` and `0` at every other place, as a
continuous `K`-linear map in `x`. -/
def infiniteSingle (w : InfinitePlace K) : w.Completion →L[K] 𝔸[K] :=
  letI := Classical.decEq (InfinitePlace K)
  -- The infinite adele ring is by definition the product of the completions.
  (ContinuousLinearMap.inl K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).comp
    (ContinuousLinearMap.single K (fun w : InfinitePlace K ↦ w.Completion) w :
      w.Completion →L[K] InfiniteAdeleRing K)

/-- The infinite and the finite part of `single K v x`. -/
@[simp]
theorem single_apply (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    single K v x = (0, FiniteAdeleRing.single K v x) := (rfl)

/-- The infinite and the finite part of `infiniteSingle K w x`. -/
@[simp]
theorem infiniteSingle_apply [DecidableEq (InfinitePlace K)] (w : InfinitePlace K)
    (x : w.Completion) : infiniteSingle K w x = (Pi.single w x, 0) := by
  obtain rfl : ‹DecidableEq (InfinitePlace K)› = Classical.decEq _ := Subsingleton.elim _ _
  rfl

/-- `single K v` is a section of the projection at `v`. -/
theorem proj_single (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    proj K v (single K v x) = x := by
  simp

/-- `infiniteSingle K w` is a section of the projection at `w`. -/
theorem infiniteProj_infiniteSingle (w : InfinitePlace K) (x : w.Completion) :
    infiniteProj K w (infiniteSingle K w x) = x := by
  classical simp

/-- The components of `single K v x` at the infinite places are `0`. -/
theorem infiniteProj_single (w : InfinitePlace K) (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) : infiniteProj K w (single K v x) = 0 := by
  simp

/-- The components of `single K v x` at the other finite places are `0`. -/
theorem proj_single_of_ne {u v : HeightOneSpectrum (𝓞 K)} (h : u ≠ v) (x : v.adicCompletion K) :
    proj K u (single K v x) = 0 := by
  simp [FiniteAdeleRing.single_apply_of_ne h]

/-- The components of `infiniteSingle K w x` at the finite places are `0`. -/
theorem proj_infiniteSingle (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K)
    (x : w.Completion) : proj K v (infiniteSingle K w x) = 0 := by
  classical simp

/-- The components of `infiniteSingle K w x` at the other infinite places are `0`. -/
theorem infiniteProj_infiniteSingle_of_ne {u w : InfinitePlace K} (h : u ≠ w) (x : w.Completion) :
    infiniteProj K u (infiniteSingle K w x) = 0 := by
  classical simp [h]

/-- `single K v` is linear over the adele ring acting on `K_v` through the projection. -/
theorem single_proj_mul (v : HeightOneSpectrum (𝓞 K)) (a : 𝔸[K]) (x : v.adicCompletion K) :
    single K v (proj K v a * x) = a * single K v x :=
  ext (fun w ↦ by simp) fun u ↦ by simp

/-- `infiniteSingle K w` is linear over the adele ring acting on `K_w` through the projection. -/
theorem infiniteSingle_infiniteProj_mul (w : InfinitePlace K) (a : 𝔸[K]) (x : w.Completion) :
    infiniteSingle K w (infiniteProj K w a * x) = a * infiniteSingle K w x := by
  classical
  refine ext (fun u ↦ ?_) fun u ↦ by simp
  obtain rfl | h := eq_or_ne u w
  · simp
  · simp [h]

/-- A neighbourhood of an adele contains a product of neighbourhoods of its components that are the
local integers at almost all finite places. -/
theorem exists_box_subset_of_mem_nhds {a : 𝔸[K]} {U : Set 𝔸[K]} (hU : U ∈ 𝓝 a) :
    ∃ (A : ∀ w : InfinitePlace K, Set w.Completion)
      (B : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)),
      (∀ w, A w ∈ 𝓝 (a.1 w)) ∧ (∀ v, B v ∈ 𝓝 (a.2 v)) ∧
      (∀ᶠ v in cofinite, B v = v.adicCompletionIntegers K) ∧
      ∀ x : 𝔸[K], (∀ w, x.1 w ∈ A w) → (∀ v, x.2 v ∈ B v) → x ∈ U := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.1 hU
  -- The infinite adele ring is by definition the product of the completions.
  rw [show 𝓝 a.1 = Filter.pi fun w ↦ 𝓝 (a.1 w) from nhds_pi] at hP
  obtain ⟨J, -, A, hA, hAP⟩ := mem_pi.1 hP
  obtain ⟨B, ⟨haB, hB, hBv⟩, hBQ⟩ := (RestrictedProduct.hasBasis_nhds_open_box
    (.of_forall fun v ↦ Valued.isOpen_valuationSubring _) a.2).mem_iff.1 hQ
  exact ⟨A, B, hA, fun v ↦ (hB v).mem_nhds (haB v), hBv, fun x hx hx' ↦
    hPQ ⟨hAP fun w _ ↦ hx w, hBQ (RestrictedProduct.mem_box.2 hx')⟩⟩

end NumberField.AdeleRing
