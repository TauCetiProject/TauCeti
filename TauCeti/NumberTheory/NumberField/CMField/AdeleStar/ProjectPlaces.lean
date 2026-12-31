/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic

/-!
# Conjugation and projection onto conjugation-stable sets of places

Let `E` be a CM field and `S` a set of finite places of `E`. The set `S ∪ conj S` is stable under
complex conjugation, so its indicator `e_{S ∪ conj S}` is self-adjoint in the finite adeles. Hence
the projection `e_{S ∪ conj S}` of finite adelic vectors onto the places of `S ∪ conj S` is
self-adjoint for the form `(z, x) ↦ z* x = Σ_i conj z_i x_i`. When `S` is disjoint from its
conjugate, written `e_S · conj e_S = 0`, the indicator `e_{S ∪ conj S}` is `e_S + conj e_S`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.star_indicatorOne_union_preimage_conjPlace`: the indicator
  of `S ∪ conj S` is self-adjoint.
* `IsDedekindDomain.FiniteAdeleRing.star_dotProduct_projectPlaces`:
  `z* (e_{S ∪ conj S} x) = (e_{S ∪ conj S} z)* x`.
* `IsDedekindDomain.FiniteAdeleRing.indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero`,
  `IsDedekindDomain.FiniteAdeleRing.projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero`:
  for `S` disjoint from its conjugate, `e_{S ∪ conj S} = e_S + conj e_S`.
* `IsDedekindDomain.FiniteAdeleRing.indicatorOne_mul_star_eq_zero_iff`: `e_S · conj e_S = 0`
  exactly when no place of `S` has its conjugate in `S`.
* `IsDedekindDomain.FiniteAdeleRing.indicatorOne_preimage_conjPlace_mul_star_eq_zero`: then also
  `e_{conj⁻¹ S} · conj e_{conj⁻¹ S} = 0`.
* `IsDedekindDomain.FiniteAdeleRing.disjoint_union_preimage_conjPlace`: for disjoint `S`, `T` with
  `S ∪ T` disjoint from its conjugate, `S ∪ conj S` and `T ∪ conj T` are disjoint.
* (in namespace `IsDedekindDomain.FiniteAdeleRing`)
  `isSelfAdjoint_indicatorOne_primesAbove_union_preimage_conjPlace`: for CM fields `K ⊆ L`, the
  indicator of the places above `S ∪ conj S` is self-adjoint.

## Attribution

The self-adjointness of the indicator is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean`
(`New.star_mem_placesAbove`).
-/

public section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing

namespace IsDedekindDomain.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (S : Set (HeightOneSpectrum (𝓞 E)))

/-- The indicator of `S ∪ conj S` is self-adjoint: `S ∪ conj S` is stable under conjugation. -/
theorem star_indicatorOne_union_preimage_conjPlace :
    star (indicatorOne (K := E) (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S)) =
      indicatorOne (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) := by
  rw [star_indicatorOne]
  congr 1
  ext w
  simp [HeightOneSpectrum.conjPlace_conjPlace, or_comm]

/-- `z* (e_{S ∪ conj S} x) = (e_{S ∪ conj S} z)* x`: the projection onto the places of the
conjugation-stable set `S ∪ conj S` is self-adjoint. -/
theorem star_dotProduct_projectPlaces {n : Type*} [Fintype n] (z x : n → 𝔸ᶠ[E]) :
    star z ⬝ᵥ projectPlaces (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) x =
      star (projectPlaces (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) z) ⬝ᵥ x := by
  simp only [projectPlaces_eq_smul, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    star_mul, star_indicatorOne_union_preimage_conjPlace]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

variable {S}

/-- If `S` is disjoint from its conjugate, written `e_S · conj e_S = 0`, the indicator of
`S ∪ conj S` is `e_S + conj e_S`. -/
theorem indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) :
    indicatorOne (K := E) (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) =
      indicatorOne (K := E) S + star (indicatorOne (K := E) S) := by
  classical
  rw [star_indicatorOne, indicatorOne_mul_indicatorOne] at hc
  rw [star_indicatorOne]
  refine ext E fun v ↦ ?_
  have hv := congrArg (fun a : FiniteAdeleRing (𝓞 E) E ↦ a v) hc
  simp only [indicatorOne_apply, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage,
    add_apply] at hv ⊢
  split_ifs at hv ⊢ <;> simp_all

/-- If `S` is disjoint from its conjugate, the part `e_{S ∪ conj S} w` of a vector above
`S ∪ conj S` is `(e_S + conj e_S) w`. -/
theorem projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero {n : Type*}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (w : n → 𝔸ᶠ[E]) :
    projectPlaces (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) w =
      (indicatorOne (K := E) S + star (indicatorOne (K := E) S)) • w := by
  rw [projectPlaces_eq_smul, indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero hc]

/-- If `S` is disjoint from its conjugate, a vector `w` is integral at every place of
`S ∪ conj S` exactly when every coordinate of `(e_S + conj e_S) w` is integral. -/
theorem mem_integralBox_union_preimage_conjPlace_iff_of_mul_star_eq_zero {n : Type*} [Finite n]
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (w : n → 𝔸ᶠ[E]) :
    w ∈ integralBox (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) ↔
      ∀ i, (indicatorOne (K := E) S + star (indicatorOne (K := E) S)) * w i ∈
        integralAdeles (𝓞 E) E := by
  simp only [mem_integralBox_iff, projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc,
    Pi.smul_apply, smul_eq_mul]

/-- The indicator of `S` satisfies `e_S · conj e_S = 0` exactly when no place of `S` has its
conjugate in `S`. -/
theorem indicatorOne_mul_star_eq_zero_iff :
    indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0 ↔
      ∀ v ∈ S, HeightOneSpectrum.conjPlace v ∉ S := by
  rw [star_indicatorOne, indicatorOne_mul_indicatorOne]
  refine ⟨fun h v hv hcv ↦ ?_, fun h ↦ ?_⟩
  · have hvS : v ∈ S ∩ HeightOneSpectrum.conjPlace ⁻¹' S := ⟨hv, hcv⟩
    have hv' := congrArg (fun a : FiniteAdeleRing (𝓞 E) E ↦ a v) h
    simp [indicatorOne_apply_of_mem hvS] at hv'
  · rw [Set.eq_empty_of_forall_notMem (s := S ∩ HeightOneSpectrum.conjPlace ⁻¹' S)
      fun v hv ↦ h v hv.1 hv.2, indicatorOne_empty]

/-- The indicator of a single place `w` satisfies `e_w · conj e_w = 0` exactly when `w` is split,
that is `conj w ≠ w`. -/
theorem indicatorOne_singleton_mul_star_eq_zero_iff {w : HeightOneSpectrum (𝓞 E)} :
    indicatorOne (K := E) {w} * star (indicatorOne (K := E) {w}) = 0 ↔ w.conjPlace ≠ w := by
  rw [indicatorOne_mul_star_eq_zero_iff]
  simp

/-- A subset of a set of places disjoint from its conjugate is disjoint from its conjugate. -/
theorem indicatorOne_mul_star_eq_zero_of_subset {T : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) T * star (indicatorOne (K := E) T) = 0) (h : S ⊆ T) :
    indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0 :=
  indicatorOne_mul_star_eq_zero_iff.2 fun v hv hcv ↦
    indicatorOne_mul_star_eq_zero_iff.1 hc v (h hv) (h hcv)

/-- If `S` contains no place together with its conjugate, then neither does the set
`conj⁻¹ S` of the conjugates of its places. -/
theorem indicatorOne_preimage_conjPlace_mul_star_eq_zero
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) :
    indicatorOne (K := E) (HeightOneSpectrum.conjPlace ⁻¹' S) *
      star (indicatorOne (K := E) (HeightOneSpectrum.conjPlace ⁻¹' S)) = 0 := by
  rw [← star_indicatorOne, star_star, mul_comm, hc]

/-- If `S` and `T` are disjoint and `S ∪ T` is disjoint from its conjugate, then `S ∪ conj S` and
`T ∪ conj T` are disjoint. -/
theorem disjoint_union_preimage_conjPlace {T : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) (S ∪ T) * star (indicatorOne (K := E) (S ∪ T)) = 0)
    (hST : Disjoint S T) :
    Disjoint (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) (T ∪ HeightOneSpectrum.conjPlace ⁻¹' T) := by
  have h := indicatorOne_mul_star_eq_zero_iff.1 hc
  refine Set.disjoint_left.2 fun v hvS hvT ↦ ?_
  simp only [Set.mem_union, Set.mem_preimage] at hvS hvT h
  rcases hvS with hvS | hvS <;> rcases hvT with hvT | hvT
  exacts [Set.disjoint_left.1 hST hvS hvT, h v (.inl hvS) (.inr hvT),
    h v (.inr hvT) (.inl hvS), Set.disjoint_left.1 hST hvS hvT]

/-- For CM fields `K ⊆ L`, the indicator of the places above `S ∪ conj S` is self-adjoint. -/
theorem isSelfAdjoint_indicatorOne_primesAbove_union_preimage_conjPlace {K L : Type*} [Field K]
    [NumberField K] [IsCMField K] [Field L] [NumberField L] [IsCMField L] [Algebra K L]
    (S : Set (HeightOneSpectrum (𝓞 K))) : IsSelfAdjoint (indicatorOne (K := L)
      (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))) := by
  -- The places above `S ∪ conj S` are those above `S` and their conjugates.
  have h := star_indicatorOne_union_preimage_conjPlace (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S)
  rw [HeightOneSpectrum.preimage_conjPlace_primesAbove] at h
  rw [isSelfAdjoint_iff]
  convert h using 3 <;> exact Set.ext fun _ ↦ by simp

end IsDedekindDomain.FiniteAdeleRing
