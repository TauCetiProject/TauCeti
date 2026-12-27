/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator

/-!
# Nondegeneracy of the adelic Heisenberg datum

Let `E` be a CM field and `β_s (x, y) = ψ (t · y* ε_s x)` the Heisenberg datum of signs `s` on
`𝔸^ι = E_∞^ι × 𝔸_f^ι` attached to a skew-adjoint `t ∈ E`. If `t ≠ 0`, then `β_s` is nondegenerate,
since the standard character `ψ` is primitive. For a set `S` of finite places, the characters
`x ↦ β_s (x, y)` of the vectors `y` that vanish at the places of `S ∪ conj S` separate the vectors
`x` up to their components at these places.

## Main results

* `TauCeti.forall_adelicHeisenbergDatum_eq_one_iff`: `β_s (x, y) = 1` for all `y` exactly when
  `x = 0`.
* `TauCeti.forall_adelicHeisenbergDatum_eq_iff_projectPlaces`: `β_s (x, y) = β_s (x', y)` for all
  `y` that vanish at the places of `S ∪ conj S` exactly when `x` and `x'` agree at all other places.

## Attribution

The separation away from a set of places is adapted from `New.SiegelWeil.smul_eq_of_frameChar_eq` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). The source treats one additive character
of the adelic `n × n₁` matrices, where the test vector is cut off instead of required to vanish.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **The adelic Heisenberg datum is nondegenerate**: for `t ≠ 0`, a vector `x` pairs trivially with
every adelic vector exactly when `x = 0`. -/
theorem forall_adelicHeisenbergDatum_eq_one_iff {t : E} (ht : t ∈ skewAdjoint E) (h0 : t ≠ 0)
    (s : ι → ℤˣ) (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    (∀ y, adelicHeisenbergDatum ι t ht s x y = 1) ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h y ↦ by rw [h, HeisenbergDatum.zero_apply]⟩
  have htA : IsUnit (algebraMap E 𝔸[E] t) := (IsUnit.mk0 t h0).map _
  -- Test on the vectors `conj u eᵢ`, for adeles `u`.
  let a (i : ι) : 𝔸[E] := (((s i : ℤ) : InfiniteAdeleRing E) * x.1 i, x.2 i)
  have key (i : ι) : a i = 0 := by
    refine htA.mul_right_eq_zero.1 (by_contra fun hne ↦ isPrimitive_adeleAddChar hne ?_)
    refine DFunLike.ext _ _ fun u ↦ Circle.ext ?_
    have hu := h (Pi.single i (star u.1), Pi.single i (star u.2))
    simp only [adelicHeisenbergDatum_apply, Pi.star_single, star_star, single_dotProduct,
      mulVec_diagonal] at hu
    have h_fst : (algebraMap E 𝔸[E] t * a i * u).1 =
        algebraMap E _ t * (u.1 * (((s i : ℤ) : InfiniteAdeleRing E) * x.1 i)) := by
      dsimp only [a]
      rw [Prod.fst_mul, Prod.fst_mul, AdeleRing.algebraMap_fst_def]
      ring
    have h_snd : (algebraMap E 𝔸[E] t * a i * u).2 = algebraMap E _ t * (u.2 * x.2 i) := by
      dsimp only [a]
      rw [Prod.snd_mul, Prod.snd_mul, AdeleRing.algebraMap_snd_def]
      ring
    simpa only [AddChar.mulShift_apply, adeleAddChar_apply, h_fst, h_snd, Circle.coe_mul,
      _root_.one_apply, Circle.coe_one] using hu
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ congrArg Prod.snd (key i))
  have hs : IsUnit ((s i : ℤ) : InfiniteAdeleRing E) := (s i).isUnit.map (Int.castRingHom _)
  exact hs.mul_right_eq_zero.1 (congrArg Prod.fst (key i))

/-- **Separation away from a set of places**: for `t ≠ 0` and a set `S` of finite places, two adelic
vectors pair in the same way with all vectors that vanish at the places of `S ∪ conj S` exactly when
they agree at the infinite places and at the finite places outside `S ∪ conj S`. -/
theorem forall_adelicHeisenbergDatum_eq_iff_projectPlaces {t : E} (ht : t ∈ skewAdjoint E)
    (h0 : t ≠ 0) (s : ι → ℤˣ) (S : Set (HeightOneSpectrum (𝓞 E)))
    (x x' : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    (∀ y : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]),
      projectPlaces (S ∪ conjPlace ⁻¹' S) y.2 = 0 →
        adelicHeisenbergDatum ι t ht s x y = adelicHeisenbergDatum ι t ht s x' y) ↔
      x.1 = x'.1 ∧ projectPlaces (S ∪ conjPlace ⁻¹' S)ᶜ x.2 =
        projectPlaces (S ∪ conjPlace ⁻¹' S)ᶜ x'.2 := by
  set T := S ∪ conjPlace ⁻¹' S
  have hcompl (z : ι → 𝔸ᶠ[E]) : projectPlaces Tᶜ z = z - projectPlaces T z := by
    rw [projectPlaces_eq_smul, projectPlaces_eq_smul, ← one_sub_indicatorOne, sub_smul, one_smul]
  -- Projecting the second argument away from `T` is projecting the first one.
  have hswap (z y : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
      adelicHeisenbergDatum ι t ht s z (y.1, projectPlaces Tᶜ y.2) =
        adelicHeisenbergDatum ι t ht s (z.1, projectPlaces Tᶜ z.2) y := by
    rw [adelicHeisenbergDatum_apply, adelicHeisenbergDatum_apply, hcompl, hcompl, star_sub,
      sub_dotProduct, dotProduct_sub, star_dotProduct_projectPlaces]
  constructor
  · intro h
    have h1 : ((x.1, projectPlaces Tᶜ x.2) - (x'.1, projectPlaces Tᶜ x'.2) :
        (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) = 0 := by
      refine (forall_adelicHeisenbergDatum_eq_one_iff ht h0 s _).1 fun y ↦ ?_
      rw [HeisenbergDatum.map_sub_left, ← hswap, h _ (projectPlaces_projectPlaces_of_disjoint
        disjoint_compl_right _), hswap, HeisenbergDatum.apply_mul_apply_swap]
    exact Prod.ext_iff.1 (sub_eq_zero.1 h1)
  · rintro ⟨h1, h2⟩ y hy
    have hy' : y = (y.1, projectPlaces Tᶜ y.2) := Prod.ext rfl (by rw [hcompl, hy, sub_zero])
    rw [hy', hswap, hswap, h1, h2]

end TauCeti
