/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SpectralFormula

/-!
# The Gelfand transform of a seminormed ring

For a commutative seminormed ring `A`, the *Gelfand transform*
`TauCeti.Spectrum.gelfandTransform : A →+* lp (fun x : Spectrum A ↦ ℋ(x)) ∞` sends `a` to the
family of its values `a(x) ∈ ℋ(x)` in the completed residue fields of the points `x` of the
Berkovich spectrum `M(A)`. Its target is the bounded product `∏ᵇ_{x ∈ M(A)} ℋ(x)`: the families
`(b_x)` with `sup_x ‖b_x‖` finite, with pointwise operations and the supremum norm. It is a
Banach ring, every `ℋ(x)` being complete. The transform lands there because `‖a(x)‖ = x a ≤ ‖a‖`.

By Berkovich's spectral formula (`TauCeti.Spectrum.smoothingFun_eq_sSup`) the norm of the Gelfand
transform of `a` is the spectral seminorm of `a` (`TauCeti.Spectrum.norm_gelfandTransform`). So
its kernel consists of the elements of spectral seminorm zero, and it is an isometry exactly when
the norm of `A` is power-multiplicative (`TauCeti.Spectrum.isometry_gelfandTransform_iff`): the
two definitions of a *uniform* Banach ring, by an isometric Gelfand transform and by a
power-multiplicative norm, agree. For such a ring with nonempty spectrum (equivalently
`‖1‖ ≠ 0`, by `TauCeti.Spectrum.nonempty_iff_norm_one_ne_zero`) the norm of every element is
attained at a point of the spectrum (`TauCeti.Spectrum.exists_apply_eq_norm_of_isPowMul`).

The coordinate projections of a bounded product of rings with multiplicative norm and `‖1‖ = 1`,
followed by the norm, are points of its spectrum (`TauCeti.Spectrum.lpPoint`). The coordinate point
at `x` pulls back along the Gelfand transform to `x` itself, so the map of spectra induced by the
Gelfand transform is surjective (`TauCeti.Spectrum.comap_gelfandTransform_surjective`): the map
from `A` to the bounded product of its completed residue fields is jointly surjective on Berkovich
spectra. Its spectrum is in general much larger than `M(A)`: for an infinite spectrum it contains
ultrafilter limits of the coordinate points.

## Main definitions and results

* `TauCeti.Spectrum.gelfandTransform`: the Gelfand transform `A →+* ∏ᵇ_{x ∈ M(A)} ℋ(x)`.
* `TauCeti.Spectrum.norm_gelfandTransform`: `‖gelfandTransform a‖` is the spectral seminorm
  `smoothingFun (normRingSeminorm A) a`; in particular the transform is contractive
  (`TauCeti.Spectrum.norm_gelfandTransform_le`).
* `TauCeti.Spectrum.gelfandTransform_eq_zero_iff`, `TauCeti.Spectrum.mem_ker_gelfandTransform`:
  the kernel consists of the elements vanishing at every point, equivalently of spectral seminorm
  zero.
* `TauCeti.Spectrum.isometry_gelfandTransform_iff`: the Gelfand transform is an isometry if and
  only if the norm of `A` is power-multiplicative.
* `TauCeti.Spectrum.exists_apply_eq_norm_of_isPowMul`: on a ring with power-multiplicative norm
  and nonempty spectrum, `‖a‖ = max_x x a`.
* `TauCeti.Spectrum.lpPoint`: the coordinate points `b ↦ ‖b i‖` of a bounded product.
* `TauCeti.Spectrum.comap_gelfandTransform_surjective`: the Gelfand transform is surjective on
  Berkovich spectra.

## References

* P. Scholze, *Berkovich motives*, Definitions 2.19–2.20 and Proposition 2.21, pp. 12–13, and
  §3, pp. 15–16.
* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, Theorem 1.3.1 and Corollary 1.3.2.
-/

public section

open scoped ENNReal

namespace TauCeti.Spectrum

/-! ### Coordinate points of a bounded product -/

section LpPoint

variable {ι : Type*} {B : ι → Type*} [∀ i, NormedRing (B i)] [∀ i, NormOneClass (B i)]
  [∀ i, NormMulClass (B i)]

variable (B) in
/-- The `i`-th coordinate point `b ↦ ‖b i‖` of the bounded product `∏ᵇ_i B i` of a family of rings
with multiplicative norm and `‖1‖ = 1`. -/
noncomputable def lpPoint (i : ι) : Spectrum (lp B ∞) where
  toMulRingSeminorm :=
    { toFun b := ‖b i‖
      map_zero' := by simp
      add_le' b c := by simpa using norm_add_le (b i) (c i)
      neg' b := by simp
      map_one' := by simp
      map_mul' b c := by simp }
  apply_le_norm' b := lp.norm_apply_le_norm ENNReal.top_ne_zero b i

@[simp]
theorem lpPoint_apply (i : ι) (b : lp B ∞) : lpPoint B i b = ‖b i‖ :=
  (rfl)

end LpPoint

/-! ### The Gelfand transform -/

variable {A : Type*} [SeminormedCommRing A]

/-- The Gelfand transform of a commutative seminormed ring `A`: the ring homomorphism from `A` to
the bounded product `∏ᵇ_{x ∈ M(A)} ℋ(x)` of the completed residue fields of the points of its
Berkovich spectrum, sending `a` to the family of its values `a(x) ∈ ℋ(x)`. -/
noncomputable def gelfandTransform :
    A →+* lp (fun x : Spectrum A ↦ x.toMulRingSeminorm.ResidueField) ∞ where
  toFun a := ⟨fun x ↦ x.toMulRingSeminorm.residueMap a,
    memℓp_infty ⟨‖a‖, by rintro _ ⟨x, rfl⟩; exact x.norm_residueMap_le a⟩⟩
  map_one' := lp.ext <| funext fun x ↦ map_one x.toMulRingSeminorm.residueMap
  map_mul' a b := lp.ext <| funext fun x ↦ map_mul x.toMulRingSeminorm.residueMap a b
  map_zero' := lp.ext <| funext fun x ↦ map_zero x.toMulRingSeminorm.residueMap
  map_add' a b := lp.ext <| funext fun x ↦ map_add x.toMulRingSeminorm.residueMap a b

@[simp]
theorem gelfandTransform_apply (a : A) (x : Spectrum A) :
    gelfandTransform a x = x.toMulRingSeminorm.residueMap a :=
  (rfl)

/-- The coordinate of the Gelfand transform of `a` at a point `x` has norm `x a`. -/
theorem norm_gelfandTransform_apply (a : A) (x : Spectrum A) : ‖gelfandTransform a x‖ = x a := by
  simp

/-- **The norm of the Gelfand transform is the spectral seminorm.** By Berkovich's spectral
formula, `‖gelfandTransform a‖ = sup_x x a` is `smoothingFun (normRingSeminorm A) a`, the limit of
`‖aⁿ‖ ^ (1 / n)`. This includes the case of an empty spectrum, where both sides are `0`. -/
theorem norm_gelfandTransform (a : A) :
    ‖gelfandTransform a‖ = smoothingFun (normRingSeminorm A) a := by
  simp_rw [lp.norm_eq_ciSup, smoothingFun_eq_sSup, sSup_range, norm_gelfandTransform_apply]

/-- The Gelfand transform does not increase norms. -/
theorem norm_gelfandTransform_le (a : A) : ‖gelfandTransform a‖ ≤ ‖a‖ :=
  lp.norm_le_of_forall_le (norm_nonneg a) fun x ↦ (norm_gelfandTransform_apply a x).trans_le
    (x.apply_le_norm a)

/-- The Gelfand transform is bounded: it does not increase norms
(`TauCeti.Spectrum.norm_gelfandTransform_le`). -/
-- Here and below the codomain is named explicitly: inferring it from `gelfandTransform` alone
-- leaves the seminormed-ring instance of the bounded product to unification, which fails.
theorem isBounded_gelfandTransform :
    RingHom.IsBounded (β := lp (fun y : Spectrum A ↦ y.toMulRingSeminorm.ResidueField) ∞)
      gelfandTransform :=
  ⟨1, one_pos, fun a ↦ by simpa using norm_gelfandTransform_le a⟩

/-- An element is killed by the Gelfand transform if and only if it vanishes at every point of the
Berkovich spectrum. -/
theorem gelfandTransform_eq_zero_iff {a : A} :
    gelfandTransform a = 0 ↔ ∀ x : Spectrum A, x a = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ lp.ext <| funext fun x ↦ ?_⟩
  · rw [← norm_gelfandTransform_apply, h]
    simp
  · simpa using norm_eq_zero.1 ((norm_gelfandTransform_apply a x).trans (h x))

/-- The kernel of the Gelfand transform consists of the elements of spectral seminorm zero. -/
theorem mem_ker_gelfandTransform {a : A} :
    a ∈ RingHom.ker (gelfandTransform (A := A)) ↔ smoothingFun (normRingSeminorm A) a = 0 := by
  rw [RingHom.mem_ker, ← norm_gelfandTransform, norm_eq_zero]

/-- **Uniform rings.** The Gelfand transform of a commutative seminormed ring is an isometry if and
only if its norm is power-multiplicative, `‖aⁿ‖ = ‖a‖ⁿ` for `n ≥ 1`. -/
theorem isometry_gelfandTransform_iff :
    Isometry (gelfandTransform (A := A)) ↔ IsPowMul (norm : A → ℝ) := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  simp_rw [norm_gelfandTransform]
  refine ⟨fun h ↦ ?_, fun h a ↦ smoothingFun_of_powMul _ ?_ fun _ hn ↦ h a hn⟩
  · -- The spectral seminorm is power-multiplicative once `‖1‖ ≤ 1`, and `‖1‖` is the norm of the
    -- Gelfand transform of `1`, whose coordinates all have norm `1`.
    have h1 : ‖(1 : A)‖ ≤ 1 := by
      rw [← h, ← norm_gelfandTransform]
      exact lp.norm_le_of_forall_le zero_le_one fun x ↦ by simp
    simpa only [funext h] using isPowMul_smoothingFun (normRingSeminorm A) h1
  · -- `‖1‖ = ‖1 ^ 2‖ = ‖1‖ ^ 2`, so `‖1‖` is `0` or `1`.
    -- The goal `normRingSeminorm A 1 ≤ 1` is `‖1‖ ≤ 1` by definition of `normRingSeminorm`.
    have h1 := h 1 (n := 2) one_le_two
    rw [one_pow] at h1
    exact (by nlinarith [norm_nonneg (1 : A)] : ‖(1 : A)‖ ≤ 1)

/-- On a commutative seminormed ring with power-multiplicative norm and nonempty Berkovich
spectrum, every element attains its norm at a point: `‖a‖ = max_x x a`. -/
theorem exists_apply_eq_norm_of_isPowMul [Nonempty (Spectrum A)] (h : IsPowMul (norm : A → ℝ))
    (a : A) : ∃ x : Spectrum A, x a = ‖a‖ := by
  obtain ⟨x, hx⟩ := exists_apply_eq_smoothingFun a
  refine ⟨x, hx.trans ?_⟩
  rw [← norm_gelfandTransform]
  exact AddMonoidHomClass.isometry_iff_norm _ |>.1 (isometry_gelfandTransform_iff.2 h) a

/-! ### The Gelfand transform is surjective on spectra -/

/-- The coordinate point at `x` of the bounded product of the completed residue fields pulls back
along the Gelfand transform to `x`. -/
@[simp]
theorem comap_gelfandTransform_lpPoint (x : Spectrum A) :
    comap (B := lp (fun y : Spectrum A ↦ y.toMulRingSeminorm.ResidueField) ∞) gelfandTransform
      isBounded_gelfandTransform (lpPoint _ x) = x :=
  ext fun a ↦ by simp

/-- The Gelfand transform `A → ∏ᵇ_{x ∈ M(A)} ℋ(x)` induces a surjection of Berkovich spectra:
every point of `M(A)` extends to the bounded product of the completed residue fields. -/
theorem comap_gelfandTransform_surjective :
    Function.Surjective
      (comap (B := lp (fun y : Spectrum A ↦ y.toMulRingSeminorm.ResidueField) ∞) gelfandTransform
        isBounded_gelfandTransform) :=
  fun x ↦ ⟨lpPoint _ x, comap_gelfandTransform_lpPoint x⟩

end TauCeti.Spectrum
