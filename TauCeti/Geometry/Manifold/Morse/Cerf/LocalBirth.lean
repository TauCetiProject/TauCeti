/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index

/-!
# Local births of a pair of critical points

In a generic one-parameter family of functions a pair of critical points is born or dies at
isolated parameters. This file isolates the situation on the two sides of such an event, at the
level of the functions alone. Two functions `f₀` and `f₁` on a manifold `M` form a local birth
(`TauCeti.IsLocalBirth`) when they agree outside a closed set `K`, both map `K` into a band
`(a, b)`, `f₀` has no critical value in this band, and the critical points of `f₁` with value in it
are two distinct points `r` and `s`. Read from `f₁` to `f₀`, this is the death of the pair.
Local births at the transversally crossed birth–death points of a family are constructed in
`TauCeti.Geometry.Manifold.Morse.Cerf.Splice`.

The critical points of `f₀` are then those of `f₁` other than `r` and `s`
(`TauCeti.IsLocalBirth.criticalPointsEquiv`), with the same values
(`TauCeti.IsLocalBirth.apply_criticalPointsEquiv`) and the same indices
(`TauCeti.IsLocalBirth.manifoldMorseIndex_criticalPointsEquiv`). The comparison of the Morse
complexes on the two sides is in `TauCeti.Geometry.Manifold.Morse.Boundary.BirthDeath`.

## Main definitions

* `TauCeti.IsLocalBirth`: two functions which differ only in a closed set where a pair of critical
  points is born.
* `TauCeti.IsLocalBirth.criticalPointsEquiv`: the critical points surviving the event.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173 (births and deaths of
  critical points in generic one-parameter families).
-/

public section

open Set
open scoped Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f₀ f₁ : M → ℝ} {K : Set M} {a b : ℝ} {r s : criticalPoints 𝓘(ℝ, E) f₁}

/-- **A local birth of a pair of critical points.** The functions `f₀` and `f₁` agree outside the
closed set `K` and map `K` into the band `(a, b)`. In this band `f₀` has no critical value, and `f₁`
has exactly the two critical points `r` and `s`. Read from `f₁` to `f₀`, this is the death of the
pair. -/
structure IsLocalBirth (f₀ f₁ : M → ℝ) (K : Set M) (a b : ℝ)
    (r s : criticalPoints 𝓘(ℝ, E) f₁) : Prop where
  /-- The set in which the functions differ is closed. -/
  isClosed : IsClosed K
  /-- The functions agree outside `K`. -/
  eqOn_compl : EqOn f₀ f₁ Kᶜ
  /-- The values of the first function on `K` lie in the band. -/
  mapsTo_left : MapsTo f₀ K (Ioo a b)
  /-- The values of the second function on `K` lie in the band. -/
  mapsTo_right : MapsTo f₁ K (Ioo a b)
  /-- The first function has no critical value in the band. -/
  apply_notMem_Ioo : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ p ∉ Ioo a b
  /-- The critical points of the second function with value in the band are `r` and `s`. -/
  apply_mem_Ioo_iff : ∀ q : criticalPoints 𝓘(ℝ, E) f₁, f₁ q ∈ Ioo a b ↔ q = r ∨ q = s
  /-- The two critical points `r` and `s` are distinct. -/
  ne : r ≠ s

namespace IsLocalBirth

/-! ### The critical points on either side of a birth -/

section CriticalPoints

variable (hB : IsLocalBirth f₀ f₁ K a b r s)
include hB

/-- The two functions have the same germ at every point outside `K`. -/
theorem eventuallyEq {x : M} (hx : x ∉ K) : f₀ =ᶠ[𝓝 x] f₁ :=
  hB.eqOn_compl.eventuallyEq_of_mem (hB.isClosed.isOpen_compl.mem_nhds hx)

/-- The critical points of the function before the birth lie outside `K`. -/
theorem notMem_of_mem_criticalPoints {p : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) : p ∉ K :=
  fun hpK ↦ hB.apply_notMem_Ioo p hp (hB.mapsTo_left hpK)

/-- A critical point of the function after the birth, other than `r` and `s`, has its value outside
the band. -/
theorem apply_notMem_Ioo_of_mem_compl {q : criticalPoints 𝓘(ℝ, E) f₁}
    (hq : q ∈ ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁))) : f₁ q ∉ Ioo a b :=
  fun h ↦ hq ((hB.apply_mem_Ioo_iff q).1 h)

/-- The value of `r` lies in the band. -/
theorem apply_left_mem_Ioo : f₁ r ∈ Ioo a b := (hB.apply_mem_Ioo_iff r).2 (.inl rfl)

/-- The value of `s` lies in the band. -/
theorem apply_right_mem_Ioo : f₁ s ∈ Ioo a b := (hB.apply_mem_Ioo_iff s).2 (.inr rfl)

/-- **The critical points on either side of a birth.** The critical points of the function before
the birth are those of the function after it other than the pair `r`, `s`. -/
noncomputable def criticalPointsEquiv :
    criticalPoints 𝓘(ℝ, E) f₀ ≃ ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁)) where
  toFun p :=
    have hp := hB.notMem_of_mem_criticalPoints p.property
    ⟨⟨p, ((hB.eventuallyEq hp).mem_criticalPoints_iff).1 p.property⟩, fun h ↦
      hB.apply_notMem_Ioo p p.property (hB.eqOn_compl hp ▸ (hB.apply_mem_Ioo_iff _).2 h)⟩
  invFun q :=
    have hq : (q : criticalPoints 𝓘(ℝ, E) f₁).val ∉ K := fun h ↦
      hB.apply_notMem_Ioo_of_mem_compl q.property (hB.mapsTo_right h)
    ⟨q.val.val, ((hB.eventuallyEq hq).mem_criticalPoints_iff).2 q.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence `criticalPointsEquiv` is the identity on the underlying points of `M`. -/
@[simp]
theorem coe_criticalPointsEquiv (p : criticalPoints 𝓘(ℝ, E) f₀) :
    ((hB.criticalPointsEquiv p : criticalPoints 𝓘(ℝ, E) f₁) : M) = p := (rfl)

/-- The inverse of `criticalPointsEquiv` is the identity on the underlying points of `M`. -/
@[simp]
theorem coe_criticalPointsEquiv_symm (q : ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁))) :
    (hB.criticalPointsEquiv.symm q : M) = (q : criticalPoints 𝓘(ℝ, E) f₁) := (rfl)

/-- The critical points surviving a birth keep their values. -/
theorem apply_criticalPointsEquiv (p : criticalPoints 𝓘(ℝ, E) f₀) :
    f₁ (hB.criticalPointsEquiv p : criticalPoints 𝓘(ℝ, E) f₁) = f₀ p :=
  (hB.eqOn_compl (hB.notMem_of_mem_criticalPoints p.property)).symm

/-- The critical points surviving a birth keep their indices. -/
theorem manifoldMorseIndex_criticalPointsEquiv (p : criticalPoints 𝓘(ℝ, E) f₀) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ (hB.criticalPointsEquiv p : criticalPoints 𝓘(ℝ, E) f₁) =
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p :=
  (manifoldMorseIndex_congr_of_eventuallyEq
    (hB.eventuallyEq (hB.notMem_of_mem_criticalPoints p.property))).symm

end CriticalPoints
end IsLocalBirth

end TauCeti
