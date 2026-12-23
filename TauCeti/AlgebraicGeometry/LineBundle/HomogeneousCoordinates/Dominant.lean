/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# A dominant point of a flat base change of an integral scheme

Let `A` be an integral scheme, `s` sections of a line bundle `L` on `A` without common zero, and
`p : A' ⟶ A` a flat morphism with a lift `Φ` of sections from `L` to a sheaf of modules `M'` on
`A'`. Pulling the generic point of `A` back along `p` gives a quasi-compact
scheme-theoretically dominant point `ξ` of `A'` (base change of a scheme-theoretically dominant
morphism along a flat one). Its homogeneous coordinates for the sections `Φ (s j)` come from a
field, so they can be chosen each zero or a unit, with one of them equal to `1`.

These are the hypotheses on a point under which the sections of high tensor powers of a line bundle
are spanned by the monomials in its coordinate sections, so this applies Serre's theorem to the
base change of a projective integral scheme over a field.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isHomogeneousCoordinates_of_isIntegral`: the point `ξ` and
  its homogeneous coordinates.

## Provenance

Adapted from `New.Variety.exists_dominant_baseChange_point` in
`src/Lib/General/Geometry/SerreTheorem.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A A' : Scheme.{u}} {ι : Type*}

/-- The point of a scheme at the residue field of `x` is quasi-compact: its source is a point. -/
instance quasiCompact_fromSpecResidueField (x : A) : QuasiCompact (A.fromSpecResidueField x) :=
  ⟨fun _ _ _ ↦ Set.Subsingleton.isCompact (Set.subsingleton_of_subsingleton)⟩

/-- **A dominant point of a flat base change.** Let `A` be an integral scheme, `s` sections of a
line bundle `L` on `A` without common zero, and `p : A' ⟶ A` a flat morphism with a lift `Φ` of
sections from `L` to a sheaf `M'` on `A'`. Then `A'` has a quasi-compact scheme-theoretically
dominant point `ξ`, the pull-back of the generic point of `A`, at which the sections `Φ (s j)` have
homogeneous coordinates `v j` that are each zero or a unit, with `v i = 1` for some `i`. -/
theorem exists_isHomogeneousCoordinates_of_isIntegral [IsIntegral A] (p : A' ⟶ A) [Flat p]
    (L : InvertibleSheaf A) {M' : A'.Modules} {Φ : Γ(L.obj, ⊤) → Γ(M', ⊤)}
    (hΦ : p.IsSectionLift L.obj M' Φ) (s : ι → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    ∃ (T : Scheme.{u}) (ξ : T ⟶ A') (v : ι → Γ(T, ⊤)) (i : ι),
      QuasiCompact ξ ∧ IsSchemeTheoreticallyDominant ξ ∧
        ξ.IsHomogeneousCoordinates M' (Φ ∘ s) v ∧ v i = 1 ∧ ∀ j, v j = 0 ∨ IsUnit (v j) := by
  let ζ := A.fromSpecResidueField (genericPoint A)
  have : IsDominant ζ := ⟨by
    simp [DenseRange, ζ, dense_iff_closure_eq, range_fromSpecResidueField]⟩
  have : IsSchemeTheoreticallyDominant ζ := .of_isDominant ζ
  obtain ⟨v₀, h₀⟩ := @Scheme.Hom.exists_isHomogeneousCoordinates_of_isLocalRing A ι
    (A.residueField (genericPoint A)) _ inferInstance ζ L s
  obtain ⟨i, hi⟩ := h₀.exists_isUnit_of_isLocalRing hs
  let u : (Γ(Spec (.of (A.residueField (genericPoint A))), ⊤))ˣ := hi.unit
  have h₁ := h₀.units_mul u⁻¹
  -- every function on the spectrum of a field is zero or a unit
  have hK (a : Γ(Spec (.of (A.residueField (genericPoint A))), ⊤)) : a = 0 ∨ IsUnit a := by
    let e : Γ(Spec (.of (A.residueField (genericPoint A))), ⊤) ≃+*
        A.residueField (genericPoint A) :=
      (Scheme.ΓSpecIso (.of (A.residueField (genericPoint A)))).commRingCatIsoToRingEquiv
    by_cases ha : e a = 0
    · exact Or.inl (e.injective (ha.trans (map_zero e).symm))
    · exact Or.inr ((isUnit_map_iff e a).1 (Ne.isUnit ha))
  have h₂ := h₁.comp (pullback.fst ζ p)
  rw [pullback.condition] at h₂
  refine ⟨_, pullback.snd ζ p, _, i, inferInstance, inferInstance,
    h₂.comp_isSectionLift hΦ, ?_, fun j ↦ ?_⟩
  · exact (congrArg _ (u.inv_mul_eq_one.2 rfl)).trans (map_one _)
  rcases hK (↑u⁻¹ * v₀ j) with h | h
  · exact Or.inl ((congrArg _ h).trans (map_zero _))
  · exact Or.inr (h.map _)

end AlgebraicGeometry.Scheme.Hom
