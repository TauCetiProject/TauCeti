/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Iterate
public import TauCeti.AlgebraicGeometry.Birational.PartialIso
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-!
# Conjugation of rational self-maps by a partial isomorphism

Let `φ` be a partial isomorphism from `X` to `Y`, an isomorphism between dense opens (Mathlib's
`AlgebraicGeometry.Scheme.PartialIso`), with `X` and `Y` irreducible. A dominant rational
self-map `f : X ⤏ X` has the *conjugate* `φ ∘ f ∘ φ⁻¹ : Y ⤏ Y`, in Mathlib's order of
composition `φ.symm.toRationalMap.comp (f.comp φ.toRationalMap)`. It is dominant, and it is the
unique rational map `g : Y ⤏ Y` with `g ∘ φ = φ ∘ f`
(`AlgebraicGeometry.Scheme.PartialIso.eq_conj_iff`), equivalently, for dominant `g`, with
`φ⁻¹ ∘ g = f ∘ φ⁻¹`. Conjugation preserves identities and composites, hence iterates:
`φ ∘ f^n ∘ φ⁻¹ = (φ ∘ f ∘ φ⁻¹)^n`. Conjugation by `φ⁻¹` undoes it, and the conjugate of an
`S`-rational map by a partial isomorphism over `S` is `S`-rational.

A modification `p : X' ⟶ X` has the partial isomorphism
`TauCeti.AlgebraicGeometry.IsModification.partialIso p`, so a dominant rational self-map `f` of
`X` lifts to the conjugate `p⁻¹ ∘ f ∘ p` of `f` by its inverse. This lift is the unique dominant
rational map `g : X' ⤏ X'` with `p ∘ g = f ∘ p`.

Conjugation by birational maps is the equivalence relation under which the dynamical degrees of
rational self-maps are invariant (Dinh–Sibony). The lift of a self-map of a variety to its
normalization, for instance, is its conjugate by the inverse of the normalization.

## Main definitions

* `AlgebraicGeometry.Scheme.PartialIso.conj`: the conjugate `φ ∘ f ∘ φ⁻¹`.

## Main results

* `AlgebraicGeometry.Scheme.PartialIso.eq_conj_iff` and
  `AlgebraicGeometry.Scheme.PartialIso.eq_conj_iff_comp_symm`: characterizations of the conjugate.
* `AlgebraicGeometry.Scheme.PartialIso.conj_id`, `AlgebraicGeometry.Scheme.PartialIso.conj_comp`
  and `AlgebraicGeometry.Scheme.PartialIso.conj_iterate`: conjugation preserves identities,
  composites and iterates.
* `AlgebraicGeometry.Scheme.PartialIso.symm_conj_conj`: conjugation by `φ⁻¹` undoes conjugation
  by `φ`.
* `AlgebraicGeometry.Scheme.PartialIso.isOver_conj`: the conjugate of an `S`-rational map by a
  partial isomorphism over `S` is `S`-rational.
* `TauCeti.AlgebraicGeometry.IsModification.partialIso_symm_conj_compHom` and
  `TauCeti.AlgebraicGeometry.IsModification.eq_partialIso_symm_conj_iff`: the lift `p⁻¹ ∘ f ∘ p`
  of `f` along a modification `p` is the unique dominant rational map `g` with `p ∘ g = f ∘ p`.
* `TauCeti.AlgebraicGeometry.IsModification.isOver_partialIso_symm_conj`: the lift of an
  `S`-rational map along a modification is `S`-rational.

## References

* [T.-C. Dinh and N. Sibony, *Une borne supérieure pour l'entropie topologique d'une application
  rationnelle*, Ann. of Math. 161 (2005)](https://arxiv.org/abs/math/0303271), Corollaire 7.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.PartialIso

variable {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y] (φ : X.PartialIso Y)

/-- The conjugate `φ ∘ f ∘ φ⁻¹ : Y ⤏ Y` of a dominant rational self-map `f : X ⤏ X` by a partial
isomorphism `φ` from `X` to `Y`, in Mathlib's order of composition
`φ.symm.toRationalMap.comp (f.comp φ.toRationalMap)`. -/
noncomputable def conj (f : X ⤏ X) [f.IsDominant] : Y ⤏ Y :=
  φ.symm.toRationalMap.comp (f.comp φ.toRationalMap)

theorem conj_def (f : X ⤏ X) [f.IsDominant] :
    φ.conj f = φ.symm.toRationalMap.comp (f.comp φ.toRationalMap) := (rfl)

/-- The conjugate of a dominant rational self-map is dominant. -/
instance isDominant_conj (f : X ⤏ X) [f.IsDominant] : (φ.conj f).IsDominant := by
  rw [conj_def]
  infer_instance

/-- `φ ∘ f ∘ φ⁻¹ ∘ φ = φ ∘ f`: the conjugate after `φ` is `f` followed by `φ`. -/
@[simp]
theorem toRationalMap_comp_conj (f : X ⤏ X) [f.IsDominant] :
    φ.toRationalMap.comp (φ.conj f) = f.comp φ.toRationalMap := by
  rw [conj_def, toRationalMap_comp_symm_comp]

/-- **Characterization of the conjugate.** A rational map `g : Y ⤏ Y` is the conjugate
`φ ∘ f ∘ φ⁻¹` exactly when `g ∘ φ = φ ∘ f`. -/
theorem eq_conj_iff (f : X ⤏ X) [f.IsDominant] (g : Y ⤏ Y) :
    g = φ.conj f ↔ φ.toRationalMap.comp g = f.comp φ.toRationalMap := by
  refine ⟨fun h ↦ h ▸ φ.toRationalMap_comp_conj f, fun h ↦ ?_⟩
  rw [conj_def, ← h, toRationalMap_symm_comp_comp]

/-- `φ⁻¹ ∘ φ ∘ f ∘ φ⁻¹ = f ∘ φ⁻¹`: the conjugate followed by `φ⁻¹` is `φ⁻¹` followed by `f`. -/
@[simp]
theorem conj_comp_symm (f : X ⤏ X) [f.IsDominant] :
    (φ.conj f).comp φ.symm.toRationalMap = φ.symm.toRationalMap.comp f := by
  simp only [conj_def, RationalMap.comp_assoc, toRationalMap_comp_symm, RationalMap.comp_id]

/-- **Characterization of the conjugate.** A dominant rational map `g : Y ⤏ Y` is the conjugate
`φ ∘ f ∘ φ⁻¹` exactly when `φ⁻¹ ∘ g = f ∘ φ⁻¹`. -/
theorem eq_conj_iff_comp_symm (f : X ⤏ X) [f.IsDominant] (g : Y ⤏ Y) [g.IsDominant] :
    g = φ.conj f ↔ g.comp φ.symm.toRationalMap = φ.symm.toRationalMap.comp f := by
  refine ⟨fun h ↦ h ▸ φ.conj_comp_symm f, fun h ↦ ?_⟩
  calc g = (g.comp φ.symm.toRationalMap).comp φ.toRationalMap := by
        rw [RationalMap.comp_assoc, toRationalMap_symm_comp, RationalMap.comp_id]
    _ = φ.conj f := by simp only [h, RationalMap.comp_assoc, conj_def]

/-- Conjugation preserves the identity. -/
@[simp]
theorem conj_id : φ.conj (RationalMap.id X) = RationalMap.id Y := by
  rw [conj_def, RationalMap.id_comp, toRationalMap_symm_comp]

/-- **Conjugation preserves composites**: `φ ∘ (g ∘ f) ∘ φ⁻¹ = (φ ∘ g ∘ φ⁻¹) ∘ (φ ∘ f ∘ φ⁻¹)`,
that is `φ.conj (f.comp g) = (φ.conj f).comp (φ.conj g)`. -/
@[simp]
theorem conj_comp (f : X ⤏ X) [f.IsDominant] (g : X ⤏ X) [g.IsDominant] :
    φ.conj (f.comp g) = (φ.conj f).comp (φ.conj g) := by
  simp only [conj_def, RationalMap.comp_assoc, toRationalMap_comp_symm_comp]

/-- **Conjugation preserves iterates**: `φ ∘ f^n ∘ φ⁻¹ = (φ ∘ f ∘ φ⁻¹)^n`. -/
@[simp]
theorem conj_iterate (f : X ⤏ X) [f.IsDominant] (n : ℕ) :
    φ.conj (f.iterate n) = (φ.conj f).iterate n := by
  induction n with
  | zero => simp only [RationalMap.iterate_zero, conj_id]
  | succ n ih => simp only [RationalMap.iterate_succ, conj_comp, ih]

/-- **Conjugation by `φ⁻¹` undoes conjugation by `φ`**: `φ⁻¹ ∘ (φ ∘ f ∘ φ⁻¹) ∘ φ = f`. -/
@[simp]
theorem symm_conj_conj (f : X ⤏ X) [f.IsDominant] : φ.symm.conj (φ.conj f) = f := by
  rw [eq_comm, eq_conj_iff_comp_symm, symm_symm, toRationalMap_comp_conj]

/-- **Conjugation preserves `S`-rationality**: the conjugate of an `S`-rational map by a partial
isomorphism over `S` is `S`-rational. -/
theorem isOver_conj {S : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S} (hφ : φ.IsOver sX sY)
    (f : X ⤏ X) [f.IsDominant] [f.IsOver sX sX] : (φ.conj f).IsOver sY sY := by
  rw [conj_def]
  exact RationalMap.isOver_comp _ hφ.symm.toRationalMap _
    (RationalMap.isOver_comp _ inferInstance _ hφ.toRationalMap)

end AlgebraicGeometry.Scheme.PartialIso

open AlgebraicGeometry Scheme

namespace TauCeti.AlgebraicGeometry.IsModification

variable {X X' : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace X'] (p : X' ⟶ X)
  [IsModification p]

/-- **The lift along a modification lies over the map**: for a modification `p : X' ⟶ X`, the lift
`p⁻¹ ∘ f ∘ p` of a dominant rational self-map `f` of `X` satisfies `p ∘ (p⁻¹ ∘ f ∘ p) = f ∘ p`. -/
@[simp]
theorem partialIso_symm_conj_compHom (f : X ⤏ X) [f.IsDominant] :
    ((partialIso p).symm.conj f).compHom p = p.toRationalMap.comp f := by
  have := PartialIso.conj_comp_symm (partialIso p).symm f
  simp only [PartialIso.symm_symm, toRationalMap_partialIso] at this
  simpa only [← RationalMap.comp_toRationalMap] using this

/-- **Characterization of the lift along a modification**: for a modification `p : X' ⟶ X`, the lift
`p⁻¹ ∘ f ∘ p` of a dominant rational self-map `f` of `X` is the unique dominant rational map
`g : X' ⤏ X'` with `p ∘ g = f ∘ p`. -/
theorem eq_partialIso_symm_conj_iff (f : X ⤏ X) [f.IsDominant] (g : X' ⤏ X') [g.IsDominant] :
    g = (partialIso p).symm.conj f ↔ g.compHom p = p.toRationalMap.comp f := by
  rw [PartialIso.eq_conj_iff_comp_symm]
  simp only [PartialIso.symm_symm, toRationalMap_partialIso, RationalMap.comp_toRationalMap]

/-- **The lift along a modification of an `S`-rational map is `S`-rational**, `X'` lying over `S`
through `p ≫ sX`. -/
instance isOver_partialIso_symm_conj {S : Scheme.{u}} (sX : X ⟶ S) (f : X ⤏ X) [f.IsDominant]
    [f.IsOver sX sX] : ((partialIso p).symm.conj f).IsOver (p ≫ sX) (p ≫ sX) :=
  PartialIso.isOver_conj _ (isOver_partialIso p sX).symm f

end TauCeti.AlgebraicGeometry.IsModification
