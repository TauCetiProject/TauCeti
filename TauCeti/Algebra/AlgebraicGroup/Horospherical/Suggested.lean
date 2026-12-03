/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction

/-!
# Horospherical subgroups

For closed subgroups `B` and `H` of a finite-type affine group `G`,
`IsStandardHorospherical G B H` means that `H` contains `R_u(B)`, and
`IsHorospherical G B H` allows a rational conjugate of `R_u(B)` instead.
These predicates use the unipotent radical construction and conjugation of Hopf ideals.
When `B` is a Borel subgroup of a connected reductive group, these are the usual
horospherical conditions (Pasquier, *Variétés horosphériques de Fano*, Definition 1.1).
-/

public section

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- The Hopf ideal cutting out `R_u(B)` inside `G`, for a closed subgroup given by `B`. -/
noncomputable def FiniteTypeCommHopfAlgCat.quotientUnipotentRadicalDefiningIdeal
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) (B : HopfIdeal k G) : HopfIdeal k G :=
  (G.quotient B).unipotentRadicalDefiningIdeal.comapOfSurjective
    (CommHopfAlgCat.mkQuotient G.obj B).hom (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- The ideal cutting out `R_u(B)` in `G` is the pullback along the coordinate quotient. -/
@[simp]
theorem FiniteTypeCommHopfAlgCat.quotientUnipotentRadicalDefiningIdeal_def
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) (B : HopfIdeal k G) :
    G.quotientUnipotentRadicalDefiningIdeal B =
      (G.quotient B).unipotentRadicalDefiningIdeal.comapOfSurjective
        (CommHopfAlgCat.mkQuotient G.obj B).hom
        (CommHopfAlgCat.mkQuotient_surjective _ _) := by
  rw [FiniteTypeCommHopfAlgCat.quotientUnipotentRadicalDefiningIdeal]

/-- `H` is standard horospherical relative to `B` if it contains `R_u(B)` as a closed
subgroup. The defining Hopf ideals are ordered by reverse subgroup inclusion. -/
def IsStandardHorospherical (G : FiniteTypeCommHopfAlgCat.{u, u} k) (B H : HopfIdeal k G) : Prop :=
  H ≤ G.quotientUnipotentRadicalDefiningIdeal B

/-- `H` is horospherical relative to `B` if it contains a conjugate of `R_u(B)` by a
`k`-rational point of `G`. -/
def IsHorospherical (G : FiniteTypeCommHopfAlgCat.{u, u} k) (B H : HopfIdeal k G) : Prop :=
  ∃ g : WithConv (G.obj →ₐ[k] k), H ≤ (G.quotientUnipotentRadicalDefiningIdeal B).conjugate g

variable {G : FiniteTypeCommHopfAlgCat.{u, u} k} {B H : HopfIdeal k G}

/-- Standard horosphericality is equivalent to reverse inclusion of the defining Hopf ideals. -/
@[simp]
theorem isStandardHorospherical_iff :
    IsStandardHorospherical G B H ↔ H ≤ G.quotientUnipotentRadicalDefiningIdeal B :=
  Iff.rfl

/-- A standard horospherical subgroup is horospherical relative to the same subgroup `B`. -/
theorem IsStandardHorospherical.isHorospherical (h : IsStandardHorospherical G B H) :
    IsHorospherical G B H := by
  have hle : H ≤ G.quotientUnipotentRadicalDefiningIdeal B := isStandardHorospherical_iff.mp h
  exact ⟨1, by simpa only [HopfIdeal.conjugate_one] using hle⟩

/-- Conjugating a horospherical subgroup by a `k`-rational point preserves horosphericality
relative to the same `B`. -/
theorem IsHorospherical.conjugate (h : IsHorospherical G B H) (g : WithConv (G.obj →ₐ[k] k)) :
    IsHorospherical G B (H.conjugate g) := by
  obtain ⟨a, ha⟩ := h
  have hga : H.conjugate g ≤
      ((G.quotientUnipotentRadicalDefiningIdeal B).conjugate a).conjugate g :=
    HopfIdeal.conjugate_mono g ha
  exact ⟨g * a, by simpa only [HopfIdeal.conjugate_mul] using hga⟩

/-- A rational conjugate is horospherical relative to `B` exactly when the original subgroup is. -/
@[simp]
theorem isHorospherical_conjugate_iff {g : WithConv (G.obj →ₐ[k] k)} :
    IsHorospherical G B (H.conjugate g) ↔ IsHorospherical G B H := by
  constructor
  · intro h
    have hinv : IsHorospherical G B ((H.conjugate g).conjugate g⁻¹) := h.conjugate g⁻¹
    simpa only [HopfIdeal.conjugate_inv_conjugate] using hinv
  · exact fun h ↦ h.conjugate g

end TauCeti
