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
`R_u(B)` here denotes the `k`-unipotent radical. These predicates use the radical construction
and conjugation of Hopf ideals. Over an algebraically closed field, for a Borel subgroup `B`
of a connected reductive group, they give the usual conditions on smooth closed subgroups
(over `ℂ`, see Pasquier, *Variétés horosphériques de Fano*, Definition 1.1).
-/

public section

namespace TauCeti

universe u

variable {k : Type u} [Field k]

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

/-- Horosphericality is reverse inclusion in the defining ideal of some rational conjugate
of the unipotent radical. This is not a simp rule: it would replace the named predicate
with an existential. -/
theorem isHorospherical_iff :
    IsHorospherical G B H ↔
      ∃ g : WithConv (G.obj →ₐ[k] k), H ≤ (G.quotientUnipotentRadicalDefiningIdeal B).conjugate g :=
  Iff.rfl

/-- A containment witnessed by one rational point proves horosphericality. -/
theorem IsHorospherical.of_le_conjugate {g : WithConv (G.obj →ₐ[k] k)}
    (h : H ≤ (G.quotientUnipotentRadicalDefiningIdeal B).conjugate g) : IsHorospherical G B H :=
  isHorospherical_iff.mpr ⟨g, h⟩

/-- A standard horospherical subgroup is horospherical relative to the same subgroup `B`. -/
theorem IsStandardHorospherical.isHorospherical (h : IsStandardHorospherical G B H) :
    IsHorospherical G B H := by
  apply IsHorospherical.of_le_conjugate (g := 1)
  simpa only [HopfIdeal.conjugate_one] using isStandardHorospherical_iff.mp h

/-- Standard horosphericality relative to `B` is preserved when the subgroup is enlarged. -/
theorem IsStandardHorospherical.mono {H' : HopfIdeal k G}
    (h : IsStandardHorospherical G B H) (hle : H' ≤ H) :
    IsStandardHorospherical G B H' := by
  apply isStandardHorospherical_iff.mpr
  exact le_trans hle (isStandardHorospherical_iff.mp h)

/-- Horosphericality is preserved when the subgroup is enlarged. -/
theorem IsHorospherical.mono {H' : HopfIdeal k G}
    (h : IsHorospherical G B H) (hle : H' ≤ H) : IsHorospherical G B H' := by
  obtain ⟨g, hg⟩ := isHorospherical_iff.mp h
  exact IsHorospherical.of_le_conjugate (le_trans hle hg)

/-- A closed subgroup contains its own unipotent radical. -/
theorem isStandardHorospherical_self : IsStandardHorospherical G B B :=
  isStandardHorospherical_iff.mpr (G.le_quotientUnipotentRadicalDefiningIdeal B)

/-- Conjugating a horospherical subgroup by a `k`-rational point preserves horosphericality
relative to the same `B`. -/
theorem IsHorospherical.conjugate (h : IsHorospherical G B H) (g : WithConv (G.obj →ₐ[k] k)) :
    IsHorospherical G B (H.conjugate g) :=
  isHorospherical_iff.mpr (HopfIdeal.exists_le_conjugate_conjugate (isHorospherical_iff.mp h) g)

/-- A rational conjugate is horospherical relative to `B` exactly when the original subgroup is. -/
@[simp]
theorem isHorospherical_conjugate_iff {g : WithConv (G.obj →ₐ[k] k)} :
    IsHorospherical G B (H.conjugate g) ↔ IsHorospherical G B H :=
  isHorospherical_iff.trans ((H.exists_le_conjugate_conjugate_iff _ g).trans
    isHorospherical_iff.symm)

end TauCeti
