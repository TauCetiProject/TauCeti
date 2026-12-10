/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence

/-!
# Horospherical subgroups

Let `G` be an affine group of finite type over a field `k` and `B` a closed subgroup, in practice
a Borel subgroup. A closed subgroup `H` of `G` is *standard horospherical* (with respect to `B`)
if it contains the unipotent radical `U = R_u(B)`, and *horospherical* if it contains a conjugate
`gUg⁻¹` by a rational point `g`.

Closed subgroups are represented contravariantly by Hopf ideals, so "`H` contains `U`" reads
`H ≤ U` on defining ideals, where `U` is cut out by `TauCeti.HopfIdeal.unipotentRadical`.
Standard horospherical subgroups need not contain `B`: for `G = SL₂` and `B` upper triangular,
`U` itself is one. For connected reductive `G` over an algebraically closed field of
characteristic zero, Pasquier classifies the standard horospherical subgroups by pairs of a set of
simple roots and a lattice of characters, with exactly one standard subgroup in each conjugacy
class of horospherical subgroups.

This file proves the basic theory of these notions: an ideal criterion for standardness,
monotonicity, invariance under conjugation of the subgroup and of `B`, that every horospherical
subgroup has a standard rational conjugate, and that the identity component of a standard
horospherical subgroup is again standard horospherical. Over an algebraically closed field,
Borel conjugacy shows that being horospherical does not depend on the chosen Borel subgroup.

## Main declarations

* `TauCeti.HopfIdeal.IsStandardHorospherical` and `TauCeti.HopfIdeal.IsHorospherical`.
* `TauCeti.HopfIdeal.isStandardHorospherical_iff_map_le`: the ideal inclusion criterion.
* `TauCeti.HopfIdeal.isHorospherical_iff_exists_isStandardHorospherical_conjugate`: a subgroup is
  horospherical exactly when it has a standard rational conjugate.
* `TauCeti.HopfIdeal.isHorospherical_iff_of_isBorelOverAlgClosed`: over an algebraically closed
  field, horosphericity is independent of the Borel subgroup.
* `TauCeti.HopfIdeal.IsStandardHorospherical.identityComponent`: `U ⊆ H°` for standard `H`.

## References

* B. Pasquier, *Variétés horosphériques de Fano*, thesis, Université Joseph Fourier (Grenoble I),
  2006, Definition 1.1, p. 12, and Proposition 1.6, pp. 13--14.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

noncomputable section

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

variable (G) in
/-- A closed subgroup `H` is *standard horospherical* with respect to `B` if it contains the
unipotent radical `R_u(B)`. Since defining ideals reverse inclusion, this reads
`H ≤ B.unipotentRadical`. -/
def IsStandardHorospherical (B H : HopfIdeal k G) : Prop :=
  H ≤ B.unipotentRadical

variable (G) in
/-- A closed subgroup `H` is *horospherical* with respect to `B` if it contains a conjugate
`g R_u(B) g⁻¹` of the unipotent radical of `B` by a rational point `g`. -/
def IsHorospherical (B H : HopfIdeal k G) : Prop :=
  ∃ g : WithConv (G →ₐ[k] k), H ≤ B.unipotentRadical.conjugate g

/-- Standard horosphericity unfolds to containment of the unipotent radical. -/
theorem isStandardHorospherical_iff (B H : HopfIdeal k G) :
    IsStandardHorospherical G B H ↔ H ≤ B.unipotentRadical :=
  Iff.rfl

/-- Horosphericity unfolds to containment of a rational conjugate of the unipotent radical. -/
theorem isHorospherical_iff (B H : HopfIdeal k G) :
    IsHorospherical G B H ↔ ∃ g : WithConv (G →ₐ[k] k), H ≤ B.unipotentRadical.conjugate g :=
  Iff.rfl

/-- **Ideal criterion for standardness.** `H` contains `R_u(B)` exactly when the image of the
defining ideal of `H` in `O(B)` lies in the defining ideal of the unipotent radical of `B`. -/
theorem isStandardHorospherical_iff_map_le (B H : HopfIdeal k G) :
    IsStandardHorospherical G B H ↔
      Ideal.map (CommHopfAlgCat.mkQuotient G.obj B).hom H.toIdeal ≤
        (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient G B)).toIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  exact ⟨fun h x hx ↦ (mem_unipotentRadical B x).mp (h hx),
    fun h x hx ↦ (mem_unipotentRadical B x).mpr (h hx)⟩

/-- A closed subgroup contains the unipotent radical of itself. -/
theorem isStandardHorospherical_self (B : HopfIdeal k G) : IsStandardHorospherical G B B :=
  le_unipotentRadical B

/-- A closed subgroup containing a standard horospherical subgroup is standard horospherical. -/
theorem IsStandardHorospherical.mono {B H K : HopfIdeal k G}
    (hH : IsStandardHorospherical G B H) (hKH : K ≤ H) : IsStandardHorospherical G B K :=
  hKH.trans hH

/-- A closed subgroup containing a horospherical subgroup is horospherical. -/
theorem IsHorospherical.mono {B H K : HopfIdeal k G}
    (hH : IsHorospherical G B H) (hKH : K ≤ H) : IsHorospherical G B K :=
  let ⟨g, hg⟩ := hH
  ⟨g, hKH.trans hg⟩

/-- A containment witnessed by one rational point proves horosphericity. -/
theorem IsHorospherical.of_le_conjugate {B H : HopfIdeal k G} {g : WithConv (G →ₐ[k] k)}
    (h : H ≤ B.unipotentRadical.conjugate g) : IsHorospherical G B H :=
  ⟨g, h⟩

/-- A standard horospherical subgroup is horospherical. -/
theorem IsStandardHorospherical.isHorospherical {B H : HopfIdeal k G}
    (hH : IsStandardHorospherical G B H) : IsHorospherical G B H :=
  ⟨1, by rwa [conjugate_one]⟩

/-- Conjugating both the subgroup and `B` by the same rational point preserves standardness. -/
@[simp]
theorem isStandardHorospherical_conjugate_conjugate_iff (B H : HopfIdeal k G)
    (g : WithConv (G →ₐ[k] k)) :
    IsStandardHorospherical G (B.conjugate g) (H.conjugate g) ↔
      IsStandardHorospherical G B H := by
  rw [isStandardHorospherical_iff, unipotentRadical_conjugate, conjugate_le_conjugate_iff,
    isStandardHorospherical_iff]

/-- The conjugate of `H` by `g` is standard horospherical exactly when `H` contains
`g⁻¹ R_u(B) g`. -/
theorem isStandardHorospherical_conjugate_iff_le (B H : HopfIdeal k G)
    (g : WithConv (G →ₐ[k] k)) :
    IsStandardHorospherical G B (H.conjugate g) ↔ H ≤ B.unipotentRadical.conjugate g⁻¹ := by
  rw [isStandardHorospherical_iff, ← conjugate_le_conjugate_iff _ _ g⁻¹, conjugate_inv_conjugate]

/-- Horosphericity is invariant under conjugating the subgroup by a rational point. -/
@[simp]
theorem isHorospherical_conjugate_iff (B H : HopfIdeal k G) (g : WithConv (G →ₐ[k] k)) :
    IsHorospherical G B (H.conjugate g) ↔ IsHorospherical G B H :=
  exists_le_conjugate_conjugate_iff H B.unipotentRadical g

/-- Conjugating a horospherical subgroup by a rational point preserves horosphericity. -/
theorem IsHorospherical.conjugate {B H : HopfIdeal k G} (hH : IsHorospherical G B H)
    (g : WithConv (G →ₐ[k] k)) : IsHorospherical G B (H.conjugate g) :=
  exists_le_conjugate_conjugate hH g

/-- Horosphericity with respect to `B` is invariant under conjugating `B` by a rational point. -/
@[simp]
theorem isHorospherical_conjugate_left_iff (B H : HopfIdeal k G) (g : WithConv (G →ₐ[k] k)) :
    IsHorospherical G (B.conjugate g) H ↔ IsHorospherical G B H := by
  simp only [isHorospherical_iff, unipotentRadical_conjugate, ← conjugate_mul]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h * g, hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨h * g⁻¹, by rwa [inv_mul_cancel_right]⟩

/-- **Standardization.** A horospherical subgroup has a standard horospherical conjugate by a
rational point. -/
theorem IsHorospherical.exists_isStandardHorospherical_conjugate {B H : HopfIdeal k G}
    (hH : IsHorospherical G B H) :
    ∃ g : WithConv (G →ₐ[k] k), IsStandardHorospherical G B (H.conjugate g) :=
  let ⟨g, hg⟩ := hH
  ⟨g⁻¹, (isStandardHorospherical_conjugate_iff_le B H g⁻¹).mpr (by rwa [inv_inv])⟩

/-- A closed subgroup is horospherical exactly when some rational conjugate of it is standard
horospherical. -/
theorem isHorospherical_iff_exists_isStandardHorospherical_conjugate (B H : HopfIdeal k G) :
    IsHorospherical G B H ↔
      ∃ g : WithConv (G →ₐ[k] k), IsStandardHorospherical G B (H.conjugate g) := by
  refine ⟨IsHorospherical.exists_isStandardHorospherical_conjugate, ?_⟩
  rintro ⟨g, hg⟩
  exact (isHorospherical_conjugate_iff B H g).mp hg.isHorospherical

/-- **Independence of the Borel subgroup.** Over an algebraically closed field, a closed subgroup
is horospherical with respect to one Borel subgroup exactly when it is horospherical with respect
to any other, since any two Borel subgroups are rationally conjugate. -/
theorem isHorospherical_iff_of_isBorelOverAlgClosed {B B' : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) (hB' : IsBorelOverAlgClosed k G B') (H : HopfIdeal k G) :
    IsHorospherical G B H ↔ IsHorospherical G B' H := by
  obtain ⟨g, rfl⟩ := hB.exists_conjugate_eq hB'
  exact (isHorospherical_conjugate_left_iff B H g).symm

/-- **The identity component of a standard horospherical subgroup is standard horospherical.**
Since `R_u(B)` is connected, `R_u(B) ⊆ H` forces `R_u(B) ⊆ H°`. -/
theorem IsStandardHorospherical.identityComponent [IsAlgClosed k] {B H : HopfIdeal k G}
    (hH : IsStandardHorospherical G B H) :
    IsStandardHorospherical G B H.identityComponent :=
  identityComponent_le_of_le hH (geometricallyConnected_unipotentRadical B)

end

end TauCeti.HopfIdeal
