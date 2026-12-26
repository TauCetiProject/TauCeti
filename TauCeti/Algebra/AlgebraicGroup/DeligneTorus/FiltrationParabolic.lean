/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.Filtration
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange

/-!
# The parabolic subgroup of a Hodge filtration

Let `h : S → G` be a homomorphism from the Deligne torus to a real affine group `G`, and let
`μ_h(z) = h_ℂ(z, 1)` be its cocharacter of `G_ℂ`. The **filtration parabolic** `P_h` is the dynamic
parabolic `P(μ_h⁻¹)` of the opposite cocharacter, as a closed subgroup scheme of `G_ℂ`
(`TauCeti.DeligneTorus.filtrationParabolic`). With the limit convention of the dynamic method, a
point `g` lies in `P(λ)` when `λ(t) g λ(t)⁻¹` extends over `t = 0`.

The main theorem says that `P_h` is the stabilizer of the Hodge filtration. If `W` is a faithful
finite-dimensional representation of `G`, regarded as a representation of `S` through `h`, then a
point of `G_ℂ` with values in any complex algebra `A` lies in `P_h` exactly when it maps
`A ⊗ Fᵃ W` into itself for every `a`, where `Fᵃ W = ⨁_{p ≥ a} W^{p,q}` is the Hodge filtration
(`TauCeti.DeligneTorus.toIdeal_filtrationParabolic_le_ker_iff_forall_mapsTo`). In particular the
stabilizer does not depend on the faithful representation. The proof combines the identification
of the Hodge filtration with the weight filtration of `μ_h⁻¹`
(`TauCeti.DeligneTorus.weightFiltration_oppositeCocharacter_cocharacter`) with the description of a
dynamic parabolic as the stabilizer of a weight filtration in a faithful representation.

The Levi subgroup of `P_h` is the dynamic Levi subgroup of `μ_h`, contained in `P_h`
(`TauCeti.DeligneTorus.filtrationParabolic_le_leviDefiningHopfIdeal`). It is the scheme-theoretic
centralizer of `μ_h` (`BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal`), and in a faithful
representation it is the stabilizer of the Hodge grading `p ↦ ⨁_q W^{p,q}`
(`TauCeti.DeligneTorus.mem_levi_cocharacter_iff_forall_mapsTo`). Conjugating `h` by a real point `g`
of `G` conjugates `P_h` by `g` (`TauCeti.DeligneTorus.filtrationParabolic_smul`). For a commutative
group, for instance a torus, `P_h` is the whole group
(`TauCeti.DeligneTorus.filtrationParabolic_eq_bot`).

## Main declarations

* `TauCeti.DeligneTorus.filtrationParabolic`: the parabolic `P_h = P(μ_h⁻¹)` of `G_ℂ`.
* `TauCeti.DeligneTorus.toIdeal_filtrationParabolic_le_ker_iff_forall_mapsTo`: `P_h` is the
  stabilizer of the Hodge filtration in a faithful representation.
* `TauCeti.DeligneTorus.filtrationParabolic_le_leviDefiningHopfIdeal` and
  `TauCeti.DeligneTorus.mem_levi_cocharacter_iff_forall_mapsTo`: the Levi subgroup, the
  centralizer of `μ_h`, lies in `P_h` and is the stabilizer of the Hodge grading.
* `TauCeti.DeligneTorus.filtrationParabolic_smul`: `P_{ghg⁻¹} = g P_h g⁻¹`.
* `TauCeti.DeligneTorus.filtrationParabolic_eq_bot`: for a commutative group `P_h` is everything.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Flag varieties*, pp. 23–24, and the proof
  of Theorem 2.14, p. 30.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory TensorProduct WithConv
open TauCeti.Cocharacter

namespace TauCeti.DeligneTorus

noncomputable section

variable {H : CommHopfAlgCat.{0} ℝ} (h : H ⟶ CommHopfAlgCat.of ℝ S)

/-- **The parabolic of the Hodge filtration** of `h : S → G`: the dynamic parabolic `P(μ_h⁻¹)` of
the opposite of the cocharacter `μ_h(z) = h_ℂ(z, 1)`, as a closed subgroup scheme of `G_ℂ`. It is
the stabilizer of the Hodge filtration of every faithful representation
(`TauCeti.DeligneTorus.toIdeal_filtrationParabolic_le_ker_iff_forall_mapsTo`). -/
def filtrationParabolic : HopfIdeal ℂ (ℂ ⊗[ℝ] H) :=
  parabolicDefiningHopfIdeal (cocharacter h).hom.oppositeCocharacter

/-- The filtration parabolic is the dynamic parabolic of the opposite of `μ_h`. -/
theorem filtrationParabolic_def :
    filtrationParabolic h = parabolicDefiningHopfIdeal (cocharacter h).hom.oppositeCocharacter :=
  (rfl)

/-- The points of the filtration parabolic are the points of the dynamic parabolic of the opposite
of `μ_h`, over every complex algebra. -/
@[simp]
theorem quotientPointsSubgroup_filtrationParabolic (A : CommAlgCat ℂ) :
    CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.baseChange (K := ℂ) H)
        (filtrationParabolic h) A =
      parabolic A (cocharacter h).hom.oppositeCocharacter :=
  quotientPointsSubgroup_parabolicDefiningHopfIdeal _

variable {h} in
/-- A point of `G_ℂ` lies in the filtration parabolic exactly when it lies in `P(μ_h⁻¹)`. -/
theorem toIdeal_filtrationParabolic_le_ker_iff_mem_parabolic {A : Type*} [CommRing A] [Algebra ℂ A]
    {g : ℂ ⊗[ℝ] H →ₐ[ℂ] A} :
    (filtrationParabolic h).toIdeal ≤ RingHom.ker g.toRingHom ↔
      toConv g ∈ parabolic A (cocharacter h).hom.oppositeCocharacter := by
  rw [← quotientPointsSubgroup_filtrationParabolic h (.of ℂ A),
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker]

section Faithful

variable {W : Type} [AddCommGroup W] [Module ℝ W] [Comodule ℝ H W]

/-- **The filtration parabolic is the stabilizer of the Hodge filtration.** Let `W` be a faithful
representation of `G`, regarded as a representation of `S` through `h`. A point `g` of `G_ℂ` with
values in a complex algebra `A` lies in `P_h` exactly when it maps `A ⊗ Fᵃ W` into itself for every
`a`, where `Fᵃ W = ⨁_{p ≥ a} W^{p,q}` is the Hodge filtration of `ℂ ⊗[ℝ] W`. -/
theorem toIdeal_filtrationParabolic_le_ker_iff_forall_mapsTo
    (hW : Comodule.IsFaithful (k := ℝ) (H := H) (V := W)) {A : Type*} [CommRing A] [Algebra ℂ A]
    {g : ℂ ⊗[ℝ] H →ₐ[ℂ] A} :
    letI := Comodule.baseChange (R := ℝ) (H := H) (M := W) ℂ
    (filtrationParabolic h).toIdeal ≤ RingHom.ker g.toRingHom ↔
      ∀ a, Set.MapsTo (Comodule.endOfPoint (ℂ ⊗[ℝ] W) g)
        ((letI := Comodule.Corestrict (M := W) h.hom.toCoalgHom
          hodgeFiltration W a).baseChange A)
        ((letI := Comodule.Corestrict (M := W) h.hom.toCoalgHom
          hodgeFiltration W a).baseChange A) := by
  let _ := Comodule.baseChange (R := ℝ) (H := H) (M := W) ℂ
  rw [toIdeal_filtrationParabolic_le_ker_iff_mem_parabolic,
    hW.baseChange.mem_parabolic_iff_mapsTo_baseChange_weightFiltration]
  exact forall_congr' fun a ↦ by rw [weightFiltration_oppositeCocharacter_cocharacter]

/-- **The Levi subgroup is the stabilizer of the Hodge grading.** Let `W` be a faithful
representation of `G`, regarded as a representation of `S` through `h`. A point `g` of `G_ℂ` with
values in a complex algebra `A` lies in the dynamic Levi subgroup of `μ_h`, its centralizer, exactly
when it maps `A ⊗ ⨁_q W^{p,q}` into itself for every `p`. -/
theorem mem_levi_cocharacter_iff_forall_mapsTo
    (hW : Comodule.IsFaithful (k := ℝ) (H := H) (V := W)) {A : Type*} [CommRing A] [Algebra ℂ A]
    {g : WithConv (ℂ ⊗[ℝ] H →ₐ[ℂ] A)} :
    letI := Comodule.baseChange (R := ℝ) (H := H) (M := W) ℂ
    g ∈ levi A (cocharacter h).hom ↔
      ∀ p, Set.MapsTo (Comodule.endOfPoint (ℂ ⊗[ℝ] W) g.ofConv)
        ((letI := Comodule.Corestrict (M := W) h.hom.toCoalgHom
          ⨆ q, hodgeComponent W p q).baseChange A)
        ((letI := Comodule.Corestrict (M := W) h.hom.toCoalgHom
          ⨆ q, hodgeComponent W p q).baseChange A) := by
  let _ := Comodule.baseChange (R := ℝ) (H := H) (M := W) ℂ
  rw [← levi_oppositeCocharacter,
    hW.baseChange.mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace]
  exact forall_congr' fun p ↦ by rw [cocharacterWeightSpace_oppositeCocharacter_cocharacter]

end Faithful

/-- The filtration parabolic contains its Levi subgroup, the centralizer of `μ_h`. -/
theorem filtrationParabolic_le_leviDefiningHopfIdeal :
    filtrationParabolic h ≤ leviDefiningHopfIdeal (cocharacter h).hom :=
  (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans_eq
    (leviDefiningHopfIdeal_oppositeCocharacter _)

/-- **Conjugation.** Conjugating `h` by a real point `g` of `G` conjugates the filtration parabolic
by the image of `g` in `G(ℂ)`: `P_{ghg⁻¹} = g P_h g⁻¹`. -/
theorem filtrationParabolic_smul (g : HopfAlgebra.points (R := ℝ) (H := H) (CommAlgCat.of ℝ ℝ)) :
    filtrationParabolic (g • h) =
      (filtrationParabolic h).conjugate (AlgHom.pointsBaseChange ℂ g) := by
  rw [filtrationParabolic_def, filtrationParabolic_def, cocharacter_smul,
    ← BialgHom.parabolicDefiningHopfIdeal_conjCocharacter]
  congr 1
  ext x : 1
  rw [BialgHom.oppositeCocharacter_apply, BialgHom.conjCocharacter_apply,
    BialgHom.oppositeCocharacter_apply, CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  congr 2
  exact DFunLike.congr_fun (CommHopfAlgCat.innerConjugationIso_hom_toAlgHom _ _) x

/-- **For a commutative group the filtration parabolic is everything.** In particular, for a torus
`T` the parabolic `P_h` is all of `T_ℂ`. -/
theorem filtrationParabolic_eq_bot [Coalgebra.IsCocomm ℝ H] : filtrationParabolic h = ⊥ := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
    (H := CommHopfAlgCat.baseChange (K := ℂ) H) fun A ↦ ?_
  rw [quotientPointsSubgroup_filtrationParabolic, CommHopfAlgCat.quotientPointsSubgroup_bot]
  exact parabolic_eq_top

end

end TauCeti.DeligneTorus
