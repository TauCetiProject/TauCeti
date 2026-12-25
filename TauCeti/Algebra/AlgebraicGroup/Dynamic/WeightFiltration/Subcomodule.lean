/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Subcomodule
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Stabilizer
import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation

/-!
# Stable submodules of the cocharacter filtration

For a representation `V` of an affine group and a cocharacter `l`, the decreasing filtration
`Fᵃ V` is the sum of the weight spaces of weights at least `a`. The dynamic parabolic `P(l)`
preserves each `Fᵃ V` (`BialgHom.parabolicWeightFiltration`), hence so does every closed subgroup of
`P(l)` (`BialgHom.subgroupWeightFiltration`), and its dynamic Levi `Z(l)` preserves
each weight space (`BialgHom.leviWeightSpace`). Both statements use the coactions of the subgroup
schemes and hold over a commutative ring without any finiteness hypothesis on the representation.

On points, every element of `P(l)` maps the scalar extension of each `Fᵃ V` onto itself
(`BialgHom.map_endOfPoint_baseChange_weightFiltration_of_mem_parabolic`), and every element of
`Z(l)` maps that of each weight space onto itself
(`BialgHom.map_endOfPoint_baseChange_cocharacterWeightSpace_of_mem_levi`). Both are cases of
`TauCeti.Subcomodule.map_endOfPoint_baseChange_of_mem_quotientPointsSubgroup`, for a subcomodule of
the restriction to any closed subgroup.

For a subgroup `K`, stability of a submodule `W` means that
the restricted coaction sends `W` into the image of `W ⊗ O(K) → V ⊗ O(K)`. This condition
requires no flatness assumption. The bundled `TauCeti.Subcomodule` records this stability.

To equip the carrier of a stable submodule with the inherited coaction,
`TauCeti.Subcomodule.instComodule` assumes that `O(K)` is flat over the base. This makes
the tensored inclusion injective. The graded projection in
`TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Graded` uses these inherited
coactions, with the Levi action inflated to the parabolic.

When `P(l)` is the whole group, each `Fᵃ V` is a subrepresentation of `V`. Over a field, `l`
therefore acts on a simple representation through a single weight
(`BialgHom.exists_cocharacterWeightSpace_eq_top`).

## References

* J. S. Milne, *Algebraic Groups*, corrected printing (2022), Theorem 25.12(b)(i)–(iii),
  pp. 550–551, for the reductive group case.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv

namespace BialgHom

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The sum of the weight spaces of weights at least `a` as a submodule of `V` stable under a closed
subgroup `Spec (H ⧸ I)` of the dynamic parabolic `P(l)`. -/
noncomputable def subgroupWeightFiltration {I : HopfIdeal R H}
    (hI : parabolicDefiningHopfIdeal l ≤ I) (a : ℤ) :
    letI := Comodule.Corestrict (M := V) (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toCoalgHom
    Subcomodule R (CommHopfAlgCat.quotient (.of R H) I) V :=
  letI := Comodule.Corestrict (M := V) (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toCoalgHom
  Subcomodule.ofSubmodule (l.weightFiltration V a) fun v hv ↦ by
    rw [Comodule.corestrict_coact_apply]
    exact (Submodule.endOfPoint_one_tmul_mem_baseChange_iff _ _).mp
      (l.mapsTo_baseChange_weightFiltration_of_mem_parabolic V
        (toConv_mkQuotient_mem_parabolic l hI) a
        (Submodule.tmul_mem_baseChange_of_mem 1 hv))

/-- The sum of the weight spaces of weights at least `a` as a `P(l)`-stable submodule of `V`. -/
noncomputable def parabolicWeightFiltration (a : ℤ) :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
    Subcomodule R (CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l)) V :=
  l.subgroupWeightFiltration V le_rfl a

-- Use the subcomodule simplification rules before simplifying the corestriction maps.
/-- The underlying submodule of the step for a subgroup of `P(l)` is the filtration step at the same
cutoff. -/
@[simp↓]
theorem subgroupWeightFiltration_toSubmodule {I : HopfIdeal R H}
    (hI : parabolicDefiningHopfIdeal l ≤ I) (a : ℤ) :
    letI := Comodule.Corestrict (M := V) (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toCoalgHom
    (l.subgroupWeightFiltration V hI a).toSubmodule = l.weightFiltration V a :=
  (rfl)

variable {V} in
/-- Membership in the subcomodule for a subgroup of `P(l)` is membership in the filtration step. -/
@[simp↓]
theorem mem_subgroupWeightFiltration {I : HopfIdeal R H}
    (hI : parabolicDefiningHopfIdeal l ≤ I) {a : ℤ} {v : V} :
    letI := Comodule.Corestrict (M := V) (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toCoalgHom
    v ∈ l.subgroupWeightFiltration V hI a ↔ v ∈ l.weightFiltration V a :=
  (Iff.rfl)

/-- The underlying submodule of the parabolic step is the filtration step at the same cutoff. -/
@[simp↓]
theorem parabolicWeightFiltration_toSubmodule (a : ℤ) :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
    (l.parabolicWeightFiltration V a).toSubmodule = l.weightFiltration V a :=
  (rfl)

variable {V} in
/-- Membership in the parabolic subcomodule is membership in the filtration step. -/
@[simp↓]
theorem mem_parabolicWeightFiltration {a : ℤ} {v : V} :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
    v ∈ l.parabolicWeightFiltration V a ↔ v ∈ l.weightFiltration V a :=
  (Iff.rfl)

/-- The individual weight space of weight `a` as a `Z(l)`-stable submodule of `V`. -/
noncomputable def leviWeightSpace (a : ℤ) :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
    Subcomodule R (CommHopfAlgCat.quotient (.of R H) (leviDefiningHopfIdeal l)) V :=
  letI := Comodule.Corestrict (M := V)
    (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
  Subcomodule.ofSubmodule (l.cocharacterWeightSpace V a) fun v hv ↦ by
    rw [Comodule.corestrict_coact_apply]
    exact (Submodule.endOfPoint_one_tmul_mem_baseChange_iff _ _).mp
      (l.mapsTo_baseChange_cocharacterWeightSpace_of_mem_levi V (toConv_mkQuotient_mem_levi l) a
        (Submodule.tmul_mem_baseChange_of_mem 1 hv))

/-- The Levi subcomodule has the original weight space as its underlying submodule. -/
@[simp↓]
theorem leviWeightSpace_toSubmodule (a : ℤ) :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
    (l.leviWeightSpace V a).toSubmodule = l.cocharacterWeightSpace V a :=
  (rfl)

variable {V} in
/-- Membership in the Levi subcomodule is membership in the weight space. -/
@[simp↓]
theorem mem_leviWeightSpace {a : ℤ} {v : V} :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
    v ∈ l.leviWeightSpace V a ↔ v ∈ l.cocharacterWeightSpace V a :=
  (Iff.rfl)

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Every point of the dynamic parabolic maps the scalar extension of each step of the weight
filtration onto itself. -/
theorem map_endOfPoint_baseChange_weightFiltration_of_mem_parabolic {g : WithConv (H →ₐ[R] A)}
    (hg : g ∈ parabolic A l) (a : ℤ) :
    ((l.weightFiltration V a).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
      (l.weightFiltration V a).baseChange A := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hg
  simpa using Subcomodule.map_endOfPoint_baseChange_of_mem_quotientPointsSubgroup V hg
    (l.parabolicWeightFiltration V a)

/-- Every point of the dynamic Levi maps the scalar extension of each weight space onto itself. -/
theorem map_endOfPoint_baseChange_cocharacterWeightSpace_of_mem_levi {g : WithConv (H →ₐ[R] A)}
    (hg : g ∈ levi A l) (a : ℤ) :
    ((l.cocharacterWeightSpace V a).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
      (l.cocharacterWeightSpace V a).baseChange A := by
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (.of R A)] at hg
  simpa using Subcomodule.map_endOfPoint_baseChange_of_mem_quotientPointsSubgroup V hg
    (l.leviWeightSpace V a)

/-- **A cocharacter whose dynamic parabolic is the whole group has a single weight on each simple
representation.** -/
theorem exists_cocharacterWeightSpace_eq_top {k H : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] {l : H →ₐc[k] LaurentPolynomial k} (hl : parabolicDefiningHopfIdeal l = ⊥)
    (M : Type*) [AddCommGroup M] [Module k M] [Comodule k H M]
    [IsSimpleOrder (Subcomodule k H M)] :
    ∃ n, l.cocharacterWeightSpace M n = ⊤ := by
  -- The universal point of the group preserves every step of the weight filtration, so each step is
  -- a subrepresentation, hence is `0` or `M`.
  have hid : toConv (AlgHom.id k H) ∈ parabolic H l :=
    l.parabolic_eq_top_of_parabolicDefiningHopfIdeal_eq_bot hl H ▸ Subgroup.mem_top _
  have hF (a : ℤ) : l.weightFiltration M a = ⊥ ∨ l.weightFiltration M a = ⊤ := by
    let N : Subcomodule k H M := .ofSubmodule (l.weightFiltration M a) fun v hv ↦ by
      simpa using (Submodule.endOfPoint_one_tmul_mem_baseChange_iff _ _).mp
        (l.mapsTo_baseChange_weightFiltration_of_mem_parabolic M hid a
          (Submodule.tmul_mem_baseChange_of_mem 1 hv))
    have hN : N.toSubmodule = l.weightFiltration M a := Subcomodule.ofSubmodule_carrier _ _
    rcases eq_bot_or_eq_top N with h | h
    · exact .inl (by rw [← hN, h, Subcomodule.bot_toSubmodule])
    · exact .inr (by rw [← hN, h, Subcomodule.top_toSubmodule])
  have := Comodule.nontrivial_of_isSimpleOrder k H M
  obtain ⟨n, hn⟩ : ∃ n, l.cocharacterWeightSpace M n ≠ ⊥ := by
    simp only [cocharacterWeightSpace_def]
    exact Multiplicative.ofAdd.surjective.exists.mp
      (DiagonalizableGroup.exists_weightSpace_ne_bot M _)
  refine ⟨n, eq_top_iff.mpr fun m _ ↦ ?_⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hvn := l.cocharacterWeightSpace_le_weightFiltration M le_rfl hv
  have hn' : l.weightFiltration M n = ⊤ :=
    (hF n).resolve_left fun h ↦ hv0 ((Submodule.mem_bot k).mp (h ▸ hvn))
  have hn1 : l.weightFiltration M (n + 1) = ⊥ := (hF (n + 1)).resolve_right fun h ↦ hv0 <| by
    rw [← l.cocharacterWeightProj_of_mem hv]
    exact (l.cocharacterWeightProj_eq_zero_iff_of_mem_weightFiltration hvn).mpr
      (h ▸ Submodule.mem_top)
  obtain ⟨w, hw, hmw⟩ := l.exists_eq_cocharacterWeightProj_add (hn' ▸ Submodule.mem_top : m ∈ _)
  rw [hn1, Submodule.mem_bot] at hw
  rw [hmw, hw, add_zero]
  exact l.cocharacterWeightProj_mem n m

end BialgHom
