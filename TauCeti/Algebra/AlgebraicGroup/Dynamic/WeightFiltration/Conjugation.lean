/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.PointConjugation

/-!
# Weight spaces of a conjugate cocharacter

Let `l` be a cocharacter of an affine group `G`, let `g` be a rational point of `G`, and let `V` be
a representation of `G`. The conjugate cocharacter `g l g⁻¹` (`BialgHom.conjCocharacter`) acts on
`g v` as `l` acts on `v`. So the action of `g` carries the weight spaces of `V` for `l` onto those
for `g l g⁻¹` (`BialgHom.map_cocharacterWeightSpace_basePointsRepresentation`), and likewise for the
steps of the weight filtration (`BialgHom.map_weightFiltration_basePointsRepresentation`). In
particular, conjugate cocharacters have the same weight multiplicities
(`BialgHom.finrank_cocharacterWeightSpace_conjCocharacter`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §13.d.
-/

public section

open TauCeti WithConv

namespace BialgHom

variable {R H V : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] (l : H →ₐc[R] LaurentPolynomial R)
  (g : WithConv (H →ₐ[R] R))

/-- If `v` has weight `n` for `l`, then `g v` has weight `n` for `g l g⁻¹`. -/
theorem basePointsRepresentation_mem_cocharacterWeightSpace_conjCocharacter {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    Comodule.basePointsRepresentation V g v ∈ (l.conjCocharacter g).cocharacterWeightSpace V n := by
  rw [mem_cocharacterWeightSpace_iff_endOfPoint] at hv ⊢
  refine Comodule.endOfPoint_one_tmul_basePointsRepresentation_of_conj _ g ?_
  have hl : (l.conjCocharacter g).toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      l.toAlgHom := by
    ext h
    simp [← AlgHom.comp_apply, ← HopfAlgebra.pointConjugationAlgHom_mul]
  rw [hl, hv]

variable (V)

/-- **The action of `g` carries the weight spaces of `l` onto those of `g l g⁻¹`.** -/
@[simp]
theorem map_cocharacterWeightSpace_basePointsRepresentation (n : ℤ) :
    (l.cocharacterWeightSpace V n).map (Comodule.basePointsRepresentation V g) =
      (l.conjCocharacter g).cocharacterWeightSpace V n := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun v hv ↦
    l.basePointsRepresentation_mem_cocharacterWeightSpace_conjCocharacter g hv) fun v hv ↦ ?_
  refine ⟨Comodule.basePointsRepresentation V g⁻¹ v, ?_, Representation.self_inv_apply _ g v⟩
  simpa using (l.conjCocharacter
    g).basePointsRepresentation_mem_cocharacterWeightSpace_conjCocharacter g⁻¹ hv

/-- **The action of `g` carries the weight filtration of `l` onto that of `g l g⁻¹`.** -/
@[simp]
theorem map_weightFiltration_basePointsRepresentation (a : ℤ) :
    (l.weightFiltration V a).map (Comodule.basePointsRepresentation V g) =
      (l.conjCocharacter g).weightFiltration V a := by
  simp only [weightFiltration_def, Submodule.map_iSup,
    map_cocharacterWeightSpace_basePointsRepresentation]

/-- Conjugate cocharacters have the same weight multiplicities. -/
@[simp]
theorem finrank_cocharacterWeightSpace_conjCocharacter (n : ℤ) :
    Module.finrank R ((l.conjCocharacter g).cocharacterWeightSpace V n) =
      Module.finrank R (l.cocharacterWeightSpace V n) := by
  rw [← map_cocharacterWeightSpace_basePointsRepresentation]
  exact (Submodule.equivMapOfInjective _
    (Representation.apply_bijective (Comodule.basePointsRepresentation V) g).injective
      _).finrank_eq.symm

end BialgHom
