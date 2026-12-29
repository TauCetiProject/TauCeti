/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.PointConjugation
import TauCeti.LinearAlgebra.Charpoly.DirectSum

/-!
# Weight spaces of a conjugate cocharacter

Let `l` be a cocharacter of an affine group `G`, let `g` be a rational point of `G`, and let `V` be
a representation of `G`. The conjugate cocharacter `g l g⁻¹` (`BialgHom.conjCocharacter`) acts on
`g v` as `l` acts on `v`. So the action of `g` carries the weight spaces of `V` for `l` onto those
for `g l g⁻¹` (`BialgHom.map_cocharacterWeightSpace_basePointsRepresentation`), and likewise for the
steps of the weight filtration (`BialgHom.map_weightFiltration_basePointsRepresentation`). In
particular, conjugate cocharacters have the same weight multiplicities
(`BialgHom.finrank_cocharacterWeightSpace_conjCocharacter`).

If `g` conjugates `l` to its opposite, the weights are symmetric about zero
(`BialgHom.weightFiltration_eq_bot_of_conjCocharacter_eq_oppositeCocharacter`).

If `g` centralizes `l`, that is `g l g⁻¹ = l`, then `g` preserves the weight spaces of `l`
(`BialgHom.mapsTo_basePointsRepresentation_cocharacterWeightSpace`). On the space of weight `n` the
product `g l(s)` acts as `s ^ n` times `g`, so its characteristic polynomial on `V` is the product
of those of `s ^ n • g` on the weight spaces
(`BialgHom.charpoly_basePointsRepresentation_mul_pointsHom`).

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

variable {l g V} in
/-- **Symmetry of the weights.** If a rational point of `G` conjugates the cocharacter `l` to its
opposite and every weight of `l` on a representation `V` of `G` is at least `a`, then every weight
is at most `-a`. -/
theorem weightFiltration_eq_bot_of_conjCocharacter_eq_oppositeCocharacter
    (hg : l.conjCocharacter g = l.oppositeCocharacter) {a b : ℤ}
    (ha : l.weightFiltration V a = ⊤) (hb : -a < b) : l.weightFiltration V b = ⊥ := by
  rw [weightFiltration_def, iSup₂_eq_bot]
  refine fun i hi ↦ (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  have htop : l.oppositeCocharacter.weightFiltration V a = ⊤ := by
    rw [← hg, ← map_weightFiltration_basePointsRepresentation, ha, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (Representation.apply_bijective (Comodule.basePointsRepresentation V) g).surjective
  -- A vector of weight `i` for `l` has weight `-i < a` for the opposite of `l`.
  have hv' : v ∈ l.oppositeCocharacter.cocharacterWeightSpace V (-i) := by
    rwa [cocharacterWeightSpace_oppositeCocharacter, neg_neg]
  rw [← l.oppositeCocharacter.cocharacterWeightProj_of_mem hv']
  exact l.oppositeCocharacter.mem_weightFiltration_iff.mp (htop ▸ Submodule.mem_top) (-i)
    (by omega)

/-- Conjugate cocharacters have the same weight multiplicities. -/
@[simp]
theorem finrank_cocharacterWeightSpace_conjCocharacter (n : ℤ) :
    Module.finrank R ((l.conjCocharacter g).cocharacterWeightSpace V n) =
      Module.finrank R (l.cocharacterWeightSpace V n) := by
  rw [← map_cocharacterWeightSpace_basePointsRepresentation]
  exact (Submodule.equivMapOfInjective _
    (Representation.apply_bijective (Comodule.basePointsRepresentation V) g).injective
      _).finrank_eq.symm

variable {l g} in
/-- A point that centralizes `l` preserves the weight spaces of `l`. -/
theorem mapsTo_basePointsRepresentation_cocharacterWeightSpace (h : l.conjCocharacter g = l)
    (n : ℤ) : Set.MapsTo (Comodule.basePointsRepresentation V g)
      (l.cocharacterWeightSpace V n) (l.cocharacterWeightSpace V n) := fun v hv ↦ by
  have hg := l.basePointsRepresentation_mem_cocharacterWeightSpace_conjCocharacter g hv
  rwa [h] at hg

section Charpoly

variable {R H : Type*} [CommRing R] [CommSemiring H] [HopfAlgebra R H]
  {l : H →ₐc[R] LaurentPolynomial R} {g : WithConv (H →ₐ[R] R)}
  (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V] [Module.Free R V] [Module.Finite R V]
  [∀ n, Module.Free R (l.cocharacterWeightSpace V n)]
  [∀ n, Module.Finite R (l.cocharacterWeightSpace V n)]

/-- If `g` centralizes `l`, then the characteristic polynomial of `g l(s)` is the product over the
weights `n` of the characteristic polynomials of `s ^ n • g` on the weight spaces. -/
theorem charpoly_basePointsRepresentation_mul_pointsHom (h : l.conjCocharacter g = l) (s : Rˣ) :
    (Comodule.basePointsRepresentation V (g * Cocharacter.pointsHom R l s)).charpoly =
      ∏ n ∈ (l.finite_setOf_cocharacterWeightSpace_ne_bot V).toFinset,
        (((s ^ n : Rˣ) : R) • (Comodule.basePointsRepresentation V g).restrict
          (mapsTo_basePointsRepresentation_cocharacterWeightSpace V h n)).charpoly := by
  have hf (n : ℤ) : Set.MapsTo
      (Comodule.basePointsRepresentation V (g * Cocharacter.pointsHom R l s))
      (l.cocharacterWeightSpace V n) (l.cocharacterWeightSpace V n) := fun v hv ↦
    l.basePointsRepresentation_mul_pointsHom_of_mem_cocharacterWeightSpace g s hv ▸
      Submodule.smul_mem _ _ (mapsTo_basePointsRepresentation_cocharacterWeightSpace V h n hv)
  rw [LinearMap.charpoly_eq_prod_charpoly_restrict' (l.isInternal_cocharacterWeightSpace V)
    (l.finite_setOf_cocharacterWeightSpace_ne_bot V) hf]
  refine Finset.prod_congr rfl fun n _ ↦ congrArg _ <| LinearMap.ext fun v ↦ Subtype.ext ?_
  exact l.basePointsRepresentation_mul_pointsHom_of_mem_cocharacterWeightSpace g s v.property

end Charpoly

end BialgHom
