/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Tate
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Descent
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction

/-!
# The weight decomposition of a representation of the Deligne torus

The diagonal `d : 𝔾ₘ → S`, `r ↦ 1 ⊗ r`, and the weight `w = d ∘ inv : 𝔾ₘ → S` of the Deligne
torus `S = Res_{ℂ/ℝ} 𝔾ₘ` are homomorphisms of real algebraic groups. This file constructs them on
coordinate rings, as the cocharacters `TauCeti.DeligneTorus.diagonalCocharacter` and
`TauCeti.DeligneTorus.weightCocharacter` of `S`: the diagonal is the unit `𝔾ₘ → Res_{ℂ/ℝ} 𝔾_{m,ℂ}`
of the adjunction between base change and Weil restriction. On points they are the maps
`TauCeti.DeligneTorus.diagonal` and `TauCeti.DeligneTorus.weight`.

Restricting a representation `h : S → GL(M)` of the Deligne torus along `w` gives the
representation `w_h = h ∘ w` of `𝔾ₘ` on `M` (`TauCeti.DeligneTorus.weightComodule`), whose
weight decomposition `M = ⊕ₙ Mₙ` is the **weight decomposition** of `M`: the point `w(r)` acts
on `Mₙ` by `rⁿ`. For a rational Hodge structure, `Mₙ` is the part of weight `n`.

Now let `V` be a `ℚ`-vector space and `h` a representation of `S` on `ℝ ⊗[ℚ] V`. A
representation of `𝔾ₘ` on `V` over `ℚ` is a cocharacter of `GL(V)` defined over `ℚ`, so the
weight `w_h` *descends to `ℚ`* when it is the scalar extension of a `ℚ[T;T⁻¹]`-comodule on `V`.
The **rational weight criterion** says that this happens exactly when the real weight
decomposition is the scalar extension of an internal `ℚ`-grading of `V`
(`TauCeti.DeligneTorus.exists_weightComodule_eq_iff`). The homomorphism `h` itself need not be
defined over `ℚ`.

## Main definitions

* `TauCeti.DeligneTorus.diagonalCocharacter`, `TauCeti.DeligneTorus.weightCocharacter`: the
  diagonal and weight cocharacters `𝔾ₘ → S`, on coordinate rings.
* `TauCeti.DeligneTorus.weightComodule`: the representation `h ∘ w` of `𝔾ₘ`.
* `TauCeti.DeligneTorus.weightComponent`: the part `Mₙ` of weight `n` of a representation of `S`.

## Main results

* `TauCeti.DeligneTorus.pointsHom_diagonalCocharacter`,
  `TauCeti.DeligneTorus.pointsHom_weightCocharacter`: on points the cocharacters are `d` and `w`.
* `TauCeti.DeligneTorus.ofConv_weight`: the point `w(r)` is the weight cocharacter followed by
  evaluation at `r`.
* `TauCeti.DeligneTorus.endOfPoint_weight_tmul_of_mem_weightComponent`: `w(r)` acts on the part
  of weight `n` by `rⁿ`.
* `TauCeti.DeligneTorus.isInternal_weightComponent`: a representation of `S` is the direct sum of
  its parts of each weight.
* `TauCeti.DeligneTorus.exists_weightComodule_eq_iff`: **the rational weight criterion**.
* `TauCeti.DeligneTorus.exists_weightComodule_eq_iff_forall`: the weight descends to `ℚ` exactly
  when each real weight component is spanned by rational vectors, that is, is the scalar
  extension of a `ℚ`-subspace.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Homomorphisms `S → GL(V)`*, p. 26, and
  the definition of rational Hodge structures, p. 27.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki, exposé 389 (1971), §1.
-/

public section

open WithConv TauCeti.Algebra
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.DeligneTorus

/-! ### The diagonal and weight cocharacters -/

/-- **The diagonal cocharacter** `d : 𝔾ₘ → S`, on coordinate rings: the unit
`𝔾ₘ → Res_{ℂ/ℝ} 𝔾_{m,ℂ}` of the adjunction between base change and Weil restriction
(`WeilRestriction.diagonal`), read through `ℂ ⊗[ℝ] ℝ[T;T⁻¹] ≃ ℂ[T;T⁻¹]`. On points it is
`TauCeti.DeligneTorus.diagonal`, `r ↦ 1 ⊗ r` (`pointsHom_diagonalCocharacter`). -/
noncomputable def diagonalCocharacter : S →ₐc[ℝ] ℝ[T;T⁻¹] :=
  (WeilRestriction.diagonal ℝ ℂ ℝ[T;T⁻¹]).comp
    (WeilRestriction.mapBialgHom ℝ ℂ
      (AddMonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ (G := ℤ)).symm.toBialgHom)

/-- **The weight cocharacter** `w = d ∘ inv : 𝔾ₘ → S`, on coordinate rings. On points it is
`TauCeti.DeligneTorus.weight`, `r ↦ 1 ⊗ r⁻¹` (`pointsHom_weightCocharacter`). -/
noncomputable def weightCocharacter : S →ₐc[ℝ] ℝ[T;T⁻¹] :=
  diagonalCocharacter.oppositeCocharacter

/-- The inverse of `ℂ ⊗[ℝ] ℝ[T;T⁻¹] ≃ ℂ[T;T⁻¹]` sends `Tⁿ` to `1 ⊗ Tⁿ`; here `Tⁿ` is by
definition `single n 1`. -/
private theorem scalarTensorBialgEquiv_symm_T (n : ℤ) :
    (AddMonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ (G := ℤ)).symm (LaurentPolynomial.T n) =
      (1 : ℂ) ⊗ₜ[ℝ] LaurentPolynomial.T n :=
  AddMonoidAlgebra.scalarTensorBialgEquiv_symm_single ℝ ℂ n 1

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- **The diagonal cocharacter on points** is the diagonal `r ↦ 1 ⊗ r`. -/
@[simp]
theorem pointsHom_diagonalCocharacter (r : Rˣ) :
    Cocharacter.pointsHom R diagonalCocharacter r = diagonal R r := by
  apply (pointsMulEquiv R).injective
  ext
  simp only [coe_pointsMulEquiv, pointsMulEquiv_diagonal, Cocharacter.pointsHom_apply,
    BialgHom.mapDomain_apply, diagonalCocharacter, BialgHom.comp_toAlgHom,
    WeilRestriction.mapBialgHom_toAlgHom]
  rw [← AlgHom.comp_assoc, WeilRestriction.homEquiv_comp_map,
    WeilRestriction.homEquiv_comp_diagonal]
  simp [scalarTensorBialgEquiv_symm_T, laurentEval_T]

/-- **The weight cocharacter on points** is the weight `r ↦ 1 ⊗ r⁻¹`. -/
@[simp]
theorem pointsHom_weightCocharacter (r : Rˣ) :
    Cocharacter.pointsHom R weightCocharacter r = weight R r := by
  rw [weightCocharacter, Cocharacter.pointsHom_oppositeCocharacter,
    pointsHom_diagonalCocharacter, weight_eq_inv_diagonal, map_inv]

/-- **The weight of a homomorphism `h` from the Deligne torus on points** is `r ↦ h(w(r))`. -/
@[simp]
theorem pointsHom_weightCocharacter_comp {H : Type*} [Semiring H] [Bialgebra ℝ H]
    (h : H →ₐc[ℝ] S) (r : Rˣ) :
    Cocharacter.pointsHom R (weightCocharacter.comp h) r = BialgHom.mapDomain h (weight R r) := by
  rw [← pointsHom_weightCocharacter, Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The weight `w(r)`, as an algebra map on `S`, is the weight cocharacter followed by evaluation
of Laurent polynomials at `r`. -/
theorem ofConv_weight (r : Rˣ) :
    (weight R r).ofConv = (laurentEval r).comp (weightCocharacter : S →ₐ[ℝ] ℝ[T;T⁻¹]) := by
  rw [← pointsHom_weightCocharacter, Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply,
    ofConv_toConv]

/-- **The weight of the norm character**: `Nm ∘ w` is `t ↦ t⁻²`, so the weight cocharacter sends
the character `Nm ^ m` to `T ^ (-2m)`. -/
@[simp]
theorem weightCocharacter_normGroupLike_zpow (m : ℤ) :
    weightCocharacter ((normGroupLike ^ m : GroupLike ℝ S) : S) = LaurentPolynomial.T (-2 * m) := by
  -- a Laurent polynomial is its value at the generic unit `T`, where `w(T)` has norm `T⁻²`
  have h := congr($(Cocharacter.genericPoint_ofConv (A := ℝ) weightCocharacter)
    ((normGroupLike ^ m : GroupLike ℝ S) : S))
  simp only [Algebra.ofId_self, AddMonoidAlgebra.mapAlgHom_id, AlgHom.id_comp,
    Cocharacter.genericPoint_eq_pointsHom, pointsHom_weightCocharacter, apply_normGroupLike_zpow,
    norm_weight, BialgHom.coe_toAlgHom] at h
  rw [← h, ← LaurentPolynomial.genericUnit_zpow_val]
  congr 1
  simp only [inv_zpow', ← zpow_natCast, ← zpow_mul]
  ring_nf

/-! ### The weight decomposition of a representation of `S` -/

section WeightDecomposition

variable (M : Type*) [AddCommGroup M] [Module ℝ M] [Comodule ℝ S M]

/-- **The weight of a representation of the Deligne torus**: a representation `h` of `S` on `M`,
restricted along the weight cocharacter, is the representation `w_h = h ∘ w` of `𝔾ₘ` on `M`. -/
@[instance_reducible]
noncomputable def weightComodule : Comodule ℝ ℝ[T;T⁻¹] M :=
  Comodule.Corestrict weightCocharacter.toCoalgHom

/-- The coaction of the weight is the coaction of `S` pushed along the weight cocharacter. -/
theorem weightComodule_coact_apply (v : M) :
    letI := weightComodule M
    Comodule.coact (R := ℝ) (C := ℝ[T;T⁻¹]) (M := M) v =
      TensorProduct.map LinearMap.id weightCocharacter.toCoalgHom.toLinearMap
        ((‹Comodule ℝ S M›).coact v) :=
  Comodule.corestrict_coact_apply weightCocharacter.toCoalgHom v

/-- **The part of weight `n`** of a representation `M` of the Deligne torus: the `n`-weight
submodule of `w_h = h ∘ w`, on which `w(r)` acts by `rⁿ`
(`TauCeti.DeligneTorus.endOfPoint_weight_tmul_of_mem_weightComponent`). -/
noncomputable def weightComponent (n : ℤ) : Submodule ℝ M :=
  letI := weightComodule M
  Comodule.addWeightSpace ℝ ℤ M n

variable {M} in
/-- A vector has weight `n` exactly when pushing its coaction along the weight cocharacter gives
`v ⊗ Tⁿ`. -/
theorem mem_weightComponent_iff {n : ℤ} {v : M} :
    v ∈ weightComponent M n ↔
      TensorProduct.map LinearMap.id weightCocharacter.toCoalgHom.toLinearMap
          ((‹Comodule ℝ S M›).coact v) = v ⊗ₜ[ℝ] LaurentPolynomial.T n := by
  let := weightComodule M
  rw [weightComponent, Comodule.mem_addWeightSpace, weightComodule_coact_apply,
    LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]

/-- **A representation of `S` is the direct sum of its parts of each weight.** -/
theorem isInternal_weightComponent : DirectSum.IsInternal (weightComponent M) :=
  letI := weightComodule M
  Comodule.isInternal_addWeightSpace ℝ ℤ M

variable {M} in
/-- **The weight `w(r)` acts on the part of weight `n` by `rⁿ`.** -/
theorem endOfPoint_weight_tmul_of_mem_weightComponent (r : Rˣ) (a : R) {n : ℤ} {v : M}
    (hv : v ∈ weightComponent M n) :
    Comodule.endOfPoint M (weight R r).ofConv (a ⊗ₜ[ℝ] v) = (a * ↑(r ^ n)) ⊗ₜ[ℝ] v := by
  have hlin : ((laurentEval (R := ℝ) r).comp (weightCocharacter : S →ₐ[ℝ] ℝ[T;T⁻¹])).toLinearMap =
      (laurentEval (R := ℝ) r).toLinearMap ∘ₗ weightCocharacter.toCoalgHom.toLinearMap := by
    rw [AlgHom.comp_toLinearMap]
    exact congrArg _
      ((BialgHom.toAlgHom_toLinearMap _).trans (BialgHom.toCoalgHom_toLinearMap _).symm)
  have hv' : LinearMap.lTensor M weightCocharacter.toCoalgHom.toLinearMap
      ((‹Comodule ℝ S M›).coact v) = v ⊗ₜ[ℝ] LaurentPolynomial.T n := by
    rw [LinearMap.lTensor_def]
    exact mem_weightComponent_iff.mp hv
  rw [ofConv_weight, Comodule.endOfPoint_tmul, hlin, LinearMap.lTensor_comp_apply, hv']
  simp [laurentEval_T, TensorProduct.smul_tmul']

omit [Comodule ℝ S M] in
/-- **The Tate representation `ℝ(m)` is pure of weight `-2m`**: its part of weight `-2m` is
everything. -/
theorem weightComponent_tateComodule (m : ℤ) :
    letI := tateComodule M m
    weightComponent M (-2 * m) = ⊤ := by
  let := tateComodule M m
  refine eq_top_iff.mpr fun v _ ↦ mem_weightComponent_iff.mpr ?_
  rw [tateComodule_coact_apply]
  simp

end WeightDecomposition

/-! ### The rational weight criterion -/

section Rational

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Comodule ℝ S (ℝ ⊗[ℚ] V)]

/-- **The rational weight criterion.** Let `V` be a `ℚ`-vector space and `h` a representation of
the Deligne torus on `ℝ ⊗[ℚ] V`. Its weight `w_h = h ∘ w` descends to `ℚ`, that is, is the scalar
extension of a representation of `𝔾ₘ` on `V` over `ℚ` (a `ℚ`-cocharacter of `GL(V)`), exactly
when the real weight decomposition is the scalar extension of an internal `ℚ`-grading of `V`,
that is, when there are `ℚ`-subspaces `Uₙ` of `V` forming an internal direct sum whose scalar
extensions are the parts of weight `n`. -/
theorem exists_weightComodule_eq_iff :
    (∃ c : Comodule ℚ ℚ[T;T⁻¹] V,
        weightComodule (ℝ ⊗[ℚ] V) = Comodule.addMonoidAlgebraBaseChange ℝ c) ↔
      ∃ U : ℤ → Submodule ℚ V, DirectSum.IsInternal U ∧
        ∀ n, (U n).baseChange ℝ = weightComponent (ℝ ⊗[ℚ] V) n :=
  Comodule.exists_eq_addMonoidAlgebraBaseChange_iff _

/-- **The rational weight criterion, one weight at a time.** The weight of a representation of the
Deligne torus on `ℝ ⊗[ℚ] V` descends to `ℚ` exactly when each part of weight `n` is the scalar
extension of a `ℚ`-subspace of `V`. -/
theorem exists_weightComodule_eq_iff_forall :
    (∃ c : Comodule ℚ ℚ[T;T⁻¹] V,
        weightComodule (ℝ ⊗[ℚ] V) = Comodule.addMonoidAlgebraBaseChange ℝ c) ↔
      ∀ n, ∃ U : Submodule ℚ V, U.baseChange ℝ = weightComponent (ℝ ⊗[ℚ] V) n :=
  Comodule.exists_eq_addMonoidAlgebraBaseChange_iff_forall _

end Rational

/-- **The weight of a Tate representation descends to `ℚ`.** For a `ℚ`-vector space `V`, the
weight of the Tate representation `ℝ(m)` on `ℝ ⊗[ℚ] V` is the scalar extension of some
representation of `𝔾ₘ` on `V` over `ℚ`. For `m = 1` this is `ℚ(1)`, pure of weight `-2`
(`TauCeti.DeligneTorus.weightComponent_tateComodule`). -/
theorem exists_weightComodule_tateComodule_eq {V : Type*} [AddCommGroup V] [Module ℚ V] (m : ℤ) :
    letI := tateComodule (ℝ ⊗[ℚ] V) m
    ∃ c : Comodule ℚ ℚ[T;T⁻¹] V,
      weightComodule (ℝ ⊗[ℚ] V) = Comodule.addMonoidAlgebraBaseChange ℝ c := by
  let := tateComodule (ℝ ⊗[ℚ] V) m
  refine exists_weightComodule_eq_iff_forall.mpr fun n ↦ ?_
  have htop := weightComponent_tateComodule (ℝ ⊗[ℚ] V) m
  by_cases hn : n = -2 * m
  · exact ⟨⊤, by rw [Submodule.baseChange_top, hn, htop]⟩
  · refine ⟨⊥, ?_⟩
    -- the parts of distinct weights are independent, and the part of weight `-2m` is everything
    have hdisj : Disjoint (weightComponent (ℝ ⊗[ℚ] V) n) (weightComponent (ℝ ⊗[ℚ] V) (-2 * m)) :=
      (isInternal_weightComponent (ℝ ⊗[ℚ] V)).submodule_iSupIndep.pairwiseDisjoint hn
    rw [htop, disjoint_top] at hdisj
    rw [Submodule.baseChange_bot, hdisj]

end TauCeti.DeligneTorus
