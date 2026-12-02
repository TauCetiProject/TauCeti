/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Splitting
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Hodge cocharacters and algebraic character lattice of the Deligne torus

Building on the complex splitting `S(R) ≃* Rˣ × Rˣ` (`TauCeti.DeligneTorus.complexSplitting`) and
the scheme-level splitting `baseChangeComplex ≃ₐc[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] ℂ[T;T⁻¹]`
(`TauCeti.DeligneTorus.baseChangeComplexBialgEquiv`), this file develops Milne's Hodge cocharacter
`μ : 𝔾_{m,ℂ} → S_ℂ`, `z ↦ (z, 1)`, its complex conjugate `muConj : 𝔾_{m,ℂ} → S_ℂ`,
`z ↦ (1, z)`, and the algebraic character lattice `X*(S_ℂ) ≃+ ℤ × ℤ`. Throughout the point-level
sections below, `R` denotes a commutative `ℂ`-algebra equipped with a compatible `ℝ`-algebra
structure (`[Algebra ℝ R] [Algebra ℂ R] [IsScalarTower ℝ ℂ R]`).

* At the coordinate Hopf algebra level over `ℂ`, `μ` and `muConj` are the bialgebra homomorphisms
  `TauCeti.DeligneTorus.muBialgHom` and `TauCeti.DeligneTorus.muConjBialgHom` obtained by composing
  `TauCeti.DeligneTorus.baseChangeComplexBialgEquiv` with the left and right tensor projections,
  sending character monomials to `C r * T p` and `C r * T q`
  (`TauCeti.DeligneTorus.muBialgHom_splittingBialgEquiv_symm_single`,
  `TauCeti.DeligneTorus.muConjBialgHom_splittingBialgEquiv_symm_single`) and inducing
  `TauCeti.DeligneTorus.mu` and `TauCeti.DeligneTorus.muConj` on `R`-points
  (`TauCeti.DeligneTorus.baseChangeComplexPointsMulEquiv_mapDomain_muBialgHom`,
  `TauCeti.DeligneTorus.baseChangeComplexPointsMulEquiv_mapDomain_muConjBialgHom`).
* Over every such algebra `R`, `d(r) = μ(r) * muConj(r)` and `w(r) = μ(r⁻¹) * muConj(r⁻¹)`
  (`TauCeti.DeligneTorus.diagonal_eq_mu_mul_muConj`,
  `TauCeti.DeligneTorus.weight_eq_mu_inv_mul_muConj_inv`), while `μ` does not descend to `ℝ`
  either on real points (`TauCeti.DeligneTorus.not_exists_realPoints_lift_mu`,
  `TauCeti.DeligneTorus.not_exists_bialgHom_inducing_mu_on_realPoints`) or as a coordinate
  bialgebra morphism (`TauCeti.DeligneTorus.not_exists_bialgHom_eq_muBialgHom`).
* Pairing `characterGroup R` with `muConj R` extracts the second exponent
  (`TauCeti.DeligneTorus.characterGroup_muConj`), and on real points the character `(1, 1)` equals
  `norm ℝ` embedded into `ℂˣ` (`TauCeti.DeligneTorus.characterGroup_norm_real`).
* The additive group of group-like elements of `baseChangeComplex` is isomorphic to `ℤ × ℤ`
  (`TauCeti.DeligneTorus.characterLatticeEquiv`), derived from
  `TauCeti.DeligneTorus.splittingBialgEquiv`, with inverse coordinate formula
  `TauCeti.DeligneTorus.val_toMul_characterLatticeEquiv_symm`, evaluating on a base-changed
  `R`-point `g` to `characterGroup R (.ofAdd (p, q))` at the corresponding point of `S(R)`, coerced
  from `Rˣ` to `R` (`TauCeti.DeligneTorus.ofConv_characterLatticeEquiv_symm`), and complex
  conjugation swapping the two coordinates
  (`TauCeti.DeligneTorus.characterLatticeEquiv_conjAe_smul`).

## Main definitions

* `TauCeti.DeligneTorus.muConj R`: the conjugate cocharacter `z ↦ (1, z)` on `R`-points for `R` as
  above.
* `TauCeti.DeligneTorus.muBialgHom`, `TauCeti.DeligneTorus.muConjBialgHom`: the coordinate
  bialgebra homomorphisms `baseChangeComplex →ₐc[ℂ] ℂ[T;T⁻¹]` representing `μ` and `muConj`.
* `TauCeti.DeligneTorus.characterLatticeEquiv`: the character-lattice isomorphism
  `Additive (GroupLike ℂ baseChangeComplex) ≃+ ℤ × ℤ`.

## Main results

* `TauCeti.DeligneTorus.muBialgHom_splittingBialgEquiv_symm_single`,
  `TauCeti.DeligneTorus.muConjBialgHom_splittingBialgEquiv_symm_single`: coordinate-ring pullback
  of character monomials along `muBialgHom` and `muConjBialgHom`.
* `TauCeti.DeligneTorus.baseChangeComplexPointsMulEquiv_mapDomain_muBialgHom`,
  `TauCeti.DeligneTorus.baseChangeComplexPointsMulEquiv_mapDomain_muConjBialgHom`: point-level
  compatibility for `muBialgHom` and `muConjBialgHom`.
* `TauCeti.DeligneTorus.mapValue_conj_mu`: complex conjugation transports `μ` to `muConj`.
* `TauCeti.DeligneTorus.diagonal_eq_mu_mul_muConj`,
  `TauCeti.DeligneTorus.weight_eq_mu_inv_mul_muConj_inv`: factorization of `d` and `w` via `μ` and
  `muConj`.
* `TauCeti.DeligneTorus.not_exists_realPoints_lift_mu`,
  `TauCeti.DeligneTorus.not_exists_bialgHom_inducing_mu_on_realPoints`,
  `TauCeti.DeligneTorus.not_exists_bialgHom_eq_muBialgHom`: `μ` does not descend to `ℝ`.
* `TauCeti.DeligneTorus.norm_mu`, `TauCeti.DeligneTorus.norm_muConj`,
  `TauCeti.DeligneTorus.characterGroup_muConj`, `TauCeti.DeligneTorus.characterGroup_norm_real`,
  `TauCeti.DeligneTorus.val_toMul_characterLatticeEquiv_symm`,
  `TauCeti.DeligneTorus.ofConv_characterLatticeEquiv_symm`,
  `TauCeti.DeligneTorus.characterLatticeEquiv_conjAe_smul`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Hodge structures as representations of
  `S`*, p. 26, displays (20)–(23).
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki, exposé 389 (1971), §1.
-/

public section

open CategoryTheory WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.DeligneTorus

/-! ### The conjugate cocharacter `muConj` and coordinate bialgebra maps -/

section Cocharacters

variable (R : Type*) [CommRing R] [Algebra ℝ R] [Algebra ℂ R] [IsScalarTower ℝ ℂ R]

/-- **The conjugate cocharacter** `muConj R : Rˣ →* S(R)` over a commutative complex algebra `R`,
sending `z` to `(1, z)` under `complexSplitting R`. -/
noncomputable def muConj : Rˣ →* WithConv (S →ₐ[ℝ] R) :=
  (complexSplitting R).symm.toMonoidHom.comp (MonoidHom.inr Rˣ Rˣ)

variable {R}

/-- Under `complexSplitting R`, `muConj R z` has components `(1, z)`. -/
@[simp]
theorem complexSplitting_muConj (z : Rˣ) :
    complexSplitting R (muConj R z) = (1, z) :=
  (complexSplitting R).apply_symm_apply (1, z)

/-- Naturality of `muConj` along `ℂ`-algebra homomorphisms. -/
theorem mapValue_muConj {R' : Type*} [CommRing R'] [Algebra ℝ R'] [Algebra ℂ R']
    [IsScalarTower ℝ ℂ R'] (h : R →ₐ[ℂ] R') (z : Rˣ) :
    AlgHom.mapValue (h.restrictScalars ℝ) (muConj R z) =
      muConj R' (Units.map (h : R →* R') z) := by
  apply (complexSplitting R').injective
  rw [complexSplitting_mapValue, complexSplitting_muConj, complexSplitting_muConj, map_one]

/-- **Complex conjugation transports `μ` to `muConj`**: conjugating `μ(z)` in `S(ℂ)` gives
`muConj ℂ (conj z)`. -/
theorem mapValue_conj_mu (z : ℂˣ) :
    AlgHom.mapValue Complex.conjAe.toAlgHom (mu ℂ z) = muConj ℂ (star z) := by
  apply (complexSplitting ℂ).injective
  rw [complexSplitting_conj, complexSplitting_mu, complexSplitting_muConj]
  simp

/-- `Nm ∘ μ = id` on `Rˣ`. -/
@[simp]
theorem norm_mu (z : Rˣ) : norm R (mu R z) = z :=
  Units.ext <| by rw [coe_norm_eq_mul, complexSplitting_mu, Units.val_one, mul_one]

/-- `Nm ∘ muConj = id` on `Rˣ`. -/
@[simp]
theorem norm_muConj (z : Rˣ) : norm R (muConj R z) = z :=
  Units.ext <| by rw [coe_norm_eq_mul, complexSplitting_muConj, Units.val_one, one_mul]

/-- Over a complex algebra `R`, the diagonal factors as `d(r) = μ(r) * muConj(r)`. -/
theorem diagonal_eq_mu_mul_muConj (r : Rˣ) :
    diagonal R r = mu R r * muConj R r := by
  apply (complexSplitting R).injective
  rw [complexSplitting_diagonal, map_mul, complexSplitting_mu, complexSplitting_muConj,
    Prod.mk_mul_mk, mul_one, one_mul]

/-- Over a complex algebra `R`, the weight factors as `w(r) = μ(r⁻¹) * muConj(r⁻¹)`. -/
theorem weight_eq_mu_inv_mul_muConj_inv (r : Rˣ) :
    weight R r = mu R r⁻¹ * muConj R r⁻¹ := by
  rw [weight_eq_inv_diagonal, ← map_inv (diagonal R), diagonal_eq_mu_mul_muConj]

/-- **Scheme-level Hodge cocharacter** `μ : 𝔾_{m,ℂ} → S_ℂ`, as the coordinate bialgebra
homomorphism `baseChangeComplex →ₐc[ℂ] ℂ[T;T⁻¹]` projecting onto the left factor of
`baseChangeComplexBialgEquiv`. -/
noncomputable def muBialgHom : baseChangeComplex →ₐc[ℂ] ℂ[T;T⁻¹] :=
  (Bialgebra.TensorProduct.projectLeft (R := ℂ) (H₁ := ℂ[T;T⁻¹]) (H₂ := ℂ[T;T⁻¹])).comp
    baseChangeComplexBialgEquiv.toBialgHom

/-- **Scheme-level conjugate cocharacter** `muConj : 𝔾_{m,ℂ} → S_ℂ`, as the coordinate bialgebra
homomorphism `baseChangeComplex →ₐc[ℂ] ℂ[T;T⁻¹]` projecting onto the right factor of
`baseChangeComplexBialgEquiv`. -/
noncomputable def muConjBialgHom : baseChangeComplex →ₐc[ℂ] ℂ[T;T⁻¹] :=
  (Bialgebra.TensorProduct.projectRight (R := ℂ) (H₁ := ℂ[T;T⁻¹]) (H₂ := ℂ[T;T⁻¹])).comp
    baseChangeComplexBialgEquiv.toBialgHom

/-- Evaluating `muBialgHom` on the coordinate basis element
`splittingBialgEquiv.symm (MonoidAlgebra.single (.ofAdd (p, q)) r)` yields `C r * T p`. -/
@[simp↓]
theorem muBialgHom_splittingBialgEquiv_symm_single (p q : ℤ) (r : ℂ) :
    muBialgHom (splittingBialgEquiv.symm (MonoidAlgebra.single (.ofAdd (p, q)) r)) =
      LaurentPolynomial.C r * LaurentPolynomial.T p := by
  simpa [muBialgHom, Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap,
    -baseChangeComplexBialgEquiv_splittingBialgEquiv_symm_single] using
    congrArg (Bialgebra.TensorProduct.projectLeft (R := ℂ) (H₁ := ℂ[T;T⁻¹]) (H₂ := ℂ[T;T⁻¹]))
      (baseChangeComplexBialgEquiv_splittingBialgEquiv_symm_single p q r)

/-- Evaluating `muConjBialgHom` on the coordinate basis element
`splittingBialgEquiv.symm (MonoidAlgebra.single (.ofAdd (p, q)) r)` yields `C r * T q`. -/
@[simp↓]
theorem muConjBialgHom_splittingBialgEquiv_symm_single (p q : ℤ) (r : ℂ) :
    muConjBialgHom (splittingBialgEquiv.symm (MonoidAlgebra.single (.ofAdd (p, q)) r)) =
      LaurentPolynomial.C r * LaurentPolynomial.T q := by
  simpa [muConjBialgHom, Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap,
    -baseChangeComplexBialgEquiv_splittingBialgEquiv_symm_single] using
    congrArg (Bialgebra.TensorProduct.projectRight (R := ℂ) (H₁ := ℂ[T;T⁻¹]) (H₂ := ℂ[T;T⁻¹]))
      (baseChangeComplexBialgEquiv_splittingBialgEquiv_symm_single p q r)

/-- **Compatibility of `muBialgHom` with `mu` on points** over every commutative `ℂ`-algebra `R`
with compatible `ℝ`-algebra structure. -/
@[simp↓]
theorem baseChangeComplexPointsMulEquiv_mapDomain_muBialgHom
    (g : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] R)) :
    baseChangeComplexPointsMulEquiv R (BialgHom.mapDomain muBialgHom g) =
      mu R (MultiplicativeGroup.pointsMulEquiv g) := by
  rw [muBialgHom, BialgHom.mapDomain_comp, MonoidHom.comp_apply, BialgHom.mapDomain_apply _ g,
    AffineGroup.Product.mapDomain_projectLeft, mapDomain_baseChangeComplexBialgEquiv]
  apply (complexSplitting R).injective
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, complexSplitting_mu, map_one]

/-- **Compatibility of `muConjBialgHom` with `muConj` on points** over every commutative
`ℂ`-algebra `R` with compatible `ℝ`-algebra structure. -/
@[simp↓]
theorem baseChangeComplexPointsMulEquiv_mapDomain_muConjBialgHom
    (g : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] R)) :
    baseChangeComplexPointsMulEquiv R (BialgHom.mapDomain muConjBialgHom g) =
      muConj R (MultiplicativeGroup.pointsMulEquiv g) := by
  rw [muConjBialgHom, BialgHom.mapDomain_comp, MonoidHom.comp_apply, BialgHom.mapDomain_apply _ g,
    AffineGroup.Product.mapDomain_projectRight, mapDomain_baseChangeComplexBialgEquiv]
  apply (complexSplitting R).injective
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, complexSplitting_muConj, map_one]

/-- **Non-example: `μ` does not lift to real points**: no homomorphism `ℝˣ →* S(ℝ)` agrees with
`μ` on real units after mapping its values from `S(ℝ)` into `S(ℂ)`. -/
theorem not_exists_realPoints_lift_mu :
    ¬ ∃ c : ℝˣ →* WithConv (S →ₐ[ℝ] ℝ),
      ∀ r : ℝˣ, AlgHom.mapValue (Algebra.ofId ℝ ℂ) (c r) =
        mu ℂ (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) r) := by
  rintro ⟨c, hc⟩
  apply mu_neg_one_notMem_range_mapValue
  refine ⟨c (-1), ?_⟩
  rw [hc (-1)]
  congr 1
  ext
  simp

/-- **Non-example: `μ` is not defined over `ℝ`**: no coordinate bialgebra homomorphism
`S →ₐc[ℝ] ℝ[T;T⁻¹]` induces `μ` on real-scalar points. -/
theorem not_exists_bialgHom_inducing_mu_on_realPoints :
    ¬ ∃ φ : S →ₐc[ℝ] ℝ[T;T⁻¹],
      ∀ r : ℝˣ,
        AlgHom.mapValue (Algebra.ofId ℝ ℂ)
            (BialgHom.mapDomain φ (MultiplicativeGroup.pointsMulEquiv.symm r)) =
          mu ℂ (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) r) := by
  rintro ⟨φ, hφ⟩
  exact not_exists_realPoints_lift_mu ⟨(BialgHom.mapDomain φ).comp
    (MultiplicativeGroup.pointsMulEquiv (R := ℝ) (A := ℝ)).symm.toMonoidHom, hφ⟩

/-- **Non-example: `muBialgHom` does not descend to `ℝ`**: no coordinate bialgebra homomorphism
`φ : S →ₐc[ℝ] ℝ[T;T⁻¹]` has scalar extension equal to `muBialgHom` under the Laurent base-change
identification `AddMonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ`. -/
theorem not_exists_bialgHom_eq_muBialgHom :
    ¬ ∃ φ : S →ₐc[ℝ] ℝ[T;T⁻¹],
      (AddMonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ (G := ℤ)).toBialgHom.comp
        (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) φ) = muBialgHom := by
  rintro ⟨φ, hφ⟩
  refine not_exists_bialgHom_inducing_mu_on_realPoints ⟨φ, fun r ↦ ?_⟩
  let x : WithConv (ℝ[T;T⁻¹] →ₐ[ℝ] ℝ) := MultiplicativeGroup.pointsMulEquiv.symm r
  let g : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] ℂ) :=
    MultiplicativeGroup.pointsMulEquiv.symm (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) r)
  have hg :
      BialgHom.mapDomain (AddMonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ (G := ℤ)).toBialgHom g =
        AlgHom.pointsBaseChange ℂ x := by
    ext1
    refine Algebra.TensorProduct.ext' fun s p ↦ ?_
    simp only [BialgHom.mapDomain_apply_apply, BialgEquiv.toBialgHom_eq_coe,
      BialgEquiv.coe_toBialgHom, AddMonoidAlgebra.scalarTensorBialgEquiv_tmul,
      AlgHom.ofConv_pointsBaseChange, AlgHom.sectionBaseChange_tmul]
    rw [map_smul, smul_eq_mul]
    congr 1
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | single n a =>
      rw [AddMonoidAlgebra.mapAlgHom_single, Algebra.ofId_apply,
        LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T, map_mul, map_mul,
        map_mul, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes,
        LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
      simp [g, x]
  have hpt := congrArg (fun ψ ↦ baseChangeComplexPointsMulEquiv ℂ (BialgHom.mapDomain ψ g)) hφ
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, hg, BialgHom.mapDomain_pointsBaseChange,
    baseChangeComplexPointsMulEquiv_mapDomain_muBialgHom, AlgHom.pointsBaseChange_def,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← baseChangeComplexPointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply] at hpt
  simpa [x, g] using hpt

end Cocharacters

/-! ### Additional character properties and algebraic character lattice over `ℂ` -/

section Characters

variable (R : Type*) [CommRing R] [Algebra ℝ R] [Algebra ℂ R] [IsScalarTower ℝ ℂ R]

/-- Pairing `characterGroup R (.ofAdd (p, q))` with `muConj R` extracts the second exponent `q`. -/
theorem characterGroup_muConj (p q : ℤ) (z : Rˣ) :
    characterGroup R (.ofAdd (p, q)) (muConj R z) = z ^ q := by
  rw [characterGroup_apply, complexSplitting_muConj, one_zpow, one_mul]

/-- **On real points, the character `(1, 1)` equals the norm `Nm : S(ℝ) →* ℝˣ` embedded into
`ℂˣ`.** -/
theorem characterGroup_norm_real (f : WithConv (S →ₐ[ℝ] ℝ)) :
    characterGroup ℂ (.ofAdd (1, 1)) (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f) =
      Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) (norm ℝ f) := by
  rw [← norm_eq_characterGroup, norm_mapValue]
  exact Units.ext (by simp)

/-! ### Identification of the algebraic character lattice over `ℂ` with `ℤ × ℤ` -/

/-- **Algebraic character lattice of `S_ℂ`**: the multiplicative group of group-like elements of
`baseChangeComplex`, written additively, is isomorphic to `ℤ × ℤ`, derived from the canonical
splitting `splittingBialgEquiv`. -/
noncomputable def characterLatticeEquiv :
    Additive (_root_.GroupLike ℂ baseChangeComplex) ≃+ ℤ × ℤ :=
  (MulEquiv.toAdditive
    (splittingBialgEquiv.mapGroupLike.trans
      (TauCeti.MonoidAlgebra.groupLikeEquiv (R := ℂ)
        (H := Multiplicative (ℤ × ℤ))))).trans
    (AddEquiv.additiveMultiplicative (ℤ × ℤ))

/-- Coordinate formula for the inverse of `characterLatticeEquiv`: the group-like element
corresponding to `pq : ℤ × ℤ` is `splittingBialgEquiv.symm (single (.ofAdd pq) 1)`. -/
@[simp]
theorem val_toMul_characterLatticeEquiv_symm (pq : ℤ × ℤ) :
    ((characterLatticeEquiv.symm pq).toMul : baseChangeComplex) =
      splittingBialgEquiv.symm (_root_.MonoidAlgebra.single (Multiplicative.ofAdd pq) 1) := by
  simp only [characterLatticeEquiv, AddEquiv.symm_trans_apply,
    MulEquiv.toAdditive_apply_symm_apply, MulEquiv.symm_trans_apply,
    BialgEquiv.mapGroupLike_symm, BialgEquiv.val_mapGroupLike,
    TauCeti.MonoidAlgebra.val_groupLikeEquiv_symm, AddEquiv.additiveMultiplicative_symm_apply,
    toMul_ofMul]

/-- **Evaluation of the algebraic character lattice on base-changed points**: evaluating a
base-changed `R`-point `g` of `S_ℂ` at the group-like element corresponding to `pq : ℤ × ℤ` under
`characterLatticeEquiv.symm` equals the value of `characterGroup R (.ofAdd pq)` at the
corresponding point `baseChangeComplexPointsMulEquiv R g : S(R)`, coerced from `Rˣ` to `R`. -/
@[simp↓]
theorem ofConv_characterLatticeEquiv_symm (pq : ℤ × ℤ)
    (g : WithConv (baseChangeComplex →ₐ[ℂ] R)) :
    g.ofConv ((characterLatticeEquiv.symm pq).toMul : baseChangeComplex) =
      (characterGroup R (.ofAdd pq) (baseChangeComplexPointsMulEquiv R g) : R) := by
  rw [val_toMul_characterLatticeEquiv_symm, ofConv_splittingBialgEquiv_symm_single]

/-- **Galois equivariance of the algebraic character lattice**: the action of complex conjugation
`Complex.conjAe` on `Additive (GroupLike ℂ baseChangeComplex)` corresponds under
`characterLatticeEquiv` to swapping the two coordinates `(p, q) ↦ (q, p)`. -/
@[simp]
theorem characterLatticeEquiv_conjAe_smul
    (x : Additive (_root_.GroupLike ℂ baseChangeComplex)) :
    characterLatticeEquiv (Complex.conjAe • x) = (characterLatticeEquiv x).swap := by
  obtain ⟨⟨p, q⟩, hx⟩ : ∃ pq, x = characterLatticeEquiv.symm pq :=
    ⟨characterLatticeEquiv x, (characterLatticeEquiv.symm_apply_apply x).symm⟩
  subst hx
  refine characterLatticeEquiv.symm.injective ?_
  rw [characterLatticeEquiv.symm_apply_apply, characterLatticeEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  apply _root_.GroupLike.val_injective
  refine EquivLike.injective splittingBialgEquiv ?_
  rw [Additive.toMul_smul, TauCeti.ScalarAut.val_smul,
    ← TauCeti.ScalarAut.tensorProductMap_eq_smul, splittingBialgEquiv_map_conj,
    val_toMul_characterLatticeEquiv_symm, val_toMul_characterLatticeEquiv_symm,
    BialgEquiv.apply_symm_apply, BialgEquiv.apply_symm_apply, conjSwap_single, map_one,
    Prod.swap_prod_mk]

end Characters

end TauCeti.DeligneTorus
