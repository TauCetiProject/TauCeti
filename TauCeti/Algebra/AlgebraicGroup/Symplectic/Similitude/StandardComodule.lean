/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.DiagonalTorus
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.MultiplierKernel

/-!
# The standard representation of `GSp₂ₘ`

The standard representation `V` of the symplectic similitude group scheme `GSp₂ₘ` is obtained by
corestricting the standard `O(GL₂ₘ)`-comodule along the coordinate morphism

```text
O(GL₂ₘ) ⟶ O(GSp₂ₘ)
```

of the matrix projection `GSp₂ₘ → GL₂ₘ`, `(h, r) ↦ h`. Its coaction sends the `j`-th standard
basis vector to `∑ᵢ eᵢ ⊗ x_{ij}`, the `j`-th column of the generic matrix, and a similitude
`(h, r)` acts on `A^(2m)` by multiplication with `h`. This is the representation whose tensor
powers and primitive exterior powers carry the representation theory of `GSp₂ₘ`, and whose
torus weights are the letters `zᵢ` and `t/zᵢ` of the character algebra.

For `m ≠ 0` the multiplier of a similitude is determined by its matrix, so the matrix projection
is a closed immersion and `V` is faithful. Restricted to `Sp₂ₘ`, the kernel of the multiplier,
`V` is the standard representation of `Sp₂ₘ`; since that is simple over a field in positive
rank, so is `V`.

## Main declarations

* `TauCeti.SymplecticSimilitude.standardComodule`: the standard `O(GSp₂ₘ)`-comodule on `R^(2m)`,
  with coaction `TauCeti.SymplecticSimilitude.standardComodule_coact` and
  `TauCeti.SymplecticSimilitude.standardComodule_coact_single`.
* `TauCeti.SymplecticSimilitude.piScalarRight_comp_endOfPoint` and
  `TauCeti.SymplecticSimilitude.basePointsRepresentation_eq_mulVec`: a point `(h, r)` acts by `h`;
  hence `TauCeti.SymplecticSimilitude.mulVec_mem`: subcomodules are stable under similitudes.
* `TauCeti.SymplecticSimilitude.inl_comp_coordinateMap_surjective` and
  `TauCeti.SymplecticSimilitude.isFaithful_standardComodule`: for `m ≠ 0` the matrix projection
  is a closed immersion and the standard comodule is faithful.
* `TauCeti.SymplecticSimilitude.corestrict_standardComodule_diagonalTorusCoordinateMap_eq_ofWeights`:
  on the diagonal torus the standard basis vectors have the weights `eᵢ` and `e_t - eᵢ`.
* `TauCeti.SymplecticSimilitude.corestrict_standardComodule_kernelInclusionCoordinateMap`: the
  restriction to `Sp₂ₘ` is the standard comodule of `Sp₂ₘ`.
* `TauCeti.SymplecticSimilitude.instIsSimpleOrderSubcomodule`: over a field and for `m ≠ 0`, the
  standard comodule is simple.

## References

* H. Yu, *Number of irreducible ℓ-adic local systems on a curve*, arXiv:1807.04659v5, §7.1 and
  Remark 7.1.1, for the standard representation of `GSp₂g` and its torus weights.
* J. S. Milne, *Algebraic Groups* (2017), §4.a, for representations as comodules.
* `TauCeti.Algebra.AlgebraicGroup.Symplectic.StandardComodule`, for the parallel construction for
  `Sp₂ₘ`.
-/

public section

open CategoryTheory WithConv
open scoped Matrix TensorProduct LaurentPolynomial
open TauCeti.ConstantFormSimilitude (inl coordinateMap matrixCoord)

namespace TauCeti.SymplecticSimilitude

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

/-- The standard right comodule of the coordinate Hopf algebra of `GSp₂ₘ` on `R^(2m)`: the
standard `O(GL₂ₘ)`-comodule corestricted along the matrix projection `GSp₂ₘ → GL₂ₘ`. -/
@[instance_reducible]
noncomputable def standardComodule :
    Comodule R (coordinateHopfAlgebra R m) (Fin (m + m) → R) :=
  GeneralLinear.corestrictStandardComodule R (m + m)
    (inl R (m + m) ≫ coordinateMap R (m + m) (JFin m R)).hom

attribute [local instance] standardComodule

/-- The standard coaction of `GSp₂ₘ` is the standard coaction of `GL₂ₘ` followed by the
coordinate morphism of the matrix projection. -/
-- Not `@[simp]`: it would fail `simpNF`, since `Comodule.corestrict_coact` already rewrites the
-- left-hand side.
theorem standardComodule_coact :
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R m) (M := Fin (m + m) → R) =
      TensorProduct.map LinearMap.id
          (inl R (m + m) ≫ coordinateMap R (m + m) (JFin m R)).hom.toLinearMap ∘ₗ
        GeneralLinear.standardCoact R (m + m) := by
  let _ := GeneralLinear.standardComodule R (m + m)
  rw [standardComodule, GeneralLinear.corestrictStandardComodule, Comodule.corestrict_coact,
    ← GeneralLinear.standardComodule_coact]
  exact LinearMap.ext fun v ↦ Comodule.corestrictCoact_apply _ v

/-- The standard coaction sends the `j`-th basis vector to the `j`-th column of the generic
matrix `X`: `δ(e_j) = ∑ᵢ eᵢ ⊗ x_{ij}`. -/
theorem standardComodule_coact_single (j : Fin (m + m)) :
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R m) (Pi.single j (1 : R)) =
      ∑ i, (Pi.single i (1 : R) : Fin (m + m) → R) ⊗ₜ[R]
        (coordinateMap R (m + m) (JFin m R)).hom (matrixCoord R (m + m) i j) := by
  let _ := GeneralLinear.standardComodule R (m + m)
  rw [standardComodule_coact, LinearMap.comp_apply, GeneralLinear.standardCoact_apply_basisFun,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply, ConstantFormSimilitude.matrixCoord_def,
    Matrix.map_apply, GeneralLinear.genericMatrix_apply]
  simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_toCoalgHom, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.comp_toLinearMap, LinearMap.coe_comp, LinearMap.coe_ofClass, BialgHom.coe_toCoalgHom,
    Function.comp_apply]

section PointAction

variable {R m} {A : Type*} [CommRing A] [Algebra R A]

/-- The point of `GL₂ₘ` obtained from a point of `GSp₂ₘ` by the matrix projection is its matrix. -/
private theorem pointToGeneralLinear_comp
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A)) :
    GeneralLinear.pointToGeneralLinear (m + m) (toConv (g.ofConv.comp
        ((inl R (m + m) ≫ coordinateMap R (m + m) (JFin m R)).hom :
          GeneralLinear.coordinateHopfAlgebra R (m + m) →ₐ[R] coordinateHopfAlgebra R m))) =
      (pointsMulEquiv R m A g : GL (Fin (m + m)) A × Aˣ).1 := by
  rw [← ConstantFormSimilitude.pointsMulEquiv_matrixProjection R (m + m) (JFin m R)
    (CommAlgCat.of R A) g, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    GeneralLinear.pointsMulEquiv_apply]

/-- Under the canonical scalar-extension identification `A ⊗[R] R^(2m) ≃ A^(2m)`, a point
`(h, r)` of `GSp₂ₘ` acts on the standard comodule by multiplication with `h`. -/
theorem piScalarRight_comp_endOfPoint
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A)) :
    (TensorProduct.piScalarRight R A A (Fin (m + m))).toLinearMap.comp
        (Comodule.endOfPoint (Fin (m + m) → R) g.ofConv) =
      (Matrix.GeneralLinearGroup.toLin (pointsMulEquiv R m A g : GL (Fin (m + m)) A × Aˣ).1 :
          (Fin (m + m) → A) →ₗ[A] Fin (m + m) → A).comp
        (TensorProduct.piScalarRight R A A (Fin (m + m))).toLinearMap := by
  rw [← pointToGeneralLinear_comp]
  exact GeneralLinear.piScalarRight_comp_endOfPoint_corestrictStandardComodule R (m + m) _ _

end PointAction

-- `@[simp]` would fail `simpNF`: the left-hand side already simplifies via
-- `basePointsRepresentation_corestrict` and the general-linear action formula.
/-- A base-valued point `(h, r)` of `GSp₂ₘ` acts on the standard comodule by `h`. -/
theorem basePointsRepresentation_eq_mulVec
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R R))
    (v : Fin (m + m) → R) :
    Comodule.basePointsRepresentation (R := R) (H := coordinateHopfAlgebra R m)
        (Fin (m + m) → R) g v =
      ((pointsMulEquiv R m R g : GL (Fin (m + m)) R × Rˣ).1 :
        Matrix (Fin (m + m)) (Fin (m + m)) R) *ᵥ v := by
  let _ := GeneralLinear.standardComodule R (m + m)
  rw [standardComodule, GeneralLinear.corestrictStandardComodule,
    Comodule.basePointsRepresentation_corestrict, GeneralLinear.basePointsRepresentation_eq_mulVec,
    BialgHom.mapDomain_apply, pointToGeneralLinear_comp]

/-- **A subcomodule of the standard comodule of `GSp₂ₘ` is stable under every similitude.** -/
theorem mulVec_mem (N : Subcomodule R (coordinateHopfAlgebra R m) (Fin (m + m) → R))
    (p : pointsSubgroup R m R) {w : Fin (m + m) → R} (hw : w ∈ N) :
    ((p : GL (Fin (m + m)) R × Rˣ).1 : Matrix (Fin (m + m)) (Fin (m + m)) R) *ᵥ w ∈ N := by
  have h := Comodule.basePointsRepresentation_mem N ((pointsMulEquiv R m R).symm p) hw
  rwa [basePointsRepresentation_eq_mulVec, MulEquiv.apply_symm_apply] at h

/-- For `m ≠ 0`, every function of the multiplier, in particular the multiplier coordinate `r`
and its inverse, is a function of the matrix of a similitude `(h, r)`: `r` is the entry
`(h Jₘ hᵀ)_{m, 0}` of `r Jₘ`, and `r⁻¹` is the antipode of `r`. -/
private theorem coordinateMap_inr_mem_range (hm : m ≠ 0) (p : R[T;T⁻¹]) :
    (coordinateMap R (m + m) (JFin m R)).hom ((ConstantFormSimilitude.inr R (m + m)).hom p) ∈
      ((inl R (m + m) ≫ coordinateMap R (m + m) (JFin m R)).hom :
        GeneralLinear.coordinateHopfAlgebra R (m + m) →ₐ[R] coordinateHopfAlgebra R m).range := by
  let F := (inl R (m + m) ≫ coordinateMap R (m + m) (JFin m R)).hom
  let Q := (coordinateMap R (m + m) (JFin m R)).hom
  have hF (x : GeneralLinear.coordinateHopfAlgebra R (m + m)) :
      F x = Q ((inl R (m + m)).hom x) := by
    simp only [F, Q, CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hJ : JFin m R (i.addNat m) (Fin.castAdd m i) = 1 := by
    have h := congrArg (fun M => M (Sum.inr i) (Sum.inl i)) (JFin_submatrix m (R := R))
    simpa [Matrix.submatrix_apply, Fin.natAdd_eq_addNat, Matrix.J] using h
  -- The multiplier coordinate is the entry `(X Jₘ Xᵀ)_{m, 0}`.
  obtain ⟨y, hy⟩ : ∃ y, F y = Q (ConstantFormSimilitude.multiplierCoord R (m + m)) := by
    refine ⟨(GeneralLinear.genericMatrix R (m + m) *
      (JFin m R).map (algebraMap R (GeneralLinear.coordinateHopfAlgebra R (m + m))) *
        (GeneralLinear.genericMatrix R (m + m))ᵀ) (i.addNat m) (Fin.castAdd m i), ?_⟩
    have h := ConstantFormSimilitude.coordinateMap_inl_genericMatrix_mul_mul_transpose_apply R
      (m + m) (JFin m R) (i.addNat m) (Fin.castAdd m i)
    rw [hJ, map_one, _root_.mul_one] at h
    rw [hF]
    exact h
  rw [ConstantFormSimilitude.multiplierCoord_def] at hy
  -- Its inverse is its antipode.
  have hy' : F (HopfAlgebra.antipode R y) =
      Q ((ConstantFormSimilitude.inr R (m + m)).hom (LaurentPolynomial.T (-1))) := by
    rw [BialgHomClass.map_antipode, hy, ← BialgHomClass.map_antipode,
      ← BialgHomClass.map_antipode, LaurentPolynomial.antipode_T]
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact add_mem hp hp'
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul]
    refine Subalgebra.smul_mem _ ?_ a
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · refine ⟨y ^ n, ?_⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, BialgHom.coe_toAlgHom]
      rw [hy, ← map_pow, ← map_pow, LaurentPolynomial.T_pow, mul_one]
    · refine ⟨HopfAlgebra.antipode R y ^ n, ?_⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, BialgHom.coe_toAlgHom]
      rw [hy', ← map_pow, ← map_pow, LaurentPolynomial.T_pow, mul_neg_one]

/-- **The matrix projection `GSp₂ₘ → GL₂ₘ` is a closed immersion** for `m ≠ 0`: its coordinate
morphism `O(GL₂ₘ) → O(GSp₂ₘ)` is surjective, because the multiplier of a similitude `(h, r)` is
determined by `h`. For `m = 0` and nontrivial `R` it fails: `O(GL₀) = R`, whereas
`O(GSp₀) = R[T, T⁻¹]`. -/
theorem inl_comp_coordinateMap_surjective (hm : m ≠ 0) :
    Function.Surjective (inl R (m + m) ≫ coordinateMap R (m + m) (JFin m R)).hom := by
  let f : GeneralLinear.coordinateHopfAlgebra R (m + m) →ₐ[R] coordinateHopfAlgebra R m :=
    (inl R (m + m) ≫ coordinateMap R (m + m) (JFin m R)).hom
  let q : ConstantFormSimilitude.ambientHopfAlgebra R (m + m) →ₐ[R] coordinateHopfAlgebra R m :=
    (coordinateMap R (m + m) (JFin m R)).hom
  refine (AlgHom.range_eq_top f).mp (eq_top_iff.mpr fun z _ ↦ ?_)
  have hq : Function.Surjective q := by
    simp only [q, BialgHom.coe_toAlgHom]
    rw [ConstantFormSimilitude.coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  obtain ⟨w, rfl⟩ := hq z
  -- `O(GL₂ₘ × 𝔾_m)` is generated by its two factors, and both land in the range.
  have hle : ((inl R (m + m)).hom.toAlgHom.range ⊔
      (ConstantFormSimilitude.inr R (m + m)).hom.toAlgHom.range).map q ≤ f.range := by
    rw [Algebra.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      simp only [f, q, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, BialgHom.coe_toAlgHom,
        CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
    · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact coordinateMap_inr_mem_range R m hm p
  exact hle ⟨w, by rw [ConstantFormSimilitude.range_inl_sup_range_inr]; trivial, rfl⟩

/-- **The standard comodule of `GSp₂ₘ` is faithful** for `m ≠ 0`. For `m = 0` it is the zero
module, which over a nontrivial ring is not faithful for `GSp₀ = 𝔾_m`. -/
theorem isFaithful_standardComodule (hm : m ≠ 0) :
    Comodule.IsFaithful (k := R) (H := coordinateHopfAlgebra R m) (V := Fin (m + m) → R) :=
  GeneralLinear.isFaithful_corestrictStandardComodule R (m + m) _
    (inl_comp_coordinateMap_surjective R m hm)

/-- **The weights of the standard representation of `GSp₂ₘ`**: restricted to the diagonal torus,
the standard comodule is diagonal in the standard basis, and the basis vectors of the `i`-th
hyperbolic pair have the weights `eᵢ` and `e_t - eᵢ`, that is, the torus acts on them by `zᵢ`
and `t/zᵢ`. -/
theorem corestrict_standardComodule_diagonalTorusCoordinateMap_eq_ofWeights :
    Comodule.Corestrict (diagonalTorusCoordinateMap R m).hom.toCoalgHom =
      Comodule.ofWeights (Pi.basisFun R (Fin (m + m)))
        (fun k ↦ Multiplicative.ofAdd (letterWeight (finSumFinEquiv.symm k))) := by
  refine Comodule.ext ((Pi.basisFun R (Fin (m + m))).ext fun j ↦ ?_)
  rw [Comodule.ofWeights_coact_basis, Comodule.corestrict_coact_apply, Pi.basisFun_apply,
    standardComodule_coact_single, map_sum, Finset.sum_eq_single j]
  · rw [TensorProduct.map_tmul, LinearMap.id_apply]
    have h := congrFun (congrFun (diagonalTorusCoordinateMap_matrixCoord (R := R) (g := m)) j) j
    rw [Matrix.map_apply, Matrix.diagonal_apply_eq] at h
    exact congrArg _ h
  · intro i _ hij
    rw [TensorProduct.map_tmul]
    have h := congrFun (congrFun (diagonalTorusCoordinateMap_matrixCoord (R := R) (g := m)) i) j
    rw [Matrix.map_apply, Matrix.diagonal_apply_ne _ hij] at h
    exact (congrArg _ h).trans (TensorProduct.tmul_zero _ _)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Restricted to `Sp₂ₘ ⊆ GSp₂ₘ`, the standard comodule of `GSp₂ₘ` is that of `Sp₂ₘ`.** -/
theorem corestrict_standardComodule_kernelInclusionCoordinateMap :
    Comodule.Corestrict
        (ConstantFormSimilitude.kernelInclusionCoordinateMap R (m + m) (JFin m R)).hom.toCoalgHom =
      Symplectic.standardComodule R m := by
  let _ := GeneralLinear.standardComodule R (m + m)
  rw [Symplectic.standardComodule_eq_corestrict]
  refine Comodule.ext ?_
  rw [Comodule.corestrict_coact, Comodule.corestrict_coact, standardComodule,
    GeneralLinear.corestrictStandardComodule, ← Comodule.corestrictCoact_comp,
    ← BialgHom.comp_toCoalgHom, ← CommHopfAlgCat.hom_comp, Category.assoc,
    ConstantFormSimilitude.inl_comp_coordinateMap_comp_kernelInclusionCoordinateMap]

section Simple

variable (k : Type u) [Field k] (m : ℕ) [NeZero m]

/-- **The standard comodule of `GSp₂ₘ` over a field is simple** when `m` is positive: already its
restriction to `Sp₂ₘ` is simple. -/
instance instIsSimpleOrderSubcomodule :
    IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k m) (Fin (m + m) → k)) := by
  let _ := Symplectic.standardComodule k m
  let q := (ConstantFormSimilitude.kernelInclusionCoordinateMap k (m + m) (JFin m k)).hom
  have hcoact (v : Fin (m + m) → k) :
      Comodule.coact (R := k) (C := Symplectic.coordinateHopfAlgebra k m) v =
        TensorProduct.map LinearMap.id q.toLinearMap
          (Comodule.coact (R := k) (C := coordinateHopfAlgebra k m) v) := by
    rw [← Comodule.corestrict_coact_apply q.toCoalgHom]
    exact congrArg (fun c ↦ c.coact v)
      (corestrict_standardComodule_kernelInclusionCoordinateMap k m).symm
  have : Nonempty (Fin (m + m)) := ⟨⟨0, by have := NeZero.pos m; omega⟩⟩
  have : Nontrivial (Subcomodule k (coordinateHopfAlgebra k m) (Fin (m + m) → k)) :=
    Subcomodule.nontrivial_iff.2 inferInstance
  refine { eq_bot_or_eq_top := fun N ↦ ?_ }
  -- A subcomodule for `GSp₂ₘ` is a subcomodule for `Sp₂ₘ`.
  let N' : Subcomodule k (Symplectic.coordinateHopfAlgebra k m) (Fin (m + m) → k) :=
    Subcomodule.ofSubmodule N.carrier fun v hv ↦ by
      obtain ⟨t, ht⟩ := N.coact_mem hv
      refine ⟨TensorProduct.map LinearMap.id q.toLinearMap t, ?_⟩
      rw [hcoact, ← ht]
      simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  have hN' : N'.toSubmodule = N.toSubmodule := by
    rw [Subcomodule.toSubmodule_carrier, Subcomodule.ofSubmodule_carrier,
      Subcomodule.toSubmodule_carrier]
  rcases eq_bot_or_eq_top N' with h | h
  · exact Or.inl (Subcomodule.toSubmodule_eq_bot.1 (hN' ▸ Subcomodule.toSubmodule_eq_bot.2 h))
  · exact Or.inr (Subcomodule.toSubmodule_eq_top.1 (hN' ▸ Subcomodule.toSubmodule_eq_top.2 h))

end Simple

end TauCeti.SymplecticSimilitude
