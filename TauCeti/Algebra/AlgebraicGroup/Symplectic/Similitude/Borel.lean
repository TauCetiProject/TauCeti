/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.DiagonalTorus
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ShortExact
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.Borel
import TauCeti.Algebra.Polynomial.Laurent.Smooth

/-!
# The Borel subgroup of `GSp₂ₘ`

Over a commutative ring `R`, let `B ⊆ GSp₂ₘ` be the closed subgroup of the similitudes `(h, r)`
whose matrix `h` is upper triangular in the order `e₁, …, eₘ, fₘ, …, f₁` of the standard symplectic
basis, that is, preserves the standard complete isotropic flag. It contains the diagonal torus, and
its intersection with `Sp₂ₘ` is the Borel subgroup `B ∩ Sp₂ₘ` of `TauCeti.Symplectic.IsotropicFlag`.
This file proves that `B` is a Borel subgroup of `GSp₂ₘ` over every commutative ring
(`TauCeti.HopfIdeal.IsBorelOver`): it is smooth over `R`, and on every geometric fibre it is maximal
among the smooth connected solvable closed subgroups.

Everything is reduced to the case of `Sp₂ₘ` by the morphism of schemes
`GSp₂ₘ → Sp₂ₘ`, `(h, r) ↦ h μ(r)⁻¹`, for the section `r ↦ (μ(r), r)` of the multiplier with
`μ(r) = diag(1, r)`. The section has values in `B`.

* A similitude `(h, r)` lies in `B` exactly when `h μ(r)⁻¹` lies in `B ∩ Sp₂ₘ`, so that
  `B ≅ 𝔾_m × (B ∩ Sp₂ₘ)` as schemes. This gives smoothness and connectedness.
* If a closed subgroup `H` of `GSp₂ₘ` contains `B`, then it contains the section, and the morphism
  above is a retraction of `H` onto `H ∩ Sp₂ₘ`. So `H ∩ Sp₂ₘ` is reduced and connected when `H` is.
  When `H` is also solvable, `H ∩ Sp₂ₘ` is `B ∩ Sp₂ₘ` by the maximality of the latter in `Sp₂ₘ`,
  and `H = B`.

## Main declarations

* `TauCeti.SymplecticSimilitude.borelHopfIdeal`: the Hopf ideal of `B`, with its points in
  `TauCeti.SymplecticSimilitude.mem_quotientPointsSubgroup_borelHopfIdeal_iff`.
* `TauCeti.SymplecticSimilitude.borelHopfIdeal_map_kernelInclusionCoordinateMap`: `B ∩ Sp₂ₘ` is the
  stabilizer in `Sp₂ₘ` of the standard complete isotropic flag.
* `TauCeti.SymplecticSimilitude.diagonalTorusCoordinateMap_apply_eq_zero_of_mem_borelHopfIdeal`: `B`
  contains the diagonal torus.
* `TauCeti.SymplecticSimilitude.borelTensorAlgEquiv`: `B ≅ 𝔾_m × (B ∩ Sp₂ₘ)` as schemes.
* `TauCeti.SymplecticSimilitude.map_baseChangeHopfIdeal_borelHopfIdeal`: `B` commutes with base
  change.
* `TauCeti.SymplecticSimilitude.isBorelOver_borelHopfIdeal`: `B` is a Borel subgroup of `GSp₂ₘ` over
  every commutative ring, and `TauCeti.SymplecticSimilitude.isBorel_borelHopfIdeal` over every
  field.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §5.2, for Borel subgroups over a base.
* J. S. Milne, *Algebraic Groups* (2017), §17.a and §24.6.
-/

public section

open CategoryTheory Matrix WithConv TensorProduct
open scoped LaurentPolynomial
open TauCeti.ConstantFormSimilitude (kernelInclusionCoordinateMap)
open TauCeti.GLSymplecticFin.IsotropicFlag (flagOrder)
open TauCeti.GSp (siegelCocharacterFin)

namespace TauCeti.SymplecticSimilitude

universe u w

/-! ### Multiplication by the section of the multiplier -/

section Section

variable {m : ℕ} {A : Type*} [CommRing A]

/-- The matrix `μ(r)` is diagonal with units on the diagonal. -/
private theorem exists_coe_siegelCocharacterFin_eq_diagonal (r : Aˣ) :
    ∃ d : Fin (m + m) → Aˣ,
      (siegelCocharacterFin m r : Matrix (Fin (m + m)) (Fin (m + m)) A) =
        diagonal fun k ↦ (d k : A) := by
  refine ⟨fun k ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ r) (finSumFinEquiv.symm k), ?_⟩
  rw [GSp.coe_siegelCocharacterFin, smul_one_eq_diagonal, ← diagonal_one, fromBlocks_diagonal,
    submatrix_diagonal_equiv]
  congr 1
  funext k
  rcases h : finSumFinEquiv.symm k with i | i <;> simp [h]

/-- Multiplying a matrix by `μ(r)` on the right does not change which entries vanish. -/
private theorem mul_siegelCocharacterFin_apply_eq_zero_iff
    (M : Matrix (Fin (m + m)) (Fin (m + m)) A) (r : Aˣ) (i j : Fin (m + m)) :
    (M * (siegelCocharacterFin m r : Matrix (Fin (m + m)) (Fin (m + m)) A)) i j = 0 ↔
      M i j = 0 := by
  obtain ⟨d, hd⟩ := exists_coe_siegelCocharacterFin_eq_diagonal (m := m) r
  rw [hd, mul_diagonal, Units.mul_left_eq_zero]

end Section

/-! ### The Borel subgroup and its points -/

section Definition

variable (R : Type u) [CommRing R] (m : ℕ)

/-- **The Borel subgroup of `GSp₂ₘ`**, as a Hopf ideal: the similitudes `(h, r)` whose matrix `h`
preserves the standard complete isotropic flag. -/
noncomputable def borelHopfIdeal : HopfIdeal R (coordinateHopfAlgebra R m) :=
  (GeneralLinear.weightParabolicDefiningHopfIdeal R (Symplectic.IsotropicFlag.weights m)).map
    (ConstantFormSimilitude.inl R (m + m) ≫
      ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom

/-- The Hopf ideal `borelHopfIdeal` is generated by the entries of the matrix of the similitude
below the diagonal in flag order. -/
theorem borelHopfIdeal_def :
    borelHopfIdeal R m =
      (GeneralLinear.weightParabolicDefiningHopfIdeal R (Symplectic.IsotropicFlag.weights m)).map
        (ConstantFormSimilitude.inl R (m + m) ≫
          ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom :=
  (rfl)

variable {R m} {A : Type w} [CommRing A] [Algebra R A]

/-- **The points of the Borel subgroup of `GSp₂ₘ`** are the similitudes `(h, r)` such that the
entries of `h` below the diagonal in flag order vanish. -/
@[simp↓]
theorem mem_quotientPointsSubgroup_borelHopfIdeal_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R m) (borelHopfIdeal R m)
        (CommAlgCat.of R A) ↔
      ∀ i j, flagOrder m j < flagOrder m i →
        ((pointsMulEquiv R m A p : GL (Fin (m + m)) A × Aˣ).1 :
          Matrix (Fin (m + m)) (Fin (m + m)) A) i j = 0 := by
  rw [borelHopfIdeal, CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff,
    GeneralLinear.mem_weightParabolicDefiningPointsSubgroup_iff_blockTriangular,
    ConstantFormSimilitude.pointsMulEquiv_matrixProjection R (m + m) (JFin m R)
      (CommAlgCat.of R A) p]
  simp only [Matrix.BlockTriangular, Function.comp_apply, OrderDual.toDual_lt_toDual,
    Symplectic.IsotropicFlag.weights_lt_weights_iff]

/-- The section `r ↦ (μ(r), r)` of the multiplier has values in the Borel subgroup. -/
theorem siegelCocharacterPoints_mem_borelHopfIdeal (r : Aˣ) :
    (pointsMulEquiv R m A).symm (siegelCocharacterPoints R m A r) ∈
      CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R m) (borelHopfIdeal R m)
        (CommAlgCat.of R A) := by
  rw [mem_quotientPointsSubgroup_borelHopfIdeal_iff, MulEquiv.apply_symm_apply,
    coe_siegelCocharacterPoints]
  intro i j hij
  obtain ⟨d, hd⟩ := exists_coe_siegelCocharacterFin_eq_diagonal (m := m) r
  rw [hd, diagonal_apply_ne]
  exact fun h ↦ hij.ne (congrArg _ h.symm)

variable (R m) in
/-- **`B ∩ Sp₂ₘ` is the Borel subgroup of `Sp₂ₘ`**: the restriction of the Hopf ideal of the Borel
subgroup of `GSp₂ₘ` to `Sp₂ₘ` is that of the stabilizer of the standard complete isotropic flag. -/
@[simp]
theorem borelHopfIdeal_map_kernelInclusionCoordinateMap :
    (borelHopfIdeal R m).map (kernelInclusionCoordinateMap R (m + m) (JFin m R)).hom =
      Symplectic.IsotropicFlag.definingHopfIdeal R m := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ Subgroup.ext fun q ↦ ?_
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff _ _ A q).trans ?_
  refine (mem_quotientPointsSubgroup_borelHopfIdeal_iff _).trans ?_
  refine Iff.trans ?_ (Symplectic.IsotropicFlag.mem_definingPointsSubgroup_iff R m q).symm
  rw [GLSymplecticFin.IsotropicFlag.mem_matrixSubgroup_iff_flagOrder,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  have h := coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap (R := R) (m := m) q
  rw [BialgHom.mapDomain_apply] at h
  rw [h]

variable (R m) in
/-- **The Borel subgroup of `GSp₂ₘ` contains the diagonal torus.** -/
theorem diagonalTorusCoordinateMap_apply_eq_zero_of_mem_borelHopfIdeal
    {x : coordinateHopfAlgebra R m} (hx : x ∈ borelHopfIdeal R m) :
    (diagonalTorusCoordinateMap R m).hom x = 0 := by
  let T := MonoidAlgebra R (Multiplicative (Weight m))
  let t : HopfAlgebra.points (R := R) (H := T) (CommAlgCat.of R T) := toConv (AlgHom.id R T)
  have h : diagonalTorusPoints t ∈ CommHopfAlgCat.quotientPointsSubgroup
      (coordinateHopfAlgebra R m) (borelHopfIdeal R m) (CommAlgCat.of R T) := by
    rw [mem_quotientPointsSubgroup_borelHopfIdeal_iff, pointsMulEquiv_diagonalTorusPoints,
      coe_diagonalSimilitude]
    intro i j hij
    rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_apply_ne]
    exact fun h ↦ hij.ne (congrArg _ h.symm)
  rw [← mapPointsFunctor_diagonalTorusCoordinateMap_app] at h
  have h' := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp h x hx
  rwa [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply] at h'

end Definition

/-! ### The morphism `(h, r) ↦ h μ(r)⁻¹` -/

section Retraction

variable (R : Type u) [CommRing R] (m : ℕ)

/-- The coordinate morphism of `GSp₂ₘ → Sp₂ₘ`, `(h, r) ↦ h μ(r)⁻¹`. -/
private noncomputable abbrev symplecticPart :
    Symplectic.coordinateHopfAlgebra R m →ₐ[R] coordinateHopfAlgebra R m :=
  (tensorCoordinateAlgEquiv R m).toAlgHom.comp Algebra.TensorProduct.includeRight

variable {R m} {A : Type u} [CommRing A] [Algebra R A]

/-- On points, `symplecticPart` is `(h, r) ↦ h μ(r)⁻¹`. -/
private theorem coe_pointsMulEquiv_comp_symplecticPart (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    (Symplectic.pointsMulEquiv R m (A := A) (toConv (f.comp (symplecticPart R m))) :
        GL (Fin (m + m)) A) =
      (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).1 *
        siegelCocharacterFin m (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).2⁻¹ := by
  rw [← hopfIdealPointsSubgroupMulEquiv_comp_tensorCoordinateAlgEquiv_includeRight,
    ← Symplectic.pointsMulEquiv_coe, GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply,
    AlgHom.comp_assoc]

/-- A similitude `(h, r)` lies in the Borel subgroup of `GSp₂ₘ` exactly when `h μ(r)⁻¹` lies in that
of `Sp₂ₘ`. -/
private theorem comp_symplecticPart_mem_iff (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    toConv (f.comp (symplecticPart R m)) ∈ CommHopfAlgCat.quotientPointsSubgroup
        (Symplectic.coordinateHopfAlgebra R m) (Symplectic.IsotropicFlag.definingHopfIdeal R m)
        (CommAlgCat.of R A) ↔
      toConv f ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R m)
        (borelHopfIdeal R m) (CommAlgCat.of R A) := by
  rw [Symplectic.IsotropicFlag.mem_definingPointsSubgroup_iff,
    GLSymplecticFin.IsotropicFlag.mem_matrixSubgroup_iff_flagOrder,
    mem_quotientPointsSubgroup_borelHopfIdeal_iff, coe_pointsMulEquiv_comp_symplecticPart]
  simp only [Units.val_mul, mul_siegelCocharacterFin_apply_eq_zero_iff]

/-- The inclusion of `Sp₂ₘ` followed by `(h, r) ↦ h μ(r)⁻¹` is the identity. -/
private theorem kernelInclusionCoordinateMap_comp_symplecticPart :
    ((kernelInclusionCoordinateMap R (m + m) (JFin m R)).hom :
        coordinateHopfAlgebra R m →ₐ[R] Symplectic.coordinateHopfAlgebra R m).comp
          (symplecticPart R m) = AlgHom.id R _ := by
  apply toConv_injective
  apply (Symplectic.pointsMulEquiv R m (A := Symplectic.coordinateHopfAlgebra R m)).injective
  apply Subtype.ext
  have h := coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap (R := R) (m := m)
    (toConv (AlgHom.id R (Symplectic.coordinateHopfAlgebra R m)))
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp] at h
  rw [coe_pointsMulEquiv_comp_symplecticPart, h, inv_one, map_one, mul_one]

/-- If a closed subgroup `H` of `GSp₂ₘ` contains the Borel subgroup and `(h, r)` lies in `H`, then
`h μ(r)⁻¹` lies in `H ∩ Sp₂ₘ`. -/
private theorem comp_symplecticPart_mem_map {J : HopfIdeal R (coordinateHopfAlgebra R m)}
    (hJ : J ≤ borelHopfIdeal R m) {f : coordinateHopfAlgebra R m →ₐ[R] A}
    (hf : toConv f ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R m) J
      (CommAlgCat.of R A)) :
    toConv (f.comp (symplecticPart R m)) ∈ CommHopfAlgCat.quotientPointsSubgroup
      (Symplectic.coordinateHopfAlgebra R m)
      (J.map (kernelInclusionCoordinateMap R (m + m) (JFin m R)).hom) (CommAlgCat.of R A) := by
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff _ _ _ _).mpr ?_
  -- The point `(h μ(r)⁻¹, 1)` is `(h, r) (μ(r), r)⁻¹`.
  have hr := CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ hJ _
    (siegelCocharacterPoints_mem_borelHopfIdeal (R := R) (m := m)
      (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).2)
  refine (congrArg (· ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R m) J
    (CommAlgCat.of R A)) ?_).mpr (Subgroup.mul_mem _ hf (Subgroup.inv_mem _ hr))
  apply (pointsMulEquiv R m A).injective
  apply Subtype.ext
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply]
  refine (coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap _).trans ?_
  rw [coe_pointsMulEquiv_comp_symplecticPart, map_mul, map_inv (pointsMulEquiv R m A),
    MulEquiv.apply_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv, coe_siegelCocharacterPoints]
  exact Prod.ext (by simp) (by simp)

end Retraction

/-! ### The Borel subgroup as a product -/

section Product

variable (R : Type u) [CommRing R] (m : ℕ)

/-- The coordinate morphism of `𝔾_m × (B ∩ Sp₂ₘ) → GSp₂ₘ`, `(r, g) ↦ (g μ(r), r)`. -/
private noncomputable def toBorelTensor :
    coordinateHopfAlgebra R m →ₐ[R]
      R[T;T⁻¹] ⊗[R] Symplectic.IsotropicFlag.coordinateHopfAlgebra R m :=
  (Algebra.TensorProduct.map (AlgHom.id R R[T;T⁻¹])
    (Ideal.Quotient.mkₐ R (Symplectic.IsotropicFlag.definingHopfIdeal R m).toIdeal)).comp
      (tensorCoordinateAlgEquiv R m).symm.toAlgHom

private theorem toBorelTensor_surjective : Function.Surjective (toBorelTensor R m) := by
  rw [toBorelTensor, AlgHom.coe_comp]
  exact (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
    (Ideal.Quotient.mkₐ_surjective _ _)).comp (tensorCoordinateAlgEquiv R m).symm.surjective

private theorem toBorelTensor_tensorCoordinateAlgEquiv
    (x : R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m) :
    toBorelTensor R m (tensorCoordinateAlgEquiv R m x) =
      Algebra.TensorProduct.map (AlgHom.id R R[T;T⁻¹])
        (Ideal.Quotient.mkₐ R (Symplectic.IsotropicFlag.definingHopfIdeal R m).toIdeal) x := by
  simp [toBorelTensor]

/-- The kernel of `toBorelTensor` is the Hopf ideal of the Borel subgroup. -/
private theorem ker_toBorelTensor :
    RingHom.ker (toBorelTensor R m : coordinateHopfAlgebra R m →+*
        R[T;T⁻¹] ⊗[R] Symplectic.IsotropicFlag.coordinateHopfAlgebra R m) =
      (borelHopfIdeal R m).toIdeal := by
  apply le_antisymm
  · -- The quotient map of `B` factors through `toBorelTensor`.
    let q := Ideal.Quotient.mkₐ R (borelHopfIdeal R m).toIdeal
    have hq := (comp_symplecticPart_mem_iff q).mpr
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hx))
    let g : R[T;T⁻¹] ⊗[R] Symplectic.IsotropicFlag.coordinateHopfAlgebra R m →ₐ[R]
        coordinateHopfAlgebra R m ⧸ (borelHopfIdeal R m).toIdeal :=
      Algebra.TensorProduct.productMap
        ((q.comp (tensorCoordinateAlgEquiv R m).toAlgHom).comp Algebra.TensorProduct.includeLeft)
        (Ideal.Quotient.liftₐ _ (q.comp (symplecticPart R m)) fun x hx ↦
          (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hq x
            (HopfIdeal.mem_toIdeal.mp hx))
    have hg : g.comp (Algebra.TensorProduct.map (AlgHom.id R R[T;T⁻¹]) (Ideal.Quotient.mkₐ R
        (Symplectic.IsotropicFlag.definingHopfIdeal R m).toIdeal)) =
        q.comp (tensorCoordinateAlgEquiv R m).toAlgHom := by
      refine Algebra.TensorProduct.ext' fun a b ↦ ?_
      have h : q (tensorCoordinateAlgEquiv R m (a ⊗ₜ[R] 1)) *
          q (tensorCoordinateAlgEquiv R m (1 ⊗ₜ[R] b)) =
          q (tensorCoordinateAlgEquiv R m (a ⊗ₜ[R] b)) := by
        rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp only [g, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.productMap_apply_tmul]
      -- The lift to a quotient ring takes the given value on a class by definition.
      exact h
    intro x hx
    obtain ⟨y, rfl⟩ := (tensorCoordinateAlgEquiv R m).surjective x
    rw [RingHom.mem_ker, RingHom.coe_coe, toBorelTensor_tensorCoordinateAlgEquiv] at hx
    have h := DFunLike.congr_fun hg y
    rw [AlgHom.comp_apply, hx, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  · -- The point `toBorelTensor` lies in `B`, because its symplectic part lies in `B ∩ Sp₂ₘ`.
    have h := (comp_symplecticPart_mem_iff (toBorelTensor R m)).mp
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦ by
        have hx' : Ideal.Quotient.mk (Symplectic.IsotropicFlag.definingHopfIdeal R m).toIdeal x =
            0 := Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hx)
        rw [ofConv_toConv, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
          toBorelTensor_tensorCoordinateAlgEquiv, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, hx', tmul_zero])
    exact fun x hx ↦ (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp h x
      (HopfIdeal.mem_toIdeal.mp hx)

/-- `borelTensorAlgEquiv`, for the quotient ring that underlies the coordinate Hopf algebra of the
Borel subgroup. -/
private noncomputable def borelQuotientAlgEquiv :
    (coordinateHopfAlgebra R m ⧸ (borelHopfIdeal R m).toIdeal) ≃ₐ[R]
      R[T;T⁻¹] ⊗[R] Symplectic.IsotropicFlag.coordinateHopfAlgebra R m :=
  (Ideal.quotientEquivAlgOfEq R (ker_toBorelTensor R m).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (toBorelTensor_surjective R m))

/-- **The Borel subgroup of `GSp₂ₘ` is `𝔾_m × (B ∩ Sp₂ₘ)` as a scheme**, by
`(h, r) ↦ (r, h μ(r)⁻¹)`, over every commutative ring. It is not an isomorphism of groups. -/
noncomputable def borelTensorAlgEquiv :
    CommHopfAlgCat.quotient (coordinateHopfAlgebra R m) (borelHopfIdeal R m) ≃ₐ[R]
      R[T;T⁻¹] ⊗[R] Symplectic.IsotropicFlag.coordinateHopfAlgebra R m :=
  borelQuotientAlgEquiv R m

/-- `borelTensorAlgEquiv` is the restriction to the Borel subgroup of the isomorphism
`GSp₂ₘ ≅ 𝔾_m × Sp₂ₘ` of schemes. -/
-- Not `@[simp]`: `simp` unfolds `CommHopfAlgCat.mkQuotient` to `Ideal.Quotient.mk`.
theorem borelTensorAlgEquiv_mk_tensorCoordinateAlgEquiv
    (x : R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m) :
    borelTensorAlgEquiv R m
        ((CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R m) (borelHopfIdeal R m)).hom
          (tensorCoordinateAlgEquiv R m x)) =
      Algebra.TensorProduct.map (AlgHom.id R R[T;T⁻¹])
        ((Symplectic.IsotropicFlag.coordinateMap R m).hom :
          Symplectic.coordinateHopfAlgebra R m →ₐ[R]
            Symplectic.IsotropicFlag.coordinateHopfAlgebra R m) x :=
  toBorelTensor_tensorCoordinateAlgEquiv R m x

/-- **The Borel subgroup of `GSp₂ₘ` is smooth** over every commutative ring. -/
instance instSmoothQuotientBorelHopfIdeal :
    Algebra.Smooth R (CommHopfAlgCat.quotient (coordinateHopfAlgebra R m) (borelHopfIdeal R m)) :=
  have : Algebra.Smooth R (R[T;T⁻¹] ⊗[R] Symplectic.IsotropicFlag.coordinateHopfAlgebra R m) :=
    .comp R R[T;T⁻¹] _
  .of_equiv (borelTensorAlgEquiv R m).symm

end Product

/-! ### Borel subgroups over fields -/

section Field

variable (k : Type u) [Field k] (m : ℕ)

/-- The group of points of the Borel subgroup of `GSp₂ₘ` is solvable: it is a group of pairs of a
matrix which is upper triangular in flag order and a unit. -/
private theorem isSolvable_points (R : Type u) [CommRing R] (A : Type w) [CommRing A]
    [Algebra R A] : Group.IsSolvable (WithConv (CommHopfAlgCat.quotient (coordinateHopfAlgebra R m)
      (borelHopfIdeal R m) →ₐ[R] A)) := by
  let q : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra R m)
      (borelHopfIdeal R m)) (CommAlgCat.of R A) →* GL (Fin (m + m)) A × Aˣ :=
    (pointsSubgroup R m A).subtype.comp ((pointsMulEquiv R m A).toMonoidHom.comp
      (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R m) (borelHopfIdeal R m)
        (CommAlgCat.of R A)).hom)
  have hq : Function.Injective q := Subtype.val_injective.comp <|
    (pointsMulEquiv R m A).injective.comp (CommHopfAlgCat.quotientPointsHom_injective _ _ _)
  let φ := ((flagOrder m).reindexGL A).toMonoidHom.comp ((MonoidHom.fst _ _).comp q)
  have hφ (x) : φ x ∈ upperTriangularGroup (Fin (m + m)) A := by
    have h := (mem_quotientPointsSubgroup_borelHopfIdeal_iff _).mp
      (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ (borelHopfIdeal R m)
        (CommAlgCat.of R A) x)
    have h' := (Matrix.blockTriangular_reindex_iff (e := flagOrder m) (b := id)).mpr
      fun i j hij ↦ h i j hij
    simpa only [φ, q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_fst,
      Subgroup.subtype_apply, UpperTriangularGroup.mem_iff, Equiv.coe_reindexGL,
      Matrix.IsUpperTriangular, Matrix.reindex_apply] using h'
  refine Group.isSolvable_of_isSolvable_injective
    (f := (φ.codRestrict _ hφ).prod ((MonoidHom.snd _ _).comp q)) fun x y hxy ↦ hq ?_
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp hxy
  exact Prod.ext (((flagOrder m).reindexGL A).injective (congrArg Subtype.val h₁)) h₂

/-- The Borel subgroup of `GSp₂ₘ` over a field is smooth, geometrically connected and geometrically
solvable. -/
theorem isBorelCandidate_borelHopfIdeal :
    HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m))
      (borelHopfIdeal k m) := by
  refine HopfIdeal.IsBorelCandidate.mk
    ((smoothCommHopfAlgProperty_iff _).mpr (instSmoothQuotientBorelHopfIdeal k m)) ?_ ?_
  · exact .of_injective (borelTensorAlgEquiv k m).toAlgHom (borelTensorAlgEquiv k m).injective
      (geometricallyConnectedCommHopfAlgProperty.tensorProduct
        (_root_.CommHopfAlgCat.of k k[T;T⁻¹]) (Symplectic.IsotropicFlag.coordinateHopfAlgebra k m)
        (MultiplicativeGroup.geometricallyConnectedCommHopfAlgProperty_laurentPolynomial k)
        (Symplectic.IsotropicFlag.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra
          m k))
  · exact (geometricallySolvablePointsCommHopfAlgProperty_iff k _).mpr (isSolvable_points m k _)

variable {k m}

/-- If a closed subgroup `H` of `GSp₂ₘ` over an algebraically closed field contains the Borel
subgroup and is smooth, connected and solvable, then so is `H ∩ Sp₂ₘ`. -/
private theorem isBorelCandidate_map [IsAlgClosed k]
    {J : HopfIdeal k (coordinateHopfAlgebra k m)} (hJB : J ≤ borelHopfIdeal k m)
    (hJ : HopfIdeal.IsBorelCandidate k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)) J) :
    HopfIdeal.IsBorelCandidate k
      (FiniteTypeCommHopfAlgCat.of k (Symplectic.coordinateHopfAlgebra k m))
      (J.map (kernelInclusionCoordinateMap k (m + m) (JFin m k)).hom) := by
  let ι := kernelInclusionCoordinateMap k (m + m) (JFin m k)
  let I := J.map ι.hom
  let q := Ideal.Quotient.mkₐ k J.toIdeal
  -- The retraction of `H` onto `H ∩ Sp₂ₘ`.
  have hq := comp_symplecticPart_mem_map hJB (f := q)
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hx))
  let σ : CommHopfAlgCat.quotient (Symplectic.coordinateHopfAlgebra k m) I →ₐ[k]
      CommHopfAlgCat.quotient (coordinateHopfAlgebra k m) J :=
    Ideal.Quotient.liftₐ I.toIdeal (q.comp (symplecticPart k m)) fun x hx ↦
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hq x (HopfIdeal.mem_toIdeal.mp hx)
  let τ := CommHopfAlgCat.quotientMap J I ι le_rfl
  have hσ : Function.LeftInverse τ.hom σ := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I.toIdeal x
    have h := DFunLike.congr_fun (kernelInclusionCoordinateMap_comp_symplecticPart (R := k)
      (m := m)) x
    exact (CommHopfAlgCat.quotientMap_mk J I ι le_rfl (symplecticPart k m x)).trans
      (congrArg (Ideal.Quotient.mkₐ k I.toIdeal) h)
  have : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k m) J) :=
    isReduced_of_smoothCommHopfAlgProperty hJ.smooth
  have : IsReduced (CommHopfAlgCat.quotient (Symplectic.coordinateHopfAlgebra k m) I) :=
    isReduced_of_injective σ hσ.injective
  exact HopfIdeal.IsBorelCandidate.mk
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _)
    (.of_injective σ hσ.injective hJ.geometricallyConnected)
    (geometricallySolvablePointsCommHopfAlgProperty_of_surjective k τ hσ.surjective
      hJ.geometricallySolvable)

variable (k m) in
/-- **The Borel subgroup of `GSp₂ₘ` over an algebraically closed field** is maximal among the smooth
connected solvable closed subgroups. -/
theorem isBorelOverAlgClosed_borelHopfIdeal [IsAlgClosed k] :
    HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)) (borelHopfIdeal k m) := by
  refine (HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mpr
    ⟨inferInstance, isBorelCandidate_borelHopfIdeal k m, fun J hJ hJB ↦ ?_⟩
  have hmin := ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp
    (Symplectic.IsotropicFlag.isBorelOverAlgClosed_definingHopfIdeal k m)).2
  have hle := hmin.le_of_le (isBorelCandidate_map hJB hJ)
    ((HopfIdeal.map_mono _ hJB).trans (borelHopfIdeal_map_kernelInclusionCoordinateMap k m).le)
  refine (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le _ _).mpr fun A p hp ↦ ?_
  exact (comp_symplecticPart_mem_iff p.ofConv).mp
    (CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ hle _ (comp_symplecticPart_mem_map hJB hp))

end Field

/-! ### Borel subgroups over a ring -/

/-- **The Borel subgroup of `GSp₂ₘ` commutes with base change**, for every homomorphism `R → K` of
commutative rings. -/
theorem map_baseChangeHopfIdeal_borelHopfIdeal (R K : Type u) [CommRing R] [CommRing K]
    [Algebra R K] (m : ℕ) :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (borelHopfIdeal R m)).map
        (ConstantFormSimilitude.coordinateHopfAlgebraBaseChangeIso
          (JFin_map m (algebraMap R K))).hom.hom =
      borelHopfIdeal K m := by
  refine CommHopfAlgCat.map_baseChangeHopfIdeal_eq_of_forall_mem_iff _ _ fun A _ _ _ _ p ↦ ?_
  rw [mem_quotientPointsSubgroup_borelHopfIdeal_iff, mem_quotientPointsSubgroup_borelHopfIdeal_iff,
    ConstantFormSimilitude.coe_pointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom]

/-- **The Borel subgroup of `GSp₂ₘ` over every commutative ring**: it is smooth over the base, and a
Borel subgroup on every geometric fibre. -/
theorem isBorelOver_borelHopfIdeal (R : Type u) [CommRing R] (m : ℕ) :
    HopfIdeal.IsBorelOver R (coordinateHopfAlgebra R m) (borelHopfIdeal R m) := by
  refine HopfIdeal.IsBorelOver.mk inferInstance fun k _ _ _ ↦ ?_
  -- `by exact` waits until the groups in the isomorphism are known.
  exact HopfIdeal.IsBorelOverAlgClosed.of_map_eq
    (ObjectProperty.isoMk _ (ConstantFormSimilitude.coordinateHopfAlgebraBaseChangeIso
      (JFin_map m (algebraMap R k))))
    (by exact map_baseChangeHopfIdeal_borelHopfIdeal R k m)
    (isBorelOverAlgClosed_borelHopfIdeal k m)

/-- **The Borel subgroup of `GSp₂ₘ` over every field.** -/
theorem isBorel_borelHopfIdeal (k : Type u) [Field k] (m : ℕ) :
    HopfIdeal.IsBorel k (coordinateHopfAlgebra k m) (borelHopfIdeal k m) :=
  (isBorelOver_borelHopfIdeal k m).isBorel

end TauCeti.SymplecticSimilitude
