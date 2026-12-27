/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.CenterQuotient
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.Symplectic.CartanInvolution
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Center

/-!
# A Cartan involution of the adjoint group of `GSp₂ₘ`

Let `k` be a field with an embedding in `ℝ`, and let `(GSp₂ₘ / Z)_ℝ` be the scalar extension of the
quotient of `GSp₂ₘ` over `k` by its center. Conjugation by the image of a symplectic multiple of
`J`, for example of `J` or `-J`, is a Cartan involution of `(GSp₂ₘ / Z)_ℝ`. It is the descent along
`Sp₂ₘ → (GSp₂ₘ / Z)_ℝ` of conjugation by the same matrix on `Sp₂ₘ`, which is inverse transpose and
has twisted real form `Sp₂ₘ(ℂ) ∩ U(2m)`. A complex symplectic matrix `g` whose image is a twisted
real point satisfies `gᴴ g = c` for a scalar `c`, so `g` is unitary. So this compact group surjects
onto the twisted real form of `(GSp₂ₘ / Z)_ℝ`.

## Main results

* `TauCeti.SymplecticSimilitude.isCartanInvolution_innerConjugationIso_of_eq_smul_JFin`: conjugation
  by the image of a symplectic multiple of `J` is a Cartan involution of `(GSp₂ₘ / Z)_ℝ`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §§1 and 6.

The proof, including the argument that a lift of a twisted real point is unitary, follows that of
`TauCeti.ProjectiveGeneralLinear.isCartanInvolution_innerConjugationIso_S_inv` for `PGL₂`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.SymplecticSimilitude

variable {k : Type} [Field k] [Algebra k ℝ] {m : ℕ} {c : ℝ}
  {j : HopfAlgebra.points (R := ℝ) (H := Symplectic.coordinateHopfAlgebra ℝ m) (CommAlgCat.of ℝ ℝ)}

/-- A symplectic matrix whose image in the adjoint group is a twisted real point for conjugation by
a multiple of `J` is unitary. -/
private theorem mem_unitaryGroup_of_comp_mem_twistedRealPoints
    (hj : ((Symplectic.pointsMulEquiv ℝ m (A := ℝ) j : GL (Fin (m + m)) ℝ) :
      Matrix (Fin (m + m)) (Fin (m + m)) ℝ) = c • JFin m ℝ)
    (q : WithConv (Symplectic.coordinateHopfAlgebra ℝ m →ₐ[ℝ] ℂ))
    (hq : q.ofConv.comp (symplecticCenterQuotientBaseChangeMap k m ℝ).hom.toAlgHom ∈
      twistedRealPoints (CommHopfAlgCat.innerConjugationIso _
        ((symplecticCenterQuotientBaseChangeMap k m ℝ).mapPointsFunctor.app
          (CommAlgCat.of ℝ ℝ) j))) :
    ((Symplectic.pointsMulEquiv ℝ m (A := ℂ) q : GL (Fin (m + m)) ℂ) :
      Matrix (Fin (m + m)) (Fin (m + m)) ℂ) ∈ Matrix.unitaryGroup (Fin (m + m)) ℂ := by
  let π := symplecticCenterQuotientBaseChangeMap k m ℝ
  let θ := (Symplectic.inverseTransposeCoordinateIso ℝ m).hom
  have hcomm := π.innerConjugationIso_hom_comp j
  rw [Symplectic.innerConjugationIso_eq_inverseTransposeCoordinateIso hj] at hcomm
  rw [mem_twistedRealPoints_iff_comp_eq] at hq
  -- The points `θ(q)` and `conj q` of `Sp₂ₘ` have the same image in the adjoint group.
  have hpt : BialgHom.mapDomain π.hom (toConv (q.ofConv.comp θ.hom.toAlgHom)) =
      BialgHom.mapDomain π.hom (AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) q) := by
    refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
    rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply]
    exact (congrArg q.ofConv (ConcreteCategory.congr_hom hcomm x).symm).trans
      (DFunLike.congr_fun hq x)
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul,
    mapDomain_symplecticCenterQuotientBaseChangeMap_eq_one_iff k,
    GLSymplecticFin.mem_center_iff] at hpt
  obtain ⟨c, hc, -⟩ := hpt
  -- The matrix `g` of `q` satisfies `gᵀ (conj g) = c`; transpose this identity.
  rw [map_mul, map_inv, Symplectic.pointsMulEquiv_mapValue, Subgroup.coe_mul, Subgroup.coe_inv,
    GLSymplecticFin.coe_map, Symplectic.coe_pointsMulEquiv_comp_inverseTransposeCoordinateIso,
    toConv_ofConv] at hc
  have hdet := GLSymplecticFin.det_eq_one (Symplectic.pointsMulEquiv ℝ m (A := ℂ) q)
  generalize (Symplectic.pointsMulEquiv ℝ m (A := ℂ) q : GL (Fin (m + m)) ℂ) = g at hc hdet ⊢
  refine Matrix.mem_unitaryGroup_of_star_mul_self_eq_scalar (u := c) (by rw [hdet, norm_one]) ?_
  have h := congrArg Matrix.transpose hc
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_inv_inverseTranspose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.scalar_apply, Matrix.diagonal_transpose,
    ← Matrix.scalar_apply] at h
  refine Eq.trans (congrArg (· * _) (Matrix.ext fun i j ↦ ?_)) h
  simp

variable (k) in
/-- **Conjugation by a multiple of `J` is a Cartan involution of the adjoint group of `GSp₂ₘ`**: if
the matrix of the real point `j` of `Sp₂ₘ` is `c • J`, then conjugation by the image of `j` is a
Cartan involution of `(GSp₂ₘ / Z)_ℝ`. This applies to `J` and to `-J`. -/
theorem isCartanInvolution_innerConjugationIso_of_eq_smul_JFin
    (hj : ((Symplectic.pointsMulEquiv ℝ m (A := ℝ) j : GL (Fin (m + m)) ℝ) :
      Matrix (Fin (m + m)) (Fin (m + m)) ℝ) = c • JFin m ℝ) :
    IsCartanInvolution (CommHopfAlgCat.innerConjugationIso _
      ((symplecticCenterQuotientBaseChangeMap k m ℝ).mapPointsFunctor.app
        (CommAlgCat.of ℝ ℝ) j)) := by
  let π := symplecticCenterQuotientBaseChangeMap k m ℝ
  have hθ := Symplectic.innerConjugationIso_eq_inverseTransposeCoordinateIso hj
  have hψ : IsCartanInvolution ((Symplectic.coordinateHopfAlgebra ℝ m).innerConjugationIso j) :=
    hθ ▸ Symplectic.isCartanInvolution_inverseTransposeCoordinateIso
  refine hψ.of_forall_exists_comp_eq π (π.innerConjugationIso_hom_comp _) ?_ fun p hp ↦ ?_
  · -- `(c • J)² = -c²` is central, so its image in the adjoint group is trivial.
    have hJ : π.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) (j * j) = 1 := by
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply]
      refine (mapDomain_symplecticCenterQuotientBaseChangeMap_eq_one_iff k).2
        (Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext (Units.ext ?_))
      simp [hj, JFin_mul_self]
    exact (congrArg Iso.hom (CommHopfAlgCat.innerConjugationIso_mul _ _ _)).symm.trans
      ((congrArg (fun x ↦ (CommHopfAlgCat.innerConjugationIso _ x).hom)
        ((map_mul _ _ _).symm.trans hJ)).trans
          (congrArg Iso.hom (CommHopfAlgCat.innerConjugationIso_one _)))
  · obtain ⟨q, hq⟩ :=
      mapDomain_symplecticCenterQuotientBaseChangeMap_surjective (k := k) ℂ (toConv p)
    obtain rfl := toConv_injective ((BialgHom.mapDomain_apply _ q).symm.trans hq)
    refine ⟨q.ofConv, ?_, rfl⟩
    rw [hθ, Symplectic.mem_twistedRealPoints_inverseTransposeCoordinateIso_iff]
    exact mem_unitaryGroup_of_comp_mem_twistedRealPoints hj q hp

end TauCeti.SymplecticSimilitude
