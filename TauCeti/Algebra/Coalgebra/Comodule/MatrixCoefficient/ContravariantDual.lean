/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Intertwiner

/-!
# Bases identifying a comodule with its contravariant dual

Let `M` be a finite free right comodule over a Hopf algebra `H` with antipode `S`, let `θ` be a
coalgebra endomorphism of `H`, and let `b` be a basis of `M` with coefficient matrix `C`. The
linear map `M → Hom(M, R)` sending `b` to its dual basis is a morphism of comodules from `M` to
its contravariant dual `TauCeti.Comodule.contravariantDual M θ` as soon as `θ ∘ S` transposes
`C`, that is `θ(S(Cᵢⱼ)) = Cⱼᵢ`. It is then an isomorphism.

In the group setting, where `H` is the coordinate Hopf algebra of an affine group scheme `G` and
`θ ∘ S` is the coordinate map of an anti-automorphism `τ` of `G`, the map sending `b` to its dual
basis is the symmetric bilinear form on `M` for which `b` is orthonormal, and the hypothesis says
that the matrix of `τ(g)` in the basis `b` is the transpose of the matrix of `g`. The conclusion
is that this form is contravariant: `⟨g v, w⟩ = ⟨v, τ(g) w⟩`.

## Main declarations

* `Module.Basis.toContravariantDual`: the morphism of comodules from `M` to its contravariant
  dual sending a basis whose coefficient matrix is transposed by `θ ∘ S` to its dual basis.
* `Module.Basis.toContravariantDual_bijective`: it is bijective.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§2.12-2.13.
-/

public section

open Module TauCeti TauCeti.Comodule
open scoped Matrix

namespace Module.Basis

variable {R H M ι : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M] [Module.Finite R M] [Module.Projective R M]
  [Finite ι] [DecidableEq ι]

/-- **A basis whose coefficient matrix is transposed by `θ ∘ S` identifies a comodule with its
contravariant dual.** If `θ(S(Cᵢⱼ)) = Cⱼᵢ` for the coefficient matrix `C` of a basis `b` of `M`,
then the linear map sending `b` to its dual basis is a morphism of comodules from `M` to the
contravariant dual of `M` with respect to `θ`.

In the group setting, the symmetric bilinear form for which `b` is orthonormal is contravariant
for the anti-automorphism `τ` with coordinate map `θ ∘ S`. -/
noncomputable def toContravariantDual (b : Basis ι R M) (θ : H →ₗc[R] H)
    (h : (coefficientMatrix (C := H) b).map (fun a ↦ θ (HopfAlgebra.antipode R a)) =
      (coefficientMatrix (C := H) b)ᵀ) :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    Comodule.Hom R H M (Module.Dual R M) :=
  letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
  { toLinearMap := b.toDual
    map_coact := by
      have := Fintype.ofFinite ι
      -- `b.toDual` sends `b` to `b.dualBasis`, so its matrix in these bases is `1`.
      have hId : LinearMap.toMatrix b b.dualBasis b.toDual = 1 := by
        ext i j
        rw [LinearMap.toMatrix_apply, dualBasis_repr, toDual_apply, Matrix.one_apply]
        simp only [eq_comm]
      refine (b.map_coact_iff_coefficientMatrix b.dualBasis b.toDual).mpr ?_
      rw [hId, coefficientMatrix_contravariantDual_dualBasis, h,
        Matrix.transpose_transpose, Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul] }

variable (b : Basis ι R M) (θ : H →ₗc[R] H)
  (h : (coefficientMatrix (C := H) b).map (fun a ↦ θ (HopfAlgebra.antipode R a)) =
    (coefficientMatrix (C := H) b)ᵀ)

/-- The linear map underlying `Module.Basis.toContravariantDual` sends the basis to its dual
basis. -/
@[simp]
theorem toContravariantDual_toLinearMap :
    letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
    (b.toContravariantDual θ h).toLinearMap = b.toDual :=
  (rfl)

/-- `Module.Basis.toContravariantDual` sends the basis to its dual basis. -/
@[simp]
theorem toContravariantDual_apply (m : M) : b.toContravariantDual θ h m = b.toDual m :=
  (rfl)

/-- The morphism from a comodule to its contravariant dual sending a basis to its dual basis is
bijective. -/
theorem toContravariantDual_bijective : Function.Bijective (b.toContravariantDual θ h) :=
  b.toDualEquiv.bijective

end Module.Basis
