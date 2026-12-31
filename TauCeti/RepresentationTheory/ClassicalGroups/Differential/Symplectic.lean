/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.OfPoints.Differential
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Tangent.Basic
public import TauCeti.LinearAlgebra.Matrix.Polynomial.Functions
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Symplectic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.PointFunctions
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointsDifferential
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Connected

/-!
# Rational representations of the symplectic group and of its Lie algebra

Let `k` be an algebraically closed field of characteristic zero. A representation `ρ` of the matrix
group `Sp₂ᵣ(k)` is rational when it is finite-dimensional and its matrix entries are polynomials in
the entries of `g`: `ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions`.
The polynomial functions on `Sp₂ᵣ(k)` are the coordinate functions of the algebraic group `Sp₂ᵣ`,
which is connected and has tangent Lie algebra `𝔰𝔭₂ᵣ(k)`. So `ρ` has a differential

`dρ : 𝔰𝔭₂ᵣ(k) →ₗ⁅k⁆ End W`,

`Representation.HasCoefficientsIn.spDifferential`, and `ρ` and `dρ` have the same stable subspaces,
the same fixed vectors and the same intertwiners. On the standard representation `k²ʳ` the
differential is matrix multiplication.

The differential is a case of `Representation.HasCoefficientsIn.differential`. Through
`Representation.HasCoefficientsIn.spDifferential_eq_differential` the general results apply to it:
the formulas for tensor products, duals and spaces of linear maps, and the bijections of
subrepresentations with Lie submodules and of intertwiners with Lie module morphisms.

## Main definitions

* `TauCeti.Symplectic.symplecticGroupMulEquivPoints`: symplectic matrices are the points of `Sp₂ᵣ`.
* `Representation.HasCoefficientsIn.spDifferential`: the differential of a rational representation
  of `Sp₂ᵣ(k)`.

## Main results

* `TauCeti.Symplectic.pointFunctions_symplecticGroupMulEquivPoints`: the coordinate functions on
  `Sp₂ᵣ(k)` are the polynomials in the matrix entries.
* `TauCeti.Symplectic.isRationalSpRep_comp_mulEquiv_iff`: over `ℂ`, this notion of rationality is
  `TauCeti.IsRationalSpRep`, for which the weight-space decomposition is proved.
* `TauCeti.Symplectic.hasCoefficientsIn_stdSymplecticRep`: the standard representation is rational.
* `Representation.HasCoefficientsIn.spDifferential_stdSymplecticRep`: the standard representation
  differentiates to matrix multiplication.
* `Representation.HasCoefficientsIn.mem_invtSubmodule_iff_spDifferential`,
  `Representation.HasCoefficientsIn.mem_invariants_iff_spDifferential`,
  `Representation.HasCoefficientsIn.isIntertwiningMap_iff_spDifferential` and
  `Representation.HasCoefficientsIn.isIrreducible_iff_spDifferential`: the comparison of stable
  subspaces, fixed vectors, intertwiners and irreducibility.

## References

* J. S. Milne, *Algebraic Groups* (2022), Proposition 10.31.
* R. Goodman, N. R. Wallach, *Symmetry, Representations, and Invariants*, §§1.4–1.5 and 2.2.
-/

public section

open Matrix TauCeti WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Symplectic

section Points

variable (k : Type*) [Field k] (r : ℕ)

/-- **Symplectic matrices are the points of `Sp₂ᵣ`**: the group `Matrix.symplecticGroup (Fin r) k`
is the group of `k`-valued points of the coordinate Hopf algebra of `Sp₂ᵣ`. -/
noncomputable def symplecticGroupMulEquivPoints :
    Matrix.symplecticGroup (Fin r) k ≃* WithConv (coordinateHopfAlgebra k r →ₐ[k] k) :=
  ((pointsMulEquivGLSymplectic k r (A := k)).trans
    (GLSymplectic.mulEquivSymplecticGroup (Fin r) k)).symm

variable {r}

/-- The point named by a symplectic matrix `g` takes the generic matrix to `g`. -/
theorem symplecticGroupMulEquivPoints_apply_genericMatrix (g : Matrix.symplecticGroup (Fin r) k)
    (i j : Fin r ⊕ Fin r) :
    (symplecticGroupMulEquivPoints k r g).ofConv ((coordinateMap k r).hom
      (GeneralLinear.genericMatrix k (r + r) (finSumFinEquiv i) (finSumFinEquiv j))) =
        (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) k) i j := by
  obtain ⟨p, rfl⟩ := (symplecticGroupMulEquivPoints k r).symm.surjective g
  rw [MulEquiv.apply_symm_apply, GeneralLinear.genericMatrix_apply,
    ← pointsMulEquiv_apply_entry k r p]
  have h := congr(($(coe_pointsMulEquivGLSymplectic k r (A := k) p) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) k) i j)
  simpa [symplecticGroupMulEquivPoints] using h.symm

variable (r)

/-- **The coordinate functions on the symplectic group are the polynomials in the matrix
entries.** -/
theorem pointFunctions_symplecticGroupMulEquivPoints :
    HopfAlgebra.pointFunctions (symplecticGroupMulEquivPoints k r) =
      (Matrix.symplecticGroup (Fin r) k).polynomialFunctions := by
  ext a
  rw [Submonoid.mem_polynomialFunctions]
  refine GeneralLinear.mem_pointFunctions_iff_exists_eval_eq (G := Matrix.symplecticGroup (Fin r) k)
    ((coordinateMap k r).hom :
      GeneralLinear.coordinateHopfAlgebra k (r + r) →ₐ[k] coordinateHopfAlgebra k r)
    ?_ finSumFinEquiv (fun g ↦ (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) k))
    (symplecticGroupMulEquivPoints_apply_genericMatrix k) fun g ↦ ?_
  · rw [coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  · rw [det_submatrix_equiv_self, SymplecticGroup.det_eq_one g.property]

/-- The standard representation of the symplectic group is rational. -/
theorem hasCoefficientsIn_stdSymplecticRep : (stdSymplecticRep k r).HasCoefficientsIn
    (Matrix.symplecticGroup (Fin r) k).polynomialFunctions :=
  (Representation.hasCoefficientsIn_iff_toMatrix_mem (Pi.basisFun k _)).mpr fun i j ↦ by simp

end Points

/-- **The two notions of rationality for the symplectic group agree.** Read on the group
`TauCeti.GLSymplecticFin` of symplectic elements of `GL (r + r) ℂ`, a representation of the matrix
group `Sp₂ᵣ(ℂ)` is rational in the sense of `TauCeti.IsRationalSpRep` exactly when its matrix
coefficients are polynomials in the matrix entries. -/
theorem isRationalSpRep_comp_mulEquiv_iff {r : ℕ} {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {ρ : Representation ℂ (Matrix.symplecticGroup (Fin r) ℂ) W} :
    IsRationalSpRep (ρ.comp ((GLSymplecticFin.mulEquivGLSymplectic r ℂ).trans
        (GLSymplectic.mulEquivSymplecticGroup (Fin r) ℂ)).toMonoidHom) ↔
      ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) ℂ).polynomialFunctions := by
  set e := (GLSymplecticFin.mulEquivGLSymplectic r ℂ).trans
    (GLSymplectic.mulEquivSymplecticGroup (Fin r) ℂ)
  have he (s : GLSymplecticFin r ℂ) (i j : Fin r ⊕ Fin r) :
      (e s : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) i j =
        ((s : GL (Fin (r + r)) ℂ) : Matrix _ _ ℂ) (finSumFinEquiv i) (finSumFinEquiv j) := by
    simp [e, GLSymplecticFin.coe_mulEquivGLSymplectic]
  rw [isRationalSpRep_iff]
  constructor
  · rintro ⟨b, P, hP⟩
    refine (Representation.hasCoefficientsIn_iff_toMatrix_mem b).mpr fun i j ↦
      Submonoid.mem_polynomialFunctions.mpr
        ⟨MvPolynomial.rename (Prod.map finSumFinEquiv.symm finSumFinEquiv.symm) (P i j), ?_⟩
    refine e.surjective.forall.mpr fun s ↦ (hP s i j).trans ?_
    simp [MvPolynomial.eval_rename, Function.comp_def, he]
  · intro h
    -- `Module.finBasis` needs an additive group, recovered here from the module structure.
    let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
    have := h.finite
    choose P hP using fun i j ↦ Submonoid.mem_polynomialFunctions.mp
      ((Representation.hasCoefficientsIn_iff_toMatrix_mem (Module.finBasis ℂ W)).mp h i j)
    refine ⟨Module.finBasis ℂ W, fun i j ↦
      MvPolynomial.rename (Prod.map finSumFinEquiv finSumFinEquiv) (P i j), fun s i j ↦
      (hP i j (e s)).trans ?_⟩
    simp [MvPolynomial.eval_rename, Function.comp_def, he]

end TauCeti.Symplectic

namespace Representation.HasCoefficientsIn

open TauCeti.Symplectic

variable {k : Type*} [Field k] {r : ℕ} {W V : Type*} [AddCommGroup W] [Module k W]
  [AddCommGroup V] [Module k V]
  {ρ : Representation k (Matrix.symplecticGroup (Fin r) k) W}
  {σ : Representation k (Matrix.symplecticGroup (Fin r) k) V}

/-- A rational representation of the symplectic group has coefficients in the coordinate functions
of `Sp₂ᵣ`. -/
theorem pointFunctions_symplecticGroup
    (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions) :
    ρ.HasCoefficientsIn
      (HopfAlgebra.pointFunctions (symplecticGroupMulEquivPoints k r)) :=
  pointFunctions_symplecticGroupMulEquivPoints k r ▸ hρ

variable [IsAlgClosed k]

/-- **The differential of a rational representation of the symplectic group**: the representation
of the symplectic Lie algebra on the same space whose matrix entries are the derivatives at the
identity of the matrix entries of `ρ`. -/
noncomputable def spDifferential
    (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions) :
    LieAlgebra.Symplectic.sp (Fin r) k →ₗ⁅k⁆ Module.End k W :=
  hρ.pointFunctions_symplecticGroup.differential (tangentLieEquivSp r).symm

/-- The differential of a rational representation of the symplectic group is its differential as a
representation of the points of `Sp₂ᵣ`. -/
theorem spDifferential_eq_differential
    (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions) :
    hρ.spDifferential =
      hρ.pointFunctions_symplecticGroup.differential (tangentLieEquivSp r).symm :=
  (rfl)

/-- **The standard representation differentiates to matrix multiplication.** -/
@[simp]
theorem spDifferential_stdSymplecticRep (h : (stdSymplecticRep k r).HasCoefficientsIn
      (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
    (X : LieAlgebra.Symplectic.sp (Fin r) k) :
    h.spDifferential X = Matrix.mulVecLin (X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) k) := by
  have hX : X = tangentMatrix r ((tangentLieEquivSp (R := k) (B := k) r).symm X) := by
    rw [← tangentLieEquivSp_apply, LieEquiv.apply_symm_apply]
  rw [spDifferential_eq_differential]
  refine (GeneralLinear.differential_eq_mulVecLin_tangentMatrix (definingHopfIdeal k r)
    finSumFinEquiv (M := fun g : Matrix.symplecticGroup (Fin r) k ↦ g.val) (fun g i j ↦ ?_)
    h.pointFunctions_symplecticGroup (fun g ↦ by ext; simp) (tangentLieEquivSp r).symm X).trans ?_
  · simpa [coordinateMap_def] using symplecticGroupMulEquivPoints_apply_genericMatrix k g i j
  · conv_rhs => rw [hX, tangentMatrix_apply_coe]

variable [CharZero k]
  (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
include hρ

/-- **Stable subspaces**: a subspace is preserved by `Sp₂ᵣ(k)` exactly when it is preserved by
`𝔰𝔭₂ᵣ(k)`. -/
theorem mem_invtSubmodule_iff_spDifferential (S : Submodule k W) :
    S ∈ ρ.invtSubmodule ↔ ∀ X, S ∈ Module.End.invtSubmodule (hρ.spDifferential X) :=
  hρ.pointFunctions_symplecticGroup.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) S

/-- **Fixed vectors**: a vector is fixed by `Sp₂ᵣ(k)` exactly when `𝔰𝔭₂ᵣ(k)` kills it. -/
theorem mem_invariants_iff_spDifferential (w : W) :
    w ∈ ρ.invariants ↔ ∀ X, hρ.spDifferential X w = 0 :=
  hρ.pointFunctions_symplecticGroup.mem_invariants_iff_forall_differential_apply_eq_zero _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) w

/-- **Intertwiners**: a linear map between rational representations commutes with `Sp₂ᵣ(k)` exactly
when it commutes with `𝔰𝔭₂ᵣ(k)`. -/
theorem isIntertwiningMap_iff_spDifferential
    (hσ : σ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
    (f : W →ₗ[k] V) :
    IsIntertwiningMap ρ σ f ↔ ∀ X w, f (hρ.spDifferential X w) = hσ.spDifferential X (f w) :=
  hρ.pointFunctions_symplecticGroup.isIntertwiningMap_iff_forall_map_differential
    hσ.pointFunctions_symplecticGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) f

/-- **Irreducibility**: a rational representation of `Sp₂ᵣ(k)` is irreducible exactly when it is
irreducible for `𝔰𝔭₂ᵣ(k)`. -/
theorem isIrreducible_iff_spDifferential :
    letI := LieRingModule.compLieHom W hρ.spDifferential
    ρ.IsIrreducible ↔ LieModule.IsIrreducible k (LieAlgebra.Symplectic.sp (Fin r) k) W :=
  hρ.pointFunctions_symplecticGroup.isIrreducible_iff_isIrreducible_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r)

end Representation.HasCoefficientsIn
