/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AffinePoisson
public import TauCeti.Algebra.Lie.Derivation.Gauge.Coordinate
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.LinearAlgebra.Eigenspace.IntCast

/-!
# Coordinate invariance of the affine Poisson bracket

Let `𝔤` be a Lie algebra over a field `K` with a basis `b`, and let `κ` be an invariant bilinear
form which identifies `𝔤` with its dual. The functions on the connections `d + A dt` on the
punctured disc form the topological algebra `TauCeti.LaurentCoordinateAlgebra ι K`, by the Laurent
coordinates `κ(A, b i)` of `A ∈ 𝔤((t))`. Suppose that `𝔤` is the direct sum of the eigenspaces of
`ad ρ` at the integers, for an element `ρ`. Then the group of formal coordinates
`φ = u t + ⋯` acts on connections from the right by the rescaled pullback
`A ↦ A^φ = φ' (φ')^ρ (A(φ)) - (φ'' / φ') ρ` (`TauCeti.connectionCoordChange`). So it acts on
functions from the left, by the automorphisms `g ↦ g(A^φ)` of topological algebras.

The main result is that these automorphisms preserve the affine Poisson bracket of `κ`: the bracket
does not depend on the choice of the coordinate `t`. Here `κ` is symmetric. For `ρ = 0` this is the
invariance under the pullback `A ↦ φ' A(φ)` of connections.

**Proof.** The action carries the linear function `H_x(A) = Res κ(A, x) dt` to a linear function
plus a constant, because the residue is invariant under changes of coordinate and `κ` is invariant
under the grading automorphisms. The bracket of two linear functions at `A` is
`Res κ(x' + [A, x], y) dt`, and changes of coordinate intertwine the covariant derivatives
`x ↦ x' + [A, x]`. This proves the invariance for linear functions, and it follows in general by
continuity.

## Main definitions

* `TauCeti.CurrentAlgebra.functionCoordChange`: the action of a formal coordinate on the functions
  of connections.

## Main results

* `TauCeti.CurrentAlgebra.residueProductPairing_derivativeUnit_smul_gradedCoordChange`: invariance
  of the residue pairing.
* `TauCeti.CurrentAlgebra.evalConnection_functionCoordChange_map`: the values of the action at the
  connections over every commutative `K`-algebra.
* `TauCeti.CurrentAlgebra.functionCoordChange_hamiltonian`: the action on linear functions.
* `TauCeti.CurrentAlgebra.isPoissonHom_functionCoordChange`: the action preserves the affine Poisson
  bracket.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3 and §8.3.2.
-/

public section

noncomputable section

open Module
-- The scoped instance says that a domain of characteristic zero is torsion-free.
open scoped IsDomain LaurentSeries TensorProduct

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- **The residue pairing is invariant under changes of coordinate**:
`Res κ(φ' T_φ y, T_φ z) dt = Res κ(y, z) dt` for an invariant form `κ` and the graded action `T_φ`
of a formal coordinate. Here `K` is a commutative ring which is torsion-free as an abelian group,
with `K⸨X⸩` flat over `K`, for instance a field of characteristic zero. -/
theorem residueProductPairing_derivativeUnit_smul_gradedCoordChange {K 𝔤 : Type*} [CommRing K]
    [HasUniqueDiv K] [Module.Flat K K⸨X⸩] [LieRing 𝔤] [LieAlgebra K 𝔤] {ρ : 𝔤}
    (hρ : DirectSum.IsInternal fun j : ℤ ↦ (LieAlgebra.ad K 𝔤 ρ).eigenspace (j : K))
    {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤)
    (φ : FormalCoordinate K) (y z : currentAlgebra K 𝔤) :
    residueProductPairing K 𝔤 κ ((φ.derivativeUnit : K⸨X⸩) • gradedCoordChange hρ φ y)
      (gradedCoordChange hρ φ z) = residueProductPairing K 𝔤 κ y z := by
  rw [residueProductPairing_apply_eq_coeff_baseChange, map_smul, LinearMap.smul_apply,
    gradedCoordChange_apply, gradedCoordChange_apply, hκ.baseChange_gradedPullback hρ,
    residueProductPairing_apply_eq_coeff_baseChange, smul_eq_mul, mul_comm,
    FormalCoordinate.val_derivativeUnit]
  simpa using LaurentSeries.coeff_neg_one_substAlgEquiv_mul_derivative φ _

/-! ### The action on functions -/

section Action

variable {ι K 𝔤 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] {ρ : 𝔤}
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (LieAlgebra.ad K 𝔤 ρ).eigenspace (j : K))
  (b : Basis ι K 𝔤) {κ : LinearMap.BilinForm K 𝔤}

variable (hκb : Function.Bijective κ)

/-- The change of coordinate on functions, as a homomorphism. -/
private def functionSubst (φ : FormalCoordinate K) :
    LaurentCoordinateAlgebra ι K →ₐ[K] LaurentCoordinateAlgebra ι K :=
  pullback (fun N ↦ connectionCoordinates b κ
      (connectionCoordChange hρ (FormalCoordinate.map (algebraMap K _) φ)
        (genericConnection b hκb N)))
    (fun _ ↦ exists_isPoleBound_connectionCoordinates b κ _) fun N i ↦ by
      rw [← connectionCoordinates_map, map_connectionCoordChange, ← FormalCoordinate.map_comp,
        AlgHom.comp_algebraMap, map_genericConnection hκb _ (A := genericConnection b hκb N)]
      simp [connectionCoordinates_genericConnection]

private theorem evalConnection_functionSubst (φ : FormalCoordinate K) {S : Type*} [CommRing S]
    [Algebra K S] (A : S⸨X⸩ ⊗[K] 𝔤) (g : LaurentCoordinateAlgebra ι K) :
    evalConnection b κ A (functionSubst hρ b hκb φ g) =
      evalConnection b κ (connectionCoordChange hρ (FormalCoordinate.map (algebraMap K S) φ) A)
        g := by
  obtain ⟨N, hN⟩ := exists_isPoleBound_connectionCoordinates b κ A
  rw [evalConnection_eq_eval b κ rfl ⟨N, hN⟩, functionSubst, eval_pullback _ _ _ _ hN]
  refine (AlgHom.congr_fun (evalConnection_eq_eval b κ (funext fun i ↦ ?_) _) g).symm
  rw [← connectionCoordinates_map, map_connectionCoordChange, ← FormalCoordinate.map_comp,
    AlgHom.comp_algebraMap, map_genericConnection hκb _ (map_stageEval_genericTuple hN)]

/-- The image of `g` in the stage `N`, moved by `φ`, is its value at the pullback of the generic
connection. -/
private theorem proj_functionSubst (φ : FormalCoordinate K) (N : ℕ)
    (g : LaurentCoordinateAlgebra ι K) :
    proj N (functionSubst hρ b hκb φ g) =
      evalConnection b κ (connectionCoordChange hρ (FormalCoordinate.map (algebraMap K _) φ)
        (genericConnection b hκb N)) g := by
  rw [functionSubst, proj_pullback, evalConnection_eq_eval b κ rfl]

private theorem functionSubst_one (g : LaurentCoordinateAlgebra ι K) :
    functionSubst hρ b hκb 1 g = g := by
  ext N : 1
  rw [proj_functionSubst, map_one, connectionCoordChange_one, Equiv.refl_apply,
    evalConnection_eq_eval b κ (connectionCoordinates_genericConnection b hκb N)
      ⟨N, isPoleBound_genericTuple ι K N⟩, eval_genericTuple]

private theorem functionSubst_mul (φ ψ : FormalCoordinate K) (g : LaurentCoordinateAlgebra ι K) :
    functionSubst hρ b hκb (φ * ψ) g = functionSubst hρ b hκb φ (functionSubst hρ b hκb ψ g) := by
  ext N : 1
  simp only [proj_functionSubst, evalConnection_functionSubst, map_mul, connectionCoordChange_mul,
    Equiv.trans_apply]

/-- **The action of formal coordinates on functions of connections**: the automorphism
`g ↦ g(A^φ)` of the topological algebra of functions on the connections `d + A dt`, where `A^φ` is
the change of coordinate `TauCeti.connectionCoordChange`. Its value at a connection over any
commutative `K`-algebra is given by
`TauCeti.CurrentAlgebra.evalConnection_functionCoordChange_map`. -/
def functionCoordChange (φ : FormalCoordinate K) :
    LaurentCoordinateAlgebra ι K ≃A[K] LaurentCoordinateAlgebra ι K where
  __ := functionSubst hρ b hκb φ
  invFun := functionSubst hρ b hκb φ⁻¹
  left_inv g := (functionSubst_mul hρ b hκb φ⁻¹ φ g).symm.trans <| by
    rw [inv_mul_cancel, functionSubst_one]
  right_inv g := (functionSubst_mul hρ b hκb φ φ⁻¹ g).symm.trans <| by
    rw [mul_inv_cancel, functionSubst_one]
  continuous_toFun := continuous_pullback _ _ _
  continuous_invFun := continuous_pullback _ _ _

/-- **The values of the action**: over a commutative `K`-algebra `S`, the value of `g` moved by `φ`
at `d + A dt` is the value of `g` at `d + A^φ dt`. -/
theorem evalConnection_functionCoordChange_map (φ : FormalCoordinate K) {S : Type*} [CommRing S]
    [Algebra K S] (A : S⸨X⸩ ⊗[K] 𝔤) (g : LaurentCoordinateAlgebra ι K) :
    evalConnection b κ A (functionCoordChange hρ b hκb φ g) =
      evalConnection b κ (connectionCoordChange hρ (FormalCoordinate.map (algebraMap K S) φ) A)
        g :=
  evalConnection_functionSubst hρ b hκb φ A g

/-- The values of the action at the connections over `K`. -/
@[simp]
theorem evalConnection_functionCoordChange (φ : FormalCoordinate K) (A : currentAlgebra K 𝔤)
    (g : LaurentCoordinateAlgebra ι K) :
    evalConnection b κ A (functionCoordChange hρ b hκb φ g) =
      evalConnection b κ (connectionCoordChange hρ φ A) g := by
  simpa using evalConnection_functionCoordChange_map hρ b hκb φ A g

@[simp]
theorem functionCoordChange_one : functionCoordChange hρ b hκb 1 = .refl K _ :=
  ContinuousAlgEquiv.ext <| funext <| functionSubst_one hρ b hκb

/-- **Formal coordinates act on functions from the left**: `φ ∘ ψ` acts by `ψ` followed by `φ`. -/
@[simp]
theorem functionCoordChange_mul (φ ψ : FormalCoordinate K) :
    functionCoordChange hρ b hκb (φ * ψ) =
      (functionCoordChange hρ b hκb ψ).trans (functionCoordChange hρ b hκb φ) :=
  ContinuousAlgEquiv.ext <| funext <| functionSubst_mul hρ b hκb φ ψ

@[simp]
theorem functionCoordChange_symm (φ : FormalCoordinate K) :
    (functionCoordChange hρ b hκb φ).symm = functionCoordChange hρ b hκb φ⁻¹ :=
  ContinuousAlgEquiv.ext <| funext fun _ ↦ (rfl)

@[simp]
theorem functionCoordChange_inv_apply_self (φ : FormalCoordinate K)
    (g : LaurentCoordinateAlgebra ι K) :
    functionCoordChange hρ b hκb φ⁻¹ (functionCoordChange hρ b hκb φ g) = g := by
  rw [← functionCoordChange_symm, ContinuousAlgEquiv.symm_apply_apply]

@[simp]
theorem functionCoordChange_apply_inv_self (φ : FormalCoordinate K)
    (g : LaurentCoordinateAlgebra ι K) :
    functionCoordChange hρ b hκb φ (functionCoordChange hρ b hκb φ⁻¹ g) = g := by
  rw [← functionCoordChange_symm, ContinuousAlgEquiv.apply_symm_apply]

/-! ### Invariance of the bracket -/

/-- **The action on linear functions**: the linear function `H_x` is carried to the affine function
`H_y - Res κ((φ'' / φ') ρ, x) dt`, where `y` is the image of `x` under the inverse of the graded
action of `φ`, the graded action of `φ⁻¹`. -/
theorem functionCoordChange_hamiltonian (hκ : κ.lieInvariant 𝔤) (φ : FormalCoordinate K)
    (x : currentAlgebra K 𝔤) :
    functionCoordChange hρ b hκb φ (hamiltonian b x) =
      hamiltonian b (gradedCoordChange hρ φ⁻¹ x) - algebraMap K _ (residueProductPairing K 𝔤 κ
        ((relativeLaurentSeriesDerivation K K).logDeriv (.ofMul φ.derivativeUnit) • 1 ⊗ₜ ρ) x) := by
  obtain _ | _ := subsingleton_or_nontrivial 𝔤
  · rw [Subsingleton.elim x 0]
    simp only [map_zero, sub_zero]
  have := Module.End.charZero_of_isInternal_eigenspace_intCast hρ
  obtain ⟨y, rfl⟩ : ∃ y, gradedCoordChange hρ φ y = x := (gradedCoordChange hρ φ).surjective x
  refine ext_of_forall_evalConnection_eq b hκb fun A ↦ ?_
  simp only [evalConnection_functionCoordChange, evalConnection_hamiltonian,
    connectionCoordChange_eq_sub, gradedCoordChange_inv_apply_self, map_sub, LinearMap.sub_apply,
    residueProductPairing_derivativeUnit_smul_gradedCoordChange hρ hκ, AlgHom.commutes,
    Algebra.algebraMap_self_apply]

/-- **The affine Poisson bracket does not depend on the coordinate**: every formal coordinate acts
on the functions of connections by a Poisson automorphism. -/
theorem isPoissonHom_functionCoordChange (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm)
    (φ : FormalCoordinate K) :
    (affinePoisson b hκ hκs).IsPoissonHom (affinePoisson b hκ hκs)
      (functionCoordChange hρ b hκb φ).toAlgEquiv := by
  have hc (f) : Continuous (affinePoisson b hκ hκs f) :=
    (continuous_affinePoisson b hκ hκs).comp (.prodMk_right f)
  -- By continuity it suffices to compare the brackets of linear functions.
  refine PoissonBracket.isPoissonHom_of_dense_adjoin dense_adjoin_range_coord
    (functionCoordChange hρ b hκb φ).continuous hc hc ?_
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  simp only [← hamiltonian_single_tmul b]
  generalize HahnSeries.single (-1 - p.2) (1 : K) ⊗ₜ[K] b p.1 = x
  generalize HahnSeries.single (-1 - q.2) (1 : K) ⊗ₜ[K] b q.1 = y
  obtain _ | _ := subsingleton_or_nontrivial 𝔤
  · rw [Subsingleton.elim y 0]
    simp only [map_zero]
  have := Module.End.charZero_of_isInternal_eigenspace_intCast hρ
  obtain ⟨u, rfl⟩ : ∃ u, gradedCoordChange hρ φ u = x := (gradedCoordChange hρ φ).surjective x
  obtain ⟨v, rfl⟩ : ∃ v, gradedCoordChange hρ φ v = y := (gradedCoordChange hρ φ).surjective y
  refine ext_of_forall_evalConnection_eq b hκb fun A ↦ ?_
  -- The scalar terms of the images of linear functions do not contribute to the bracket.
  have hl : affinePoisson b hκ hκs
      (functionCoordChange hρ b hκb φ (hamiltonian b (gradedCoordChange hρ φ u)))
      (functionCoordChange hρ b hκb φ (hamiltonian b (gradedCoordChange hρ φ v))) =
        affinePoisson b hκ hκs (hamiltonian b u) (hamiltonian b v) := by
    simp only [functionCoordChange_hamiltonian hρ b hκb hκ, gradedCoordChange_inv_apply_self,
      map_sub, PoissonBracket.map_algebraMap, Derivation.map_algebraMap, sub_zero]
  -- Changes of coordinate intertwine the covariant derivatives.
  simp only [AlgEquiv.coe_toAlgHom, ContinuousAlgEquiv.coe_toAlgEquiv, hl,
    evalConnection_functionCoordChange, evalConnection_affinePoisson_hamiltonian_hamiltonian,
    vectorFieldDerivation_one, ofDerivation_gradedCoordChange_add_lie,
    residueProductPairing_derivativeUnit_smul_gradedCoordChange hρ hκ]

end Action

end TauCeti.CurrentAlgebra
