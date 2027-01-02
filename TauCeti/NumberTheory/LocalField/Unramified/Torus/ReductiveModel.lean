/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Torus
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Character
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Torus.Splitting
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.GaloisPoints
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField

/-!
# The rational points of an unramified torus and its reductive model

Let `E` be a nonarchimedean local field and let `T` be a torus over `E` with a reductive model `𝒢`
over `𝒪[E]`. Then `T` splits over the completed maximal unramified extension `Breve E`, and the
integral points `𝒢(𝒪[E])` are the kernel of the valuation of `T(E)`, whose values are the
cocharacters of `T` over `Breve E` fixed by the Frobenius. These are the cocharacters of `T` over
`E`, so a uniformizer `π` of `E` gives the decomposition
`T(E) = {ν(π) | ν a cocharacter of T over E} · 𝒢(𝒪[E])`. The cocharacters extend to `𝒢`, and the
decomposition is also stated for a torus over `𝒪[E]`.

## Main results

* `TauCeti.IntegralModel.SmoothModel.IsReductive.splitsOver_breve`: `T` splits over `Breve E`.
* `TauCeti.IntegralModel.SmoothModel.IsReductive.integralPoints_eq_ker_torusValuation`: the integral
  points are the points of trivial valuation.
* `TauCeti.IntegralModel.SmoothModel.IsReductive.exists_inv_pointsHom_mul_mem_integralPoints`: the
  decomposition of `T(E)`.
* `TauCeti.reductiveCommHopfAlgPropertyOver.exists_pointsHom_mul_mapValue_eq`: the decomposition of
  the `E`-points of a torus over `𝒪[E]`, with cocharacters over `𝒪[E]`.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §1.2 and §3.3.
* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §9.5.
-/

public section

open CategoryTheory TauCeti.Cocharacter TauCeti.MaxUnramifiedCompletion ValuativeRel
open scoped TensorProduct

universe u

namespace TauCeti

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

namespace IntegralModel.SmoothModel

variable {T : FiniteTypeCommHopfAlgCat.{u, u} E}

/-- **A torus over a nonarchimedean local field `E` with a reductive model over `𝒪[E]` splits over
the completed maximal unramified extension of `E`.** -/
theorem IsReductive.splitsOver_breve {𝒢 : SmoothModel 𝒪[E] E T}
    (h𝒢 : 𝒢.IsReductive) (hT : torusCommHopfAlgProperty E T) :
    MultiplicativeType.SplitsOver E (Breve E) T :=
  have : @IsScalarTower 𝒪[E] E (Breve E) _ Algebra.toSMul Algebra.toSMul := inferInstance
  have : @IsScalarTower 𝒪[E] 𝒪[Breve E] (Breve E) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun _ ↦ rfl
  h𝒢.splitsOver hT 𝒪[Breve E] (Breve E)

/-- **The integral points of a reductive model of a torus are the points of trivial valuation.** -/
theorem IsReductive.integralPoints_eq_ker_torusValuation
    {𝒢 : SmoothModel 𝒪[E] E T} (h𝒢 : 𝒢.IsReductive)
    (hsplit : MultiplicativeType.SplitsOver E (Breve E) T) :
    𝒢.integralPoints = (torusValuation hsplit).ker := by
  have := hsplit.isCocomm
  rw [h𝒢.integralPoints_eq_compactElements, compactElements_eq_ker_torusValuation hsplit]

/-- **The rational points of an unramified torus.** Let `𝒢` be a reductive model over `𝒪[E]` of a
torus `T` and let `π` be a uniformizer of `E`. Every `t ∈ T(E)` is the product of `ν(π)`, for a
cocharacter `ν` of `T` over `E`, and a point of `𝒢(𝒪[E])`. -/
theorem IsReductive.exists_inv_pointsHom_mul_mem_integralPoints
    [Coalgebra.IsCocomm E T] {𝒢 : SmoothModel 𝒪[E] E T}
    (h𝒢 : 𝒢.IsReductive) {π : Eˣ} (hπ : IsUniformizer E π) (t : WithConv (T →ₐ[E] E)) :
    ∃ ν : T →ₐc[E] LaurentPolynomial E, (pointsHom E ν π)⁻¹ * t ∈ 𝒢.integralPoints := by
  have hT : torusCommHopfAlgProperty E T := h𝒢.genericFiber.torus_of_geometricallySolvable
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm _ _)
  have hsplit := h𝒢.splitsOver_breve hT
  let c := torusValuation hsplit t
  obtain ⟨ν, hν⟩ := (MultiplicativeType.mem_fixedCocharacters_iff_exists
    (FaithfulSMul.algebraMap_injective _ _) (fixedPoints_frobenius E) hsplit).mp c.property
  refine ⟨ν, ?_⟩
  rw [h𝒢.integralPoints_eq_ker_torusValuation hsplit, MonoidHom.mem_ker, map_mul, map_inv,
    ← MultiplicativeType.pointOfFixedCocharacter_eq_pointsHom (fixedPoints_frobenius E) hsplit hν,
    torusValuation_pointOfFixedCocharacter hsplit hπ, inv_mul_cancel]

end IntegralModel.SmoothModel

/-- **The `E`-points of a torus over `𝒪[E]`.** Let `T = Spec A` be a commutative reductive group
over `𝒪[E]`, that is, a torus, and let `π` be a uniformizer of `E`. Every `t ∈ T(E)` is the product
of `ν(π)`, for a cocharacter `ν` of `T` over `𝒪[E]`, and a point of `T(𝒪[E])`. -/
theorem reductiveCommHopfAlgPropertyOver.exists_pointsHom_mul_mapValue_eq
    {A : FiniteTypeCommHopfAlgCat.{u, u} 𝒪[E]} (hA : reductiveCommHopfAlgPropertyOver 𝒪[E] A)
    [Coalgebra.IsCocomm 𝒪[E] A] {π : Eˣ} (hπ : IsUniformizer E π) (t : WithConv (A →ₐ[𝒪[E]] E)) :
    ∃ (ν : A →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]) (s : WithConv (A →ₐ[𝒪[E]] 𝒪[E])),
      pointsHom E ν π * AlgHom.mapValue (Algebra.ofId 𝒪[E] E) s = t := by
  let 𝒢 : IntegralModel.SmoothModel 𝒪[E] E (FiniteTypeCommHopfAlgCat.baseChange (K := E) A) :=
    ⟨A, hA.smooth, Iso.refl _⟩
  have h𝒢 : 𝒢.IsReductive :=
    IntegralModel.SmoothModel.isReductive_of_reductiveCommHopfAlgPropertyOver hA
  have : Coalgebra.IsCocomm E (FiniteTypeCommHopfAlgCat.baseChange (K := E) A) :=
    inferInstanceAs (Coalgebra.IsCocomm E (E ⊗[𝒪[E]] A))
  have hT := h𝒢.genericFiber.torus_of_geometricallySolvable
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm _ _)
  obtain ⟨ν', hν'⟩ := h𝒢.exists_inv_pointsHom_mul_mem_integralPoints hπ
    (AlgHom.baseChangePointsMulEquiv t)
  have hinj := FaithfulSMul.algebraMap_injective 𝒪[E] E
  let e := AddMonoidAlgebra.scalarTensorBialgEquiv 𝒪[E] E (G := ℤ)
  let φ : E ⊗[𝒪[E]] A →ₐc[E] E ⊗[𝒪[E]] LaurentPolynomial 𝒪[E] := e.symm.toBialgHom.comp ν'
  obtain ⟨ν, hν, -⟩ := BialgHom.existsUnique_one_tmul_eq_of_adjoin_eq_top hinj
    (Algebra.adjoin_univ 𝒪[E] A) φ fun a _ ↦
      (h𝒢.exists_one_tmul_eq_apply_one_tmul hT φ a).imp fun _ ↦ Eq.symm
  have hνν' : ν.baseChangeCocharacter E = ν' := by
    refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s x ↦ ?_)
    have h : ν' (1 ⊗ₜ x) = AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId 𝒪[E] E) (ν x) := by
      simpa [φ, e] using congrArg e (hν x)
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    simp [h]
  obtain ⟨s, hs⟩ := IntegralModel.mem_integralPoints_iff_exists.mp
    ((IntegralModel.SmoothModel.mem_integralPoints_iff_mapDomain _ _).mp hν')
  refine ⟨ν, s, (AlgHom.baseChangePointsMulEquiv (K := E)).injective ?_⟩
  rw [map_mul, baseChangePointsMulEquiv_pointsHom, hνν']
  have hs' : AlgHom.baseChangePointsMulEquiv (K := E) (AlgHom.mapValue (Algebra.ofId 𝒪[E] E) s) =
      (pointsHom E ν' π)⁻¹ * AlgHom.baseChangePointsMulEquiv t := by
    rw [AlgHom.pointsBaseChange_def] at hs
    -- The generic fibre of `𝒢` is identified with `T` by the identity.
    exact hs.trans (WithConv.ofConv_injective (AlgHom.ext fun x ↦
      BialgHom.mapDomain_apply_apply _ _ _))
  rw [hs', mul_inv_cancel_left]

end TauCeti
