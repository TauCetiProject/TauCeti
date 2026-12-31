/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
public import TauCeti.Algebra.Lie.TraceForm.CocharacterLattice
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# The cocharacter lattice in the Lie algebra of a reductive group

Let `π : D(X) → G` be a homomorphism from the diagonalizable group with character group `X` to an
affine group `G`. A homomorphism `y : X → ℤ` defines the cocharacter `λ_y` of `G`, the composite of
`π` with the cocharacter `𝔾ₘ → D(X)` dual to `y`. This file studies its derivative at `1`, an
element of the Lie algebra of `G` which is additive in `y`.

On every representation of `G` the derivative of `λ_y` is diagonalizable with integer eigenvalues,
and its eigenspace at `n` is the space of vectors of weight `n` for `λ_y`. If `G` is connected
reductive and `D(X)` is a split maximal torus, then these elements form a cocharacter lattice of
`Lie G` in the sense of `TauCeti.IsCocharacterLattice`.

## Main definitions

* `BialgHom.cocharacterTangent`: the derivative of `λ_y`, as an additive map of `y`.

## Main results

* `BialgHom.cocharacterTangent_eq_derivationComp`: it is the differential of the cocharacter `λ_y`
  at the unit tangent vector of `𝔾ₘ`.
* `BialgHom.cocharacterWeightSpace_eq_eigenspace_cocharacterTangent` and
  `BialgHom.iSup_eigenspace_cocharacterTangent`: the weight spaces of `λ_y` on a representation are
  the eigenspaces of its derivative at the integers, and they span.
* `BialgHom.range_tangentVector_le_span`: these derivatives span the tangent vectors of `D(X)`, if
  `X` is finitely generated and free.
* `TauCeti.SplitMaximalTorus.isCocharacterLattice_cocharacterTangent`: the cocharacter lattice of a
  split maximal torus of a reductive group in characteristic zero.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§8.17 and 13.18.
-/

public section

open LieAlgebra Module TauCeti

namespace BialgHom

variable {k H X : Type*} [Field k] [CommRing H] [Bialgebra k H] [AddCommGroup X]
  (π : H →ₐc[k] MonoidAlgebra k (Multiplicative X))

/-- The derivative at `1` of the cocharacter of `G` attached to a homomorphism `π : D(X) → G` and an
additive map `y : X → ℤ`, as an additive map of `y`. -/
noncomputable def cocharacterTangent :
    Dual ℤ X →+ Derivation k H (Bialgebra.CounitAlgebra k H k) :=
  ((Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ∘ₗ
    tangentVector π).toAddMonoidHom.comp
      (LinearMap.compRight ℤ (Algebra.linearMap ℤ k)).toAddMonoidHom

/-- The derivative of the cocharacter attached to `y` is the tangent vector of `π : D(X) → G` which
differentiates the character `x` to `y x`. -/
theorem cocharacterTangent_apply (y : Dual ℤ X) :
    cocharacterTangent π y =
      Derivation.cotangentLinearEquiv (B := k) (tangentVector π (Algebra.linearMap ℤ k ∘ₗ y)) :=
  (rfl)

/-- `cocharacterTangent π y` is the differential of the cocharacter attached to `y`, at the unit
tangent vector of `𝔾ₘ`. -/
theorem cocharacterTangent_eq_derivationComp (y : Dual ℤ X) :
    cocharacterTangent π y =
      derivationComp (B := k) (π.cocharacter (AddMonoidHom.toMultiplicative y.toAddMonoidHom))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) := by
  rw [cocharacterTangent_apply, cotangentLinearEquiv_tangentVector, ← cocharacter_id_comp,
    derivationComp_comp, LinearMap.comp_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext x
  rw [DiagonalizableGroup.tangentLinearEquiv_apply, algEquivSelf_derivationComp_apply,
    coe_toAlgHom, cocharacter_id_single, ← LaurentPolynomial.T,
    MultiplicativeGroup.tangentLinearEquiv_symm_apply_T, zsmul_one]
  rfl

/-- The tangent vectors of `π : D(X) → G` are spanned by the derivatives of the cocharacters, if `X`
is a finitely generated free group. -/
theorem range_tangentVector_le_span [Module.Free ℤ X] [Module.Finite ℤ X] :
    LinearMap.range (tangentVector π) ≤ Submodule.span k
      (Set.range fun y : Dual ℤ X ↦ tangentVector π (Algebra.linearMap ℤ k ∘ₗ y)) := by
  rintro _ ⟨c, rfl⟩
  let b := Free.chooseBasis ℤ X
  have hc : c = ∑ i, c (b i) • (Algebra.linearMap ℤ k ∘ₗ b.coord i) := b.ext fun j ↦ by
    simp [Finsupp.single_apply, apply_ite]
  rw [hc, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.coord i, rfl⟩)

variable (V : Type*) [AddCommGroup V] [Module k V] [Comodule k H V]

/-- The weight spaces on a representation of the cocharacter attached to `y` are the eigenspaces of
its derivative at the integers. -/
theorem cocharacterWeightSpace_eq_eigenspace_cocharacterTangent [CharZero k] (y : Dual ℤ X)
    (n : ℤ) :
    (π.cocharacter (AddMonoidHom.toMultiplicative y.toAddMonoidHom)).cocharacterWeightSpace V n =
      (Comodule.differential (R := k) (H := H) (M := V) (cocharacterTangent π y)).eigenspace
        (n : k) := by
  rw [cocharacterWeightSpace_eq_eigenspace, cocharacterTangent_eq_derivationComp]

/-- The derivative of a cocharacter acts on every representation with integer eigenvalues. -/
theorem iSup_eigenspace_cocharacterTangent (y : Dual ℤ X) :
    ⨆ n : ℤ, (Comodule.differential (R := k) (H := H) (M := V)
      (cocharacterTangent π y)).eigenspace (n : k) = ⊤ := by
  classical
  refine top_le_iff.mp ((DiagonalizableGroup.isInternal_weightSpace V
    π.toCoalgHom).submodule_iSup_eq_top.ge.trans (iSup_le fun x ↦ le_iSup_of_le (y x.toAdd) ?_))
  intro v hv
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [cocharacterTangent_apply, cotangentLinearEquiv_tangentVector, End.mem_eigenspace_iff,
    DiagonalizableGroup.differential_of_mem_weightSpace V π _ hv,
    DiagonalizableGroup.algEquivSelf_tangentLinearEquiv_symm_single]
  simp

end BialgHom

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-- **The cocharacter lattice of a reductive group.** Let `G` be connected reductive over a
field of characteristic zero. The derivatives of the cocharacters of a split maximal torus form a
cocharacter lattice of the Lie algebra of `G`. -/
theorem isCocharacterLattice_cocharacterTangent
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) :
    IsCocharacterLattice k
      (BialgHom.cocharacterTangent (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom) := by
  let X := ULift.{u} (Fin r) →₀ ℤ
  let π : H →ₐc[k] MonoidAlgebra k (Multiplicative X) := T.coordinateMap.hom
  -- Work in the dual of the cotangent space, where the root spaces are defined.
  let d : Dual ℤ X →+ Dual k (Bialgebra.CotangentSpace k H) :=
    (BialgHom.tangentVector π).toAddMonoidHom.comp
      (LinearMap.compRight ℤ (Algebra.linearMap ℤ k)).toAddMonoidHom
  let W (x : X) := Derivation.adjointWeightSpace π (Multiplicative.ofAdd x)
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let _ : DecidableEq (Multiplicative X) := Classical.decEq _
  have htop : ⨆ x, W x = ⊤ := (Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top
  have hW (x : X) : W x ≤ ⨅ y, (ad k _ (d y)).eigenspace ((y x : ℤ) : k) :=
    le_iInf fun y v hv ↦ End.mem_eigenspace_iff.mpr (BialgHom.lie_tangentVector π _ hv)
  have hinj : Function.Injective fun (x : X) (y : Dual ℤ X) ↦ ((y x : ℤ) : k) := fun x x' h ↦
    (Module.forall_dual_apply_eq_zero_iff ℤ (x - x')).mp (fun y ↦ by
      simpa [sub_eq_zero] using congrFun h y) |> sub_eq_zero.mp
  have hspan : LinearMap.range (BialgHom.tangentVector π) ≤ Submodule.span k (Set.range d) :=
    π.range_tangentVector_le_span
  suffices hd : IsCocharacterLattice k d by
    convert hd.map Derivation.cotangentDualLieEquiv
    exact AddMonoidHom.ext fun y ↦ (BialgHom.cocharacterTangent_apply π y).trans
      (Derivation.cotangentDualLieEquiv_apply _).symm
  exact {
    injective := fun y y' h ↦ LinearMap.ext fun x ↦ Int.cast_injective (α := k)
      (LinearMap.congr_fun (BialgHom.tangentVector_injective π T.surjective h) x)
    lie_eq_zero := fun y y' ↦ BialgHom.lie_tangentVector_tangentVector π _ _
    iSup_eigenspace_ad := fun y ↦ top_le_iff.mp <| htop ▸ iSup_le fun x ↦
      (hW x).trans ((iInf_le _ y).trans (le_iSup (fun n : ℤ ↦ (ad k _ (d y)).eigenspace (n : k)) _))
    mem_span_range := fun {x} hx ↦ by
      have h0 := iInf_eigenspace_eq_of_iSup_eq_top (fun y ↦ ad k _ (d y)) hW htop hinj 0
      refine hspan ((T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp
        (h0.le ((Submodule.mem_iInf _).mpr fun y ↦ ?_)))
      simpa using hx y
    exists_isSl2Triple := fun {c e} he hc ⟨y, hy⟩ ↦ by
      have hec : e ∈ ⨅ y, (ad k _ (d y)).eigenspace (c y) :=
        (Submodule.mem_iInf _).mpr fun y ↦ End.mem_eigenspace_iff.mpr (hc y)
      obtain ⟨x, rfl⟩ : c ∈ Set.range fun (x : X) (y : Dual ℤ X) ↦ ((y x : ℤ) : k) := by
        by_contra h
        exact he ((Submodule.mem_bot k).mp
          ((iInf_eigenspace_eq_bot_of_iSup_eq_top _ hW htop h).le hec))
      rw [iInf_eigenspace_eq_of_iSup_eq_top (fun y ↦ ad k _ (d y)) hW htop hinj x] at hec
      obtain ⟨h, hh, f, -, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH
        (α := x) (by rintro rfl; simp at hy) hec he
      exact ⟨h, hspan ((T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp hh),
        f, t⟩ }

end TauCeti.SplitMaximalTorus
