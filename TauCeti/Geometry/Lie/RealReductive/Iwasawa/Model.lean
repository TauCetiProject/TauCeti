/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Solvable
import TauCeti.Analysis.InnerProductSpace.Spectral.Triangularization
import TauCeti.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Triangular matrix models of a real reductive group

Let `θ` be a Cartan involution of a real Lie group `G`, let `𝔞` be an abelian subspace of the
`-1`-eigenspace `𝔭` of its differential, and let `𝔫` be a Lie subalgebra of the Lie algebra `𝔤` of
`G` normalized by `𝔞` which meets the centralizer `𝔤_0` of `𝔞` trivially. Then `𝔞 + 𝔫` is solvable
and `𝔫` acts nilpotently in every finite-dimensional representation of `𝔤`. In the matrix-cover
model of `θ` the elements of `𝔞` are commuting symmetric matrices. So a change of orthonormal basis
gives a matrix model of `G` in which

* the fixed subgroup `K` of `θ` is orthogonal,
* `𝔞` is diagonal, and
* `𝔫` is strictly upper triangular

(`TauCeti.Lie.CartanInvolution.exists_triangular_model`). This model is used to show that `exp 𝔫` is
a closed connected subgroup of `G` with Lie algebra `𝔫`
(`TauCeti.Lie.CartanInvolution.expSubgroup`).

## Main results

* `TauCeti.Lie.CartanInvolution.iSup_restrictedRootSpace_eq_top`: the restricted root spaces of `𝔞`
  span `𝔤`.
* `TauCeti.Lie.CartanInvolution.exists_triangular_model`: the triangular matrix model.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open Module Matrix NormedSpace
open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Lie.CartanInvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (θ : CartanInvolution I G)
  {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
  {𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}

/-- The restricted root spaces of an abelian subspace `𝔞` of `𝔭` span the Lie algebra. -/
theorem iSup_restrictedRootSpace_eq_top (h𝔞 : 𝔞 ≤ θ.differential.cartanP)
    (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0) : ⨆ μ : Dual ℝ 𝔞, 𝔞.restrictedRootSpace μ = ⊤ :=
  have := I.t2Space_of_lieGroup (G := G) ∞
  have := finiteDimensional_leftInvariantDerivation (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  θ.isReductiveCartanInvolution_differential.iSup_restrictedRootSpace_eq_top h𝔞 hab

/-- A change of orthonormal basis of the matrix-cover model of `θ` makes `𝔞` diagonal and `𝔫`
strictly upper triangular. -/
private theorem exists_starAlgEquiv_isDiag_strictBlockTriangular [T2Space G]
    (h𝔞 : 𝔞 ≤ θ.differential.cartanP) (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0)
    (h𝔫 : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔫, ⁅X, Y⁆ ∈ 𝔫) (h0 : Disjoint (𝔞.restrictedRootSpace 0) 𝔫.toSubmodule) :
    ∃ (n : ℕ) (Ψ : Matrix (Fin θ.model.N) (Fin θ.model.N) ℝ ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ),
      (∀ X ∈ 𝔞, (Ψ (θ.model.lieHom I X)).IsDiag) ∧
      ∀ Y ∈ 𝔫, (Ψ (θ.model.lieHom I Y)).StrictBlockTriangular id := by
  have := finiteDimensional_leftInvariantDerivation (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  -- `𝔫` acts nilpotently in every finite-dimensional representation
  have hnil {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (f : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ End ℝ V) {Y} (hY : Y ∈ 𝔫) : IsNilpotent (f Y) := by
    let _ := LieRingModule.compLieHom V f
    have _ := LieModule.compLieHom V f
    have h : LieModule.toEnd ℝ (LeftInvariantDerivation I G) V Y = f Y := LinearMap.ext fun v ↦ by
      rw [LieModule.toEnd_apply_apply, LieRingModule.compLieHom_apply, Module.End.lie_apply]
    rw [← h]
    exact LieSubalgebra.isNilpotent_toEnd_of_disjoint_restrictedRootSpace_zero
      (θ.iSup_restrictedRootSpace_eq_top h𝔞 hab) h𝔫 h0 hab V hY
  let M := θ.model
  let V := EuclideanSpace ℝ (Fin M.N)
  let Φ : Matrix (Fin M.N) (Fin M.N) ℝ ≃⋆ₐ[ℝ] End ℝ V :=
    (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin M.N) ℝ)).symm
  let ρ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ End ℝ V :=
    (Φ.toAlgEquiv : Matrix (Fin M.N) (Fin M.N) ℝ →ₐ[ℝ] End ℝ V).toLieHom.comp (M.lieHom I)
  have hρ (X) : ρ X = Φ (M.lieHom I X) := rfl
  obtain ⟨b, χ, hdiag, hupper⟩ :=
    (𝔫.map ρ).exists_orthonormalBasis_apply_eq_smul_and_inner_apply_eq_zero (V := V)
      (T := fun X : 𝔞 ↦ ρ X) (by
        rintro _ ⟨Y, hY, rfl⟩
        exact hnil ρ hY)
      (fun X ↦ by
        have hsa : IsSelfAdjoint (M.lieHom I X) :=
          θ.mem_cartanP_differential_iff_isSelfAdjoint.1
            (h𝔞 X.property)
        exact (LinearMap.isSymmetric_iff_isSelfAdjoint _).2 (hρ X ▸ hsa.map Φ))
      (fun X Y _ ↦ by
        have h := congrArg ρ (hab X X.property Y Y.property)
        rw [LieHom.map_lie, map_zero, LieRing.of_associative_ring_bracket, sub_eq_zero] at h
        exact h)
      (by
        rintro X _ ⟨Y, hY, rfl⟩
        exact ⟨⁅(X : LeftInvariantDerivation I G), Y⁆, h𝔫 X X.property Y hY,
          LieHom.map_lie ρ _ _⟩)
  let n := finrank ℝ V
  let Ψ : Matrix (Fin M.N) (Fin M.N) ℝ ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    Φ.trans (LinearMap.toMatrixOrthonormal b)
  have hΨ (X) (i j) : Ψ (M.lieHom I X) i j = inner ℝ (b i) (ρ X (b j)) := by
    rw [hρ]
    exact LinearMap.toMatrixOrthonormal_apply_apply b _ i j
  refine ⟨n, Ψ, fun X hX i j hij ↦ ?_, fun Y hY i j hij ↦ ?_⟩
  · refine (hΨ X i j).trans ?_
    rw [hdiag ⟨X, hX⟩ j, inner_smul_right, b.inner_eq_ite, ite_eq_right hij, mul_zero]
  · exact (hΨ Y i j).trans (hupper _ ⟨Y, hY, rfl⟩ i j hij)

/-- **Triangular matrix model.** Let `θ` be a Cartan involution of `G` with fixed subgroup `K`, let
`𝔞` be an abelian subspace of `𝔭`, and let `𝔫` be a Lie subalgebra normalized by `𝔞` which meets
the centralizer of `𝔞` trivially. There are a continuous homomorphism `φ : G → GL n ℝ` with finite
kernel and an injective Lie algebra homomorphism `f` from the Lie algebra of `G` to `n × n`
matrices, with `exp (f X) = φ (exp X)`, such that `φ` maps `K` to orthogonal matrices, `f` maps `𝔞`
to diagonal matrices, and `f` maps `𝔫` to strictly upper triangular matrices. -/
theorem exists_triangular_model [T2Space G] (h𝔞 : 𝔞 ≤ θ.differential.cartanP)
    (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0) (h𝔫 : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔫, ⁅X, Y⁆ ∈ 𝔫)
    (h0 : Disjoint (𝔞.restrictedRootSpace 0) 𝔫.toSubmodule) :
    ∃ (n : ℕ) (φ : G →ₜ* GL (Fin n) ℝ)
      (f : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ),
      Finite (φ : G →* GL (Fin n) ℝ).ker ∧ Function.Injective f ∧
      (∀ X, exp (f X) = (φ (lieExp X) : Matrix (Fin n) (Fin n) ℝ)) ∧
      (∀ k ∈ θ.fixedSubgroup, φ k ∈ unitarySubgroup (GL (Fin n) ℝ)) ∧
      (∀ X ∈ 𝔞, (f X).IsDiag) ∧
      (∀ Y ∈ 𝔫, (f Y).StrictBlockTriangular id) := by
  obtain ⟨n, Ψ, hdiag, hupper⟩ := θ.exists_starAlgEquiv_isDiag_strictBlockTriangular h𝔞 hab h𝔫 h0
  let M := θ.model
  have hΨc : Continuous Ψ :=
    (Ψ.toAlgEquiv.toLinearMap).continuous_of_finiteDimensional
  let ψ : GL (Fin M.N) ℝ →* GL (Fin n) ℝ :=
    Units.map (Ψ : Matrix (Fin M.N) (Fin M.N) ℝ →* Matrix (Fin n) (Fin n) ℝ)
  have hψ : Continuous ψ := Continuous.units_map _ hΨc
  let φ : G →ₜ* GL (Fin n) ℝ :=
    { toMonoidHom := ψ.comp (M.toGL : G →* GL (Fin M.N) ℝ)
      continuous_toFun := hψ.comp (map_continuous M.toGL) }
  have hφ (g) : (φ g : Matrix (Fin n) (Fin n) ℝ) =
      Ψ ((M.toGL g : GL (Fin M.N) ℝ) : Matrix (Fin M.N) (Fin M.N) ℝ) := rfl
  let f : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ :=
    (Ψ.toAlgEquiv :
      Matrix (Fin M.N) (Fin M.N) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ).toLieHom.comp
      (M.lieHom I)
  have hf (X) : f X = Ψ (M.lieHom I X) := rfl
  refine ⟨n, φ, f, ?_, Ψ.injective.comp M.lieHom_injective, fun X ↦ ?_, fun k hk ↦ ?_,
    hdiag, hupper⟩
  · refine Set.Finite.subset (s := (M.π.ker : Set G)) M.finite_ker fun g hg ↦ ?_
    have h : Ψ ((M.toGL g : GL (Fin M.N) ℝ) : Matrix (Fin M.N) (Fin M.N) ℝ) = Ψ 1 :=
      (congrArg Units.val (MonoidHom.mem_ker.1 hg)).trans (map_one Ψ).symm
    rw [M.toGL_apply] at h
    exact MonoidHom.mem_ker.2 (Subtype.ext (Units.ext (Ψ.injective h)))
  · rw [hf, hφ, FiniteCartanMatrixModel.toGL_apply, ← M.exp_lieHom X]
    open scoped Matrix.Norms.Operator in
    exact (NormedSpace.map_exp Ψ hΨc _).symm
  · rw [θ.fixedSubgroup_eq_compactSubgroup, M.mem_compactSubgroup_iff, ← M.toGL_apply,
      mem_unitarySubgroup_GL_iff_mem_unitaryGroup] at hk
    exact mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 (Unitary.map_mem Ψ hk)

end TauCeti.Lie.CartanInvolution
