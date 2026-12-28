/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.MaslovIndex
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Path
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Loop
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Pair

/-!
# The Robbin–Salamon index of a loop of Lagrangian subspaces is its Maslov index

Let `E` be a finite-dimensional complex inner product space, with the symplectic form
`Im ⟪·, ·⟫`. Its Lagrangian subspaces are maximal totally real, so a path of Lagrangian subspaces
`Λ` (`TauCeti.SymplecticForm.LagrangianPath`) is also a path of maximal totally real subspaces
(`TauCeti.SymplecticForm.LagrangianPath.toTotallyRealPath`). Two integer invariants are then
attached to a closed path: the native Maslov index of the loop
(`TauCeti.TotallyRealLoop.maslovIndex`), the degree of its loop of Maslov phases
`t ↦ det² (Λ t)`, and the Robbin–Salamon index `μ(Λ, L)` of the path relative to a constant
Lagrangian subspace `L` (`TauCeti.SymplecticForm.LagrangianPath.pairMaslovIndex`). This file shows
that they agree:

* **The path comparison.** For two paths `Λ` and `Λ'` of Lagrangian subspaces with the same
  endpoints and every Lagrangian subspace `L`, the relative Maslov index of `Λ` and `Λ'` is
  `μ(Λ, L) - μ(Λ', L)`
  (`TauCeti.SymplecticForm.LagrangianPath.relativeMaslovIndex_toTotallyRealPath`).
* **The loop comparison.** For a closed path `Λ` and every Lagrangian subspace `L`, the native
  Maslov index of the loop `Λ` is `μ(Λ, L)`
  (`TauCeti.SymplecticForm.LagrangianPath.maslovIndex_toTotallyRealLoop`).

So the closed-loop specialization of the Robbin–Salamon index has the sign and normalization of
the native loop invariant, which counts half-turns of the determinant of a frame. In particular
on any finite-dimensional symplectic vector space, the index `μ(Λ, L)` of a closed path `Λ` of
Lagrangian subspaces is an integer that does not depend on the Lagrangian subspace `L`
(`TauCeti.SymplecticForm.LagrangianPath.exists_int_forall_pairMaslovIndex_const_eq`). Conversely,
since every loop of maximal totally real subspaces of `ℂⁿ` deforms to a Lagrangian loop with the
same Maslov index (`TauCeti.TotallyRealLoop.exists_unitary_maslovIndex_eq`), the Maslov index of
every such loop is the Robbin–Salamon index of a closed path of Lagrangian subspaces
(`TauCeti.TotallyRealLoop.exists_lagrangianPath_maslovIndex_eq_pairMaslovIndex`).

The proof reads both indices in the coordinates `e : E ≃ ℂⁿ` of an orthonormal basis, a
complex-linear isometry and hence a symplectomorphism of the forms `Im ⟪·, ·⟫`. There `Λ` and
`Λ'` have paths `γ` and `γ'` of unitary frames, and `L` a unitary frame `O`. The index `μ(Λ, L)`
is Souriau's index of the path `O⁻¹ γ` relative to `ℝⁿ`, and the relative Maslov index of the
paths of Lagrangians `t ↦ O⁻¹ γ t ℝⁿ` and `t ↦ O⁻¹ γ' t ℝⁿ`, which are the images of `Λ` and `Λ'`
under the complex-linear isomorphism `O⁻¹ e`, is the difference of their Souriau indices
(`Matrix.UnitaryGroup.relativeMaslovIndex_realImagePath`). The loop comparison is the path
comparison against the constant path at `Λ 0`, whose Robbin–Salamon index vanishes by the zero
axiom and whose loop has Maslov index zero.

## Main declarations

* `TauCeti.SymplecticForm.LagrangianPath.toTotallyRealPath`: a path of Lagrangian subspaces of `E`,
  read as a path of maximal totally real subspaces.
* `TauCeti.SymplecticForm.LagrangianPath.relativeMaslovIndex_toTotallyRealPath`: the path
  comparison.
* `TauCeti.SymplecticForm.LagrangianPath.maslovIndex_toTotallyRealLoop`: the loop comparison.
* `TauCeti.SymplecticForm.LagrangianPath.exists_int_forall_pairMaslovIndex_const_eq`: on any
  finite-dimensional symplectic vector space, the index of a closed path relative to a constant
  Lagrangian subspace is an integer independent of that subspace.
* `TauCeti.TotallyRealLoop.exists_lagrangianPath_maslovIndex_eq_pairMaslovIndex`: the Maslov index
  of a loop of maximal totally real subspaces of `ℂⁿ` is the Robbin–Salamon index of a closed path
  of Lagrangian subspaces.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827--844,
  Section 2 (for a loop, the index relative to a fixed Lagrangian subspace is the Maslov index of
  the loop, independently of the subspace).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.3 (the Maslov index of loops of Lagrangian subspaces as the
  degree of `det²`).
-/

public section

noncomputable section

open Matrix Matrix.UnitaryGroup
open scoped unitInterval

namespace TauCeti.SymplecticForm.LagrangianPath

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The coordinates of a path of Lagrangian subspaces of `E` in a unitary frame: the images of `Λ`
under a complex-linear isometry `e` onto `ℂⁿ` are the images `γ t ℝⁿ` of a path `γ` of unitary
matrices, and the images under `O⁻¹ e`, for a unitary matrix `O`, are those of `O⁻¹ γ`. -/
private theorem exists_path_realImage_eq_map {n : Type*} [Fintype n] [DecidableEq n]
    (Λ : (imInnerSymplecticForm E).LagrangianPath) (e : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ n) :
    ∃ (U₀ U₁ : unitaryGroup n ℂ) (γ : Path U₀ U₁),
      (∀ t, (γ t : Matrix n n ℂ).realImage =
        (Λ t).map (e.toLinearEquiv.restrictScalars ℝ : E →ₗ[ℝ] EuclideanSpace ℂ n)) ∧
      ∀ (O : unitaryGroup n ℂ) t, (((Path.refl O).inv.mul γ t : unitaryGroup n ℂ) :
          Matrix n n ℂ).realImage =
        (Λ t).map ((e.toLinearEquiv.trans
          (((O⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ).toEuclideanCLE
            (det_isUnit O⁻¹).ne_zero).toLinearEquiv : E →ₗ[ℂ] EuclideanSpace ℂ n).restrictScalars
            ℝ) := by
  obtain ⟨U₀, U₁, γ, hγ⟩ :=
    Λ.exists_path_realImage_eq _ e.isSymplectomorphism_imInnerSymplecticForm
  refine ⟨U₀, U₁, γ, hγ, fun O t ↦ ?_⟩
  rw [Path.mul_apply, Path.inv_apply, Path.refl_apply, Submonoid.coe_mul, realImage_mul, hγ,
    ← Submodule.map_comp]
  congr 1
  ext v
  simp

/-- **A path of Lagrangian subspaces of a complex inner product space is a path of maximal totally
real subspaces.** For the symplectic form `Im ⟪·, ·⟫` of `E`, the subspaces `Λ t` of a path of
Lagrangian subspaces are moved by a continuous path of complex-linear automorphisms from one
maximal totally real subspace. -/
def toTotallyRealPath (Λ : (imInnerSymplecticForm E).LagrangianPath) : TotallyRealPath E where
  toFun := Λ
  exists_frame := by
    set e := (stdOrthonormalBasis ℂ E).repr
    obtain ⟨U₀, U₁, γ, hγ, -⟩ := Λ.exists_path_realImage_eq_map e
    -- The frames of the images of `Λ` in `ℂⁿ`, carried back to `E` by `e⁻¹`.
    obtain ⟨L₀, hL₀, A, hA, hP⟩ :=
      ((realImagePath γ).mapEquiv e.symm.toContinuousLinearEquiv).exists_frame
    refine ⟨L₀, hL₀, A, hA, fun t ↦ (Eq.trans ?_ (hP t))⟩
    rw [TotallyRealPath.mapEquiv_apply, realImagePath_apply, hγ, ← Submodule.map_comp]
    refine (Submodule.map_id _).symm.trans (congrArg₂ _ (LinearMap.ext fun v ↦ ?_) rfl)
    simp

@[simp]
theorem toTotallyRealPath_apply (Λ : (imInnerSymplecticForm E).LagrangianPath) (t : I) :
    Λ.toTotallyRealPath t = Λ t :=
  (rfl)

/-- **The path comparison.** For two paths `Λ` and `Λ'` of Lagrangian subspaces of `E` with the
same endpoints, the relative Maslov index of `Λ` and `Λ'`, read as paths of maximal totally real
subspaces, is the difference `μ(Λ, L) - μ(Λ', L)` of their Robbin–Salamon indices relative to any
constant Lagrangian subspace `L`. -/
theorem relativeMaslovIndex_toTotallyRealPath (Λ Λ' : (imInnerSymplecticForm E).LagrangianPath)
    (h₀ : Λ 0 = Λ' 0) (h₁ : Λ 1 = Λ' 1) {L : Submodule ℝ E}
    (hL : (imInnerSymplecticForm E).IsLagrangian L) :
    (Λ.toTotallyRealPath.relativeMaslovIndex Λ'.toTotallyRealPath (by simpa using h₀)
        (by simpa using h₁) : ℝ) =
      Λ.pairMaslovIndex (const _ hL) - Λ'.pairMaslovIndex (const _ hL) := by
  set e := (stdOrthonormalBasis ℂ E).repr
  have he := e.isSymplectomorphism_imInnerSymplecticForm
  obtain ⟨U₀, U₁, γ, hγ, hγO⟩ := Λ.exists_path_realImage_eq_map e
  obtain ⟨U₀', U₁', γ', hγ', hγ'O⟩ := Λ'.exists_path_realImage_eq_map e
  -- A unitary frame `O` of the image of `L`.
  obtain ⟨O, hO⟩ := exists_realImage_eq_of_isLagrangian (he.isLagrangian_map_iff.2 hL)
  have hδ (t : I) : ((Path.refl O t : unitaryGroup _ ℂ) : Matrix _ _ ℂ).realImage =
      (const _ hL t).map (e.toLinearEquiv.restrictScalars ℝ :
        E →ₗ[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E))) := by
    simpa using hO
  rw [Λ.pairMaslovIndex_eq _ _ he γ (Path.refl O) hγ hδ,
    Λ'.pairMaslovIndex_eq _ _ he γ' (Path.refl O) hγ' hδ, pairMaslovIndex_def,
    pairMaslovIndex_def, ← relativeMaslovIndex_realImagePath _ _
      (by rw [realImagePath_apply, realImagePath_apply, hγO, hγ'O, h₀])
      (by rw [realImagePath_apply, realImagePath_apply, hγO, hγ'O, h₁])]
  -- Both sides are relative indices of the images of `Λ` and `Λ'` under `O⁻¹ e`.
  exact_mod_cast (TotallyRealPath.relativeMaslovIndex_eq_of_map_linearEquiv
    Λ.toTotallyRealPath Λ'.toTotallyRealPath _ _ _
    (fun t ↦ by rw [realImagePath_apply, toTotallyRealPath_apply]; exact hγO O t)
    (fun t ↦ by rw [realImagePath_apply, toTotallyRealPath_apply]; exact hγ'O O t) _ _ _ _).symm

/-- **The loop comparison.** For a closed path `Λ` of Lagrangian subspaces of `E`, the Maslov
index of the loop `Λ` of maximal totally real subspaces, the degree of its loop of Maslov phases,
is the Robbin–Salamon index `μ(Λ, L)` of `Λ` relative to any constant Lagrangian subspace `L`. -/
theorem maslovIndex_toTotallyRealLoop (Λ : (imInnerSymplecticForm E).LagrangianPath)
    (h : Λ 0 = Λ 1) {L : Submodule ℝ E} (hL : (imInnerSymplecticForm E).IsLagrangian L) :
    ((Λ.toTotallyRealPath.toTotallyRealLoop (by simpa using h)).maslovIndex : ℝ) =
      Λ.pairMaslovIndex (const _ hL) := by
  -- Compare `Λ` with the constant path `Γ` at `Λ 0`.
  set Γ := const _ (Λ.isLagrangian 0)
  have hΓ : Γ.pairMaslovIndex (const _ hL) = 0 :=
    pairMaslovIndex_eq_zero_of_finrank_eq _ _ (k := Module.finrank ℝ ↥(Λ 0 ⊓ L)) fun t ↦ by
      rw [const_apply, const_apply]
  -- As loops, the relative index of `Λ` and `Γ` is the Maslov index of `Λ` minus that of the
  -- constant loop, which vanishes.
  have hloop := TotallyRealLoop.relativeMaslovIndex_toTotallyRealPath
    (Λ.toTotallyRealPath.toTotallyRealLoop (by simpa using h))
    (TotallyRealLoop.const (Λ.toTotallyRealPath.isMaximalTotallyReal 0)) (by simp)
  rw [TotallyRealLoop.maslovIndex_const, sub_zero] at hloop
  have hΓ' :
      (TotallyRealLoop.const (Λ.toTotallyRealPath.isMaximalTotallyReal 0)).toTotallyRealPath =
        Γ.toTotallyRealPath :=
    TotallyRealPath.ext fun t ↦ by simp [Γ]
  have hpath :=
    relativeMaslovIndex_toTotallyRealPath Λ Γ (by simp [Γ]) (by simpa [Γ] using h.symm) hL
  rw [hΓ, sub_zero] at hpath
  rw [← hloop, TotallyRealPath.relativeMaslovIndex_congr_right hΓ', ← hpath]
  simp only [TotallyRealPath.toTotallyRealLoop_toTotallyRealPath]

end InnerProductSpace

/-- **The index of a closed path relative to a constant Lagrangian subspace is an integer
independent of that subspace.** For a closed path `Λ` of Lagrangian subspaces of a
finite-dimensional symplectic vector space `(V, ω)`, there is an integer `k`, the Maslov index of
the loop `Λ`, such that `μ(Λ, L) = k` for every Lagrangian subspace `L`. -/
theorem exists_int_forall_pairMaslovIndex_const_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} (Λ : ω.LagrangianPath)
    (h : Λ 0 = Λ 1) :
    ∃ k : ℤ, ∀ (L : Submodule ℝ V) (hL : ω.IsLagrangian L),
      Λ.pairMaslovIndex (const ω hL) = k := by
  -- Read `Λ` in Darboux coordinates `f : (V, ω) ≃ (ℂᵐ, Im ⟪·, ·⟫)`.
  obtain ⟨m, f, hf⟩ := exists_isSymplectomorphism_euclideanSpace ω
  have hfΛ : Λ.map f hf 0 = Λ.map f hf 1 := by simp [h]
  refine ⟨((Λ.map f hf).toTotallyRealPath.toTotallyRealLoop (by simpa using hfΛ)).maslovIndex,
    fun L hL ↦ ?_⟩
  rw [maslovIndex_toTotallyRealLoop _ hfΛ (hf.isLagrangian_map_iff.2 hL), ← map_const hL f hf,
    pairMaslovIndex_map]

end TauCeti.SymplecticForm.LagrangianPath

namespace TauCeti.TotallyRealLoop

variable {n : Type*} [Fintype n]

/-- **The Maslov index of every loop of maximal totally real subspaces is a Robbin–Salamon index.**
Every loop `Λ` of maximal totally real subspaces of `ℂⁿ` has the Maslov index of a closed path
`Λ'` of Lagrangian subspaces for `Im ⟪·, ·⟫`, so that `μ(Λ) = μ(Λ', L)` for every Lagrangian
subspace `L`. -/
theorem exists_lagrangianPath_maslovIndex_eq_pairMaslovIndex
    (Λ : TotallyRealLoop (EuclideanSpace ℂ n)) :
    ∃ Λ' : (imInnerSymplecticForm (EuclideanSpace ℂ n)).LagrangianPath, Λ' 0 = Λ' 1 ∧
      ∀ (L : Submodule ℝ (EuclideanSpace ℂ n))
        (hL : (imInnerSymplecticForm (EuclideanSpace ℂ n)).IsLagrangian L),
        (Λ.maslovIndex : ℝ) = Λ'.pairMaslovIndex (SymplecticForm.LagrangianPath.const _ hL) := by
  classical
  -- Deform `Λ` to a loop `t ↦ U t ℝⁿ` of Lagrangian subspaces with the same Maslov index.
  obtain ⟨U, hU, Λ'', hΛ'', hμ⟩ := Λ.exists_unitary_maslovIndex_eq
  -- The unitary matrices `U t`, as linear maps preserving `Im ⟪·, ·⟫`.
  let Φ : I → EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n := fun t ↦
    ((UnitaryGroup.toLinearIsometryEquiv (U t)).toContinuousLinearEquiv :
      EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n).restrictScalars ℝ
  let Λ' : (imInnerSymplecticForm (EuclideanSpace ℂ n)).LagrangianPath :=
    { toFun := Λ''
      exists_frame := ⟨realSubspace n, isLagrangian_realSubspace, Φ,
        (ContinuousLinearMap.restrictScalarsIsometry ℂ _ _ ℝ ℝ).continuous.comp
          (UnitaryGroup.continuous_toLinearIsometryEquiv.comp hU),
        fun t u v ↦ (UnitaryGroup.toLinearIsometryEquiv
          (U t)).isSymplectomorphism_imInnerSymplecticForm.apply u v, fun t ↦ by
          rw [hΛ'' t, realImage_eq_map_toEuclideanCLE (det_isUnit (U t)).ne_zero]
          congr 1
          ext v
          simp [Φ]⟩ }
  have hΛ' : Λ' 0 = Λ' 1 := Λ''.toFun_zero_eq_toFun_one
  refine ⟨Λ', hΛ', fun L hL ↦ ?_⟩
  rw [← hμ, ← SymplecticForm.LagrangianPath.maslovIndex_toTotallyRealLoop Λ' hΛ' hL]
  congr 2
  exact TotallyRealLoop.ext fun t ↦ by simp [Λ']

end TauCeti.TotallyRealLoop
