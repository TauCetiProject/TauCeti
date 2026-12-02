/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder.FrameChange
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov.Lagrangian
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basis

/-!
# Loops of linear symplectic maps preserving a Lagrangian subspace

Let `(V, ω)` be a finite-dimensional symplectic vector space and `L ⊆ V` a Lagrangian subspace. A
loop `g` of linear symplectic maps of `V` that preserves `L` at every time has Maslov index zero
(`TauCeti.SymplecticForm.maslovIndex_eq_zero_of_mapsTo`). Indeed, a basis of `L` extends to a
symplectic basis of `V` with `L` spanned by its first half
(`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_inl_eq`); in this basis the matrices of
`g` have a vanishing lower left block, and such loops of symplectic matrices have Maslov index
zero (`TauCeti.GLSymplectic.maslovIndex_eq_zero_of_toBlocks₂₁_eq_zero`).

So changing the frame of a path of linear symplectic maps by a loop preserving `L` does not change
its Conley–Zehnder index (`TauCeti.SymplecticForm.conleyZehnderIndex_frameChange_of_mapsTo`), by
the change of frame law `TauCeti.SymplecticForm.conleyZehnderIndex_frameChange`. This is the
linear algebra behind gradings read in frames adapted to a Lagrangian distribution, such as the
vertical distribution of a cotangent bundle: two such frames along a periodic orbit differ by a
loop preserving the model Lagrangian, so they assign the orbit the same Conley–Zehnder index.

The statement concerns loops, not single maps: the shear `(q, p) ↦ (q, p + c q)` preserves the
vertical Lagrangian `0 ⊕ ℝ` of `ℝ²` for every `c`, but its Maslov phase is not `±1` for `c ≠ 0`.

## Main results

* `TauCeti.SymplecticForm.maslovIndex_eq_zero_of_mapsTo`: a loop of linear symplectic maps
  preserving a Lagrangian subspace has Maslov index zero.
* `TauCeti.SymplecticForm.conleyZehnderIndex_frameChange_of_mapsTo`: changing the frame by such a
  loop keeps the Conley–Zehnder index.
* `TauCeti.SymplecticForm.maslovIndex_eq_zero_of_mul_eq_mul`: a loop conjugate, by a path from
  `b 0` to `T ∘ b 0`, to a path from `g 0` to `T ∘ g 0 ∘ T` preserving `L`, for an involution `T`
  preserving `L`, has Maslov index zero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.2 (the canonical grading of Floer
  homology of cotangent bundles, read in frames adapted to the vertical distribution).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.2 (the Maslov index of loops of symplectic matrices).
-/

public section

noncomputable section

open Matrix Module
open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {L : Submodule ℝ V}

/-- **Loops preserving a Lagrangian subspace have Maslov index zero.** If a loop `g` of linear
symplectic maps of `(V, ω)` maps a Lagrangian subspace `L` into itself at every time, then its
Maslov index vanishes. -/
theorem maslovIndex_eq_zero_of_mapsTo (hL : ω.IsLagrangian L) {A : V →L[ℝ] V} (g : Path A A)
    (hg : ∀ t u v, ω (g t u) (g t v) = ω u v) (hgL : ∀ t, Set.MapsTo (g t) L L) :
    ω.maslovIndex g hg = 0 := by
  -- A symplectic basis whose first half is a basis of `L`.
  let e := Module.finBasis ℝ L
  -- `IsLagrangian` is not exposed, so `L = ω.orthogonal L` comes from its two halves.
  obtain ⟨b, hb, hbe⟩ := ω.isAlt.exists_basis_toMatrix_eq_J_inl_eq ω.nondegenerate e
    (le_antisymm (isIsotropic_iff_le.1 hL.isIsotropic) (isCoisotropic_iff_le.1 hL.isCoisotropic))
  rw [ω.maslovIndex_eq hb]
  -- In it, the matrices of `g` have a vanishing lower left block.
  refine GLSymplectic.maslovIndex_eq_zero_of_toBlocks₂₁_eq_zero _ fun t ↦ ?_
  ext i j
  simp only [matrixPath_apply, coe_toGLSymplectic, toBlocks₂₁, of_apply, LinearMap.toMatrix_apply,
    Matrix.zero_apply]
  refine b.repr_inr_eq_zero_of_mem hbe (hgL t ?_) i
  rw [SetLike.mem_coe, hbe]
  exact (e j).property

/-- **Changing the frame by a loop preserving a Lagrangian keeps the Conley–Zehnder index.** Let
`g` be a loop of linear symplectic maps of `(V, ω)` preserving a Lagrangian subspace `L`, with
pointwise inverses `g'`, and `Ψ` a path of linear symplectic maps. Then the path
`t ↦ g(t)⁻¹ Ψ(t) g(0)` has the same Conley–Zehnder index as `Ψ`. -/
theorem conleyZehnderIndex_frameChange_of_mapsTo (hL : ω.IsLagrangian L) {A A' B C : V →L[ℝ] V}
    (g : Path A A) (hg : ∀ t u v, ω (g t u) (g t v) = ω u v) (hgL : ∀ t, Set.MapsTo (g t) L L)
    (g' : Path A' A') (hg' : ∀ t u, g' t (g t u) = u) (Ψ : Path B C)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) :
    ω.conleyZehnderIndex (frameChange g' Ψ A) (ω.apply_frameChange_apply hg hg' hΨ) =
      ω.conleyZehnderIndex Ψ hΨ := by
  rw [ω.conleyZehnderIndex_frameChange g hg g' hg' Ψ hΨ, maslovIndex_eq_zero_of_mapsTo hL g hg hgL,
    Int.cast_zero, mul_zero, add_zero]

/-- **Loops conjugate to a twisted path preserving a Lagrangian have Maslov index zero.** Let `T` be
a linear symplectic involution of `(V, ω)` mapping the Lagrangian subspace `L` into itself, `b` a
path of linear symplectic maps with `b 1 = T ∘ b 0`, and `g` a path of linear symplectic maps
mapping `L` into itself with `g 1 = T ∘ g 0 ∘ T`. Then a loop `h` of linear symplectic maps with
`b(t) ∘ h(t) = g(t) ∘ b(t)` has Maslov index zero.

Run twice, `h` is conjugate by the loop `b ⋆ T b` to the loop `g ⋆ T g T`, which preserves `L`; so
`2 μ(h) = 0`. This is the case of the change of frame between two twisted frames adapted to a
Lagrangian, both made periodic by the same path `b` from the identity to the twist `T`. -/
theorem maslovIndex_eq_zero_of_mul_eq_mul (hL : ω.IsLagrangian L) {T : V →L[ℝ] V}
    (hT : T * T = 1) (hTω : ∀ u v, ω (T u) (T v) = ω u v) (hTL : Set.MapsTo T L L)
    {B₀ B₁ : V →L[ℝ] V} (b : Path B₀ B₁) (hb : B₁ = T * B₀)
    (hbω : ∀ t u v, ω (b t u) (b t v) = ω u v) {G₀ G₁ : V →L[ℝ] V} (g : Path G₀ G₁)
    (hg : G₁ = T * G₀ * T) (hgω : ∀ t u v, ω (g t u) (g t v) = ω u v)
    (hgL : ∀ t, Set.MapsTo (g t) L L) {A : V →L[ℝ] V} (h : Path A A)
    (hh : ∀ t u v, ω (h t u) (h t v) = ω u v) (hbh : ∀ t, b t * h t = g t * b t) :
    ω.maslovIndex h hh = 0 := by
  -- The loops `b ⋆ T b` and `g ⋆ T g T`.
  have hb₀ : B₀ = T * B₁ := by rw [hb, ← mul_assoc, hT, one_mul]
  have hg₀ : G₀ = T * G₁ * T := by
    rw [hg, ← mul_assoc, ← mul_assoc, hT, one_mul, mul_assoc, hT, mul_one]
  let bL := b.trans ((b.map (f := fun x ↦ T * x) (by fun_prop)).cast hb hb₀)
  let gL := g.trans ((g.map (f := fun x ↦ T * x * T) (by fun_prop)).cast hg hg₀)
  have hbLω : ∀ t u v, ω (bL t u) (bL t v) = ω u v :=
    ω.apply_path_trans_apply hbω fun t u v ↦ by
      -- The second half of the loop is `T ∘ b`, read through `Path.cast` and `Path.map`.
      change ω (T (b t u)) (T (b t v)) = ω u v
      rw [hTω, hbω]
  have hgLω : ∀ t u v, ω (gL t u) (gL t v) = ω u v :=
    ω.apply_path_trans_apply hgω fun t u v ↦ by
      -- The second half of the loop is `T ∘ g ∘ T`, read through `Path.cast` and `Path.map`.
      change ω (T (g t (T u))) (T (g t (T v))) = ω u v
      rw [hTω, hgω, hTω]
  have hgL0 : ω.maslovIndex gL hgLω = 0 := by
    refine maslovIndex_eq_zero_of_mapsTo hL gL hgLω fun t v hv ↦ ?_
    simp only [gL, Path.trans_apply]
    split_ifs
    · exact hgL _ hv
    · exact hTL (hgL _ (hTL hv))
  -- Run twice, `h` is conjugate to `g ⋆ T g T` by `b ⋆ T b`.
  have hconj : ∀ t, (bL.mul (h.trans h)) t = (gL.mul bL) t := fun t ↦ by
    simp only [Path.mul_apply, bL, gL, Path.trans_apply]
    split_ifs
    · exact hbh _
    · -- On the second half, the loops are `T ∘ b` and `T ∘ g ∘ T`, read through `Path.cast`
      -- and `Path.map`.
      change T * b _ * h _ = T * g _ * T * (T * b _)
      simp only [mul_assoc, hbh]
      rw [← mul_assoc T T, hT, one_mul]
  have key := ω.maslovIndex_congr _ _ (ω.apply_path_mul_apply hbLω
    (ω.apply_path_trans_apply hh hh)) hconj
  rw [ω.maslovIndex_mul bL (h.trans h) hbLω (ω.apply_path_trans_apply hh hh),
    ω.maslovIndex_trans h h hh hh,
    show ω.maslovIndex (gL.mul bL) _ = ω.maslovIndex gL hgLω + ω.maslovIndex bL hbLω from
      ω.maslovIndex_mul gL bL hgLω hbLω, hgL0] at key
  omega

end TauCeti.SymplecticForm
