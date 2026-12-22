/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.Algebra.Lie.BaseChange.Hom

/-!
# Base change of Serre's presentation

The Lie algebra `Matrix.ToLieAlgebra R CM` presented by Serre's relations for an integral matrix
`CM` is compatible with extension of scalars: for a commutative `R`-algebra `A`, the Lie algebra
`A ⊗[R] Matrix.ToLieAlgebra R CM` is `Matrix.ToLieAlgebra A CM`, with matching generators.

## Main definitions

* `TauCeti.serreBaseChangeEquiv`: the isomorphism
  `Matrix.ToLieAlgebra A CM ≃ₗ⁅A⁆ A ⊗[R] Matrix.ToLieAlgebra R CM`.

## Main results

* `TauCeti.IsSerreSystem.one_tmul`: a Serre system stays one after extension of scalars.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI, appendix
-/

public section

open LieAlgebra TensorProduct

namespace TauCeti

variable {B R : Type*} [CommRing R]

/-! ### Serre systems under change of scalars -/

namespace IsSerreSystem

variable {CM : Matrix B B ℤ}

/-- A Serre system in `L` gives one in `A ⊗[R] L`. -/
theorem one_tmul {L : Type*} [LieRing L] [LieAlgebra R L] {H E F : B → L}
    (hs : IsSerreSystem R CM H E F) (A : Type*) [CommRing A] [Algebra R A] :
    IsSerreSystem A CM (fun i ↦ (1 : A) ⊗ₜ[R] H i) (fun i ↦ (1 : A) ⊗ₜ[R] E i)
      (fun i ↦ (1 : A) ⊗ₜ[R] F i) := by
  let ι : L →ₗ⁅R⁆ A ⊗[R] L :=
    { TensorProduct.mk R A L 1 with
      map_lie' := by simp [ExtendScalars.bracket_tmul] }
  exact (hs.map ι).changeScalars

end IsSerreSystem

/-! ### The presentation under extension of scalars -/

variable [DecidableEq B] (R) (A : Type*) [CommRing A] [Algebra R A] (CM : Matrix B B ℤ)

/-- There is a homomorphism from `A ⊗[R] Matrix.ToLieAlgebra R CM` to `Matrix.ToLieAlgebra A CM`
sending each generator to the generator of the same name. -/
private theorem exists_serreOfBaseChange :
    ∃ g : A ⊗[R] Matrix.ToLieAlgebra R CM →ₗ⁅A⁆ Matrix.ToLieAlgebra A CM,
      (∀ i, g (1 ⊗ₜ serreE R CM i) = serreE A CM i) ∧
        ∀ i, g (1 ⊗ₜ serreF R CM i) = serreF A CM i := by
  let _ : Module R (Matrix.ToLieAlgebra A CM) := Module.compHom _ (algebraMap R A)
  have _ : IsScalarTower R A (Matrix.ToLieAlgebra A CM) := .of_compHom R A _
  -- The body of `LieAlgebra.restrictScalars` is not exposed, so Lean would not identify its scalar
  -- action with the one above.
  let _ : LieAlgebra R (Matrix.ToLieAlgebra A CM) :=
    { lie_smul r x y := lie_smul (algebraMap R A r) x y }
  let g := LieHom.liftBaseChange A
    (serreLift ((isSerreSystem_serre A CM).changeScalars (S := R)))
  exact ⟨g, fun i ↦ by simp [g], fun i ↦ by simp [g]⟩

/-- **Serre's presentation commutes with extension of scalars.** -/
noncomputable def serreBaseChangeEquiv :
    Matrix.ToLieAlgebra A CM ≃ₗ⁅A⁆ A ⊗[R] Matrix.ToLieAlgebra R CM := by
  let f := serreLift ((isSerreSystem_serre R CM).one_tmul A)
  refine LieEquiv.ofBijective f ⟨?_, ?_⟩
  · obtain ⟨g, hE, hF⟩ := exists_serreOfBaseChange R A CM
    have h : g.comp f = LieHom.id := serre_hom_ext (fun i ↦ ?_) fun i ↦ ?_
    · exact Function.LeftInverse.injective (g := g) fun x ↦ DFunLike.congr_fun h x
    · simp [f, hE]
    · simp [f, hF]
  · have hmem (x : Matrix.ToLieAlgebra R CM) : (1 : A) ⊗ₜ[R] x ∈ f.range := by
      have hx : x ∈ LieSubalgebra.lieSpan R _ (Set.range (serreE R CM) ∪ Set.range (serreF R CM)) :=
        lieSpan_serreE_union_serreF_eq_top R CM ▸ LieSubalgebra.mem_top x
      induction hx using LieSubalgebra.lieSpan_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨serreE A CM i, by simp [f]⟩
        · exact ⟨serreF A CM i, by simp [f]⟩
      | zero => simp
      | add x y _ _ hx hy => simpa only [tmul_add] using add_mem hx hy
      | smul r x _ hx => simpa [tmul_smul, algebraMap_smul] using
          f.range.smul_mem (algebraMap R A r) hx
      | lie x y _ _ hx hy =>
        simpa [ExtendScalars.bracket_tmul] using f.range.lie_mem hx hy
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact f.range.add_mem hx hy
    | tmul a x => simpa [smul_tmul'] using f.range.smul_mem a (hmem x)

section Generators

variable (i : B)

@[simp]
theorem serreBaseChangeEquiv_serreH :
    serreBaseChangeEquiv R A CM (serreH A CM i) = 1 ⊗ₜ[R] serreH R CM i :=
  serreLift_serreH _ i

@[simp]
theorem serreBaseChangeEquiv_serreE :
    serreBaseChangeEquiv R A CM (serreE A CM i) = 1 ⊗ₜ[R] serreE R CM i :=
  serreLift_serreE _ i

@[simp]
theorem serreBaseChangeEquiv_serreF :
    serreBaseChangeEquiv R A CM (serreF A CM i) = 1 ⊗ₜ[R] serreF R CM i :=
  serreLift_serreF _ i

@[simp]
theorem serreBaseChangeEquiv_symm_one_tmul_serreH :
    (serreBaseChangeEquiv R A CM).symm (1 ⊗ₜ[R] serreH R CM i) = serreH A CM i :=
  (serreBaseChangeEquiv R A CM).symm_apply_eq.2 (serreBaseChangeEquiv_serreH R A CM i).symm

@[simp]
theorem serreBaseChangeEquiv_symm_one_tmul_serreE :
    (serreBaseChangeEquiv R A CM).symm (1 ⊗ₜ[R] serreE R CM i) = serreE A CM i :=
  (serreBaseChangeEquiv R A CM).symm_apply_eq.2 (serreBaseChangeEquiv_serreE R A CM i).symm

@[simp]
theorem serreBaseChangeEquiv_symm_one_tmul_serreF :
    (serreBaseChangeEquiv R A CM).symm (1 ⊗ₜ[R] serreF R CM i) = serreF A CM i :=
  (serreBaseChangeEquiv R A CM).symm_apply_eq.2 (serreBaseChangeEquiv_serreF R A CM i).symm

end Generators

end TauCeti
