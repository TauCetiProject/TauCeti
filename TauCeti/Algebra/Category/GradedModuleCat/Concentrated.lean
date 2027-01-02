/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Generated
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Degree-zero action on concentrated graded modules

A graded module concentrated in a single internal degree is its own piece in that degree, and is
annihilated by positive-degree scalars. Concentration is preserved by graded surjections,
and moves with internal shifts.
Such modules are the test targets for detecting the generating degrees of minimal
projective resolution terms via Ext. The algebra itself need not be nonnegatively graded.
For a decomposed graded algebra, every scalar acts through its degree-zero component, so a
linear map over the degree-zero subalgebra between two modules concentrated in the same degree
is a graded map over the original algebra. Restriction therefore identifies the endomorphism
ring of a concentrated module with its endomorphism ring over the degree-zero subalgebra
(`endEquivGradeZero`). Any finitely generated `A`-module concentrated in one degree is finite
over `k` whenever `𝒜 0` is finite over `k` (`finite_of_concentrated`).

## References

* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Section 1.2, for the concentrated targets of the diagonal Ext criterion.
* The endomorphism ring identification is adapted from the unpublished AugmentationEnd by
  The Tau Ceti contributors.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory _root_.DirectSum

universe uk uA v

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- A graded module concentrated in degree `p` is its own degree-`p` piece. -/
theorem piece_eq_top_of_concentrated {N : GradedModuleCat.{v} 𝒜} {p : ℤ}
    (hN : ∀ q, q ≠ p → N.grading.piece q = ⊥) : N.grading.piece p = ⊤ :=
  N.grading.isInternal.submodule_eq_top_of_forall_ne hN

/-- The shift `N{j}` of a graded module concentrated in degree `p` is concentrated in degree
`p + j`. -/
theorem shiftObj_piece_eq_bot_of_concentrated {N : GradedModuleCat.{v} 𝒜} {p : ℤ}
    (hN : ∀ q, q ≠ p → N.grading.piece q = ⊥) (j : ℤ) :
    ∀ q, q ≠ p + j → (N.shiftObj j).grading.piece q = ⊥ := fun q hq ↦ by
  simpa [sub_eq_add_neg] using hN (q - j) (by omega)

/-- A graded map out of a module generated in degree `d` vanishes whenever the target has zero
degree-`d` piece. -/
theorem hom_eq_zero_of_isGeneratedInDegree {P N : GradedModuleCat.{v} 𝒜} {d : ℤ}
    (hP : P.grading.IsGeneratedInDegree A d) (hN : N.grading.piece d = ⊥) (f : P ⟶ N) :
    f = 0 := by
  apply hom_ext
  rw [hom_zero]
  exact P.grading.linearMap_eq_zero_of_isGeneratedInDegree hP f.isHomogeneous
    (by simpa only [add_zero] using hN)

/-- Maps out of a module generated in degree `d` are unique if the target misses degree `d`. -/
theorem subsingleton_hom_of_isGeneratedInDegree {P N : GradedModuleCat.{v} 𝒜} {d : ℤ}
    (hP : P.grading.IsGeneratedInDegree A d) (hN : N.grading.piece d = ⊥) :
    Subsingleton (P ⟶ N) :=
  subsingleton_of_forall_eq 0 (hom_eq_zero_of_isGeneratedInDegree hP hN)

/-- A graded module generated in degree `d` has no nonzero graded maps into `N{j}` for `j ≠ d`
when `N` is concentrated in degree zero. -/
theorem subsingleton_hom_shiftObj_of_isGeneratedInDegree {P N : GradedModuleCat.{v} 𝒜}
    {d j : ℤ} (hP : P.grading.IsGeneratedInDegree A d)
    (hN : ∀ p, p ≠ 0 → N.grading.piece p = ⊥) (hj : j ≠ d) :
    Subsingleton (P ⟶ N.shiftObj j) :=
  subsingleton_hom_of_isGeneratedInDegree hP
    (shiftObj_piece_eq_bot_of_concentrated hN j d (by omega))

/-- Positive-degree scalars annihilate any module concentrated in one internal degree. -/
theorem positive_smul_top_eq_bot_of_concentrated (N : GradedModuleCat.{v} 𝒜) (p : ℤ)
    (hN : ∀ q, q ≠ p → N.grading.piece q = ⊥) :
    (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥ := by
  apply le_antisymm _ bot_le
  refine Submodule.smul_le.mpr fun a ha y hy ↦ ?_
  clear hy
  refine Submodule.iSup_induction _ (motive := fun a => a • y ∈ (⊥ : Submodule k N))
    ha (fun i a ha => ?_) (by simp)
    (fun a b ha hb => by simpa only [add_smul] using Submodule.add_mem _ ha hb)
  refine Submodule.iSup_induction _ (motive := fun a => a • y ∈ (⊥ : Submodule k N))
    ha (fun hi a ha => ?_) (by simp)
    (fun a b ha hb => by simpa only [add_smul] using Submodule.add_mem _ ha hb)
  induction y using DirectSum.Decomposition.inductionOn N.grading.piece with
  | zero => simp
  | add y z hy hz => simpa [smul_add] using Submodule.add_mem _ hy hz
  | @homogeneous q y =>
    by_cases hq : q = p
    · have hz := SetLike.GradedSMul.smul_mem (B := N.grading.piece) ha y.property
      simpa only [vadd_eq_add, hN (i + q) (by omega), Submodule.mem_bot] using hz
    · have hz : (y : N) = 0 := by simpa only [hN q hq, Submodule.mem_bot] using y.property
      simp [hz]

/-- On a module concentrated in one degree, a scalar acts through its degree-zero component. -/
theorem smul_eq_decompose_zero_smul_of_concentrated [GradedAlgebra 𝒜]
    {N : GradedModuleCat.{v} 𝒜} {p : ℤ}
    (hN : ∀ q, q ≠ p → N.grading.piece q = ⊥) (a : A) (x : N) :
    a • x = (DirectSum.decompose 𝒜 a 0 : A) • x := by
  have hmem (y : N) : y ∈ N.grading.piece p :=
    (piece_eq_top_of_concentrated hN).symm ▸ Submodule.mem_top
  have h := DirectSum.coe_decompose_smul_add_of_right_mem 𝒜 N.grading.piece
    (a := a) (i := 0) (hmem x)
  rw [zero_add, decompose_of_mem_same N.grading.piece (hmem (a • x))] at h
  exact h

/-- A degree-zero-linear map between modules concentrated in the same degree is a graded
`A`-linear map. The degree-zero scalar actions are the restrictions of the given `A`-actions. -/
def ofGradeZeroLinearMapOfConcentrated [GradedAlgebra 𝒜]
    {M N : GradedModuleCat.{v} 𝒜} {p : ℤ}
    (hM : ∀ q, q ≠ p → M.grading.piece q = ⊥)
    (hN : ∀ q, q ≠ p → N.grading.piece q = ⊥)
    (f : M →ₗ[SetLike.GradeZero.subalgebra 𝒜] N) : M ⟶ N :=
  ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' a x := by
        rw [smul_eq_decompose_zero_smul_of_concentrated hM,
          smul_eq_decompose_zero_smul_of_concentrated hN]
        exact f.map_smul (DirectSum.decompose 𝒜 a 0) x }
    (LinearMap.isHomogeneous_def.2 fun q x hx => by
      by_cases hq : q = p
      · subst q
        simpa only [add_zero, piece_eq_top_of_concentrated hN] using Submodule.mem_top
      · have hx0 : x = 0 := by simpa only [hM q hq, Submodule.mem_bot] using hx
        simp [hx0])

/-- The underlying function of the induced graded map is the original degree-zero-linear map. -/
@[simp]
theorem ofGradeZeroLinearMapOfConcentrated_apply [GradedAlgebra 𝒜]
    {M N : GradedModuleCat.{v} 𝒜} {p : ℤ}
    (hM : ∀ q, q ≠ p → M.grading.piece q = ⊥)
    (hN : ∀ q, q ≠ p → N.grading.piece q = ⊥)
    (f : M →ₗ[SetLike.GradeZero.subalgebra 𝒜] N) (x : M) :
    (ofGradeZeroLinearMapOfConcentrated hM hN f).hom x = f x := (rfl)

section Endomorphisms

variable [GradedAlgebra 𝒜] (M : GradedModuleCat.{v} 𝒜) {p : ℤ}
  (hc : ∀ q, q ≠ p → M.grading.piece q = ⊥)

/-- Endomorphisms of a module concentrated in a single degree are exactly its endomorphisms
over the degree-zero ring, with their usual composition product. -/
noncomputable def endEquivGradeZero :
    End M ≃+* Module.End (SetLike.GradeZero.subalgebra 𝒜) M where
  toFun f := f.asHom.hom.restrictScalars _
  invFun f := End.of (ofGradeZeroLinearMapOfConcentrated hc hc f)
  left_inv f := End.ext (hom_ext (LinearMap.ext fun x => by
    rw [ofGradeZeroLinearMapOfConcentrated_apply, LinearMap.restrictScalars_apply]))
  right_inv f := LinearMap.ext fun x => by
    rw [LinearMap.restrictScalars_apply, ofGradeZeroLinearMapOfConcentrated_apply]
  map_mul' f g := by
    simp only [End.mul_asHom, hom_comp, LinearMap.restrictScalars_comp, Module.End.mul_eq_comp]
  map_add' f g := by
    simp only [End.add_asHom, hom_add, LinearMap.restrictScalars_add]

/-- Restricting the scalar action leaves the underlying function unchanged. -/
@[simp] theorem endEquivGradeZero_apply (f : End M) (x : M) :
    endEquivGradeZero M hc f x = f.asHom.hom x := (rfl)

/-- Every degree-zero-linear endomorphism lifts with its original action on elements. -/
@[simp] theorem endEquivGradeZero_symm_apply
    (f : Module.End (SetLike.GradeZero.subalgebra 𝒜) M) (x : M) :
    ((endEquivGradeZero M hc).symm f).asHom.hom x = f x :=
  ofGradeZeroLinearMapOfConcentrated_apply hc hc f x

end Endomorphisms

/-- Over a decomposed graded algebra whose degree-zero piece is finite over `k`, any finitely
generated `A`-module concentrated in one internal degree is finite over `k`. -/
theorem finite_of_concentrated [DirectSum.Decomposition 𝒜] [Module.Finite k (𝒜 0)]
    {N : GradedModuleCat.{v} 𝒜} [Module.Finite A N] {p : ℤ}
    (hN : ∀ q, q ≠ p → N.grading.piece q = ⊥) : Module.Finite k N := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := N)
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := k) (M := 𝒜 0)
  have hmem (y : N) : y ∈ N.grading.piece p :=
    (piece_eq_top_of_concentrated hN).symm ▸ Submodule.mem_top
  let S : Finset N := (t ×ˢ s).image fun z ↦ (z.fst : A) • z.snd
  refine ⟨⟨S, eq_top_iff.mpr fun y _ ↦ ?_⟩⟩
  obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.mp (hs.symm ▸ Submodule.mem_top : y ∈ _)
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  have hsmul : f x • x = (DirectSum.decompose 𝒜 (f x) 0 : A) • x := by
    have h := DirectSum.coe_decompose_smul_add_of_right_mem 𝒜 N.grading.piece
      (a := f x) (i := 0) (hmem x)
    rwa [zero_add, decompose_of_mem_same N.grading.piece (hmem (f x • x))] at h
  obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.mp
    (ht.symm ▸ Submodule.mem_top : DirectSum.decompose 𝒜 (f x) 0 ∈ _)
  rw [hsmul, ← hg, AddSubmonoidClass.coe_finsetSum, Finset.sum_smul]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  rw [Submodule.coe_smul_of_tower, smul_assoc]
  exact Submodule.smul_mem _ (g b) <| Submodule.subset_span <| Finset.mem_coe.mpr <|
    Finset.mem_image.mpr ⟨(b, x), Finset.mem_product.mpr ⟨hb, hx⟩, rfl⟩

end TauCeti.GradedModuleCat
