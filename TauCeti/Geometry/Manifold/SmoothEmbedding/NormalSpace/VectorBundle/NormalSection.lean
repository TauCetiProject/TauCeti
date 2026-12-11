/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Riemannian
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.Section.LineTrivialization

/-!
# Triviality of the normal line from a nowhere-zero normal section

A smooth nowhere-zero orthogonal normal section of a codimension-one embedding gives a
nowhere-zero smooth section of its intrinsic normal bundle. More generally, a transverse
`C^m` ambient tangent section along a `C^n` embedding suffices when `m + 1 ≤ n`, without a metric.
The resulting bundle diffeomorphism sends a scalar to its multiple of the chosen normal class;
its inverse reads the scalar coordinate. These maps identify intrinsic normal graphs with scalar
graphs in the chosen section, as needed in MS12.1 of the minimal-surfaces roadmap.

The compatible linear trivialization uses `IsLocalFrameOn.of_finrank_eq_one`,
`IsLocalFrameOn.trivialization`, and `IsLocalFrameOn.trivialization_symm_apply`.
The composable diffeomorphism uses `TauCeti.VectorBundle.lineSectionDiffeomorph`.
No compactness, completeness, or normalization assumption is needed.
-/

public noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.SmoothEmbedding

variable {E E' H H' M S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace S] [ChartedSpace H' S]
  {n m : ℕ∞ω} [IsManifold I (m + 1) M] [IsManifold I' (m + 1) S]
  (f : SmoothEmbedding I' I n S M) (hn : n ≠ 0) (hm : m + 1 ≤ n)
  (hdim : Module.finrank ℝ ℝ = Module.finrank ℝ E - Module.finrank ℝ E')
  (ν : ∀ x : S, TangentSpace I (f x))
  (hν : haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    ContMDiff I' I.tangent m (fun x ↦ TotalSpace.mk' E (f x) (ν x)))
  (hνclass : ∀ x, f.isImmersion.normalClass x hn (ν x) ≠ 0)

/-- A transverse `C^m` tangent section along an embedding trivializes its intrinsic normal line.
The forward map takes a scalar to its multiple of the normal class of the section. -/
def normalSpaceLineDiffeomorph :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    TotalSpace ℝ (Trivial S ℝ) ≃ₘ^m⟮I'.prod 𝓘(ℝ, ℝ), I'.prod 𝓘(ℝ, ℝ)⟯
      TotalSpace ℝ (fun x ↦ f.isImmersion.NormalSpace x hn) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact VectorBundle.lineSectionDiffeomorph (by simp)
    (f.contMDiff_normalClass_section hn hm hdim ν hν) hνclass

/-- Scalar normal coordinates map to the corresponding multiple of the chosen normal class. -/
@[simp]
theorem normalSpaceLineDiffeomorph_apply (p : TotalSpace ℝ (Trivial S ℝ)) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    f.normalSpaceLineDiffeomorph hn hm hdim ν hν hνclass p =
      TotalSpace.mk' ℝ p.proj (p.snd • f.isImmersion.normalClass p.proj hn (ν p.proj)) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact VectorBundle.lineSectionDiffeomorph_apply _ _ _ p

/-- The inverse reads the scalar coordinate along the chosen nowhere-zero normal class. -/
@[simp]
theorem normalSpaceLineDiffeomorph_symm_apply
    (p : TotalSpace ℝ (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (f.normalSpaceLineDiffeomorph hn hm hdim ν hν hνclass).symm p =
      TotalSpace.mk' ℝ (E := Trivial S ℝ) p.proj
        (VectorBundle.lineCoord (E := fun x ↦ f.isImmersion.NormalSpace x hn)
          (by simp : Module.finrank ℝ ℝ = 1) (hνclass p.proj) p.snd) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact VectorBundle.lineSectionDiffeomorph_symm_apply _ _ _ p

include hm hν hνclass in
/-- A transverse `C^m` tangent section along a codimension-one embedding determines a compatible
linear trivialization whose inverse sends `t` to `t` times its intrinsic normal class. -/
theorem exists_normalSpace_trivialization_symm_apply_eq_smul_normalClass :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ (e : Trivialization ℝ (π ℝ (fun x ↦ f.isImmersion.NormalSpace x hn)))
      (_ : e.IsLinear ℝ),
      e.toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear S ℝ I' m).maximalAtlas
          (TotalSpace ℝ (fun x ↦ f.isImmersion.NormalSpace x hn)) ∧
      e.baseSet = univ ∧
      ∀ x : S, ∀ t : ℝ, e.symm x t = t • f.isImmersion.normalClass x hn (ν x) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  let σ : (x : S) → f.isImmersion.NormalSpace x hn := fun x ↦ f.isImmersion.normalClass x hn (ν x)
  let b : Basis Unit ℝ ℝ := Basis.singleton Unit ℝ
  let hs : IsLocalFrameOn I' ℝ m (fun _ : Unit ↦ σ) univ :=
    IsLocalFrameOn.of_finrank_eq_one (by simp)
      (f.contMDiff_normalClass_section hn hm hdim ν hν).contMDiffOn (fun x _ ↦ hνclass x)
  let e := hs.trivialization isOpen_univ b
  have heq (x : S) (t : ℝ) : e.symm x t = t • σ x := by
    rw [hs.trivialization_symm_apply (by simp)]
    all_goals simp [b]
  exact ⟨e, inferInstance, hs.trivialization_mem_maximalAtlas isOpen_univ b,
    hs.baseSet_trivialization isOpen_univ b, heq⟩

include hm hν in
/-- A `C^m` nowhere-zero orthogonal normal section of a codimension-one embedding determines a
compatible linear trivialization whose inverse sends `t` to `t` times its intrinsic normal class. -/
theorem exists_normalSpace_trivialization_symm_apply_eq_smul_normalClass_of_orthogonal
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (hν_ne : ∀ x, ν x ≠ 0)
    (hν₀ : ∀ x (v : TangentSpace I' x), ⟪ν x, mfderiv I' I (f : S → M) x v⟫_ℝ = 0) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ (e : Trivialization ℝ (π ℝ (fun x ↦ f.isImmersion.NormalSpace x hn)))
      (_ : e.IsLinear ℝ),
      e.toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear S ℝ I' m).maximalAtlas
          (TotalSpace ℝ (fun x ↦ f.isImmersion.NormalSpace x hn)) ∧
      e.baseSet = univ ∧
      ∀ x : S, ∀ t : ℝ, e.symm x t = t • f.isImmersion.normalClass x hn (ν x) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold I' 1 S := .of_le (n := m + 1) le_add_self
  apply f.exists_normalSpace_trivialization_symm_apply_eq_smul_normalClass hn hm hdim ν hν
  intro x hz
  let w : orthogonalNormalSpace I' I (f : S → M) x :=
    ⟨ν x, mem_orthogonalNormalSpace_iff.mpr fun v ↦ (real_inner_comm _ _).trans (hν₀ x v)⟩
  have heq : orthogonalNormalSpaceEquivQuotient (f : S → M) x w = 0 :=
    (f.orthogonalNormalSpaceEquivQuotient_eq_normalClass x hn w).trans hz
  have hw : w = 0 :=
    (orthogonalNormalSpaceEquivQuotient (I := I') (J := I) (f : S → M) x).map_eq_zero_iff.mp heq
  exact hν_ne x (congrArg Subtype.val hw)

end TauCeti.SmoothEmbedding
