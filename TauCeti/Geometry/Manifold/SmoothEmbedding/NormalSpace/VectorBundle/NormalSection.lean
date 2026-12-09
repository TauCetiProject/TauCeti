/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Coordinates

/-!
# Triviality of the normal line from a nonzero normal section

A smooth nonzero normal to a codimension-one smooth embedding gives a nowhere-zero smooth section
of its intrinsic normal bundle. The line-bundle frame criterion then produces a global smooth
linear trivialization of that bundle. No compactness or completeness assumption is needed.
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
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace S] [ChartedSpace H' S] [IsManifold I' ∞ S]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]

/-- A nonzero normal determines a smooth trivialization whose inverse sends `t` to `t` times its
intrinsic normal class. -/
theorem exists_normalSpace_trivialization_symm_smul_normal
    (f : SmoothEmbedding I' I ∞ S M)
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E)
    (ν : ∀ x : S, TangentSpace I (f x))
    (hν : ContMDiff I' I.tangent ∞
      (fun x ↦ TotalSpace.mk' E (f x) (ν x)))
    (hν_ne : ∀ x, ν x ≠ 0)
    (hν₀ : ∀ x (v : TangentSpace I' x),
      ⟪ν x, mfderiv I' I (f : S → M) x v⟫_ℝ = 0) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle (P := ℝ) hn (by simp; omega :
      Module.finrank ℝ ℝ = Module.finrank ℝ E - Module.finrank ℝ E')
    ∃ (e : Trivialization ℝ (π ℝ (fun x ↦ f.isImmersion.NormalSpace x hn)))
      (_ : e.IsLinear ℝ),
      e.toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear S ℝ I' ∞).maximalAtlas
          (TotalSpace ℝ (fun x ↦ f.isImmersion.NormalSpace x hn)) ∧
      e.baseSet = univ ∧
      ∀ x : S, ∀ t : ℝ, e.symm x t = t • f.isImmersion.normalClass x hn (ν x) := by
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have : IsManifold I' (∞ + 1) S := by simpa using (inferInstance : IsManifold I' ∞ S)
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hcodim : Module.finrank ℝ ℝ = Module.finrank ℝ E - Module.finrank ℝ E' := by
    simp
    omega
  let := f.normalSpaceFiberBundle (P := ℝ) hn hcodim
  let := f.normalSpaceVectorBundle (P := ℝ) hn hcodim
  let := f.normalSpaceContMDiffVectorBundle (P := ℝ) (m := ∞) hn (by simp) hcodim
  let σ : (x : S) → f.isImmersion.NormalSpace x hn := fun x ↦ f.isImmersion.normalClass x hn (ν x)
  have hσ : ContMDiff I' (I'.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ℝ x (σ x)) := by
    let fc : C^∞⟮I', S; I, M⟯ := ⟨f, f.contMDiff⟩
    let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := ∞)
    let := ContMDiffVectorBundle.pullback E (TangentSpace I) I' fc
    have hpb : ContMDiff I' (I'.prod 𝓘(ℝ, E)) ∞
        (fun x : S ↦ (⟨x, ν x⟩ : TotalSpace E ((f : S → M) *ᵖ (TangentSpace I)))) :=
      (Pullback.contMDiff_iff fc.toContinuousMap f.contMDiff).2 ⟨contMDiff_id, hν⟩
    have h := (f.contMDiff_normalQuotientMap hn (by simp) hcodim).comp hpb
    exact h.congr (fun x ↦ by simp [σ])
  have hσ₀ : ∀ x, σ x ≠ 0 := by
    intro x hz
    have hmem : ν x ∈ f.isImmersion.tangentRange x hn :=
      (f.isImmersion.normalClass_eq_zero_iff x hn (ν x)).mp hz
    obtain ⟨v, hv⟩ := hmem
    have horth := hν₀ x v
    have hinner : ⟪ν x, ν x⟫_ℝ = 0 :=
      (congrArg (fun w : TangentSpace I (f x) ↦ ⟪ν x, w⟫_ℝ) hv.symm).trans horth
    exact hν_ne x (inner_self_eq_zero.mp hinner)
  let b : Basis Unit ℝ ℝ := Basis.singleton Unit ℝ
  let hs : IsLocalFrameOn I' ℝ ∞ (fun _ : Unit ↦ σ) univ :=
    IsLocalFrameOn.of_finrank_eq_one (by simp) hσ.contMDiffOn (fun x _ ↦ hσ₀ x)
  let e := hs.trivialization isOpen_univ b
  have heq (x : S) (t : ℝ) : e.symm x t = t • σ x := by
    rw [hs.trivialization_symm_apply (by simp)]
    all_goals simp [b]
  exact ⟨e, inferInstance, hs.trivialization_mem_maximalAtlas isOpen_univ b,
    hs.baseSet_trivialization isOpen_univ b, heq⟩

end TauCeti.SmoothEmbedding
