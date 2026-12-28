/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.DetLine

/-!
# Complex-positive frames for the complex orientation of `δ_ω` and other complex-linear operators

On an oriented Riemannian four-manifold with a compatible almost complex structure `J` and Kähler
form `ω`, Taubes's complex-linear deformation operator
`δ_ω : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` (`TauCeti.SeibergWitten.complexDeformationOperator`) intertwines
`J₁` on one-forms with the target structure
`J′(f, η) = (-(√2 / 2) ⟨ω, η⟩, (√2 / 2) f ω - D_J η / 2)`
(`TauCeti.SeibergWitten.deformationTargetComplexStructure`). Its determinant line therefore
carries the complex orientation, the canonical orientation from which Taubes's homology
orientation is built. This file reads that orientation in frames of the kernel and of a
complement of the range, the model of the harmonic forms `H¹` and `H⁰ ⊕ H⁺`.

**The target frame.** On functions `J′` is multiplication by the Kähler form:
`J′(g, 0) = (0, (√2 / 2) g ω)`
(`TauCeti.SeibergWitten.deformationTargetComplexStructure_mk_zero_eq`). For `g = 1` this is
`J′(1, 0) = (0, ω_u)` with `ω_u = ω / √2`, so `(1, ω_u)` is a frame `(c, J′ c)` of a complex
line.

**The calibration.** It is stated for any operator `T : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` intertwining `J₁`
and `J′`, such as `δ_ω`, or `δ₀` on a Kähler surface. Let `C` be a complement of the range of `T`
which is `J′`-stable, of dimension `2 c + 2`, and contains `(g, 0)`. Let the kernel of `T` have
dimension `2 n`. For a family `a` of `n` vectors of the kernel with linearly independent complex
frame `(a₀, J₁ a₀, …, a_(n-1), J₁ a_(n-1))` (`TauCeti.AlmostComplexStructure.complexRealFrame`),
and a family `u` of `c` vectors of `C`, the element of the determinant line corresponding to
`(a₀ ∧ J₁ a₀ ∧ ⋯) ⊗ φ` under `LinearMap.detLineEquivOfIsCompl` lies in the complex orientation of
`T`, for any functional `φ` positive on `(g, 0) ∧ (0, (√2 / 2) g ω) ∧ u₀ ∧ J′ u₀ ∧ ⋯`
(`TauCeti.SeibergWitten.isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul_of_mk_zero_mem`).
With `g = 1`, when `C = H⁰ ⊕ H⁺` is `J′`-stable (as the hypothesis on `C` requires) and
`uᵢ = (0, ρᵢ)` with each `ρᵢ` pointwise orthogonal to `ω`, the vector
`J′ uᵢ = (0, -D_J ρᵢ / 2)` has no `H⁰` component and lies in `C`, so `-D_J ρᵢ / 2 ∈ H⁺`. The
frame of `C` is then the frame `1` of `H⁰` followed by the frame `(ω_u, ρ₀, -D_J ρ₀ / 2, …)` of
`H⁺`: this is the complex orientation in the order `H¹`, then `H⁰ ⊕ H⁺`. For `S¹ × S¹ × S²`
with its product Kähler structure and `J ∂_s = ∂_t`, `H¹` has the frame `(ds, dt)` with
`J₁ ds = dt` and `H⁰ ⊕ H⁺` the frame `(1, ω_u)`. The statement here takes the complement `C` as a
hypothesis, as `TauCeti.SeibergWitten.sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv`
does for `δ₀`. The Hodge decomposition `Ω⁰ × Ω⁺ = δ_ω Ω¹ ⊕ ker δ_ω*` supplies `C = ker δ_ω*`, which
meets the hypotheses on `C` when `ω` is closed
(`TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Decomposition`).

## Main results

* `TauCeti.SeibergWitten.deformationTargetComplexStructure_mk_zero_eq`: `J′(g, 0) = (0, η)` for
  the self-dual form `η = (√2 / 2) g ω`.
* `TauCeti.SeibergWitten.zero_mk_mem_of_mk_zero_mem`: a `J′`-stable submodule containing `(g, 0)`
  contains `(0, η)`.
* `TauCeti.SeibergWitten.isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul_of_mk_zero_mem`:
  for an operator `T` intertwining `J₁` and `J′`, such as `δ_ω`, complex frames `(a₀, J₁ a₀, …)`
  of the kernel and `(g, 0), (0, (√2 / 2) g ω), u₀, J′ u₀, …` of a complement are complex
  positive for the complex orientation of `T`.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.6: orientations of determinant lines through harmonic forms.
-/

public section

noncomputable section

open Bundle Module Real exteriorPower
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
  (hJo : J.IsCompatibleOrientation o)

/-- **`J′` on functions is multiplication by the Kähler form.** For a function `g` and the
self-dual form `η = (√2 / 2) g ω`, `J′(g, 0) = (0, η)`. For `g = 1` this is `J′(1, 0) = (0, ω_u)`
with `ω_u = ω / √2`. -/
theorem deformationTargetComplexStructure_mk_zero_eq {g : SmoothForm I M ℝ 0}
    {η : SmoothForm.selfDualForms (I := I) (M := M) o}
    (hη : (η : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g) :
    deformationTargetComplexStructure o J hJo (g, 0) = (0, η) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp
  · simp [hη]

/-- A `J′`-stable submodule containing `(g, 0)` contains `(0, η)` for the self-dual form
`η = (√2 / 2) g ω`, since `J′(g, 0) = (0, η)`. -/
theorem zero_mk_mem_of_mk_zero_mem
    {C : Submodule ℝ (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o)}
    (hCJ : ∀ y ∈ C, deformationTargetComplexStructure o J hJo y ∈ C)
    {g : SmoothForm I M ℝ 0} (hg : (g, 0) ∈ C) {η : SmoothForm.selfDualForms (I := I) (M := M) o}
    (hη : (η : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g) :
    ((0, η) : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) ∈ C := by
  rw [← deformationTargetComplexStructure_mk_zero_eq o J hJo hη]
  exact hCJ _ hg

/-- **The Kähler calibration of the complex orientation of a complex-linear
`T : Ω¹(M) → Ω⁰(M) × Ω⁺(M)`.** Let `T` be an operator `Ω¹(M) → Ω⁰(M) × Ω⁺(M)` intertwining `J₁`
and `J′`, such as `δ_ω`, or `δ₀` on a Kähler surface. Let the kernel of `T` have
dimension `2 n`, and let `C` be a complement of its range of dimension `2 c + 2`, stable under
`J′` and containing `(g, 0)` for a function `g`. Put `η = (√2 / 2) g ω`, so that
`J′(g, 0) = (0, η)`. Let `a` be a family of `n` vectors of the kernel whose complex frame
`(a₀, J₁ a₀, …)` is linearly independent, and let `u` be a family of `c` vectors of `C`. Then the
element of the determinant line corresponding under `LinearMap.detLineEquivOfIsCompl` to
`(a₀ ∧ J₁ a₀ ∧ ⋯) ⊗ φ`, for a functional `φ` positive on `(g, 0) ∧ (0, η) ∧ u₀ ∧ J′ u₀ ∧ ⋯`,
lies in the complex orientation of `T`.

For `g = 1` the frame of `C` begins with `(1, ω_u)`. When `C = H⁰ ⊕ H⁺` is `J′`-stable (as
`hCJ` requires) and `uᵢ = (0, ρᵢ)` with each `ρᵢ` pointwise orthogonal to `ω`, the vector
`J′ uᵢ = (0, -D_J ρᵢ / 2)` has no `H⁰` component and lies in `C`, so the frame of `C` is the
frame `1` of `H⁰` followed by the frame `(ω_u, ρ₀, -D_J ρ₀ / 2, …)` of `H⁺`. For
`S¹ × S¹ × S²` with its product Kähler structure and `J ∂_s = ∂_t`, `n = 1`, `c = 0`, and `H¹`
has the frame `(ds, dt)` with `J₁ ds = dt`. -/
theorem isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul_of_mk_zero_mem
    {T : SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o}
    (hT :
      IsComplexLinearMap J.covectorComplexStructure (deformationTargetComplexStructure o J hJo) T)
    [FiniteDimensional ℝ (LinearMap.ker T)]
    {C : Submodule ℝ (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o)}
    (hC : IsCompl (LinearMap.range T) C)
    (hCJ : ∀ y ∈ C, deformationTargetComplexStructure o J hJo y ∈ C) {n c : ℕ}
    (hK : finrank ℝ (LinearMap.ker T) = 2 * n) (hCc : finrank ℝ C = 2 * c + 2)
    {a : Fin n → LinearMap.ker T}
    (ha : LinearIndependent ℝ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
      hT.apply_apply_eq_zero_of_apply_eq_zero hx).complexRealFrame a))
    {g : SmoothForm I M ℝ 0} (hg : (g, 0) ∈ C)
    {η : SmoothForm.selfDualForms (I := I) (M := M) o}
    (hη : (η : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g)
    {u : Fin c → C} {φ : Dual ℝ (detLine ℝ C)}
    (hφ : 0 < φ (ιMulti ℝ _ ((Fin.cons ⟨(g, 0), hg⟩ (Fin.cons
      ⟨(0, η), zero_mk_mem_of_mk_zero_mem o J hJo hCJ hg hη⟩
        (((deformationTargetComplexStructure o J hJo).restrict C hCJ).complexRealFrame u)) :
          Fin (2 * c + 1 + 1) → C) ∘ Fin.cast hCc))) :
    hT.IsComplexPositiveDetLine
      ((LinearMap.detLineEquivOfIsCompl hC).symm
        (ιMulti ℝ _ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
          hT.apply_apply_eq_zero_of_apply_eq_zero hx).complexRealFrame a ∘ Fin.cast hK) ⊗ₜ
            φ)) := by
  have : FiniteDimensional ℝ C := .of_finrank_pos (by omega)
  set JC := (deformationTargetComplexStructure o J hJo).restrict C hCJ
  -- The frame of `C` is the complex frame of `(g, 0), u₀, …`, since `J′(g, 0) = (0, η)`.
  have hmem := zero_mk_mem_of_mk_zero_mem o J hJo hCJ hg hη
  have hc : JC ⟨(g, 0), hg⟩ = ⟨(0, η), hmem⟩ :=
    Subtype.ext ((AlmostComplexStructure.coe_restrict_apply _ _ _ _).trans
      (deformationTargetComplexStructure_mk_zero_eq o J hJo hη))
  have hframe : (Fin.cons ⟨(g, 0), hg⟩ (Fin.cons ⟨(0, η), hmem⟩ (JC.complexRealFrame u)) :
      Fin (2 * c + 1 + 1) → C) ∘ Fin.cast hCc =
      JC.complexRealFrame (Fin.cons ⟨(g, 0), hg⟩ u) ∘ Fin.cast (hCc.trans (by ring)) := by
    rw [AlmostComplexStructure.complexRealFrame_cons, hc]
    funext j
    simp
  rw [hframe] at hφ
  exact hT.isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul hC hCJ hK (hCc.trans (by ring))
    ha hφ

end TauCeti.SeibergWitten
