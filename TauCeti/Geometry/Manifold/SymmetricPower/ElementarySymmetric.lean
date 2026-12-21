/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.SymmetricPower.Manifold

/-!
# The elementary symmetric chart of `Sym ℂ n` is a biholomorphism onto `ℂⁿ`

The `n`-th symmetric power of the plane carries two descriptions as a complex manifold.

* **Local charts.** As the symmetric power of a complex curve, `Sym ℂ n` carries the
  elementary-symmetric charted structure `TauCeti.symChartedSpace`: near an unordered tuple it is
  charted by the elementary symmetric functions of the points lying in disjoint coordinate patches
  around its distinct points, one patch at a time. Its transitions are analytic
  (`TauCeti.isManifold_symChartedSpace`).
* **One global chart.** The coefficients of the monic polynomial `∏_{a ∈ s} (X - a)` identify
  `Sym ℂ n` with `ℂⁿ` as a topological space (`Sym.coeffHomeomorph`), collisions of points
  included: this is the fundamental theorem of algebra together with the continuity of roots.

This file shows that the two agree. The global chart is the explicit elementary-symmetric chart
built from a single coordinate patch, the whole plane with its identity chart, so it belongs to
the maximal analytic atlas of `TauCeti.symChartedSpace`
(`Sym.coeffHomeomorph_mem_maximalAtlas`). Since its source and target are everything, it is a
biholomorphism `Sym ℂ n ≃ ℂⁿ` (`Sym.coeffDiffeomorph`), and in particular a diffeomorphism of the
underlying real manifolds. So a map into or out of `Sym ℂ n` is holomorphic, or smooth, exactly
when its composite with the coefficient map is; the symmetric product of `n` points of the plane,
as a complex manifold, is affine `n`-space.

## Main results

* `Sym.coeffHomeomorph_mem_maximalAtlas`: the elementary symmetric chart belongs to the maximal
  analytic atlas of `Sym ℂ n`.
* `Sym.coeffDiffeomorph`: the elementary symmetric chart as a biholomorphism `Sym ℂ n ≃ ℂⁿ`.
* `Sym.mdifferentiableOn_iff_differentiableOn_coeffEquiv`: a map into `Sym ℂ n` is holomorphic
  exactly when its elementary symmetric coordinates are.
* `Sym.differentiableOn_eval_toMonic`: along a holomorphic map into `Sym ℂ n`, the monic
  polynomial of the tuple, evaluated at a fixed point, is holomorphic.
* `Sym.analyticAt_coeffEquiv_symChartAt_symm`, `Sym.analyticAt_symChartAt_coeffEquiv_symm`: the
  changes of coordinates between the coefficient chart and each chosen elementary-symmetric chart
  are analytic.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. 159 (2004), 1027–1158, §2.2.
-/

public section

open TauCeti
open scoped Manifold ContDiff

namespace Sym

variable (n : ℕ)

/-- Every unordered tuple of points of `ℂ` is the concatenation of the single unordered tuple of
points of the whole plane that it defines. -/
private theorem sumSubtype_univ_map_mk (s : Sym ℂ n) :
    sumSubtype (fun _ : Unit ↦ (Set.univ : Set ℂ)) (fun _ ↦ n) (by simp)
      (fun _ ↦ s.map fun z ↦ ⟨z, Set.mem_univ z⟩) = s := by
  ext1
  simp [Multiset.map_map]

/-- **The elementary symmetric chart belongs to the maximal analytic atlas of `Sym ℂ n`.** The
coefficient chart `Sym.coeffHomeomorph`, sending an unordered tuple `s` to the lower coefficients
of `∏_{a ∈ s} (X - a)`, is the explicit elementary-symmetric chart of a single coordinate patch,
the whole plane with its identity chart. -/
theorem coeffHomeomorph_mem_maximalAtlas :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
    (coeffHomeomorph ℂ n).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω (Sym ℂ n) := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
  have hp : Nonempty (∀ _ : Unit, Sym (Set.univ : Set ℂ) n) :=
    ⟨fun _ ↦ Sym.replicate n ⟨0, Set.mem_univ 0⟩⟩
  have hC := symOpenPartialHomeomorph_mem_maximalAtlas (α := ℂ) (n := n)
    (fun _ : Unit ↦ OpenPartialHomeomorph.refl ℂ) (fun _ ↦ Set.univ) (fun _ ↦ n) (by simp)
    (fun _ ↦ isOpen_univ) (fun _ ↦ subset_of_eq (OpenPartialHomeomorph.refl_source ℂ).symm)
    Subsingleton.pairwise
    (Equiv.uniqueSigma fun _ ↦ Fin n) hp (fun _ ↦ StructureGroupoid.id_mem_maximalAtlas _)
  refine StructureGroupoid.mem_maximalAtlas_of_eqOnSource ⟨?_, ?_⟩ hC
  · rw [symOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_source,
      eq_comm, Set.range_eq_univ]
    exact fun s ↦ ⟨_, sumSubtype_univ_map_mk n s⟩
  · intro s _
    rw [Homeomorph.toOpenPartialHomeomorph_apply, ← sumSubtype_univ_map_mk n s,
      symOpenPartialHomeomorph_apply, sumSubtype_univ_map_mk n s]
    ext j
    simp [Sym.map_map]

/-- **The symmetric product of `n` points of the plane is biholomorphic to `ℂⁿ`.** The elementary
symmetric chart `Sym.coeffHomeomorph`, sending an unordered tuple `s` to the lower coefficients of
`∏_{a ∈ s} (X - a)`, is a biholomorphism from `Sym ℂ n`, with its elementary-symmetric charted
structure `TauCeti.symChartedSpace`, onto `ℂⁿ`. Collisions of points are included. -/
noncomputable def coeffDiffeomorph :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
    Sym ℂ n ≃ₘ^ω⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯ (Fin n → ℂ) :=
  letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
  haveI := isManifold_symChartedSpace (α := ℂ) (n := n)
  { toEquiv := (coeffHomeomorph ℂ n).toEquiv
    contMDiff_toFun := by
      rw [← contMDiffOn_univ]
      simpa using contMDiffOn_of_mem_maximalAtlas (coeffHomeomorph_mem_maximalAtlas n)
    contMDiff_invFun := by
      rw [← contMDiffOn_univ]
      simpa using contMDiffOn_symm_of_mem_maximalAtlas (coeffHomeomorph_mem_maximalAtlas n) }

/-- The biholomorphism `Sym.coeffDiffeomorph` is the elementary symmetric chart. -/
@[simp]
theorem coeffDiffeomorph_apply (s : Sym ℂ n) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
    coeffDiffeomorph n s = coeffEquiv ℂ n s :=
  coeffHomeomorph_apply ℂ n s

/-- The inverse of `Sym.coeffDiffeomorph` sends coefficients to the unordered tuple of roots. -/
@[simp]
theorem coeffDiffeomorph_symm_apply (c : Fin n → ℂ) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
    (coeffDiffeomorph n).symm c = (coeffEquiv ℂ n).symm c :=
  coeffHomeomorph_symm_apply ℂ n c

/-- The underlying homeomorphism of `Sym.coeffDiffeomorph` is the elementary symmetric chart. -/
@[simp]
theorem coeffDiffeomorph_toHomeomorph :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
    (coeffDiffeomorph n).toHomeomorph = coeffHomeomorph ℂ n :=
  Homeomorph.ext fun _ ↦ (rfl)

variable {n}

/-- **A map into `Sym ℂ n` is holomorphic exactly when its elementary symmetric coordinates are.**
A map `f` from a complex normed space to `Sym ℂ n`, with its elementary-symmetric charted structure
`TauCeti.symChartedSpace`, is complex differentiable on a set `s` exactly when the lower
coefficients `Sym.coeffEquiv ℂ n (f z)` of the monic polynomials `∏_{a ∈ f z} (X - a)` are. -/
theorem mdifferentiableOn_iff_differentiableOn_coeffEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → Sym ℂ n} {s : Set E} :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
    MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) f s ↔
      DifferentiableOn ℂ (fun z ↦ coeffEquiv ℂ n (f z)) s := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
  have := isManifold_symChartedSpace (α := ℂ) (n := n)
  rw [← mdifferentiableOn_iff_differentiableOn]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · simpa [Function.comp_def] using
      ((coeffDiffeomorph n).contMDiff.mdifferentiable (by simp)).comp_mdifferentiableOn hf
  · simpa [Function.comp_def] using
      ((coeffDiffeomorph n).symm.contMDiff.mdifferentiable (by simp)).comp_mdifferentiableOn hf

/-- Along a map `f` into `Sym ℂ n`, holomorphic on `s` for the elementary-symmetric charted
structure `TauCeti.symChartedSpace`, the monic polynomial `∏_{a ∈ f z} (X - a)` evaluated at a
fixed point `q` is holomorphic on `s`: its coefficients are the coordinates
`Sym.coeffEquiv ℂ n (f z)`. -/
theorem differentiableOn_eval_toMonic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Sym ℂ n} {s : Set E}
    (hf : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
      MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) f s) (q : ℂ) :
    DifferentiableOn ℂ (fun z ↦ (toMonic (f z) : Polynomial ℂ).eval q) s := by
  have hc := mdifferentiableOn_iff_differentiableOn_coeffEquiv.1 hf
  simp only [toMonic_eq_monicOfCoeff_coeffEquiv, TauCeti.Polynomial.eval_monicOfCoeff]
  exact (differentiableOn_const _).add (DifferentiableOn.fun_sum fun i _ =>
    (differentiableOn_pi.1 hc i).mul_const _)

/-- **The coefficients are analytic in every elementary-symmetric chart.** In the chosen chart `C`
of `TauCeti.symChartedSpace` at a tuple `s₀`, the coefficient map `Sym.coeffEquiv` read in the
coordinates of `C` is analytic at the image of every tuple `s` of the chart: both charts belong to
the analytic atlas of `Sym ℂ n`. -/
theorem analyticAt_coeffEquiv_symChartAt_symm {s₀ s : Sym ℂ n}
    (hs : s ∈ (symChartAt (K := ℂ) s₀).source) :
    AnalyticAt ℂ (fun c => coeffEquiv ℂ n ((symChartAt (K := ℂ) s₀).symm c))
      (symChartAt (K := ℂ) s₀ s) := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
  have := isManifold_symChartedSpace (α := ℂ) (n := n)
  set C := symChartAt (K := ℂ) s₀
  have hC : chartAt (Fin n → ℂ) s₀ = C := symChartedSpace_chartAt _
  have h := (coeffDiffeomorph n).contMDiff.comp_contMDiffOn
    (hC ▸ contMDiffOn_chart_symm (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) (x := s₀))
  have h' : ContDiffOn ℂ ω (fun c => coeffEquiv ℂ n (C.symm c)) C.target := by
    simpa [Function.comp_def] using contMDiffOn_iff_contDiffOn.1 h
  exact (h'.contDiffAt (C.open_target.mem_nhds (C.map_source hs))).analyticAt

/-- **Every elementary-symmetric chart is analytic in the coefficients.** The chosen chart `C` of
`TauCeti.symChartedSpace` at a tuple `s₀`, read on the coefficients `Sym.coeffEquiv`, is analytic
at the coefficients of every tuple `s` of the chart. -/
theorem analyticAt_symChartAt_coeffEquiv_symm {s₀ s : Sym ℂ n}
    (hs : s ∈ (symChartAt (K := ℂ) s₀).source) :
    AnalyticAt ℂ (fun c => symChartAt (K := ℂ) s₀ ((coeffEquiv ℂ n).symm c))
      (coeffEquiv ℂ n s) := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n)
  have := isManifold_symChartedSpace (α := ℂ) (n := n)
  have hsym : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (coeffEquiv ℂ n).symm
      (coeffEquiv ℂ n s) := by
    have h := (coeffDiffeomorph n).symm.contMDiff (x := coeffEquiv ℂ n s)
    have hfun : ⇑(coeffDiffeomorph n).symm = (coeffEquiv ℂ n).symm :=
      funext fun c => coeffDiffeomorph_symm_apply n c
    rwa [hfun] at h
  have hC : chartAt (Fin n → ℂ) s₀ = symChartAt (K := ℂ) s₀ := symChartedSpace_chartAt _
  have hs' : (coeffEquiv ℂ n).symm (coeffEquiv ℂ n s) ∈ (symChartAt (K := ℂ) s₀).source := by
    rwa [Equiv.symm_apply_apply]
  have hchart := (hC ▸ contMDiffOn_chart (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω)
    (x := s₀)).contMDiffAt ((symChartAt (K := ℂ) s₀).open_source.mem_nhds hs')
  exact (contMDiffAt_iff_contDiffAt.1 (hchart.comp _ hsym)).analyticAt

end Sym
