/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContinuousMap.Local
public import TauCeti.Topology.ContinuousMap.ConstProd
import TauCeti.Topology.ContinuousMap.MkD

/-!
# Superposition on continuous maps with an outer map depending on a parameter

Let `K` be a compact space and let `f (a, y)` depend on a parameter `a` in a normed space `P` and a
point `y` of a normed space `E`. The superposition operator `(a, h) ↦ (t ↦ f (a, h t))` on
`P × C(K, E)`, totalized by `ContinuousMap.mkD`, is as regular in the parameter and the map together
as `f` is near the values `(a, h t)` (`ContinuousMap.contDiffAt_mkD_comp_prodMk`), and its
derivative is pointwise (`ContinuousMap.hasFDerivAt_mkD_comp_prodMk`).

The pairing `(a, h) ↦ (t ↦ (a, h t))` is continuous and linear (`ContinuousMap.constProdCLM`), so
this follows from the superposition theorem `ContinuousMap.contDiffAt_mkD_comp` for a fixed outer
map. A family of outer maps indexed by the points of `K` is treated in
`TauCeti.Analysis.Calculus.ContinuousMap.Family`.
-/

public section

open scoped ContDiff

noncomputable section

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Superposition with parameters.** If `f` is `C^n` on an open subset of `P × E`, the totalized
operator `(a, h) ↦ mkD (fun t ↦ f (a, h t)) default` is `C^n` on `P × C(K, E)`, at every pair
`(a, g)` whose values `(a, g t)` lie in that set. No derivative of `f` is lost, although the outer
map `f (a, ·)` varies together with `h`. -/
theorem contDiffAt_mkD_comp_prodMk (n : ℕ∞) {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {f : P × E → F} {s : Set (P × E)} (hs : IsOpen s) (hf : ContDiffOn 𝕜 (n : ℕ∞ω) f s) {a : P}
    {g : C(K, E)} (hg : ∀ t, (a, g t) ∈ s) (default : C(K, F)) :
    ContDiffAt 𝕜 (n : ℕ∞ω)
      (fun q : P × C(K, E) ↦ mkD (fun t ↦ f (q.1, q.2 t)) default) (a, g) :=
  ((contDiffAt_mkD_comp n hs hf (g := constProdCLM 𝕜 (a, g)) (by simpa using hg)
    default).comp (a, g) (ContinuousLinearMap.contDiff (𝕜 := 𝕜) _).contDiffAt).congr_of_eventuallyEq
      (.of_forall fun q ↦ by simp)

/-- **The derivative of superposition with parameters.** If `f` is `C¹` on an open subset of
`P × E` containing the values `(a, g t)`, the derivative of
`(a, h) ↦ mkD (fun t ↦ f (a, h t)) default` at `(a, g)` sends `(b, k)` to
`t ↦ f'(a, g t) (b, k t)`. -/
theorem hasFDerivAt_mkD_comp_prodMk {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {f : P × E → F} {s : Set (P × E)} (hs : IsOpen s) (hf : ContDiffOn 𝕜 1 f s) {a : P}
    {g : C(K, E)} (hg : ∀ t, (a, g t) ∈ s) (default : C(K, F)) :
    HasFDerivAt (fun q : P × C(K, E) ↦ mkD (fun t ↦ f (q.1, q.2 t)) default)
      ((applyContinuousLinearMap
        ⟨fun t ↦ fderiv 𝕜 f (a, g t),
          (hf.fderiv_of_isOpen hs (m := 0) (by simp)).continuousOn.comp_continuous
            (by fun_prop) hg⟩).comp (constProdCLM 𝕜 (P := P))) (a, g) := by
  have hg' : ∀ t, constProdCLM 𝕜 (a, g) t ∈ s := by simpa using hg
  refine (((hasFDerivAt_of_eventually_apply_eq hs hf hg'
    (eventually_mkD_comp_apply hs hf.continuousOn hg' default)).comp (a, g)
    (ContinuousLinearMap.hasFDerivAt (𝕜 := 𝕜) _)).congr_of_eventuallyEq
      (.of_forall fun q ↦ by simp)).congr_fderiv ?_
  congr 2
  exact ContinuousMap.ext fun t ↦ by simp

end ContinuousMap
