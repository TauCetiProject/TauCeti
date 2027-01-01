/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Limits of translated differences of `C¹` maps

Let the `C¹` maps `g i : E → F` converge to a `C¹` map `f` together with their derivatives, locally
uniformly, and let `W : P → E → F` be `C¹` jointly in the parameter and the point. If the
translation vectors `b i` converge to `d` and the parameters `a i` to `c`, then the maps
`z ↦ g i (z - b i) - W (a i) z` converge to `z ↦ f (z - d) - W c z`, also along convergent
families of points, and so do their derivatives at every point
(`TauCeti.tendsto_comp_sub_sub_of_tendstoLocallyUniformly_fderiv`).

The reflection `z ↦ -z` exchanges translates by `b` and by `-b`: if the translates
`z ↦ g i (z - b i)` converge to `f` with their derivatives, then the reflected maps `z ↦ g i (-z)`,
translated by `b i`, converge to `z ↦ f (-z)` with their derivatives
(`TendstoLocallyUniformly.comp_neg_add_and_fderiv_of_comp_sub`). This turns statements about one
end of a cylinder into statements about the other.

This is how limits of glued maps are identified: the translates of solutions centred on one piece,
minus a reference family of maps depending on the gluing parameter, converge along convergent
families of points, and their derivatives converge at every point.
-/

public section

open Filter Function Topology

namespace TauCeti

variable {𝕜 ι E F P : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup P] [NormedSpace 𝕜 P] {l : Filter ι}

/-- **Limits of translated differences of `C¹` maps.** Let the `C¹` maps `g i` converge to the
`C¹` map `f` with their derivatives, locally uniformly, let `a i → c` and `b i → d`, and let `W` be
`C¹` jointly in the parameter and the point. Then the maps `g i (z - b i) - W (a i) z` converge to
`f (z - d) - W c z` along convergent families of points `y i → z`, and their derivatives converge
at every point `z`. -/
theorem tendsto_comp_sub_sub_of_tendstoLocallyUniformly_fderiv {W : P → E → F}
    (hW : ContDiff 𝕜 1 (uncurry W)) {g : ι → E → F} {f : E → F}
    (hg : ∀ i, ContDiff 𝕜 1 (g i)) (hf : ContDiff 𝕜 1 f)
    (hlim : TendstoLocallyUniformly g f l)
    (hdlim : TendstoLocallyUniformly (fun i ↦ fderiv 𝕜 (g i)) (fderiv 𝕜 f) l)
    {a : ι → P} {c : P} (ha : Tendsto a l (𝓝 c)) {b : ι → E} {d : E} (hb : Tendsto b l (𝓝 d)) :
    (∀ (y : ι → E) (z : E), Tendsto y l (𝓝 z) →
      Tendsto (fun i ↦ g i (y i - b i) - W (a i) (y i)) l (𝓝 (f (z - d) - W c z))) ∧
      ∀ z, Tendsto (fun i ↦ fderiv 𝕜 (fun z ↦ g i (z - b i) - W (a i) z) z) l
        (𝓝 (fderiv 𝕜 (fun z ↦ f (z - d) - W c z) z)) := by
  have hsub {y : ι → E} {z : E} (hy : Tendsto y l (𝓝 z)) :
      Tendsto (fun i ↦ y i - b i) l (𝓝 (z - d)) :=
    hy.sub hb
  refine ⟨fun y z hy ↦ (hlim.tendsto_comp hf.continuous.continuousAt (hsub hy)).sub
    ((hW.continuous.tendsto (c, z)).comp (ha.prodMk_nhds hy)), fun z ↦ ?_⟩
  have hdW : Continuous fun p : P × E ↦ fderiv 𝕜 (W p.1) p.2 :=
    Continuous.fderiv_one (f := fun (p : P × E) z ↦ W p.1 z)
      (hW.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) continuous_snd
  have hfd {h : E → F} (hh : ContDiff 𝕜 1 h) (p : P) (e : E) :
      fderiv 𝕜 (fun z ↦ h (z - e) - W p z) z = fderiv 𝕜 h (z - e) - fderiv 𝕜 (W p) z := by
    have hhe : DifferentiableAt 𝕜 (fun z ↦ h (z - e)) z :=
      (hh.comp (contDiff_id.sub contDiff_const)).differentiable one_ne_zero z
    have hWp : DifferentiableAt 𝕜 (W p) z :=
      (hW.comp (contDiff_prodMk_right p)).differentiable one_ne_zero z
    rw [fderiv_fun_sub hhe hWp, fderiv_comp_sub]
  simp only [hfd (hg _), hfd hf]
  exact (hdlim.tendsto_comp (hf.continuous_fderiv one_ne_zero).continuousAt
    (hsub tendsto_const_nhds)).sub ((hdW.tendsto (c, z)).comp (ha.prodMk_nhds tendsto_const_nhds))

/-- **Reflected translates.** If the translates `z ↦ g i (z - b i)` converge locally uniformly to
`f`, together with their derivatives, then the reflected maps `z ↦ g i (-z)`, translated by `b i`,
converge locally uniformly to `z ↦ f (-z)`, together with their derivatives. -/
theorem _root_.TendstoLocallyUniformly.comp_neg_add_and_fderiv_of_comp_sub {g : ι → E → F}
    {f : E → F} {b : ι → E}
    (hlim : TendstoLocallyUniformly (fun i z ↦ g i (z - b i)) f l)
    (hdlim : TendstoLocallyUniformly (fun i z ↦ fderiv 𝕜 (g i) (z - b i)) (fderiv 𝕜 f) l) :
    TendstoLocallyUniformly (fun i z ↦ g i (-(z + b i))) (fun z ↦ f (-z)) l ∧
      TendstoLocallyUniformly (fun i z ↦ fderiv 𝕜 (fun z ↦ g i (-z)) (z + b i))
        (fderiv 𝕜 fun z ↦ f (-z)) l := by
  have hneg (i : ι) (z : E) : -(z + b i) = -z - b i := neg_add' z (b i)
  have hd (h : E → F) : fderiv 𝕜 (fun z ↦ h (-z)) = fun z ↦ -fderiv 𝕜 h (-z) :=
    funext (fderiv_comp_neg h)
  refine ⟨(hlim.comp _ continuous_neg).congr fun i z ↦ by simp only [comp_apply, hneg], ?_⟩
  simp only [hd, hneg]
  exact (hdlim.comp _ continuous_neg).neg

end TauCeti
