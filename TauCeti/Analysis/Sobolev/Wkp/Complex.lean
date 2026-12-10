/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.IteratedGraph
public import TauCeti.MeasureTheory.Function.Lp.RCLike
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.MeasureTheory.Function.Lp.Complexification

/-!
# Complex-valued Sobolev functions through their real and imaginary parts

The library's scalar Sobolev space `TauCeti.Wkp μ Ω p k` consists of real functions, while the
Banach-valued graph `TauCeti.sobolevGraph μ Ω p X k` accepts any fibre, in particular `X = ℂ`. This
file describes complex-valued Sobolev functions through the real space: a complex function lies in
`W^{k,p}(Ω; ℂ)` exactly when its real and imaginary parts lie in `W^{k,p}(Ω)`, and the complex graph
is isomorphic, as a real Banach space, to the product of two copies of `TauCeti.Wkp μ Ω p k`.

* Functions: `TauCeti.memWkp_complex_iff` states that `f : E → ℂ` satisfies
  `TauCeti.MemWkp k p Ω f μ` if and only if `x ↦ (f x).re` and `x ↦ (f x).im` do. This holds on
  every real normed space `E`, for every measure and every exponent.
* Representatives: `TauCeti.memWkp_complex_iff_exists_wkp_value_ae_eq` and its bundled form
  `TauCeti.memWkp_complex_iff_exists_wkp_value_eq` say that this happens exactly when the real and
  imaginary parts are represented by elements of `TauCeti.Wkp μ Ω p k`.
* Elements and norms: `TauCeti.sobolevGraphComplexEquivWkpProd μ Ω p k` is a continuous real-linear
  equivalence between the carrier of `TauCeti.sobolevGraph μ Ω p ℂ k` and
  `TauCeti.Wkp μ Ω p k × TauCeti.Wkp μ Ω p k`. Its components are the real and imaginary parts of
  the value (`TauCeti.Wkp.value_fst_sobolevGraphComplexEquivWkpProd`,
  `TauCeti.Wkp.value_snd_sobolevGraphComplexEquivWkpProd`), its inverse sends `(w₁, w₂)` to
  `w₁ + i w₂` (`TauCeti.SobolevGraphStage.value_sobolevGraphComplexEquivWkpProd_symm`), and it is
  the only map with these components (`TauCeti.sobolevGraphComplexEquivWkpProd_unique`). Its
  continuity in both directions makes the graph norm equivalent to the norm of the pair of real and
  imaginary parts.

## Implementation notes

As for the real-valued identification `TauCeti.sobolevGraphEquivWkp`, the equivalence comes from
the closed graph theorem (`ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq`):
the value map of the complex graph and the map `(w₁, w₂) ↦ w₁ + i w₂` into `Lᵖ(Ω; ℂ)` are injective
with the same range, by the membership criterion above.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5 (weak derivatives of Bochner functions).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

/-! ### Membership through the real and imaginary parts -/

section MemWkp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}

/-- **Complex Sobolev functions.** A complex function lies in `W^{k,p}(Ω; ℂ)` if and only if its
real and imaginary parts lie in `W^{k,p}(Ω)`. -/
theorem memWkp_complex_iff {f : E → ℂ} :
    MemWkp k p Ω f μ ↔
      MemWkp k p Ω (fun x => (f x).re) μ ∧ MemWkp k p Ω (fun x => (f x).im) μ := by
  refine ⟨fun h => ⟨h.clm_comp Complex.reCLM, h.clm_comp Complex.imCLM⟩, fun ⟨hre, him⟩ => ?_⟩
  -- Reassemble `f = re f + i im f` from the two real functions.
  refine ((hre.clm_comp Complex.ofRealCLM).add
    ((him.clm_comp Complex.ofRealCLM).const_smul Complex.I)).congr_ae
      (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [mul_comm]
  exact Complex.re_add_im (f x)

end MemWkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- For `1 ≤ p ≤ ∞`, a complex function `f` satisfies `TauCeti.MemWkp k p Ω f μ` exactly when its
real and imaginary parts agree almost everywhere on `Ω` with the values of elements of
`TauCeti.Wkp μ Ω p k`. -/
theorem memWkp_complex_iff_exists_wkp_value_ae_eq {f : E → ℂ} :
    MemWkp k p Ω f μ ↔ ∃ w₁ w₂ : Wkp μ Ω p k,
      (Wkp.value k w₁ : E → ℝ) =ᵐ[μ.restrict Ω] (fun x => (f x).re) ∧
        (Wkp.value k w₂ : E → ℝ) =ᵐ[μ.restrict Ω] (fun x => (f x).im) := by
  rw [memWkp_complex_iff, memWkp_iff_exists_wkp_value_ae_eq, memWkp_iff_exists_wkp_value_ae_eq]
  exact ⟨fun ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩ => ⟨w₁, w₂, h₁, h₂⟩,
    fun ⟨w₁, w₂, h₁, h₂⟩ => ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩⟩

/-- The bundled form of `TauCeti.memWkp_complex_iff_exists_wkp_value_ae_eq`: for `1 ≤ p ≤ ∞`, a
function `F ∈ Lᵖ(Ω; ℂ)` satisfies `TauCeti.MemWkp k p Ω F μ` exactly when its real and imaginary
parts in `Lᵖ(Ω)` are values of elements of `TauCeti.Wkp μ Ω p k`. -/
theorem memWkp_complex_iff_exists_wkp_value_eq (F : Lp ℂ p (μ.restrict Ω)) :
    MemWkp k p Ω F μ ↔ ∃ w₁ w₂ : Wkp μ Ω p k,
      Wkp.value k w₁ = (RCLike.reCLM (K := ℂ)).compLp F ∧
        Wkp.value k w₂ = (RCLike.imCLM (K := ℂ)).compLp F := by
  rw [memWkp_complex_iff_exists_wkp_value_ae_eq]
  have hre := (RCLike.reCLM (K := ℂ)).coeFn_compLp' F
  have him := (RCLike.imCLM (K := ℂ)).coeFn_compLp' F
  simp only [RCLike.reCLM_apply, RCLike.imCLM_apply, RCLike.re_to_complex,
    RCLike.im_to_complex] at hre him
  simp only [Lp.ext_iff]
  exact ⟨fun ⟨w₁, w₂, h₁, h₂⟩ => ⟨w₁, w₂, h₁.trans hre.symm, h₂.trans him.symm⟩,
    fun ⟨w₁, w₂, h₁, h₂⟩ => ⟨w₁, w₂, h₁.trans hre, h₂.trans him⟩⟩

/-! ### The complex graph as a pair of real Sobolev spaces -/

/-- The map `(w₁, w₂) ↦ w₁ + i w₂` from two copies of `W^{k,p}(Ω)` to `Lᵖ(Ω; ℂ)`. -/
private def wkpProdToLpComplexL (k : ℕ) :
    (Wkp μ Ω p k × Wkp μ Ω p k) →L[ℝ] Lp ℂ p (μ.restrict Ω) :=
  ((RCLike.ofRealCLM (K := ℂ)).compLpL p (μ.restrict Ω)).comp
      ((Wkp.valueL k).comp (ContinuousLinearMap.fst ℝ _ _)) +
    (Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLpL p (μ.restrict Ω)).comp
      ((Wkp.valueL k).comp (ContinuousLinearMap.snd ℝ _ _))

private theorem wkpProdToLpComplexL_apply (w : Wkp μ Ω p k × Wkp μ Ω p k) :
    wkpProdToLpComplexL k w = (RCLike.ofRealCLM (K := ℂ)).compLp (Wkp.value k w.1) +
      Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp (Wkp.value k w.2) := by
  simp only [wkpProdToLpComplexL, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Wkp.valueL_apply, ContinuousLinearMap.compLpL_apply]

/-- The real part of `w₁ + i w₂` is `w₁`. -/
private theorem reCLM_compLp_wkpProdToLpComplexL (w : Wkp μ Ω p k × Wkp μ Ω p k) :
    (RCLike.reCLM (K := ℂ)).compLp (wkpProdToLpComplexL k w) = Wkp.value k w.1 := by
  have h := Lp.reCLM_compLp_complexificationEquiv (p := p) (μ := μ.restrict Ω)
    (WithLp.toLp 2 ⟨Wkp.value k w.1, Wkp.value k w.2⟩)
  rwa [Lp.complexificationEquiv_apply, ← wkpProdToLpComplexL_apply] at h

/-- The imaginary part of `w₁ + i w₂` is `w₂`. -/
private theorem imCLM_compLp_wkpProdToLpComplexL (w : Wkp μ Ω p k × Wkp μ Ω p k) :
    (RCLike.imCLM (K := ℂ)).compLp (wkpProdToLpComplexL k w) = Wkp.value k w.2 := by
  have h := Lp.imCLM_compLp_complexificationEquiv (p := p) (μ := μ.restrict Ω)
    (WithLp.toLp 2 ⟨Wkp.value k w.1, Wkp.value k w.2⟩)
  rwa [Lp.complexificationEquiv_apply, ← wkpProdToLpComplexL_apply] at h

private theorem wkpProdToLpComplexL_injective (k : ℕ) :
    Function.Injective (wkpProdToLpComplexL (μ := μ) (Ω := Ω) (p := p) k) := fun w w' h =>
  Prod.ext
    (Wkp.ext k (by rw [← reCLM_compLp_wkpProdToLpComplexL, h, reCLM_compLp_wkpProdToLpComplexL]))
    (Wkp.ext k (by rw [← imCLM_compLp_wkpProdToLpComplexL, h, imCLM_compLp_wkpProdToLpComplexL]))

/-- There is a continuous real-linear equivalence between the carrier of the complex graph of
order `k` and two copies of `W^{k,p}(Ω)`, under which the value is `w₁ + i w₂`. -/
private theorem exists_continuousLinearEquiv_wkpProdToLpComplexL_eq (k : ℕ) :
    ∃ e : (sobolevGraph μ Ω p ℂ k).Carrier ≃L[ℝ] Wkp μ Ω p k × Wkp μ Ω p k,
      (wkpProdToLpComplexL k).comp
          (e : (sobolevGraph μ Ω p ℂ k).Carrier →L[ℝ] Wkp μ Ω p k × Wkp μ Ω p k) =
        (sobolevGraph μ Ω p ℂ k).value := by
  -- Both maps are injective, and both ranges consist of the complex functions in
  -- `W^{k,p}(Ω; ℂ)`, so the closed graph theorem applies.
  refine ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq _ _
    (sobolevGraph_value_injective k) (wkpProdToLpComplexL_injective k) ?_
  ext F
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  calc (∃ u, (sobolevGraph μ Ω p ℂ k).value u = F) ↔ MemWkp k p Ω F μ :=
        ⟨fun ⟨u, hu⟩ => hu ▸ memWkp_sobolevGraph_value u,
          fun h => ((memWkp_iff_existsUnique_sobolevGraph_value_eq F).1 h).exists⟩
    _ ↔ ∃ w, wkpProdToLpComplexL k w = F := by
        rw [memWkp_complex_iff_exists_wkp_value_eq]
        refine ⟨fun ⟨w₁, w₂, h₁, h₂⟩ => ⟨(w₁, w₂), ?_⟩, fun ⟨w, hw⟩ => ⟨w.1, w.2, ?_, ?_⟩⟩
        · rw [wkpProdToLpComplexL_apply, h₁, h₂]
          exact Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM F
        · rw [← hw, reCLM_compLp_wkpProdToLpComplexL]
        · rw [← hw, imCLM_compLp_wkpProdToLpComplexL]

variable (μ Ω p) in
/-- **The complex graph is a pair of real Sobolev spaces.** For `1 ≤ p ≤ ∞`, the carrier of the
complex-valued iterated weak-derivative graph `TauCeti.sobolevGraph μ Ω p ℂ k` and two copies of the
scalar Sobolev space `TauCeti.Wkp μ Ω p k` are isomorphic as real Banach spaces, through the
continuous real-linear equivalence taking an element to the real and imaginary parts of its value
(`TauCeti.Wkp.value_fst_sobolevGraphComplexEquivWkpProd`,
`TauCeti.Wkp.value_snd_sobolevGraphComplexEquivWkpProd`). It is the only such map
(`TauCeti.sobolevGraphComplexEquivWkpProd_unique`), and its continuity in both directions makes the
graph norm equivalent to the norm of the pair of real and imaginary parts. -/
def sobolevGraphComplexEquivWkpProd (k : ℕ) :
    (sobolevGraph μ Ω p ℂ k).Carrier ≃L[ℝ] Wkp μ Ω p k × Wkp μ Ω p k :=
  Classical.choose (exists_continuousLinearEquiv_wkpProdToLpComplexL_eq k)

/-- The image of `u` under `TauCeti.sobolevGraphComplexEquivWkpProd` is the pair whose value is the
value of `u`, written `w₁ + i w₂`. -/
private theorem wkpProdToLpComplexL_sobolevGraphComplexEquivWkpProd
    (u : (sobolevGraph μ Ω p ℂ k).Carrier) :
    wkpProdToLpComplexL k (sobolevGraphComplexEquivWkpProd μ Ω p k u) =
      (sobolevGraph μ Ω p ℂ k).value u :=
  DFunLike.congr_fun (Classical.choose_spec (exists_continuousLinearEquiv_wkpProdToLpComplexL_eq k))
    u

-- As for `TauCeti.Wkp.value_sobolevGraphEquivWkp`, the simp lemmas below do not index the image
-- under the equivalence: the simp index unfolds `Wkp μ Ω p (n + 1)` to the recursion
-- `sobolevStage`, so an indexed left-hand side would never match at positive orders.
/-- The first component of the image of `u` under `TauCeti.sobolevGraphComplexEquivWkpProd` has the
real part of the value of `u` as its value. -/
@[simp]
theorem Wkp.value_fst_sobolevGraphComplexEquivWkpProd (u : (sobolevGraph μ Ω p ℂ k).Carrier) :
    Wkp.value k (no_index (sobolevGraphComplexEquivWkpProd μ Ω p k u).1) =
      (RCLike.reCLM (K := ℂ)).compLp ((sobolevGraph μ Ω p ℂ k).value u) := by
  rw [← wkpProdToLpComplexL_sobolevGraphComplexEquivWkpProd, reCLM_compLp_wkpProdToLpComplexL]

/-- The second component of the image of `u` under `TauCeti.sobolevGraphComplexEquivWkpProd` has
the imaginary part of the value of `u` as its value. -/
@[simp]
theorem Wkp.value_snd_sobolevGraphComplexEquivWkpProd (u : (sobolevGraph μ Ω p ℂ k).Carrier) :
    Wkp.value k (no_index (sobolevGraphComplexEquivWkpProd μ Ω p k u).2) =
      (RCLike.imCLM (K := ℂ)).compLp ((sobolevGraph μ Ω p ℂ k).value u) := by
  rw [← wkpProdToLpComplexL_sobolevGraphComplexEquivWkpProd, imCLM_compLp_wkpProdToLpComplexL]

/-- The inverse of `TauCeti.sobolevGraphComplexEquivWkpProd` sends `(w₁, w₂)` to the element of the
complex graph whose value is `w₁ + i w₂`. -/
@[simp]
theorem SobolevGraphStage.value_sobolevGraphComplexEquivWkpProd_symm
    (w : Wkp μ Ω p k × Wkp μ Ω p k) :
    (sobolevGraph μ Ω p ℂ k).value (no_index ((sobolevGraphComplexEquivWkpProd μ Ω p k).symm w)) =
      (RCLike.ofRealCLM (K := ℂ)).compLp (Wkp.value k w.1) +
        Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp (Wkp.value k w.2) := by
  rw [← wkpProdToLpComplexL_apply, ← wkpProdToLpComplexL_sobolevGraphComplexEquivWkpProd,
    ContinuousLinearEquiv.apply_symm_apply]

/-- `TauCeti.sobolevGraphComplexEquivWkpProd` is the only map from the complex graph to two copies
of `W^{k,p}(Ω)` whose components have the real and imaginary parts of the value as values. -/
theorem sobolevGraphComplexEquivWkpProd_unique
    (e : (sobolevGraph μ Ω p ℂ k).Carrier → Wkp μ Ω p k × Wkp μ Ω p k)
    (he₁ : ∀ u, Wkp.value k (e u).1 =
      (RCLike.reCLM (K := ℂ)).compLp ((sobolevGraph μ Ω p ℂ k).value u))
    (he₂ : ∀ u, Wkp.value k (e u).2 =
      (RCLike.imCLM (K := ℂ)).compLp ((sobolevGraph μ Ω p ℂ k).value u)) :
    e = sobolevGraphComplexEquivWkpProd μ Ω p k :=
  funext fun u => Prod.ext
    (Wkp.ext k ((he₁ u).trans (Wkp.value_fst_sobolevGraphComplexEquivWkpProd u).symm))
    (Wkp.ext k ((he₂ u).trans (Wkp.value_snd_sobolevGraphComplexEquivWkpProd u).symm))

end TauCeti
