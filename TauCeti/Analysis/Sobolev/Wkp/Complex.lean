/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.ScalarField
public import TauCeti.Analysis.Sobolev.Wkp.IteratedGraph
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.MeasureTheory.Function.Lp.Complexification

/-!
# Complex-valued Sobolev functions through their real and imaginary parts

The library's scalar Sobolev space `TauCeti.Wkp μ Ω p k` consists of real functions, while the
Banach-valued graph `TauCeti.sobolevGraph μ Ω p X k` accepts any fibre, in particular `X = ℂ`. This
file describes complex-valued Sobolev functions through the real space. Throughout, `E` is a
finite-dimensional real inner product space with its Borel measurable structure, `μ` is an additive
Haar measure, `Ω` is open and `1 ≤ p ≤ ∞`. The underlying membership criterion
`TauCeti.memWkp_iff_re_im`, in `TauCeti.Analysis.Sobolev.GraphStep.Iterated`, holds more generally,
on every real normed space whose open sets are measurable, for every measure and every exponent.

* Representatives: `TauCeti.memWkp_iff_exists_wkp_value_ae_eq_re_im` and its bundled form
  `TauCeti.memWkp_iff_exists_wkp_value_eq_re_im` say that `f : E → ℂ` satisfies
  `TauCeti.MemWkp k p Ω f μ` exactly when its real and imaginary parts are represented by elements
  of `TauCeti.Wkp μ Ω p k`. So the values of the complex graph `TauCeti.sobolevGraph μ Ω p ℂ k` are
  exactly the functions in `Lᵖ(Ω; ℂ)` whose real and imaginary parts are values of
  `TauCeti.Wkp μ Ω p k`.
* Elements and norms: `TauCeti.sobolevGraphComplexEquivWkpProd μ Ω p k` is a continuous real-linear
  equivalence between the carrier of `TauCeti.sobolevGraph μ Ω p ℂ k` and
  `TauCeti.Wkp μ Ω p k × TauCeti.Wkp μ Ω p k`. Its components have the real and imaginary parts of
  the value of an element as values (`TauCeti.Wkp.value_fst_sobolevGraphComplexEquivWkpProd`,
  `TauCeti.Wkp.value_snd_sobolevGraphComplexEquivWkpProd`). Its inverse sends `(w₁, w₂)` to the
  element of the complex graph whose value is `Wkp.value k w₁ + i Wkp.value k w₂`, both real values
  embedded into `Lᵖ(Ω; ℂ)` (`TauCeti.SobolevGraphStage.value_sobolevGraphComplexEquivWkpProd_symm`).
  It is the only map with these components (`TauCeti.sobolevGraphComplexEquivWkpProd_unique`), and
  its continuity in both directions makes the graph norm equivalent to the norm of the pair of real
  and imaginary parts.
* Derivatives and orders: the highest recorded iterated gradients of the two components are the
  real and imaginary parts of the highest field of the graph
  (`TauCeti.Wkp.iteratedGradient_fst_sobolevGraphComplexEquivWkpProd`,
  `TauCeti.Wkp.iteratedGradient_snd_sobolevGraphComplexEquivWkpProd`,
  `TauCeti.SobolevGraphStage.highest_sobolevGraphComplexEquivWkpProd_symm`), and the equivalence
  commutes with lowering the order (`TauCeti.Wkp.toOrderL_sobolevGraphComplexEquivWkpProd`, with
  componentwise forms `TauCeti.Wkp.toOrderL_fst_sobolevGraphComplexEquivWkpProd` and
  `TauCeti.Wkp.toOrderL_snd_sobolevGraphComplexEquivWkpProd`).
* Complex scalars: for the complex structure `TauCeti.sobolevGraphNormedSpace` of the complex
  graph, the equivalence sends `c • u` to `(re c • w₁ - im c • w₂, im c • w₁ + re c • w₂)`, where
  `(w₁, w₂)` is the image of `u` (`TauCeti.sobolevGraphComplexEquivWkpProd_smul`).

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-! ### Representatives of the real and imaginary parts -/

/-- On a finite-dimensional real inner product space with an additive Haar measure, and for
`1 ≤ p ≤ ∞`, a complex function `f` satisfies `TauCeti.MemWkp k p Ω f μ` exactly when its real and
imaginary parts agree almost everywhere on `Ω` with the values of elements of
`TauCeti.Wkp μ Ω p k`. -/
theorem memWkp_iff_exists_wkp_value_ae_eq_re_im {f : E → ℂ} :
    MemWkp k p Ω f μ ↔ ∃ w₁ w₂ : Wkp μ Ω p k,
      (Wkp.value k w₁ : E → ℝ) =ᵐ[μ.restrict Ω] (fun x => (f x).re) ∧
        (Wkp.value k w₂ : E → ℝ) =ᵐ[μ.restrict Ω] (fun x => (f x).im) := by
  rw [memWkp_iff_re_im, memWkp_iff_exists_wkp_value_ae_eq, memWkp_iff_exists_wkp_value_ae_eq]
  exact ⟨fun ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩ => ⟨w₁, w₂, h₁, h₂⟩,
    fun ⟨w₁, w₂, h₁, h₂⟩ => ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩⟩

/-- The bundled form of `TauCeti.memWkp_iff_exists_wkp_value_ae_eq_re_im`: on a finite-dimensional
real inner product space with an additive Haar measure, and for `1 ≤ p ≤ ∞`, a function
`F ∈ Lᵖ(Ω; ℂ)` satisfies `TauCeti.MemWkp k p Ω F μ` exactly when its real and imaginary parts in
`Lᵖ(Ω)` are values of elements of `TauCeti.Wkp μ Ω p k`. -/
theorem memWkp_iff_exists_wkp_value_eq_re_im (F : Lp ℂ p (μ.restrict Ω)) :
    MemWkp k p Ω F μ ↔ ∃ w₁ w₂ : Wkp μ Ω p k,
      Wkp.value k w₁ = (RCLike.reCLM (K := ℂ)).compLp F ∧
        Wkp.value k w₂ = (RCLike.imCLM (K := ℂ)).compLp F := by
  rw [memWkp_iff_exists_wkp_value_ae_eq_re_im]
  have hre := (RCLike.reCLM (K := ℂ)).coeFn_compLp' F
  have him := (RCLike.imCLM (K := ℂ)).coeFn_compLp' F
  simp only [RCLike.reCLM_apply, RCLike.imCLM_apply, RCLike.re_to_complex,
    RCLike.im_to_complex] at hre him
  simp only [Lp.ext_iff, hre.congr_right, him.congr_right]

/-! ### The complex graph as a pair of real Sobolev spaces -/

/-- The map `(w₁, w₂) ↦ Wkp.value k w₁ + i Wkp.value k w₂` from two copies of `W^{k,p}(Ω)` to
`Lᵖ(Ω; ℂ)`: the pair of values, read in the `L²` complexification of `Lᵖ(Ω)`, followed by
`MeasureTheory.Lp.complexificationEquiv`. -/
private def wkpProdToLpComplexL (k : ℕ) :
    (Wkp μ Ω p k × Wkp μ Ω p k) →L[ℝ] Lp ℂ p (μ.restrict Ω) :=
  ((Lp.complexificationEquiv p (μ.restrict Ω) :
      _ →L[ℂ] Lp ℂ p (μ.restrict Ω)).restrictScalars ℝ).comp
    (((WithLp.complexificationEquivProd
        (Lp ℝ p (μ.restrict Ω))).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ p (μ.restrict Ω))
          (Lp ℝ p (μ.restrict Ω))).symm.toContinuousLinearMap).comp
      ((Wkp.valueL k).prodMap (Wkp.valueL k)))

private theorem wkpProdToLpComplexL_apply (w : Wkp μ Ω p k × Wkp μ Ω p k) :
    wkpProdToLpComplexL k w = Lp.complexificationEquiv p (μ.restrict Ω)
      (WithLp.toLp 2 ⟨Wkp.value k w.1, Wkp.value k w.2⟩) := by
  simp [wkpProdToLpComplexL, Wkp.valueL_apply,
    WithLp.complexificationEquivProd_symm_apply]

/-- The real part of `w₁ + i w₂` is `w₁`. -/
private theorem reCLM_compLp_wkpProdToLpComplexL (w : Wkp μ Ω p k × Wkp μ Ω p k) :
    (RCLike.reCLM (K := ℂ)).compLp (wkpProdToLpComplexL k w) = Wkp.value k w.1 := by
  rw [wkpProdToLpComplexL_apply, Lp.reCLM_compLp_complexificationEquiv, WithLp.ofLp_toLp]

/-- The imaginary part of `w₁ + i w₂` is `w₂`. -/
private theorem imCLM_compLp_wkpProdToLpComplexL (w : Wkp μ Ω p k × Wkp μ Ω p k) :
    (RCLike.imCLM (K := ℂ)).compLp (wkpProdToLpComplexL k w) = Wkp.value k w.2 := by
  rw [wkpProdToLpComplexL_apply, Lp.imCLM_compLp_complexificationEquiv, WithLp.ofLp_toLp]

private theorem wkpProdToLpComplexL_injective (k : ℕ) :
    Function.Injective (wkpProdToLpComplexL (μ := μ) (Ω := Ω) (p := p) k) := fun w w' h => by
  simp only [wkpProdToLpComplexL_apply, (Lp.complexificationEquiv p _).injective.eq_iff,
    (WithLp.toLp_injective 2).eq_iff, Complexification.mk.injEq] at h
  exact Prod.ext (Wkp.ext k h.1) (Wkp.ext k h.2)

/-- There is a continuous real-linear equivalence between the carrier of the complex graph of
order `k` and two copies of `W^{k,p}(Ω)`, under which the value is `w₁ + i w₂`. -/
private theorem exists_continuousLinearEquiv_wkpProdToLpComplexL_eq (k : ℕ) :
    ∃ e : (sobolevGraph μ Ω p ℂ k).Carrier ≃L[ℝ] Wkp μ Ω p k × Wkp μ Ω p k,
      (wkpProdToLpComplexL k).comp
          (e : (sobolevGraph μ Ω p ℂ k).Carrier →L[ℝ] Wkp μ Ω p k × Wkp μ Ω p k) =
        (sobolevGraph μ Ω p ℂ k).value := by
  -- Both maps are injective, and both ranges consist of the complex functions in
  -- `W^{k,p}(Ω; ℂ)`, so the closed graph theorem
  -- (`ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq`) applies, as for the
  -- real-valued identification `TauCeti.sobolevGraphEquivWkp`.
  refine ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq _ _
    (sobolevGraph_value_injective k) (wkpProdToLpComplexL_injective k) ?_
  ext F
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  calc (∃ u, (sobolevGraph μ Ω p ℂ k).value u = F) ↔ MemWkp k p Ω F μ :=
        ⟨fun ⟨u, hu⟩ => hu ▸ memWkp_sobolevGraph_value u,
          fun h => ((memWkp_iff_existsUnique_sobolevGraph_value_eq F).1 h).exists⟩
    _ ↔ ∃ w, wkpProdToLpComplexL k w = F := by
        simp only [memWkp_iff_exists_wkp_value_eq_re_im, wkpProdToLpComplexL_apply,
          ← ContinuousLinearEquiv.eq_symm_apply, Lp.complexificationEquiv_symm_apply,
          (WithLp.toLp_injective 2).eq_iff, Complexification.mk.injEq, Prod.exists]

variable (μ Ω p) in
/-- **The complex graph is a pair of real Sobolev spaces.** On a finite-dimensional real inner
product space with an additive Haar measure, and for `1 ≤ p ≤ ∞`, the carrier of the complex-valued
iterated weak-derivative graph `TauCeti.sobolevGraph μ Ω p ℂ k` and two copies of the scalar Sobolev
space `TauCeti.Wkp μ Ω p k` are isomorphic as real Banach spaces, through the continuous real-linear
equivalence taking an element to the real and imaginary parts of its value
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
      (sobolevGraph μ Ω p ℂ k).value u := by
  have h := DFunLike.congr_fun
    (Classical.choose_spec (exists_continuousLinearEquiv_wkpProdToLpComplexL_eq k)) u
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sobolevGraphComplexEquivWkpProd] using h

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
complex graph whose value is `Wkp.value k w₁ + i Wkp.value k w₂`, with both real values embedded
into `Lᵖ(Ω; ℂ)`. -/
@[simp]
theorem SobolevGraphStage.value_sobolevGraphComplexEquivWkpProd_symm
    (w : Wkp μ Ω p k × Wkp μ Ω p k) :
    (sobolevGraph μ Ω p ℂ k).value (no_index ((sobolevGraphComplexEquivWkpProd μ Ω p k).symm w)) =
      (RCLike.ofRealCLM (K := ℂ)).compLp (Wkp.value k w.1) +
        Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp (Wkp.value k w.2) := by
  rw [← wkpProdToLpComplexL_sobolevGraphComplexEquivWkpProd,
    ContinuousLinearEquiv.apply_symm_apply, wkpProdToLpComplexL_apply,
    Lp.complexificationEquiv_apply, WithLp.ofLp_toLp]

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

/-- **Complex scalars.** For the complex structure `TauCeti.sobolevGraphNormedSpace` of the complex
graph, `TauCeti.sobolevGraphComplexEquivWkpProd` sends `c • u` to
`(re c • w₁ - im c • w₂, im c • w₁ + re c • w₂)`, where `(w₁, w₂)` is the image of `u`. -/
theorem sobolevGraphComplexEquivWkpProd_smul (c : ℂ) (u : (sobolevGraph μ Ω p ℂ k).Carrier) :
    letI := sobolevGraphNormedSpace ℂ μ Ω p ℂ k
    sobolevGraphComplexEquivWkpProd μ Ω p k (c • u) =
      (c.re • (sobolevGraphComplexEquivWkpProd μ Ω p k u).1 -
          c.im • (sobolevGraphComplexEquivWkpProd μ Ω p k u).2,
        c.im • (sobolevGraphComplexEquivWkpProd μ Ω p k u).1 +
          c.re • (sobolevGraphComplexEquivWkpProd μ Ω p k u).2) := by
  let := sobolevGraphNormedSpace ℂ μ Ω p ℂ k
  refine Prod.ext (Wkp.ext k ?_) (Wkp.ext k ?_) <;>
    simp only [Wkp.value_fst_sobolevGraphComplexEquivWkpProd,
      Wkp.value_snd_sobolevGraphComplexEquivWkpProd, sobolevGraph_value_smul, Lp.reCLM_compLp_smul,
      Lp.imCLM_compLp_smul, Wkp.value_sub, Wkp.value_add, Wkp.value_smul, RCLike.re_to_complex,
      RCLike.im_to_complex, add_comm]

-- Besides the image under the equivalence, the two simp lemmas below do not index the type
-- arguments of the coercion of `TauCeti.Wkp.toOrderL h`: they contain `Wkp μ Ω p k`, which the
-- simp index unfolds at positive orders, so an indexed coercion would not match there either.
/-- Truncating the first component of the image under `TauCeti.sobolevGraphComplexEquivWkpProd` to
a lower order gives the first component of the image of the truncated element of the graph. -/
@[simp]
theorem Wkp.toOrderL_fst_sobolevGraphComplexEquivWkpProd {j : ℕ} (h : j ≤ k)
    (u : (sobolevGraph μ Ω p ℂ k).Carrier) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Wkp.toOrderL h)
        (no_index (sobolevGraphComplexEquivWkpProd μ Ω p k u).1) =
      (sobolevGraphComplexEquivWkpProd μ Ω p j (sobolevGraphToOrderL h u)).1 :=
  Wkp.ext j (by
    simp only [Wkp.value_toOrderL, Wkp.value_fst_sobolevGraphComplexEquivWkpProd,
      sobolevGraph_value_toOrderL])

/-- Truncating the second component of the image under `TauCeti.sobolevGraphComplexEquivWkpProd`
to a lower order gives the second component of the image of the truncated element of the graph. -/
@[simp]
theorem Wkp.toOrderL_snd_sobolevGraphComplexEquivWkpProd {j : ℕ} (h : j ≤ k)
    (u : (sobolevGraph μ Ω p ℂ k).Carrier) :
    DFunLike.coe (F := no_index _) (α := no_index _) (Wkp.toOrderL h)
        (no_index (sobolevGraphComplexEquivWkpProd μ Ω p k u).2) =
      (sobolevGraphComplexEquivWkpProd μ Ω p j (sobolevGraphToOrderL h u)).2 :=
  Wkp.ext j (by
    simp only [Wkp.value_toOrderL, Wkp.value_snd_sobolevGraphComplexEquivWkpProd,
      sobolevGraph_value_toOrderL])

/-- The complex graph equivalence commutes with truncation to any lower order. The componentwise
forms `TauCeti.Wkp.toOrderL_fst_sobolevGraphComplexEquivWkpProd` and
`TauCeti.Wkp.toOrderL_snd_sobolevGraphComplexEquivWkpProd` are the simp lemmas. -/
theorem Wkp.toOrderL_sobolevGraphComplexEquivWkpProd {j : ℕ} (h : j ≤ k)
    (u : (sobolevGraph μ Ω p ℂ k).Carrier) :
    Prod.map (Wkp.toOrderL h) (Wkp.toOrderL h) (sobolevGraphComplexEquivWkpProd μ Ω p k u) =
      sobolevGraphComplexEquivWkpProd μ Ω p j (sobolevGraphToOrderL h u) :=
  Prod.ext (Wkp.toOrderL_fst_sobolevGraphComplexEquivWkpProd h u)
    (Wkp.toOrderL_snd_sobolevGraphComplexEquivWkpProd h u)

/-- If the value of `w` in `W^{n+1,p}(Ω)` is the image under `L : X →L[ℝ] ℝ` of the value of `u`
in the `X`-valued graph, then the highest recorded iterated gradient of `w` is the highest field of
`u` composed with `L`, transported back through the linear isometry
`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ E n`. -/
private theorem wkp_iteratedGradient_eq_compLp_of_value_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {n : ℕ} (L : X →L[ℝ] ℝ)
    {u : (sobolevGraph μ Ω p X (n + 1)).Carrier} {w : Wkp μ Ω p (n + 1)}
    (h : Wkp.value (n + 1) w = L.compLp ((sobolevGraph μ Ω p X (n + 1)).value u)) :
    Wkp.iteratedGradient n w =
      ((IteratedGradient.toContinuousMultilinearMapₗᵢ E n).symm.toContinuousLinearEquiv :
        (E [×(n + 1)]→L[ℝ] ℝ) →L[ℝ] IteratedGradient E n).compLp
        ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (n + 1) => E) X ℝ
          L).compLp ((sobolevGraph μ Ω p X (n + 1)).highest u)) := by
  rw [← (sobolevGraphEquivWkp μ Ω p (n + 1)).apply_symm_apply w,
    Wkp.iteratedGradient_sobolevGraphEquivWkp, sobolevGraph_highest_eq_compLp_of_value_eq L
      (by rw [SobolevGraphStage.value_sobolevGraphEquivWkp_symm, h])]

/-- Under `TauCeti.sobolevGraphComplexEquivWkpProd`, the highest recorded iterated gradient of the
first component is the real part of the highest field of the complex graph, transported back
through the linear isometry `TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ E n`. -/
@[simp]
theorem Wkp.iteratedGradient_fst_sobolevGraphComplexEquivWkpProd {n : ℕ}
    (u : (sobolevGraph μ Ω p ℂ (n + 1)).Carrier) :
    Wkp.iteratedGradient n (no_index (sobolevGraphComplexEquivWkpProd μ Ω p (n + 1) u).1) =
      ((IteratedGradient.toContinuousMultilinearMapₗᵢ E n).symm.toContinuousLinearEquiv :
        (E [×(n + 1)]→L[ℝ] ℝ) →L[ℝ] IteratedGradient E n).compLp
        ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (n + 1) => E) ℂ ℝ
          (RCLike.reCLM (K := ℂ))).compLp ((sobolevGraph μ Ω p ℂ (n + 1)).highest u)) :=
  wkp_iteratedGradient_eq_compLp_of_value_eq _ (Wkp.value_fst_sobolevGraphComplexEquivWkpProd u)

/-- Under `TauCeti.sobolevGraphComplexEquivWkpProd`, the highest recorded iterated gradient of the
second component is the imaginary part of the highest field of the complex graph, transported back
through the linear isometry `TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ E n`. -/
@[simp]
theorem Wkp.iteratedGradient_snd_sobolevGraphComplexEquivWkpProd {n : ℕ}
    (u : (sobolevGraph μ Ω p ℂ (n + 1)).Carrier) :
    Wkp.iteratedGradient n (no_index (sobolevGraphComplexEquivWkpProd μ Ω p (n + 1) u).2) =
      ((IteratedGradient.toContinuousMultilinearMapₗᵢ E n).symm.toContinuousLinearEquiv :
        (E [×(n + 1)]→L[ℝ] ℝ) →L[ℝ] IteratedGradient E n).compLp
        ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (n + 1) => E) ℂ ℝ
          (RCLike.imCLM (K := ℂ))).compLp ((sobolevGraph μ Ω p ℂ (n + 1)).highest u)) :=
  wkp_iteratedGradient_eq_compLp_of_value_eq _ (Wkp.value_snd_sobolevGraphComplexEquivWkpProd u)

/-- Under the inverse of `TauCeti.sobolevGraphComplexEquivWkpProd`, the highest field of the
complex graph is assembled from the multilinear forms of the highest recorded iterated gradients of
the two components: it is `T₁ + i T₂`, where `Tⱼ` is the multilinear form of the highest iterated
gradient of `wⱼ`, embedded into complex-valued multilinear maps. -/
@[simp]
theorem SobolevGraphStage.highest_sobolevGraphComplexEquivWkpProd_symm {n : ℕ}
    (w : Wkp μ Ω p (n + 1) × Wkp μ Ω p (n + 1)) :
    (sobolevGraph μ Ω p ℂ (n + 1)).highest
        (no_index ((sobolevGraphComplexEquivWkpProd μ Ω p (n + 1)).symm w)) =
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (n + 1) => E) ℝ ℂ
          (RCLike.ofRealCLM (K := ℂ))).compLp
          (((IteratedGradient.toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv :
            IteratedGradient E n →L[ℝ] E [×(n + 1)]→L[ℝ] ℝ).compLp (Wkp.iteratedGradient n w.1)) +
        Complex.I •
          (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (n + 1) => E) ℝ ℂ
            (RCLike.ofRealCLM (K := ℂ))).compLp
            (((IteratedGradient.toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv :
              IteratedGradient E n →L[ℝ] E [×(n + 1)]→L[ℝ] ℝ).compLp
              (Wkp.iteratedGradient n w.2)) := by
  set T := ((IteratedGradient.toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv :
    IteratedGradient E n →L[ℝ] E [×(n + 1)]→L[ℝ] ℝ)
  set C := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (n + 1) => E) ℝ ℂ
    (RCLike.ofRealCLM (K := ℂ))
  set e := sobolevGraphEquivWkp μ Ω p (n + 1)
  -- The weak derivatives of the two real values, read off from the real-valued graph.
  have hw (w' : Wkp μ Ω p (n + 1)) (v : Fin (n + 1) → E) :
      HasWeakIteratedLineDerivOn μ Ω (Wkp.value (n + 1) w')
        (fun x => T.compLp (Wkp.iteratedGradient n w') x v) v := by
    simpa only [SobolevGraphStage.value_sobolevGraphEquivWkp_symm,
      SobolevGraphStage.highest_sobolevGraphEquivWkp_symm, e, T] using
      hasWeakIteratedLineDerivOn_sobolevGraph_highest (e.symm w') v
  refine (sobolevGraph_highest_eq_iff _ _).2 fun v => ?_
  refine ((((hw w.1 v).clm_comp (RCLike.ofRealCLM (K := ℂ))).add
    (((hw w.2 v).clm_comp (RCLike.ofRealCLM (K := ℂ))).const_smul Complex.I)).congr_ae ?_)
      |>.congr_ae_deriv ?_
  · rw [SobolevGraphStage.value_sobolevGraphComplexEquivWkpProd_symm]
    let L := RCLike.ofRealCLM (K := ℂ)
    filter_upwards [Lp.coeFn_add (L.compLp (Wkp.value (n + 1) w.1))
        (Complex.I • L.compLp (Wkp.value (n + 1) w.2)),
      Lp.coeFn_smul Complex.I (L.compLp (Wkp.value (n + 1) w.2)),
      (RCLike.ofRealCLM (K := ℂ)).coeFn_compLp (Wkp.value (n + 1) w.1),
      (RCLike.ofRealCLM (K := ℂ)).coeFn_compLp (Wkp.value (n + 1) w.2)] with x h₁ h₂ h₃ h₄
    dsimp only [L] at h₁ h₂
    simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄]
  · filter_upwards [Lp.coeFn_add (C.compLp (T.compLp (Wkp.iteratedGradient n w.1)))
        (Complex.I • C.compLp (T.compLp (Wkp.iteratedGradient n w.2))),
      Lp.coeFn_smul Complex.I (C.compLp (T.compLp (Wkp.iteratedGradient n w.2))),
      C.coeFn_compLp (T.compLp (Wkp.iteratedGradient n w.1)),
      C.coeFn_compLp (T.compLp (Wkp.iteratedGradient n w.2))] with x h₁ h₂ h₃ h₄
    simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄]
    simp [C, ContinuousLinearMap.compContinuousMultilinearMapL_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe]

end TauCeti
