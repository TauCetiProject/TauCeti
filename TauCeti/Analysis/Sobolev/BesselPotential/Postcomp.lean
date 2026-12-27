/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Applying a continuous linear map to the values of Bessel-potential functions

A continuous linear map `L : F →L[ℂ] G` acts on `F`-valued tempered distributions by
`(L u) φ = L (u φ)`. The Bessel potential acts on the test function, so it commutes with `L`, and
`L` maps `Lᵖ(E, F)` to `Lᵖ(E, G)` with norm at most `‖L‖`. Hence `L` induces a bounded operator
`H^{s,p}(E, F) → H^{s,p}(E, G)` on Mathlib's Bessel-potential spaces, which on Schwartz functions
is `u ↦ L ∘ u`.

For finite-dimensional `F`, an isomorphism `F ≃L[ℂ] F'` with a complex inner product space `F'`
turns these operators into isomorphisms of the Bessel-potential spaces, so results proved for
Hilbert-space values with Plancherel's theorem transfer to any finite-dimensional normed `F`.

## Main declarations

* `BesselPotentialSpace.postcomp`: the operator `H^{s,p}(E, F) →L[ℂ] H^{s,p}(E, G)` induced by
  `L : F →L[ℂ] G`, of norm at most `‖L‖` (`BesselPotentialSpace.norm_postcomp_le`); the identity
  induces the identity (`BesselPotentialSpace.postcomp_id`).
* `SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM`: on Schwartz functions it is
  `u ↦ L ∘ u`, and `BesselPotentialSpace.toDistr_postcomp`: on tempered distributions it applies
  `L` to the values.
* `BesselPotentialSpace.toDistribution_toDistr_postcomp`: as a distribution on an open set, `L u`
  is `L` applied to the values of `u`.
* `BesselPotentialSpace.inclusion_postcomp`, `BesselPotentialSpace.inclusionLp_postcomp` and
  `BesselPotentialSpace.lineDerivCLM_postcomp`: the operator induced by `L` commutes with the
  inclusions `H^{s,p} ⊆ H^{r,p}` and `H^{s,p} ⊆ Lᵖ` and with directional derivatives.
* `BesselPotentialSpace.sum_postcomp_toSpanSingleton_coord`: for a basis `(e_j)` of a
  finite-dimensional `F` with coordinate functionals `(c_j)`, every `u ∈ H^{s,p}(E, F)` is
  `∑ⱼ e_j (c_j u)`.
* `BesselPotentialSpace.toDistr_postcomp_innerSL_complexificationOfRealₗᵢ`: the component along
  `e` of the complexification of a real field `u` is the complexification of `⟪e, u⟫`; this
  operator has norm at most `‖e‖`
  (`BesselPotentialSpace.norm_postcomp_innerSL_complexificationOfRealₗᵢ_le`).
* `TemperedDistribution.MemSobolev.postcomp`: applying `L` to the values of a tempered
  distribution in `H^{s,p}(E, F)` gives one in `H^{s,p}(E, G)`.
* `TemperedDistribution.memSobolev_iff_forall_postcomp_coord`: for finite-dimensional `F`,
  membership in `H^{s,p}(E, F)` is tested on the coordinates in a basis, and
  `TemperedDistribution.postcomp_coord_sum_postcomp_toSpanSingleton`: the coordinates of
  `∑ᵢ e_i u_i` are the `u_i`.
* `TemperedDistribution.MemSobolev.compLp`: applying `L` to the values of an `Lᵖ` function in
  `H^{s,p}` gives an `Lᵖ` function in `H^{s,p}`; its element of `H^{s,p}` is the image under the
  operator induced by `L` (`TemperedDistribution.MemSobolev.toBesselPotentialSpace_compLp`), and
  the Bessel potential commutes with applying `L` (`TemperedDistribution.besselPotential_compLp`).
* `TemperedDistribution.MemSobolev.exists_component_norm_le`: if the complexification of a real
  `L²` field `f` lies in `Hˢ`, so does the complexification of `⟪e, f⟫`, with norm at most that of
  `f` when `‖e‖ ≤ 1`.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

namespace BesselPotentialSpace

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (E s p) in
/-- The bounded operator `H^{s,p}(E, F) → H^{s,p}(E, G)` induced by a continuous linear map
`L : F →L[ℂ] G`. It sends the tempered distribution `u` to `φ ↦ L (u φ)` and its `Lᵖ` part
`J^s u` to `L ∘ J^s u`. -/
def postcomp (L : F →L[ℂ] G) : H^{s, p}(E, F) →L[ℂ] H^{s, p}(E, G) :=
  LinearMap.mkContinuous
    { toFun f :=
        { toDistr := PointwiseConvergenceCLM.postcomp _ L f.toDistr
          toLp := L.compLp f.toLp
          bessel_toDistr_eq_toLp := by
            ext φ
            rw [Lp.toTemperedDistribution_compLp_apply, ← f.bessel_toDistr_eq_toLp]
            -- The Bessel potential acts on the test function, so it commutes with `L` by
            -- definition.
            rfl }
      map_add' f g := ext (map_add (PointwiseConvergenceCLM.postcomp _ L) f.toDistr g.toDistr)
      map_smul' c f := ext (map_smul (PointwiseConvergenceCLM.postcomp _ L) c f.toDistr) }
    ‖L‖ fun f ↦ by
      rw [← norm_toLp_eq, ← norm_toLp_eq]
      exact L.norm_compLp_le f.toLp

@[simp]
theorem toDistr_postcomp_apply (L : F →L[ℂ] G) (f : H^{s, p}(E, F)) (φ : 𝓢(E, ℂ)) :
    (postcomp E s p L f).toDistr φ = L (f.toDistr φ) :=
  (rfl)

/-- As a tempered distribution, `L f` is `L` applied to the values of `f`. -/
theorem toDistr_postcomp (L : F →L[ℂ] G) (f : H^{s, p}(E, F)) :
    (postcomp E s p L f).toDistr = PointwiseConvergenceCLM.postcomp _ L f.toDistr := by
  ext φ
  rw [toDistr_postcomp_apply, PointwiseConvergenceCLM.postcomp_apply_apply]

/-- Restricting `L ∘ f` to a distribution on `Ω` applies `L` to the values of the restriction
of `f`. -/
theorem toDistribution_toDistr_postcomp {Ω : TopologicalSpace.Opens E} (L : F →L[ℂ] G)
    (f : H^{s, p}(E, F)) :
    toDistribution Ω (postcomp E s p L f).toDistr =
      Distribution.mapCLM (L.restrictScalars ℝ) (toDistribution Ω f.toDistr) := by
  ext φ
  simp [Distribution.mapCLM_apply]

@[simp]
theorem toLp_postcomp (L : F →L[ℂ] G) (f : H^{s, p}(E, F)) :
    (postcomp E s p L f).toLp = L.compLp f.toLp :=
  (rfl)

/-- The identity of the values induces the identity of `H^{s,p}`. -/
@[simp]
theorem postcomp_id : postcomp E s p (ContinuousLinearMap.id ℂ F) = ContinuousLinearMap.id ℂ _ :=
  ContinuousLinearMap.ext fun f ↦ ext <| by ext φ; simp

/-- `L` commutes with the inclusion `H^{s,p} ⊆ H^{r,p}`. -/
@[simp]
theorem inclusion_postcomp {r : ℝ} (h : r ≤ s) (L : F →L[ℂ] G) (f : H^{s, p}(E, F)) :
    inclusion h (postcomp E s p L f) = postcomp E r p L (inclusion h f) :=
  ext <| by ext φ; simp

/-- The `Lᵖ` function of `L f` is `L` applied to the values of the `Lᵖ` function of `f`. -/
@[simp]
theorem inclusionLp_postcomp (hs : 0 ≤ s) (L : F →L[ℂ] G) (f : H^{s, p}(E, F)) :
    inclusionLp hs (postcomp E s p L f) = L.compLp (inclusionLp hs f) := by
  rw [← toLp_inclusion, inclusion_postcomp, toLp_postcomp, toLp_inclusion]

/-- The operator induced by `L` on `H^{s,p}` has norm at most `‖L‖`. -/
theorem norm_postcomp_le (L : F →L[ℂ] G) : ‖postcomp E s p L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

/-- The operator induced by `L` commutes with the directional derivative `∂_v`. -/
@[simp]
theorem lineDerivCLM_postcomp {F' G' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    [CompleteSpace F'] [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
    (hp : 1 < p) (hp_top : p ≠ ∞) (v : E) (L : F' →L[ℂ] G') (f : H^{s + 1, p}(E, F')) :
    lineDerivCLM hp hp_top v (postcomp E (s + 1) p L f) =
      postcomp E s p L (lineDerivCLM hp hp_top v f) :=
  ext <| by ext φ; simp

/-- **Expansion in a basis of the values.** For a basis `(e_j)` of a finite-dimensional `F` with
coordinate functionals `(c_j)`, every `u ∈ H^{s,p}(E, F)` is the sum `∑ⱼ e_j (c_j u)` of its
scalar coordinates `c_j u ∈ H^{s,p}(E, ℂ)` times the basis vectors. -/
theorem sum_postcomp_toSpanSingleton_coord [FiniteDimensional ℂ F] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ F) (u : H^{s, p}(E, F)) :
    ∑ j, postcomp E s p (ContinuousLinearMap.toSpanSingleton ℂ (b j))
      (postcomp E s p (b.coord j).toContinuousLinearMap u) = u := by
  refine ext ?_
  ext φ
  rw [← toDistrCLM_apply, map_sum, _root_.sum_apply]
  simp only [toDistrCLM_apply, toDistr_postcomp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  exact b.sum_repr _

section Complexification

open TauCeti

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The component along `e` of the complexification of a real `L^q` field `u` is the
complexification `x ↦ ⟪e, u x⟫` of the component of `u`. -/
theorem toDistr_postcomp_innerSL_complexificationOfRealₗᵢ {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : H^{s, p}(E, WithLp 2 (Complexification X))} {u : Lp X q (volume : Measure E)}
    (hw : w.toDistr =
      ((WithLp.complexificationOfRealₗᵢ X).toContinuousLinearMap.compLp u : Lp _ q volume))
    (e : X) :
    (postcomp E s p (innerSL ℂ (WithLp.complexificationOfRealₗᵢ X e)) w).toDistr =
      ((Complex.ofRealCLM ∘L innerSL ℝ e).compLp u : Lp ℂ q volume) := by
  ext ψ
  rw [toDistr_postcomp_apply, hw, ← Lp.toTemperedDistribution_compLp_apply]
  congr 2
  refine Lp.ext ?_
  filter_upwards [(innerSL ℂ (WithLp.complexificationOfRealₗᵢ X e)).coeFn_compLp
    ((WithLp.complexificationOfRealₗᵢ X).toContinuousLinearMap.compLp u),
    (WithLp.complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLp u,
    (Complex.ofRealCLM ∘L innerSL ℝ e).coeFn_compLp u] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, innerSL_apply_apply]
  exact WithLp.inner_complexificationOfRealₗᵢ e (u x)

/-- Taking the component along `e` of a field with values in a complexification is an operator on
`H^{s,p}` of norm at most `‖e‖`. -/
theorem norm_postcomp_innerSL_complexificationOfRealₗᵢ_le (e : X) :
    ‖postcomp E s p (innerSL ℂ (WithLp.complexificationOfRealₗᵢ X e))‖ ≤ ‖e‖ :=
  (norm_postcomp_le _).trans_eq (by rw [innerSL_apply_norm, LinearIsometry.norm_map])

end Complexification

end BesselPotentialSpace

/-- **Applying a continuous linear map to the values preserves `H^{s,p}`.** If the tempered
distribution `f` lies in `H^{s,p}(E, F)`, then `φ ↦ L (f φ)` lies in `H^{s,p}(E, G)`. -/
theorem TemperedDistribution.MemSobolev.postcomp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : 𝓢'(E, F)} (hf : MemSobolev s p f) (L : F →L[ℂ] G) :
    MemSobolev s p (PointwiseConvergenceCLM.postcomp _ L f) := by
  have h := BesselPotentialSpace.toDistr_postcomp L hf.toBesselPotentialSpace
  rw [MemSobolev.toBesselPotentialSpace_toDistr] at h
  exact h ▸ BesselPotentialSpace.memSobolev_toDistr _

/-- **`H^{s,p}` is tested on coordinates.** For a basis `(e_j)` of a finite-dimensional `F` with
coordinate functionals `(c_j)`, a tempered distribution `f` with values in `F` lies in
`H^{s,p}(E, F)` exactly when each coordinate `φ ↦ c_j (f φ)` lies in `H^{s,p}(E, ℂ)`. -/
theorem TemperedDistribution.memSobolev_iff_forall_postcomp_coord [FiniteDimensional ℂ F]
    {ι : Type*}
    (b : Module.Basis ι ℂ F) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : 𝓢'(E, F)} :
    MemSobolev s p f ↔
      ∀ j, MemSobolev s p
        (PointwiseConvergenceCLM.postcomp _ (b.coord j).toContinuousLinearMap f) := by
  refine ⟨fun hf j ↦ hf.postcomp _, fun h ↦ ?_⟩
  have := FiniteDimensional.fintypeBasisIndex b
  rw [← PointwiseConvergenceCLM.sum_postcomp_toSpanSingleton_coord b f]
  exact Finset.sum_induction _ (MemSobolev s p) (fun _ _ ↦ MemSobolev.add)
    (memSobolev_fun_zero E _ s p) fun j _ ↦ (h j).postcomp _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- **Assembling coordinates.** For a basis `(e_j)` of `F` with coordinate functionals `(c_j)` and
complex tempered distributions `u_j`, the coordinates `φ ↦ c_j (f φ)` of `f = ∑ᵢ e_i u_i` are the
`u_j`. -/
theorem TemperedDistribution.postcomp_coord_sum_postcomp_toSpanSingleton [FiniteDimensional ℂ F]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ F) (u : ι → 𝓢'(E, ℂ)) (j : ι) :
    PointwiseConvergenceCLM.postcomp _ (b.coord j).toContinuousLinearMap
      (∑ i, PointwiseConvergenceCLM.postcomp _ (ContinuousLinearMap.toSpanSingleton ℂ (b i))
        (u i)) = u j := by
  classical
  ext φ
  simp only [PointwiseConvergenceCLM.postcomp_apply_apply, _root_.sum_apply, map_sum,
    ContinuousLinearMap.toSpanSingleton_apply, map_smul]
  simp [Finsupp.single_apply]

/-- On Schwartz functions, the operator induced by `L` on `H^{s,p}` is `u ↦ L ∘ u`. -/
theorem SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : F →L[ℂ] G) (u : 𝓢(E, F)) :
    toBesselPotentialSpaceCLM s p (u.postcompCLM L) =
      BesselPotentialSpace.postcomp E s p L (toBesselPotentialSpaceCLM s p u) := by
  ext φ
  rw [toDistr_toBesselPotentialSpaceCLM, BesselPotentialSpace.toDistr_postcomp_apply,
    toDistr_toBesselPotentialSpaceCLM, toTemperedDistributionCLM_postcompCLM_apply]

namespace TemperedDistribution

/-- Applying a complex-linear map to the values of an `Lᵖ` function preserves `H^{s,p}`. -/
theorem MemSobolev.compLp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : Lp F p (volume : Measure E)}
    (hu : MemSobolev s p (u : 𝓢'(E, F))) (L : F →L[ℂ] G) :
    MemSobolev s p ((L.compLp u : Lp G p volume) : 𝓢'(E, G)) := by
  have h := (BesselPotentialSpace.postcomp E s p L hu.toBesselPotentialSpace).memSobolev_toDistr
  convert h using 1
  ext φ
  rw [BesselPotentialSpace.toDistr_postcomp_apply, MemSobolev.toBesselPotentialSpace_toDistr,
    Lp.toTemperedDistribution_compLp_apply]

/-- The element of `H^{s,p}` defined by `L` applied to the values of an `Lᵖ` function `u` is the
operator induced by `L` applied to the element defined by `u`. -/
@[simp]
theorem MemSobolev.toBesselPotentialSpace_compLp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp F p (volume : Measure E)} (hu : MemSobolev s p (u : 𝓢'(E, F))) (L : F →L[ℂ] G) :
    (hu.compLp L).toBesselPotentialSpace =
      BesselPotentialSpace.postcomp E s p L hu.toBesselPotentialSpace := by
  refine BesselPotentialSpace.ext ?_
  ext φ
  rw [MemSobolev.toBesselPotentialSpace_toDistr, BesselPotentialSpace.toDistr_postcomp_apply,
    MemSobolev.toBesselPotentialSpace_toDistr, Lp.toTemperedDistribution_compLp_apply]

/-- Applying `L` to the values of an `Lᵖ` function in `H^{s,p}` multiplies its `H^{s,p}` norm by
at most `‖L‖`. -/
theorem MemSobolev.norm_toBesselPotentialSpace_compLp_le {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp F p (volume : Measure E)} (hu : MemSobolev s p (u : 𝓢'(E, F))) (L : F →L[ℂ] G) :
    ‖(hu.compLp L).toBesselPotentialSpace‖ ≤ ‖L‖ * ‖hu.toBesselPotentialSpace‖ := by
  rw [hu.toBesselPotentialSpace_compLp L]
  exact ((BesselPotentialSpace.postcomp E s p L).le_opNorm _).trans
    (by gcongr; exact BesselPotentialSpace.norm_postcomp_le L)

/-- **The Bessel potential commutes with applying `L` to the values.** If the Bessel potential
`J^r u` of an `Lᵖ` function `u` is the `L^q` function `v`, then `J^r (L ∘ u)` is `L ∘ v`. -/
theorem besselPotential_compLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (r : ℝ)
    {u : Lp F p (volume : Measure E)} {v : Lp F q (volume : Measure E)}
    (huv : besselPotential E F r (u : 𝓢'(E, F)) = v) (L : F →L[ℂ] G) :
    besselPotential E G r ((L.compLp u : Lp G p volume) : 𝓢'(E, G)) =
      ((L.compLp v : Lp G q volume) : 𝓢'(E, G)) := by
  ext φ
  rw [Lp.toTemperedDistribution_compLp_apply, ← huv]
  simp only [besselPotential, fourierMultiplierCLM_apply_apply,
    Lp.toTemperedDistribution_compLp_apply]

section Complexification

open TauCeti
open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Components of a complexified real field.** If the complexification of a real field
`f ∈ L²(E; X)` lies in `Hˢ`, then so does the complexification of its component `⟪e, f⟫`, with
`Hˢ` norm at most that of `f` when `‖e‖ ≤ 1`. -/
theorem MemSobolev.exists_component_norm_le {s : ℝ} {f : Lp X 2 (volume : Measure E)}
    (hf : MemSobolev s 2
      (Lp.toTemperedDistribution ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f)))
    {e : X} (he : ‖e‖ ≤ 1) :
    ∃ hu : MemSobolev s 2 (Lp.toTemperedDistribution
        ((Complex.ofRealCLM ∘L innerSL ℝ e).compLp f : Lp ℂ 2 (volume : Measure E))),
      ‖hu.toBesselPotentialSpace‖ ≤ ‖hf.toBesselPotentialSpace‖ := by
  set T := BesselPotentialSpace.postcomp E s 2 (innerSL ℂ (WithLp.complexificationOfRealₗᵢ X e))
  have hw : (T hf.toBesselPotentialSpace).toDistr = Lp.toTemperedDistribution
      ((Complex.ofRealCLM ∘L innerSL ℝ e).compLp f : Lp ℂ 2 (volume : Measure E)) :=
    BesselPotentialSpace.toDistr_postcomp_innerSL_complexificationOfRealₗᵢ
      (by
        rw [MemSobolev.toBesselPotentialSpace_toDistr,
          ← LinearIsometry.toContinuousLinearMap_compLp]) e
  have hu := hw ▸ (T hf.toBesselPotentialSpace).memSobolev_toDistr
  refine ⟨hu, ?_⟩
  have hT : hu.toBesselPotentialSpace = T hf.toBesselPotentialSpace :=
    BesselPotentialSpace.ext (by rw [MemSobolev.toBesselPotentialSpace_toDistr, hw])
  rw [hT]
  calc ‖T hf.toBesselPotentialSpace‖ ≤ ‖T‖ * ‖hf.toBesselPotentialSpace‖ := T.le_opNorm _
    _ ≤ 1 * ‖hf.toBesselPotentialSpace‖ := by
        gcongr
        exact (BesselPotentialSpace.norm_postcomp_innerSL_complexificationOfRealₗᵢ_le e).trans he
    _ = ‖hf.toBesselPotentialSpace‖ := one_mul _

end Complexification

end TemperedDistribution
