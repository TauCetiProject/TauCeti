/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Unimodular
import TauCeti.MeasureTheory.Measure.Haar.ContinuousMulEquiv

/-!
# The archimedean and the finite points of the adelic Bessel group

Let `Y` be a grading of the hermitian space `V = (J, x)` over a CM field `E`, and `R(𝔸) ⊆ G(s)` its
adelic Bessel group. Its **archimedean points** `R_∞ ⊆ G_∞(s)` are the `g` with `(g, 1) ∈ R(𝔸)`,
and its **finite points** `R_f ⊆ G_f` the `t` with `(1, t) ∈ R(𝔸)`. Since `R(𝔸)` is defined by a
condition at the infinite and a condition at the finite places, `(g, t) ↦ (g, t)` identifies
`R_∞ × R_f` with `R(𝔸)` as topological groups. Both factors are unimodular, as `R(𝔸)` is.

Finally, let `K` be a level of `G_f` (an open subgroup of `K₀`). There is a constant `c ≠ 0`,
depending on the Haar measures and on `K`, such that every integrable `f` on `R(𝔸)` that vanishes
off `R_∞ × t₀ (K ∩ R_f)` and equals `a(g)` at `(g, t₀ t)` has `a` integrable on `R_∞` and
`∫_{R(𝔸)} f = c ∫_{R_∞} a`.

## Main definitions

* `TauCeti.FramedHermitianSpace.besselInfinite`, `TauCeti.FramedHermitianSpace.besselFinite`:
  the groups `R_∞` and `R_f`.
* `TauCeti.FramedHermitianSpace.besselProdEquiv`: the isomorphism `R_∞ × R_f ≃ₜ* R(𝔸)`.
* `TauCeti.FramedHermitianSpace.infiniteGradedCoordsEquiv`: the graded-coordinate isomorphism
  `G_∞(s) ≃ₜ* U(gradedGram X m N)(E_∞)`.
* `TauCeti.FramedHermitianSpace.besselLeviAt`: the `Φ_v`-component `R_∞ →* U(X)` of the Levi
  projection.

## Main results

* `TauCeti.FramedHermitianSpace.isMulRightInvariant_besselInfinite`,
  `TauCeti.FramedHermitianSpace.isMulRightInvariant_besselFinite`: `R_∞` and `R_f` are
  unimodular.
* `TauCeti.FramedHermitianSpace.exists_integral_eq_smul_integral_besselInfinite`: the reduction of
  an integral over `R(𝔸)` to one over `R_∞`.

## Attribution

Adapted from `New.Grading.besselProdEquiv`, `New.Grading.exists_measurePreserving_besselProdEquiv`,
`New.Grading.isMulRightInvariant_haar_besselReal` and
`New.Grading.exists_integral_eq_mul_integral_besselReal` in
`src/Lib/Weil/Periods/RealAndFinitePoints.lean`, and from `New.Grading.besselFin` in
`src/Lib/Weil/Periods/Grading.lean`, of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from
https://github.com/lsernau/grh-lean. Unimodularity of the finite points is new here.
-/

public section
noncomputable section

open Matrix MeasureTheory Measure Set NumberField TauCeti adelicUnitaryGroup

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The **archimedean points** `R_∞ ⊆ G_∞(s)` of the adelic Bessel group: the `g` with
`(g, 1) ∈ R(𝔸)`. -/
def besselInfinite : Subgroup (infiniteAdelicUnitaryGroup E s) :=
  (V.besselGroup Y).comap (ofInfinite E s)

/-- The **finite points** `R_f ⊆ G_f` of the adelic Bessel group: the `t` with `(1, t) ∈ R(𝔸)`. -/
def besselFinite : Subgroup (finiteAdelicUnitaryGroup E ι) :=
  (V.besselGroup Y).comap (ofFinite E s)

/-- `g ∈ R_∞` exactly when `(g, 1) ∈ R(𝔸)`. -/
@[simp] theorem mem_besselInfinite_iff {g : infiniteAdelicUnitaryGroup E s} :
    g ∈ V.besselInfinite Y ↔ ofInfinite E s g ∈ V.besselGroup Y :=
  -- `besselInfinite` is by definition a preimage.
  Iff.rfl

/-- `t ∈ R_f` exactly when `(1, t) ∈ R(𝔸)`. -/
@[simp] theorem mem_besselFinite_iff {t : finiteAdelicUnitaryGroup E ι} :
    t ∈ V.besselFinite Y ↔ ofFinite E s t ∈ V.besselGroup Y :=
  -- `besselFinite` is by definition a preimage.
  Iff.rfl

/-- The infinite graded coordinates of `(1, t)` are trivial. -/
@[simp] theorem infiniteGradedCoords_ofFinite (t : finiteAdelicUnitaryGroup E ι) :
    V.infiniteGradedCoords Y (ofFinite E s t) = 1 := by
  ext : 3; simp [coe_ofFinite, Matrix.one_apply]

/-- The finite graded coordinates of `(g, 1)` are trivial. -/
@[simp] theorem finiteGradedCoords_ofInfinite (g : infiniteAdelicUnitaryGroup E s) :
    V.finiteGradedCoords Y (ofInfinite E s g) = 1 := by
  ext : 3; simp [coe_ofInfinite, Matrix.one_apply]

/-- The infinite graded coordinates of `(g_∞, 1)` are those of `g`. -/
@[simp] theorem infiniteGradedCoords_ofInfinite_infinitePart (g : adelicUnitaryGroup E s) :
    V.infiniteGradedCoords Y (ofInfinite E s (infinitePart E s g)) =
      V.infiniteGradedCoords Y g := by
  conv_rhs => rw [← ofFinite_finitePart_mul_ofInfinite_infinitePart g]
  rw [map_mul, infiniteGradedCoords_ofFinite, one_mul]

/-- The finite graded coordinates of `(1, g_f)` are those of `g`. -/
@[simp] theorem finiteGradedCoords_ofFinite_finitePart (g : adelicUnitaryGroup E s) :
    V.finiteGradedCoords Y (ofFinite E s (finitePart E s g)) = V.finiteGradedCoords Y g := by
  conv_rhs => rw [← ofFinite_finitePart_mul_ofInfinite_infinitePart g]
  rw [map_mul, finiteGradedCoords_ofInfinite, mul_one]

/-- `g ∈ R(𝔸)` exactly when `g_∞ ∈ R_∞` and `g_f ∈ R_f`. -/
theorem mem_besselGroup_iff_infinitePart_finitePart {g : adelicUnitaryGroup E s} :
    g ∈ V.besselGroup Y ↔
      infinitePart E s g ∈ V.besselInfinite Y ∧ finitePart E s g ∈ V.besselFinite Y := by
  simp [one_mem]

/-- **`R(𝔸)` is the product of `R_∞` and `R_f`** as a topological group: `(g, t) ↦ (g, t)`. -/
def besselProdEquiv : V.besselInfinite Y × V.besselFinite Y ≃ₜ* V.besselGroup Y where
  toFun z := ⟨ofInfinite E s z.1 * ofFinite E s z.2, mul_mem z.1.property z.2.property⟩
  invFun g := (⟨infinitePart E s g,
      ((V.mem_besselGroup_iff_infinitePart_finitePart Y).1 g.property).1⟩,
    ⟨finitePart E s g, ((V.mem_besselGroup_iff_infinitePart_finitePart Y).1 g.property).2⟩)
  left_inv z := by ext : 2 <;> simp
  right_inv g := Subtype.ext <|
    (ofInfinite_mul_ofFinite (infinitePart E s g.val) (finitePart E s g.val)).trans
      (ofFinite_finitePart_mul_ofInfinite_infinitePart g.val)
  map_mul' z z' := Subtype.ext <| by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul, mul_assoc]
    rw [← mul_assoc (ofFinite E s _), ← ofInfinite_mul_ofFinite, mul_assoc]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.mul ?_ ?_) _
    · exact (continuous_ofInfinite s).comp (continuous_subtypeVal.comp continuous_fst)
    · exact (continuous_ofFinite s).comp (continuous_subtypeVal.comp continuous_snd)
  continuous_invFun := .prodMk
    (((continuous_infinitePart s).comp continuous_subtypeVal).subtype_mk _)
    (((continuous_finitePart s).comp continuous_subtypeVal).subtype_mk _)

/-- `besselProdEquiv` sends `(g, t)` to `(g, 1) (1, t) = (g, t)`. -/
@[simp] theorem coe_besselProdEquiv (z : V.besselInfinite Y × V.besselFinite Y) :
    (V.besselProdEquiv Y z : adelicUnitaryGroup E s) = ofInfinite E s z.1 * ofFinite E s z.2 :=
  (rfl)

/-- The first component of `besselProdEquiv⁻¹ g` is the infinite part `g_∞`. -/
@[simp] theorem coe_besselProdEquiv_symm_fst (g : V.besselGroup Y) :
    (((V.besselProdEquiv Y).symm g).1 : infiniteAdelicUnitaryGroup E s) = infinitePart E s g := by
  conv_rhs => rw [← (V.besselProdEquiv Y).apply_symm_apply g, coe_besselProdEquiv]
  simp

/-- The second component of `besselProdEquiv⁻¹ g` is the finite part `g_f`. -/
@[simp] theorem coe_besselProdEquiv_symm_snd (g : V.besselGroup Y) :
    (((V.besselProdEquiv Y).symm g).2 : finiteAdelicUnitaryGroup E ι) = finitePart E s g := by
  conv_rhs => rw [← (V.besselProdEquiv Y).apply_symm_apply g, coe_besselProdEquiv]
  simp

/-- `R_∞` is closed in `G_∞(s)`. -/
theorem isClosed_besselInfinite :
    IsClosed (V.besselInfinite Y : Set (infiniteAdelicUnitaryGroup E s)) :=
  (V.isClosed_besselGroup Y).preimage (continuous_ofInfinite s)

/-- `R_f` is closed in `G_f`. -/
theorem isClosed_besselFinite : IsClosed (V.besselFinite Y : Set (finiteAdelicUnitaryGroup E ι)) :=
  (V.isClosed_besselGroup Y).preimage (continuous_ofFinite s)

/-- `R_∞` is second countable, as a subspace of `G_∞(s)`. -/
instance : SecondCountableTopology (V.besselInfinite Y) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- `R_f` is second countable, as a subspace of `G_f`. -/
instance : SecondCountableTopology (V.besselFinite Y) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- `R_∞` is locally compact, as a closed subgroup of `G_∞(s)`. -/
instance : LocallyCompactSpace (V.besselInfinite Y) :=
  (V.isClosed_besselInfinite Y).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- `R_f` is locally compact, as a closed subgroup of `G_f`. -/
instance : LocallyCompactSpace (V.besselFinite Y) :=
  (V.isClosed_besselFinite Y).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The graded coordinates on `G_∞(s)` as an isomorphism of topological groups onto
`U(gradedGram X m N)(E_∞)`. -/
def infiniteGradedCoordsEquiv :
    infiniteAdelicUnitaryGroup E s ≃ₜ*
      unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) where
  toFun g := V.infiniteGradedCoords Y (ofInfinite E s g)
  invFun u := infinitePart E s (V.ofGradedCoords Y (u, 1))
  left_inv g := by
    dsimp only
    have h := V.ofGradedCoords_gradedCoords Y (ofInfinite E s g)
    rw [finiteGradedCoords_ofInfinite] at h
    rw [h, infinitePart_ofInfinite]
  right_inv u := by
    dsimp only
    rw [infiniteGradedCoords_ofInfinite_infinitePart, infiniteGradedCoords_ofGradedCoords]
  map_mul' g₁ g₂ := by rw [map_mul, map_mul]
  continuous_toFun := (V.continuous_infiniteGradedCoords Y).comp (continuous_ofInfinite s)
  continuous_invFun := (continuous_infinitePart s).comp <|
    (V.continuous_ofGradedCoords Y).comp (continuous_id.prodMk continuous_const)

/-- `V.infiniteGradedCoordsEquiv Y g` is `V.infiniteGradedCoords Y (ofInfinite E s g)`. -/
@[simp]
theorem infiniteGradedCoordsEquiv_apply (g : infiniteAdelicUnitaryGroup E s) :
    V.infiniteGradedCoordsEquiv Y g = V.infiniteGradedCoords Y (ofInfinite E s g) :=
  (rfl)

/-- The inverse of `V.infiniteGradedCoordsEquiv Y` embeds `(u, 1)` via `V.ofGradedCoords Y` and
takes its infinite part. -/
theorem infiniteGradedCoordsEquiv_symm_apply
    (u : unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N))) :
    (V.infiniteGradedCoordsEquiv Y).symm u = infinitePart E s (V.ofGradedCoords Y (u, 1)) :=
  (rfl)

/-- The infinite graded coordinates of `(V.infiniteGradedCoordsEquiv Y).symm u` are `u`. -/
@[simp]
theorem infiniteGradedCoords_ofInfinite_infiniteGradedCoordsEquiv_symm
    (u : unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N))) :
    V.infiniteGradedCoords Y (ofInfinite E s ((V.infiniteGradedCoordsEquiv Y).symm u)) = u := by
  rw [← infiniteGradedCoordsEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- `(V.infiniteGradedCoordsEquiv Y).symm` recovers `g` from the infinite graded coordinates of
`(g, 1)`. -/
@[simp]
theorem infiniteGradedCoordsEquiv_symm_infiniteGradedCoords_ofInfinite
    (g : infiniteAdelicUnitaryGroup E s) :
    (V.infiniteGradedCoordsEquiv Y).symm (V.infiniteGradedCoords Y (ofInfinite E s g)) = g := by
  rw [← infiniteGradedCoordsEquiv_apply, ContinuousMulEquiv.symm_apply_apply]

/-- The `Φ_v`-component in `U(X)` of the Levi projection `V.besselLevi Y` on `R_∞`. -/
def besselLeviAt (Φ : CMType E) (v : InfinitePlace E) :
    V.besselInfinite Y →* unitaryGroup X ℂ :=
  (unitaryEquivOfEq (by simp [unitaryGroupOf_one])).toMonoidHom.comp <|
    (Φ.unitaryAt v 1).comp <| (infinitePart E 1).comp <| (V.besselLevi Y).comp <|
      ((ofInfinite E s).comp (V.besselInfinite Y).subtype).codRestrict (V.besselGroup Y)
        fun g ↦ (V.mem_besselInfinite_iff Y).1 g.property

/-- The matrix of `V.besselLeviAt Y Φ v g` is the `Φ_v`-component of the infinite part of
`V.besselLevi Y (ofInfinite E s g)`. -/
@[simp]
theorem coe_besselLeviAt (Φ : CMType E) (v : InfinitePlace E) (g : V.besselInfinite Y) :
    (V.besselLeviAt Y Φ v g : Matrix X X ℂ) =
      ((Φ.unitaryAt v 1 (infinitePart E 1
        (V.besselLevi Y ⟨ofInfinite E s g.val, (V.mem_besselInfinite_iff Y).1 g.property⟩)) :
        GL X ℂ) : Matrix X X ℂ) := by
  simp [besselLeviAt, coe_unitaryEquivOfEq]

/-- `V.besselLeviAt Y Φ v` is continuous. -/
@[fun_prop]
theorem continuous_besselLeviAt (Φ : CMType E) (v : InfinitePlace E) :
    Continuous (V.besselLeviAt Y Φ v) :=
  (continuous_unitaryEquivOfEq _).comp <| (Φ.continuous_unitaryAt v 1).comp <|
    (continuous_infinitePart 1).comp <| (V.continuous_besselLevi Y).comp <|
      ((continuous_ofInfinite s).comp continuous_subtypeVal).subtype_mk _

section Measure

variable [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
  [MeasurableSpace (V.besselInfinite Y)] [BorelSpace (V.besselInfinite Y)]
  [MeasurableSpace (V.besselFinite Y)] [BorelSpace (V.besselFinite Y)]
  (μ : Measure (V.besselGroup Y)) [μ.IsHaarMeasure]
  (ν₁ : Measure (V.besselInfinite Y)) [ν₁.IsHaarMeasure]
  (ν₂ : Measure (V.besselFinite Y)) [ν₂.IsHaarMeasure]

/-- For Haar measures `ν₁` on `R_∞`, `ν₂` on `R_f` and `μ` on `R(𝔸)`, the isomorphism
`R_∞ × R_f ≃ₜ* R(𝔸)` carries `ν₁ × ν₂` to `c • μ` for some `c > 0`. -/
theorem exists_measurePreserving_besselProdEquiv :
    ∃ c : NNReal, 0 < c ∧ MeasurePreserving (V.besselProdEquiv Y) (ν₁.prod ν₂) (c • μ) :=
  (V.besselProdEquiv Y).exists_measurePreserving_smul _ μ

omit [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
  [MeasurableSpace (V.besselFinite Y)] [BorelSpace (V.besselFinite Y)] in
/-- **`R_∞` is unimodular**: every left Haar measure on `R_∞` is right invariant. -/
theorem isMulRightInvariant_besselInfinite : ν₁.IsMulRightInvariant := by
  borelize ↥(V.besselGroup Y) ↥(V.besselFinite Y)
  exact ((V.besselProdEquiv Y).isMulRightInvariant_of_prod
    (fun μ _ ↦ V.isMulRightInvariant_besselGroup Y μ) ν₁ haar).1

omit [MeasurableSpace (V.besselGroup Y)] [BorelSpace (V.besselGroup Y)]
  [MeasurableSpace (V.besselInfinite Y)] [BorelSpace (V.besselInfinite Y)] in
/-- **`R_f` is unimodular**: every left Haar measure on `R_f` is right invariant. -/
theorem isMulRightInvariant_besselFinite : ν₂.IsMulRightInvariant := by
  borelize ↥(V.besselGroup Y) ↥(V.besselInfinite Y)
  exact ((V.besselProdEquiv Y).isMulRightInvariant_of_prod
    (fun μ _ ↦ V.isMulRightInvariant_besselGroup Y μ) haar ν₂).2

/-- **Integrals over `R(𝔸)` of functions supported on a coset of a level in the finite variable.**
Let `K` be a level of `G_f`. There is `c ≠ 0` such that for every `t₀ ∈ R_f` and every integrable
`f` on `R(𝔸)` with `f (g, t₀ t) = 1_K(t) • a(g)` for `g ∈ R_∞` and `t ∈ R_f`, the function `a` is
integrable on `R_∞` and `∫_{R(𝔸)} f = c ∫_{R_∞} a`. -/
theorem exists_integral_eq_smul_integral_besselInfinite {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsUnitaryLevel K) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (t₀ : V.besselFinite Y) {f : V.besselGroup Y → F}
      {a : V.besselInfinite Y → F},
      (∀ g t, f (V.besselProdEquiv Y (g, t₀ * t)) =
        (K : Set (finiteAdelicUnitaryGroup E ι)).indicator (fun _ ↦ (1 : ℝ)) t • a g) →
      Integrable f μ → Integrable a ν₁ ∧ ∫ r, f r ∂μ = c • ∫ g, a g ∂ν₁ := by
  obtain ⟨κ, hκ, hmp⟩ := V.exists_measurePreserving_besselProdEquiv Y μ ν₁ haar
  let J : Set (V.besselFinite Y) := Subtype.val ⁻¹' K
  have hJo : IsOpen J := hK.isOpen.preimage continuous_subtypeVal
  have hJc : IsCompact J :=
    (V.isClosed_besselFinite Y).isClosedEmbedding_subtypeVal.isCompact_preimage hK.isCompact
  have hJ₀ : haar J ≠ 0 := hJo.measure_ne_zero haar ⟨1, one_mem K⟩
  have hemb : MeasurableEmbedding (V.besselProdEquiv Y) :=
    (V.besselProdEquiv Y).toHomeomorph.measurableEmbedding
  refine ⟨(κ⁻¹ : NNReal) * haar.real J, mul_ne_zero (by simp [hκ.ne']) ?_,
    fun t₀ f a hfa hf ↦ ?_⟩
  · simp [measureReal_def, ENNReal.toReal_eq_zero_iff, hJ₀, hJc.measure_ne_top]
  -- Translate by `(1, t₀)`; in the coordinates `(g, t)` the integrand is a product.
  set τ := V.besselProdEquiv Y (1, t₀)
  have hprod (p : V.besselInfinite Y × V.besselFinite Y) :
      f (τ * V.besselProdEquiv Y p) = J.indicator (fun _ ↦ (1 : ℝ)) p.2 • a p.1 := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul, hfa]
    -- `J` is the preimage of `K` in `R_f`, so the two indicators agree by definition.
    rfl
  have hint : Integrable (fun p : V.besselInfinite Y × V.besselFinite Y ↦
      J.indicator (fun _ ↦ (1 : ℝ)) p.2 • a p.1) (ν₁.prod haar) := by
    simpa only [Function.comp_def, hprod] using
      (hmp.integrable_comp_emb hemb).2 (hf.comp_mul_left τ).smul_measure_nnreal
  obtain ⟨t, ht, hslice⟩ :=
    exists_mem_of_measure_ne_zero_of_ae hJ₀ (ae_restrict_of_ae hint.prod_left_ae)
  refine ⟨by simpa [ht] using hslice, ?_⟩
  -- Without completeness both integrals vanish by convention.
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  calc ∫ r, f r ∂μ = ∫ r, f (τ * r) ∂μ := (integral_mul_left_eq_self f τ).symm
    _ = (κ⁻¹ : NNReal) • ∫ p, J.indicator (fun _ ↦ (1 : ℝ)) p.2 • a p.1 ∂ν₁.prod haar := by
        rw [← inv_smul_smul₀ hκ.ne' μ, integral_smul_nnreal_measure,
          ← hmp.integral_comp hemb]
        simp [hprod]
    _ = ((κ⁻¹ : NNReal) * haar.real J : ℝ) • ∫ g, a g ∂ν₁ := by
        simp_rw [integral_prod _ hint, integral_smul_const, integral_smul,
          integral_indicator_const _ hJo.measurableSet, mul_smul, NNReal.smul_def]
        simp

end Measure

end TauCeti.FramedHermitianSpace
