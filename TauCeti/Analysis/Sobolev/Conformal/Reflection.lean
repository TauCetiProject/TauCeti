/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.Measure

/-!
# Point reflections of the conformal Sobolev space

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ`, and let `c ∈ ℝ × ℝ` be such that the point
reflection `r(z) = c - z` maps `U` onto itself and preserves `ρ`. For the pair of pants
`ℂ ∖ {0, 1}` with its cylindrical weight and `c = (1, 0)`, `r` is the holomorphic involution
`w ↦ 1 - w` that exchanges the two input punctures.

The reflection is a rotation by `π`, so it reverses both coordinate directions: the derivatives of
`ξ ∘ r` are `-(∂s ξ) ∘ r` and `-(∂t ξ) ∘ r`, while the weighted value `√ρ ξ` is carried along.
On conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` this is the linear isometric involution
`TauCeti.ConformalSobolev.jetReflection`, `(a, b, c) ↦ (a, -b, -c)`, read at the reflected point
(`TauCeti.ConformalSobolev.jet_comp_const_sub`). Accordingly:

* `TauCeti.ConformalSobolev.reflectionLp` is the composition `f ↦ f ∘ r` on `Lᵖ(U)`, a linear
  isometric involution since `r` preserves the Lebesgue measure;
* `TauCeti.ConformalSobolev.reflectionJetLp` is `f ↦ jetReflection ∘ f ∘ r` on `Lᵖ` jets;
* it maps the Sobolev space `W^{1,2}_0(U, V)` (`TauCeti.ConformalSobolev.H1`) onto itself, and
  `TauCeti.ConformalSobolev.reflection` is the resulting linear isometric involution of `H1`, which
  sends the jet of a test section `ξ` to the jet of `ξ ∘ r`
  (`TauCeti.ConformalSobolev.reflection_toLp_jet`);
* a first-order operator `TauCeti.jetOperator` intertwines the two reflections when its coefficient
  field `M'` is obtained from a coefficient field `M` by `M'(z) ∘ jetReflection = M(c - z)`
  (`TauCeti.ConformalSobolev.jetOperator_reflectionJetLp`). This is how the realization of an
  operator `∂s + J ∂t + C` is compared with the realization of the operator whose coefficients are
  pulled back along `r`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces of sections over Riemann surfaces and their invariance under
  biholomorphisms.
-/

public section

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (c : ℝ × ℝ)

/-! ### The reflection of jets -/

variable (V) in
/-- The reflection `(a, b, c) ↦ (a, -b, -c)` of conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)`: a point
reflection of the plane carries the weighted value of a section along and reverses both of its
derivatives. It is a linear isometric involution of `V × V × V`. -/
def jetReflection : V × V × V ≃ₗᵢ[ℝ] V × V × V where
  toFun x := (x.1, -x.2.1, -x.2.2)
  invFun x := (x.1, -x.2.1, -x.2.2)
  map_add' x y := by simp [add_comm]
  map_smul' a x := by simp
  left_inv x := by simp
  right_inv x := by simp
  norm_map' x := by simp [Prod.norm_def]

/-- The reflection of jets keeps the weighted value and negates both derivatives. -/
@[simp]
theorem jetReflection_apply (x : V × V × V) : jetReflection V x = (x.1, -x.2.1, -x.2.2) :=
  (rfl)

/-- The reflection of jets is an involution. -/
theorem jetReflection_jetReflection (x : V × V × V) : jetReflection V (jetReflection V x) = x := by
  simp

/-- The reflection of jets is its own inverse. -/
@[simp]
theorem jetReflection_symm : (jetReflection V).symm = jetReflection V :=
  LinearIsometryEquiv.ext fun x ↦ (LinearIsometryEquiv.symm_apply_eq _).2 (by simp)

/-- **The jet of a reflected section.** If the weight is invariant under the point reflection
`z ↦ c - z`, the jet of `ξ ∘ (c - ·)` at `z` is the reflection of the jet of `ξ` at `c - z`. -/
theorem jet_comp_const_sub (hρ : ∀ z, ρ (c - z) = ρ z) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    jet ρ (fun w ↦ ξ (c - w)) z = jetReflection V (jet ρ ξ (c - z)) := by
  simp [jet_apply, fderiv_comp_const_sub, hρ]

/-- The reflection of a test section is a test section, when the point reflection `z ↦ c - z` maps
`U` onto itself. -/
theorem comp_const_sub_mem_testSection (hU : ∀ z, c - z ∈ U ↔ z ∈ U) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ testSection V U) : (fun w ↦ ξ (c - w)) ∈ testSection V U := by
  obtain ⟨hξd, hξc, hξU⟩ := mem_testSection_iff.1 hξ
  refine mem_testSection_iff.2 ⟨hξd.comp (contDiff_const.sub contDiff_id),
    hξc.comp_homeomorph (Homeomorph.subLeft c),
    fun z hz ↦ ?_⟩
  have hz' : z ∈ Homeomorph.subLeft c ⁻¹' tsupport ξ := by
    rwa [← tsupport_comp_eq_preimage]
  exact (hU z).1 (hξU hz')

/-! ### The reflection on `Lᵖ` -/

/-- The point reflection `z ↦ c - z` preserves the Lebesgue measure restricted to a set that it
maps onto itself: `MeasureTheory.Measure.measurePreserving_sub_left_restrict` for the Lebesgue
measure of the plane, whose add-Haar instance is not found by instance search. -/
private theorem measurePreserving_const_sub_restrict (hU : ∀ z, c - z ∈ U ↔ z ∈ U) :
    MeasurePreserving (fun z ↦ c - z) (volume.restrict U) (volume.restrict U) :=
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  volume.measurePreserving_sub_left_restrict c hU

variable (W) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The composition `f ↦ f ∘ (c - ·)` with the point reflection `z ↦ c - z` on `Lᵖ(U, W)`, when
the reflection maps `U` onto itself. It is a linear isometric involution
(`TauCeti.ConformalSobolev.reflectionLp_symm`). -/
def reflectionLp (hU : ∀ z, c - z ∈ U ↔ z ∈ U) :
    Lp W p (volume.restrict U) ≃ₗᵢ[ℝ] Lp W p (volume.restrict U) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_const_sub_restrict c hU)
    (measurePreserving_const_sub_restrict c hU) (.of_forall fun z ↦ sub_sub_cancel c z)

variable {W p}

/-- The reflection of an `Lᵖ` class is represented by the reflection of its representative. -/
theorem coeFn_reflectionLp (hU : ∀ z, c - z ∈ U ↔ z ∈ U) (f : Lp W p (volume.restrict U)) :
    reflectionLp W c p hU f =ᵐ[volume.restrict U] fun z ↦ f (c - z) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- The reflection on `Lᵖ` is an involution. -/
@[simp]
theorem reflectionLp_reflectionLp (hU : ∀ z, c - z ∈ U ↔ z ∈ U) (f : Lp W p (volume.restrict U)) :
    reflectionLp W c p hU (reflectionLp W c p hU f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectionLp c hU (reflectionLp W c p hU f),
    (measurePreserving_const_sub_restrict c hU).quasiMeasurePreserving.ae_eq_comp
      (coeFn_reflectionLp c hU f)] with z h₁ h₂
  simp only [comp_apply, sub_sub_cancel] at h₂
  rw [h₁, h₂]

/-- The reflection on `Lᵖ` is its own inverse. -/
@[simp]
theorem reflectionLp_symm (hU : ∀ z, c - z ∈ U ↔ z ∈ U) :
    (reflectionLp W c p hU).symm = reflectionLp W c p hU :=
  Lp.compMeasurePreservingₗᵢEquiv_symm ℝ _ _ _ _ _ (.of_forall fun z ↦ sub_sub_cancel c z) .rfl

variable (V p) in
/-- The reflection `f ↦ jetReflection ∘ f ∘ (c - ·)` of `Lᵖ` jets on `U`, when the point
reflection `z ↦ c - z` maps `U` onto itself. On the jet of a section it is the jet of the
reflected section (`TauCeti.ConformalSobolev.jet_comp_const_sub`). -/
def reflectionJetLp (hU : ∀ z, c - z ∈ U ↔ z ∈ U) :
    Lp (V × V × V) p (volume.restrict U) ≃ₗᵢ[ℝ] Lp (V × V × V) p (volume.restrict U) :=
  (reflectionLp (V × V × V) c p hU).trans ((jetReflection V).compLpₗᵢ p _)

/-- The reflection of an `Lᵖ` jet is represented by the reflected jet. -/
theorem coeFn_reflectionJetLp (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    (f : Lp (V × V × V) p (volume.restrict U)) :
    reflectionJetLp V c p hU f =ᵐ[volume.restrict U] fun z ↦ jetReflection V (f (c - z)) := by
  filter_upwards [(jetReflection V).coeFn_compLpₗᵢ (reflectionLp (V × V × V) c p hU f),
    coeFn_reflectionLp c hU f] with z h₁ h₂
  rw [reflectionJetLp, LinearIsometryEquiv.trans_apply, h₁, h₂]

/-- The reflection of `Lᵖ` jets is an involution. -/
@[simp]
theorem reflectionJetLp_reflectionJetLp (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    (f : Lp (V × V × V) p (volume.restrict U)) :
    reflectionJetLp V c p hU (reflectionJetLp V c p hU f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectionJetLp c hU (reflectionJetLp V c p hU f),
    (measurePreserving_const_sub_restrict c hU).quasiMeasurePreserving.ae_eq_comp
      (coeFn_reflectionJetLp c hU f)] with z h₁ h₂
  simp only [comp_apply, sub_sub_cancel] at h₂
  rw [h₁, h₂, jetReflection_jetReflection]

/-- The reflection of `Lᵖ` jets is its own inverse. -/
@[simp]
theorem reflectionJetLp_symm (hU : ∀ z, c - z ∈ U ↔ z ∈ U) :
    (reflectionJetLp V c p hU).symm = reflectionJetLp V c p hU :=
  LinearIsometryEquiv.ext fun f ↦ (LinearIsometryEquiv.symm_apply_eq _).2
    (reflectionJetLp_reflectionJetLp c hU f).symm

/-! ### The reflection of the Sobolev space -/

/-- The reflection of the class of the jet of a test section is the class of the jet of the
reflected test section. -/
theorem reflectionJetLp_toLp_jet (hρ : IsWeight U ρ) (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    (hρc : ∀ z, ρ (c - z) = ρ z) {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U) :
    reflectionJetLp V c 2 hU ((memLp_jet hρ hξ).toLp (jet ρ ξ)) =
      (memLp_jet hρ (comp_const_sub_mem_testSection c hU hξ)).toLp
        (jet ρ fun w ↦ ξ (c - w)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectionJetLp c hU ((memLp_jet hρ hξ).toLp (jet ρ ξ)),
    (memLp_jet hρ (comp_const_sub_mem_testSection c hU hξ)).coeFn_toLp,
    (measurePreserving_const_sub_restrict c hU).quasiMeasurePreserving.ae_eq_comp
      (memLp_jet hρ hξ).coeFn_toLp] with z h₁ h₂ h₃
  simp only [comp_apply] at h₃
  rw [h₁, h₂, h₃, jet_comp_const_sub c hρc]

/-- The reflection of `L²` jets maps the Sobolev space `H1` into itself. -/
theorem reflectionJetLp_mem_H1 (hρ : IsWeight U ρ) (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    (hρc : ∀ z, ρ (c - z) = ρ z) {f : Lp (V × V × V) 2 (volume.restrict U)}
    (hf : f ∈ H1 V U ρ) : reflectionJetLp V c 2 hU f ∈ H1 V U ρ := by
  have h : (H1 V U ρ : Set (Lp (V × V × V) 2 (volume.restrict U))) ⊆
      reflectionJetLp V c 2 hU ⁻¹' H1 V U ρ :=
    H1_subset_of_isClosed ((isClosed_H1 (V := V)).preimage (reflectionJetLp V c 2 hU).continuous)
      fun g hg ↦ by
        obtain ⟨ξ, hξ, hg⟩ := mem_jetSubmodule_iff.1 hg
        have hg' : g = (memLp_jet hρ hξ).toLp (jet ρ ξ) :=
          Lp.ext (hg.trans (memLp_jet hρ hξ).coeFn_toLp.symm)
        rw [mem_preimage, hg', reflectionJetLp_toLp_jet c hρ hU hρc hξ]
        exact jetSubmodule_le_H1
          (toLp_jet_mem_jetSubmodule hρ (comp_const_sub_mem_testSection c hU hξ))
  exact h hf

variable (V) in
/-- **The point reflection of the Sobolev space.** When the point reflection `z ↦ c - z` maps `U`
onto itself and preserves the weight `ρ`, the reflection of jets
`f ↦ jetReflection ∘ f ∘ (c - ·)` is a linear isometric involution of `W^{1,2}_0(U, V)`
(`TauCeti.ConformalSobolev.H1`). It sends the jet of a test section `ξ` to the jet of
`ξ ∘ (c - ·)` (`TauCeti.ConformalSobolev.reflection_toLp_jet`). -/
def reflection (hρ : IsWeight U ρ) (hU : ∀ z, c - z ∈ U ↔ z ∈ U) (hρc : ∀ z, ρ (c - z) = ρ z) :
    H1 V U ρ ≃ₗᵢ[ℝ] H1 V U ρ :=
  ((reflectionJetLp V c 2 hU).submoduleMap (H1 V U ρ)).trans <|
    LinearIsometryEquiv.ofEq _ _ <| le_antisymm
      (Submodule.map_le_iff_le_comap.2 fun _ ↦ reflectionJetLp_mem_H1 c hρ hU hρc)
      fun f hf ↦ ⟨_, reflectionJetLp_mem_H1 c hρ hU hρc hf, by simp⟩

/-- The reflection of `H1` is the reflection of `L²` jets. -/
@[simp]
theorem coe_reflection (hρ : IsWeight U ρ) (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    (hρc : ∀ z, ρ (c - z) = ρ z) (x : H1 V U ρ) :
    (reflection V c hρ hU hρc x : Lp (V × V × V) 2 (volume.restrict U)) =
      reflectionJetLp V c 2 hU x :=
  (rfl)

/-- The reflection of `H1` is an involution. -/
@[simp]
theorem reflection_reflection (hρ : IsWeight U ρ) (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    (hρc : ∀ z, ρ (c - z) = ρ z) (x : H1 V U ρ) :
    reflection V c hρ hU hρc (reflection V c hρ hU hρc x) = x :=
  Subtype.ext (by simp)

/-- The reflection of `H1` is its own inverse. -/
@[simp]
theorem reflection_symm (hρ : IsWeight U ρ) (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    (hρc : ∀ z, ρ (c - z) = ρ z) :
    (reflection V c hρ hU hρc).symm = reflection V c hρ hU hρc :=
  LinearIsometryEquiv.ext fun x ↦ (LinearIsometryEquiv.symm_apply_eq _).2 (by simp)

/-- The reflection of the jet of a test section `ξ` in `H1` is the jet of `ξ ∘ (c - ·)`. -/
theorem reflection_toLp_jet (hρ : IsWeight U ρ) (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    (hρc : ∀ z, ρ (c - z) = ρ z) {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U) :
    reflection V c hρ hU hρc
        ⟨(memLp_jet hρ hξ).toLp (jet ρ ξ), jetSubmodule_le_H1 (toLp_jet_mem_jetSubmodule hρ hξ)⟩ =
      ⟨(memLp_jet hρ (comp_const_sub_mem_testSection c hU hξ)).toLp (jet ρ fun w ↦ ξ (c - w)),
        jetSubmodule_le_H1
          (toLp_jet_mem_jetSubmodule hρ (comp_const_sub_mem_testSection c hU hξ))⟩ :=
  Subtype.ext (reflectionJetLp_toLp_jet c hρ hU hρc hξ)

/-! ### First-order operators intertwine the reflections -/

/-- A coefficient field whose pullback along the point reflection, composed with the reflection of
jets, is essentially bounded on `U`, is itself essentially bounded on `U`. -/
private theorem memLp_top_of_apply_jetReflection (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hMM' : ∀ z x, M' z (jetReflection V x) = M (c - z) x)
    (hM : MemLp M ∞ (volume.restrict U)) : MemLp M' ∞ (volume.restrict U) := by
  let Ψ : V × V × V →L[ℝ] V × V × V := (jetReflection V).toContinuousLinearEquiv
  -- `M' z = M (c - z) ∘ jetReflection`, since the reflection of jets is an involution.
  have hM' : M' = fun z ↦ (ContinuousLinearMap.compL ℝ _ _ W).flip Ψ (M (c - z)) := by
    funext z
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simpa [Ψ] using hMM' z (jetReflection V x)
  have hMr : MemLp (M ∘ fun z ↦ c - z) ∞ (volume.restrict U) :=
    hM.comp_measurePreserving (measurePreserving_const_sub_restrict c hU)
  rw [hM']
  exact ((ContinuousLinearMap.compL ℝ (V × V × V) (V × V × V) W).flip Ψ).comp_memLp' hMr

/-- **First-order operators intertwine the point reflections.** Let `M` and `M'` be coefficient
fields related by `M'(z) ∘ jetReflection = M(c - z)`, as the coefficients of an operator and of its
pullback along the point reflection `z ↦ c - z`. Then the first-order operators of `M'` and `M` on
`Lᵖ` jets intertwine the reflection of jets with the reflection of `Lᵖ(U, W)`. -/
theorem jetOperator_reflectionJetLp (hU : ∀ z, c - z ∈ U ↔ z ∈ U)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hMM' : ∀ z x, M' z (jetReflection V x) = M (c - z) x)
    (f : Lp (V × V × V) p (volume.restrict U)) :
    jetOperator p (volume.restrict U) M' (reflectionJetLp V c p hU f) =
      reflectionLp W c p hU (jetOperator p (volume.restrict U) M f) := by
  -- The relation is symmetric: `M(z) ∘ jetReflection = M'(c - z)`.
  have hM'M (z : ℝ × ℝ) (x : V × V × V) : M z (jetReflection V x) = M' (c - z) x := by
    simpa using (hMM' (c - z) (jetReflection V x)).symm
  by_cases hM : MemLp M ∞ (volume.restrict U)
  · have hM' := memLp_top_of_apply_jetReflection c hU hMM' hM
    refine Lp.ext ?_
    filter_upwards [coeFn_jetOperator hM' (reflectionJetLp V c p hU f),
      coeFn_reflectionJetLp c hU f, coeFn_reflectionLp c hU (jetOperator p _ M f),
      (measurePreserving_const_sub_restrict c hU).quasiMeasurePreserving.ae_eq_comp
        (coeFn_jetOperator hM f)] with z h₁ h₂ h₃ h₄
    simp only [comp_apply] at h₄
    rw [h₁, h₂, h₃, h₄, hMM' z]
  · have hM' : ¬ MemLp M' ∞ (volume.restrict U) := fun h ↦
      hM (memLp_top_of_apply_jetReflection c hU hM'M h)
    simp [jetOperator_of_not_memLp hM, jetOperator_of_not_memLp hM']

end TauCeti.ConformalSobolev
