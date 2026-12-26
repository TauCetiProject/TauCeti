/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.Topology.Defs.Filter

/-!
# Quasi-measure-preserving maps

An almost everywhere measurable map `f` with `μ.map f ≤ C • ν` is quasi-measure preserving from `μ`
to `ν`, since domination by a multiple implies absolute continuity.

An almost-everywhere property holds on a measurable conull set that is forward invariant under a
countable family of quasi-measure-preserving maps `φ : ι → X → X`: replace each `φ i` by its
measurable version `φ' i`, take a measurable null superset `N` of the points where the property
fails or some `φ i x ≠ φ' i x`, and intersect the preimages of `Nᶜ` under all finite compositions
of the `φ' i`. Neither measurability of the `φ i` nor any monoid structure on `ι` is required.

Maps `f : α → β` and `g : β → α` that are mutually inverse almost everywhere are inverse on
measurable conull sets mapped into each other: take a conull set `X₁` on which `g ∘ f = id` and a
conull set `Y₀` on which `f ∘ g = id` and which `g` maps into `X₁`; then `X₁ ∩ f ⁻¹' Y₀` and `Y₀`
work.

If a map intertwines a convergent iteration with a quasi-measure-preserving map,
positive measure of the range implies positive measure of the image of each
neighborhood of the limit.

## Main declarations

* `MeasureTheory.QuasiMeasurePreserving.measure_image_pos_of_semiconj_tendsto` gives positive
  measure for images of neighborhoods of a common limit under a semiconjugacy.

* `MeasureTheory.QuasiMeasurePreserving.of_map_le_smul`: an almost everywhere measurable map whose
  pushforward is dominated by a multiple of `ν` is quasi-measure preserving.
* `MeasureTheory.QuasiMeasurePreserving.measure_compl_inter_preimage_eq_zero`: `A ∩ f ⁻¹' B` is
  conull when `A` and `B` are.
* `MeasureTheory.QuasiMeasurePreserving.toEquiv_zpow`: if an automorphism and its inverse are
  quasi-measure preserving, so are all integer powers.
* `MeasureTheory.QuasiMeasurePreserving.comp_iterate_ae_eq`: an almost-everywhere intertwining
  `π ∘ T =ᵐ[μ] S ∘ π` by a quasi-measure-preserving `T` passes to all iterates.
* `MeasureTheory.QuasiMeasurePreserving.comp_ae_eq_self_congr`: almost everywhere invariance of a
  function under a quasi-measure-preserving map depends only on its almost everywhere class.
* `MeasureTheory.QuasiMeasurePreserving.of_comp_ae_eq`,
  `MeasureTheory.QuasiMeasurePreserving.iff_of_comp_ae_eq`: quasi-measure-preservation transfers
  along almost-everywhere intertwining quasi-measure-preserving maps with an almost-everywhere
  inverse.
* `MeasureTheory.exists_measurableSet_forall_mapsTo_of_ae`: for a countable family of
  quasi-measure-preserving maps, an almost-everywhere property holds on a measurable conull set
  that is forward invariant under every map in the family.
* `MeasureTheory.QuasiMeasurePreserving.exists_measurableSet_mapsTo_of_ae`: the same for a single
  quasi-measure-preserving map.
* `MeasureTheory.QuasiMeasurePreserving.exists_measurableSet_invOn`: the common conull set
  `X₁ ∩ f ⁻¹' Y₀` of an almost-everywhere inverse pair, forward invariant under the maps that
  preserve `X₁` and that `f` intertwines on `X₁` with maps preserving `Y₀`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → β}

/-- An almost everywhere measurable map whose pushforward is dominated by a multiple of `ν` is
quasi-measure preserving. -/
theorem QuasiMeasurePreserving.of_map_le_smul {R : Type*} [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] {C : R} (hf : AEMeasurable f μ) (hmap : μ.map f ≤ C • ν) :
    QuasiMeasurePreserving f μ ν :=
  ⟨hf, (Measure.absolutelyContinuous_of_le hmap).trans (.smul_left .rfl C)⟩

open Set in
/-- For a quasi-measure-preserving `f`, the set `A ∩ f ⁻¹' B` is conull when `A` and `B` are. -/
theorem QuasiMeasurePreserving.measure_compl_inter_preimage_eq_zero
    (hf : QuasiMeasurePreserving f μ ν) {A : Set α} {B : Set β} (hA : μ Aᶜ = 0) (hB : ν Bᶜ = 0) :
    μ (A ∩ f ⁻¹' B)ᶜ = 0 := by
  rw [compl_inter, ← preimage_compl]
  exact measure_union_null hA (hf.preimage_null hB)

/-- If a measurable automorphism and its inverse are quasi-measure preserving, then so are all its
integer powers. -/
theorem QuasiMeasurePreserving.toEquiv_zpow {e : α ≃ᵐ α} (he : QuasiMeasurePreserving e μ μ)
    (he' : QuasiMeasurePreserving e.symm μ μ) (n : ℤ) :
    QuasiMeasurePreserving ⇑(e.toEquiv ^ n) μ μ := by
  refine zpow_induction_right (P := fun σ : Equiv.Perm α ↦ QuasiMeasurePreserving ⇑σ μ μ) ?_
    (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_) n
  · rw [Equiv.Perm.coe_one]
    exact .id μ
  · rw [Equiv.Perm.coe_mul, MeasurableEquiv.coe_toEquiv]
    exact hσ.comp he
  · rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, MeasurableEquiv.coe_toEquiv_symm]
    exact hσ.comp he'

/-- If `T` is quasi-measure preserving and `π ∘ T = S ∘ π` almost everywhere, then
`π ∘ T^[k] = S^[k] ∘ π` almost everywhere for every `k`. -/
theorem QuasiMeasurePreserving.comp_iterate_ae_eq {γ : Type*} {T : α → α} {S : γ → γ}
    {π : α → γ} (hT : QuasiMeasurePreserving T μ μ) (h : π ∘ T =ᵐ[μ] S ∘ π) (k : ℕ) :
    π ∘ T^[k] =ᵐ[μ] S^[k] ∘ π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h₁ : π ∘ T^[k] ∘ T =ᵐ[μ] (S^[k] ∘ π) ∘ T := hT.ae_eq_comp ih
    have h₂ : S^[k] ∘ (π ∘ T) =ᵐ[μ] S^[k] ∘ (S ∘ π) := h.fun_comp _
    rw [Function.iterate_succ, Function.iterate_succ]
    exact h₁.trans h₂

/-- Almost everywhere invariance of a function under a quasi-measure-preserving map depends only on
the almost everywhere class of the function. -/
theorem QuasiMeasurePreserving.comp_ae_eq_self_congr {γ : Type*} {T : α → α} {g g' : α → γ}
    (hT : QuasiMeasurePreserving T μ μ) (h : g =ᵐ[μ] g') :
    (fun x ↦ g (T x)) =ᵐ[μ] g ↔ (fun x ↦ g' (T x)) =ᵐ[μ] g' :=
  ⟨fun hg ↦ (hT.ae_eq_comp h).symm.trans (hg.trans h),
    fun hg' ↦ (hT.ae_eq_comp h).trans (hg'.trans h.symm)⟩

/-- If quasi-measure-preserving maps `f : α → β` and `g : β → α` satisfy `f ∘ g =ᵐ[ν] id` and
`f ∘ T =ᵐ[μ] S ∘ f`, then quasi-measure-preservation transfers from `T` to `S`. -/
theorem QuasiMeasurePreserving.of_comp_ae_eq {g : β → α} {T : α → α} {S : β → β}
    (hT : QuasiMeasurePreserving T μ μ) (hf : QuasiMeasurePreserving f μ ν)
    (hg : QuasiMeasurePreserving g ν μ) (hfg : f ∘ g =ᵐ[ν] id) (h : f ∘ T =ᵐ[μ] S ∘ f) :
    QuasiMeasurePreserving S ν ν :=
  (hf.comp (hT.comp hg)).congr ((hg.ae_eq_comp h).trans (hfg.fun_comp S))

/-- If quasi-measure-preserving maps `f : α → β` and `g : β → α` are mutually inverse almost
everywhere and intertwine `T` and `S` in both directions almost everywhere, then `T` is
quasi-measure-preserving if and only if `S` is. -/
theorem QuasiMeasurePreserving.iff_of_comp_ae_eq {g : β → α} {T : α → α} {S : β → β}
    (hf : QuasiMeasurePreserving f μ ν) (hg : QuasiMeasurePreserving g ν μ)
    (hl : g ∘ f =ᵐ[μ] id) (hr : f ∘ g =ᵐ[ν] id)
    (hfT : f ∘ T =ᵐ[μ] S ∘ f) (hgS : g ∘ S =ᵐ[ν] T ∘ g) :
    QuasiMeasurePreserving T μ μ ↔ QuasiMeasurePreserving S ν ν :=
  ⟨fun hT ↦ hT.of_comp_ae_eq hf hg hr hfT, fun hS ↦ hS.of_comp_ae_eq hg hf hl hgS⟩

section Invariant

open Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For a countable family of quasi-measure-preserving maps, an almost-everywhere property holds on
a measurable conull set that is forward invariant under every map in the family. -/
theorem exists_measurableSet_forall_mapsTo_of_ae {ι : Type*} [Countable ι] {φ : ι → X → X}
    (hφ : ∀ i, QuasiMeasurePreserving (φ i) μ μ) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∃ X₀ : Set X, MeasurableSet X₀ ∧ μ X₀ᶜ = 0 ∧ (∀ i, MapsTo (φ i) X₀ X₀) ∧
      ∀ x ∈ X₀, p x := by
  let φ' : ι → X → X := fun i ↦ (hφ i).aemeasurable.mk (φ i)
  have hφ'm (i : ι) : Measurable (φ' i) := (hφ i).aemeasurable.measurable_mk
  have hφ'ae (i : ι) : φ i =ᵐ[μ] φ' i := (hφ i).aemeasurable.ae_eq_mk
  have hφ' (i : ι) : QuasiMeasurePreserving (φ' i) μ μ := (hφ i).congr (hφ'ae i)
  have hp' : ∀ᵐ x ∂μ, p x ∧ ∀ i, φ i x = φ' i x := hp.and (ae_all_iff.mpr hφ'ae)
  obtain ⟨N, hpN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp')
  let eval : List ι → X → X := fun l x ↦ l.foldr φ' x
  have heval_m (l : List ι) : Measurable (eval l) := by
    induction l with
    | nil => exact measurable_id
    | cons i l ih => exact (hφ'm i).comp ih
  have heval_qmp (l : List ι) : QuasiMeasurePreserving (eval l) μ μ := by
    induction l with
    | nil => exact .id μ
    | cons i l ih => exact (hφ' i).comp ih
  refine ⟨⋂ l : List ι, eval l ⁻¹' Nᶜ, .iInter fun l ↦ heval_m l hNm.compl, ?_,
    fun i x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [compl_iInter]
    exact measure_iUnion_null fun l ↦ by
      rw [← preimage_compl, compl_compl]
      exact (heval_qmp l).preimage_null hN0
  · have hx0 : p x ∧ ∀ j, φ j x = φ' j x := by
      by_contra h
      exact (mem_iInter.mp hx []) (hpN h)
    rw [hx0.2 i]
    simp only [mem_iInter, mem_preimage] at hx ⊢
    intro l
    simpa only [eval, List.foldr_append, List.foldr_cons, List.foldr_nil] using hx (l ++ [i])
  · have hx0 : x ∈ Nᶜ := mem_iInter.mp hx []
    by_contra h
    exact hx0 (hpN fun h' ↦ h h'.1)

/-- For a quasi-measure-preserving map `T`, an almost-everywhere property holds on a measurable
conull set that is forward invariant under `T`. -/
theorem QuasiMeasurePreserving.exists_measurableSet_mapsTo_of_ae {T : X → X}
    (hT : QuasiMeasurePreserving T μ μ) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∃ X₀ : Set X, MeasurableSet X₀ ∧ μ X₀ᶜ = 0 ∧ MapsTo T X₀ X₀ ∧ ∀ x ∈ X₀, p x := by
  obtain ⟨X₀, hm, h0, hmaps, hp⟩ :=
    exists_measurableSet_forall_mapsTo_of_ae (ι := Unit) (fun _ ↦ hT) hp
  exact ⟨X₀, hm, h0, hmaps (), hp⟩

end Invariant

section InvOn

open Set

/-- **Common conull set of an almost-everywhere inverse pair.** Let `f` be measurable and
quasi-measure preserving, `X₁` a measurable conull set on which `g ∘ f = id`, and `Y₀` a
measurable conull set on which `f ∘ g = id` and which `g` maps into `X₁`. Then `X₁` contains a
measurable conull set `X₀` (namely `X₁ ∩ f ⁻¹' Y₀`) such that `f` maps `X₀` into `Y₀`, `g` maps
`Y₀` into `X₀`, and `f`, `g` are inverse there. If moreover maps `φ i` preserve `X₁`, maps `ψ i`
preserve `Y₀`, and `f ∘ φ i = ψ i ∘ f` on `X₁`, then every `φ i` preserves `X₀`. -/
theorem QuasiMeasurePreserving.exists_measurableSet_invOn {ι : Type*} {g : β → α}
    {φ : ι → α → α} {ψ : ι → β → β} (hf : QuasiMeasurePreserving f μ ν) (hfm : Measurable f)
    {X₁ : Set α} {Y₀ : Set β} (hX₁m : MeasurableSet X₁) (hX₁0 : μ X₁ᶜ = 0)
    (hX₁φ : ∀ i, MapsTo (φ i) X₁ X₁) (hX₁gf : LeftInvOn g f X₁)
    (hX₁comm : ∀ i, EqOn (f ∘ φ i) (ψ i ∘ f) X₁) (hY₀m : MeasurableSet Y₀)
    (hY₀0 : ν Y₀ᶜ = 0) (hY₀ψ : ∀ i, MapsTo (ψ i) Y₀ Y₀) (hY₀fg : LeftInvOn f g Y₀)
    (hY₀g : MapsTo g Y₀ X₁) :
    ∃ X₀ ⊆ X₁, MeasurableSet X₀ ∧ μ X₀ᶜ = 0 ∧ (∀ i, MapsTo (φ i) X₀ X₀) ∧ MapsTo f X₀ Y₀ ∧
      MapsTo g Y₀ X₀ ∧ InvOn g f X₀ Y₀ := by
  refine ⟨X₁ ∩ f ⁻¹' Y₀, inter_subset_left, hX₁m.inter (hfm hY₀m),
    hf.measure_compl_inter_preimage_eq_zero hX₁0 hY₀0, fun i x hx ↦ ⟨hX₁φ i hx.1, ?_⟩,
    fun _ hx ↦ hx.2, fun y hy ↦ ⟨hY₀g hy, ?_⟩,
    ⟨fun _ hx ↦ hX₁gf hx.1, hY₀fg⟩⟩
  · have h := hX₁comm i hx.1
    rw [Function.comp_apply, Function.comp_apply] at h
    rw [mem_preimage, h]
    exact hY₀ψ i hx.2
  · rw [mem_preimage, hY₀fg hy]
    exact hy

end InvOn

open Set Filter Topology in
/-- Suppose that `φ` has range of positive measure and intertwines `F` and `D`.
If the iterates of `F` converge to a common point and `D` preserves null sets
under preimage, then `φ` maps each neighborhood of that point to a set of
positive measure. -/
theorem QuasiMeasurePreserving.measure_image_pos_of_semiconj_tendsto
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y] {m : Measure Y}
    {F : X → X} {φ : X → Y} {D : Y → Y}
    {x₀ : X} (hD : QuasiMeasurePreserving D m m) (he : Function.Semiconj φ F D)
    (hF : ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 x₀))
    (ho : 0 < m (range φ)) {A : Set X} (ha : A ∈ 𝓝 x₀) : 0 < m (φ '' A) := by
  have hi : range φ ⊆ ⋃ n : ℕ, D^[n] ⁻¹' (φ '' A) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := ((hF x).eventually (eventually_mem_set.mpr ha)).exists
    exact mem_iUnion.mpr ⟨n, F^[n] x, hn, he.iterate_right n x⟩
  by_contra! hz
  refine ho.ne' (measure_mono_null hi (measure_iUnion_null ?_))
  intro n
  exact (hD.iterate n).preimage_null (nonpos_iff_eq_zero.mp hz)

end MeasureTheory
