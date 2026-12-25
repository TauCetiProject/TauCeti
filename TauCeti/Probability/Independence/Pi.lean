/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Process.Basic

/-!
# Independence of coordinate families and product laws

Let `(Xᵢ, Yᵢ)` be an independent family of pairs of random variables, and suppose that
within each pair `Xᵢ` and `Yᵢ` are independent. Then the whole family `(Xᵢ)ᵢ` is independent of
the whole family `(Yᵢ)ᵢ`. This is how the past and the future increments of a process with several
independent coordinates, each with independent increments, are seen to be independent.

For a finite family the proof compares laws: the joint law of the pairs is the product of the laws
of the `Xᵢ` and the `Yᵢ`, and Mathlib's `MeasureTheory.measurePreserving_arrowProdEquivProdArrow`
rearranges it into the product of the two coordinate laws. Mathlib's
`ProbabilityTheory.IndepFun.process_indepFun_process₀` reduces an arbitrary family to finite ones.

Conversely, whenever a measurable equivalence `e : E ≃ᵐ (∀ i, α i)` over a finite index type
pushes a measure `μ` forward to a product of probability measures `Measure.pi ν`, having law `μ`
is equivalent to the `e`-coordinates being mutually independent with marginal laws `ν i`.

Two measurable functions of an independent family that depend on disjoint sets of coordinates, in
the sense of Mathlib's `DependsOn`, are independent: each factors through the restriction to its
set of coordinates, and these restrictions are independent.

In the same way, a linear combination `∑ i ∈ s, a i * X i` of independent variables over a
finite set `s` has the image of the product of the marginal laws under the linear form
`z ↦ ∑ i, a i * z i`.

## Main results

* `ProbabilityTheory.iIndepFun.indepFun_pi_of_indepFun`
* `ProbabilityTheory.Kernel.indepFun_select_iff_range`: independence of a selection of
  coordinates only depends on the set of selected coordinates.
* `ProbabilityTheory.Kernel.indepFun_select_select_iff_range`: the same for two selections.
* `ProbabilityTheory.iIndepFun.indepFun_of_dependsOn`: functions of disjoint sets of coordinates
  of an independent family are independent.
* `ProbabilityTheory.iIndepFun.hasLaw_sum_mul`
* `TauCeti.Probability.hasLaw_iff_iIndepFun_of_map_eq_pi`
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {P : Measure Ω}

/-- The case of a finite family, where the laws of the two halves are finite products. -/
private theorem iIndepFun.indepFun_pi_of_indepFun_of_finite [Finite ι] {X : ι → Ω → α}
    {Y : ι → Ω → β} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (h : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) (hXY : ∀ i, IndepFun (X i) (Y i) P) :
    IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
  have := Fintype.ofFinite ι
  have := h.isProbabilityMeasure
  have hZ i : AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P := (hX i).prodMk (hY i)
  have hpair : P.map (fun ω i ↦ (X i ω, Y i ω)) =
      Measure.pi fun i ↦ (P.map (X i)).prod (P.map (Y i)) := by
    rw [h.map_fun_eq_pi_map hZ]
    exact congrArg Measure.pi
      (funext fun i ↦ (indepFun_iff_map_prod_eq_prod_map_map (hX i) (hY i)).1 (hXY i))
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    (h.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst).map_fun_eq_pi_map hX,
    (h.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd).map_fun_eq_pi_map hY,
    ← (measurePreserving_arrowProdEquivProdArrow α β ι _ _).map_eq, ← hpair,
    AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable
      (AEMeasurable.of_eval hZ)]
  -- `arrowProdEquivProdArrow` sends a family of pairs to its two coordinate families
  rfl

/-- If the pairs `(X i, Y i)` form an independent family and `X i` is independent of `Y i` for
every `i`, then the family `(X i)ᵢ` is independent of the family `(Y i)ᵢ`. -/
theorem iIndepFun.indepFun_pi_of_indepFun {X : ι → Ω → α} {Y : ι → Ω → β}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (h : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) (hXY : ∀ i, IndepFun (X i) (Y i) P) :
    IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
  classical
  have := h.isProbabilityMeasure
  -- it suffices to treat the coordinates in finite sets `I` and `J`, and both lie in `I ∪ J`
  refine IndepFun.process_indepFun_process₀ hX hY fun I J ↦ ?_
  have hK := iIndepFun.indepFun_pi_of_indepFun_of_finite (ι := ↥(I ∪ J)) (fun i ↦ hX i)
    (fun i ↦ hY i) (h.precomp Subtype.val_injective) fun i ↦ hXY i
  exact hK.comp (φ := fun x (i : I) ↦ x ⟨i, Finset.mem_union_left J i.property⟩)
    (ψ := fun y (j : J) ↦ y ⟨j, Finset.mem_union_right I j.property⟩) (by fun_prop) (by fun_prop)

/-- Independence of a family of selected coordinates `F ω (p k)` from `G` only depends on the
set of selected coordinates: it is equivalent to the same statement indexed by the range of `p`.
Stated for kernels, this covers both independence and conditional independence. -/
theorem Kernel.indepFun_select_iff_range {α' Ω' β' γ δ κ : Type*} {_ : MeasurableSpace α'}
    {_ : MeasurableSpace Ω'} [MeasurableSpace γ] [MeasurableSpace δ] {K : Kernel α' Ω'}
    {μ : Measure α'} {F : Ω' → β' → γ} {G : Ω' → δ} (p : κ → β') :
    Kernel.IndepFun (fun ω k ↦ F ω (p k)) G K μ ↔
      Kernel.IndepFun (fun ω (c : Set.range p) ↦ F ω c) G K μ := by
  constructor
  · intro h
    have e : (fun ω (c : Set.range p) ↦ F ω c) =
        (fun (w : κ → γ) (c : Set.range p) ↦ w c.property.choose) ∘ fun ω k ↦ F ω (p k) := by
      funext ω c
      simp only [Function.comp_apply, c.property.choose_spec]
    rw [e]
    exact h.comp (ψ := id) (by fun_prop) measurable_id
  · intro h
    exact h.comp (φ := fun w k ↦ w ⟨p k, Set.mem_range_self k⟩) (ψ := id) (by fun_prop)
      measurable_id

/-- Independence of two families of selected coordinates `F ω (p k)` and `F ω (q t)` only
depends on the two sets of selected coordinates. Stated for kernels, this covers both
independence and conditional independence. -/
theorem Kernel.indepFun_select_select_iff_range {α' Ω' β' γ κ τ : Type*}
    {_ : MeasurableSpace α'} {_ : MeasurableSpace Ω'} [MeasurableSpace γ] {K : Kernel α' Ω'}
    {μ : Measure α'} (F : Ω' → β' → γ) (p : κ → β') (q : τ → β') :
    Kernel.IndepFun (fun ω k ↦ F ω (p k)) (fun ω t ↦ F ω (q t)) K μ ↔
      Kernel.IndepFun (fun ω (c : Set.range p) ↦ F ω c) (fun ω (c : Set.range q) ↦ F ω c) K μ := by
  rw [Kernel.indepFun_select_iff_range p]
  exact ⟨fun h ↦ ((Kernel.indepFun_select_iff_range q).1 h.symm).symm,
    fun h ↦ ((Kernel.indepFun_select_iff_range q).2 h.symm).symm⟩

/-- Independence of two coordinate selections depends only on their ranges. -/
theorem indepFun_select_select_iff_range {Ω' β' γ κ τ : Type*}
    {_ : MeasurableSpace Ω'} [MeasurableSpace γ] {μ : Measure Ω'}
    (F : Ω' → β' → γ) (p : κ → β') (q : τ → β') :
    IndepFun (fun ω k ↦ F ω (p k)) (fun ω t ↦ F ω (q t)) μ ↔
      IndepFun (fun ω (c : Set.range p) ↦ F ω c) (fun ω (c : Set.range q) ↦ F ω c) μ := by
  simpa only [IndepFun] using
    Kernel.indepFun_select_select_iff_range (K := Kernel.const Unit μ)
      (μ := Measure.dirac ()) F p q

/-- Functions of disjoint sets of coordinates of an independent family are independent: if `f`
depends only on the coordinates in `S` and `g` only on those in `T`, with `S` and `T` disjoint,
then `ω ↦ f (X · ω)` and `ω ↦ g (X · ω)` are independent. -/
theorem iIndepFun.indepFun_of_dependsOn {𝓧 : ι → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    {X : ∀ i, Ω → 𝓧 i} (h : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {S T : Set ι}
    (hST : Disjoint S T) {f : (∀ i, 𝓧 i) → α} {g : (∀ i, 𝓧 i) → β} (hf : Measurable f)
    (hg : Measurable g) (hfS : DependsOn f S) (hgT : DependsOn g T) :
    IndepFun (fun ω ↦ f (X · ω)) (fun ω ↦ g (X · ω)) P := by
  classical
  have := h.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  -- extend a family of coordinates in `U` by the values of `X · ω₀` elsewhere
  let fill (U : Set ι) (y : ∀ i : U, 𝓧 i) : ∀ i, 𝓧 i :=
    (MeasurableEquiv.piEquivPiSubtypeProd 𝓧 (· ∈ U)).symm (y, fun i ↦ X i ω₀)
  have hfill (U : Set ι) : Measurable (fill U) :=
    (MeasurableEquiv.piEquivPiSubtypeProd 𝓧 (· ∈ U)).symm.measurable.comp
      (measurable_id.prodMk measurable_const)
  -- a function of the coordinates in `U` factors through the restriction to `U`
  have hf' : (fun ω ↦ f (X · ω)) = (f ∘ fill S) ∘ fun ω (i : S) ↦ X i ω :=
    funext fun ω ↦ hfS fun i hi ↦ by
      simp [fill, hi, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  have hg' : (fun ω ↦ g (X · ω)) = (g ∘ fill T) ∘ fun ω (i : T) ↦ X i ω :=
    funext fun ω ↦ hgT fun i hi ↦ by
      simp [fill, hi, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  rw [hf', hg']
  exact (h.indepFun_set₀ hST hX).comp (hf.comp (hfill S)) (hg.comp (hfill T))

/-- **Laws of linear combinations of independent variables.** If the variables indexed by `s` are
independent with laws `μ i`, then `∑ i ∈ s, a i * X i` has the image of the product law
`Measure.pi fun i : s ↦ μ i` under `z ↦ ∑ i : s, a i * z i`. -/
theorem iIndepFun.hasLaw_sum_mul {R : Type*} [Semiring R] [MeasurableSpace R] [MeasurableMul R]
    [MeasurableAdd₂ R] {X : ι → Ω → R} {μ : ι → Measure R} {s : Finset ι}
    (hInd : iIndepFun (s.restrict X) P) (hLaw : ∀ i ∈ s, HasLaw (X i) (μ i) P) (a : ι → R) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * X i ω)
      ((Measure.pi fun i : s ↦ μ i).map fun z ↦ ∑ i : s, a i * z i) P := by
  have hpi : HasLaw (fun ω (i : s) ↦ X i ω) (Measure.pi fun i : s ↦ μ i) P :=
    hInd.hasLaw_pi fun i ↦ hLaw i i.property
  -- Summing over the subtype of `s` is summing over `s`.
  have hsum : (fun ω ↦ ∑ i ∈ s, a i * X i ω) =
      (fun z : s → R ↦ ∑ i : s, a i * z i) ∘ fun ω (i : s) ↦ X i ω := by
    funext ω
    exact (Finset.sum_coe_sort s fun i ↦ a i * X i ω).symm
  rw [hsum]
  have hmeas : Measurable fun z : s → R ↦ ∑ i : s, a i * z i := by fun_prop
  exact (hasLaw_map hmeas.aemeasurable).comp hpi

end ProbabilityTheory

namespace TauCeti.Probability

open ProbabilityTheory

/-- **Product-law equivalence through a measurable coordinate equivalence.** If a measurable
equivalence `e : E ≃ᵐ (∀ i, α i)` over a finite index type `ι` pushes a measure `μ` forward to a
product of probability measures `Measure.pi ν`, then a random variable `H` on a probability space
has law `μ` if and only if its coordinates `i ↦ e (H ·) i` are mutually independent with marginal
laws `ν i`. -/
theorem hasLaw_iff_iIndepFun_of_map_eq_pi {Ω E ι : Type*} {α : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι] [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} {ν : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (ν i)] (e : E ≃ᵐ (∀ i, α i)) (hμ : μ.map e = Measure.pi ν)
    {H : Ω → E} :
    HasLaw H μ P ↔
      iIndepFun (fun i ω ↦ e (H ω) i) P ∧ ∀ i, HasLaw (fun ω ↦ e (H ω) i) (ν i) P := by
  have he : HasLaw H μ P ↔ HasLaw (fun ω ↦ e (H ω)) (Measure.pi ν) P := by
    rw [← hμ]
    refine ⟨fun h ↦ HasLaw.comp ⟨e.measurable.aemeasurable, rfl⟩ h, fun h ↦ ?_⟩
    have hinv : HasLaw e.symm μ (μ.map e) := ⟨e.symm.measurable.aemeasurable, by
      rw [Measure.map_map e.symm.measurable e.measurable]; simp⟩
    simpa [Function.comp_def] using hinv.comp h
  rw [he]
  refine ⟨fun h ↦ ?_, fun ⟨hind, hc⟩ ↦ hind.hasLaw_pi hc⟩
  have hc : ∀ i, HasLaw (fun ω ↦ e (H ω) i) (ν i) P := fun i ↦
    HasLaw.comp ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval ν i).map_eq⟩ h
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hc).2 h, hc⟩

end TauCeti.Probability
