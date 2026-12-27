/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProductKernel
public import TauCeti.MeasureTheory.Measure.Measurability
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.RandomMeasure.Superposition
public import TauCeti.MeasureTheory.MeasurableSpace.Option
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.RandomMeasure.AeEq

/-!
# Independent marking of optional occurrence sequences

`Kernel.optionalTupleMarking` attaches independent marks to the occurrences in a
countable `Option`-valued tuple. A `none` entry contributes the zero measure, not a
point at a chosen default location. Thus finite configurations, empty spaces, gaps
in an enumeration, and repeated locations are all allowed.

The construction first samples zero or one marked occurrence at each index with
`Kernel.optionalMark`, and then superposes the independently sampled measures.
The intensity and infinite-product Laplace formula require neither local finiteness
nor finite test integrals. These identities allow optional occurrence enumerations
to be used for independent marking of integer-valued measures.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Chapter 5 (independent marking).

With a constant kernel `Q`, optional tuple marking is the image of an independent sequence of
marks of law `Q` (`ProbabilityTheory.Kernel.optionalTupleMarking_const`).

Ordinary tuple marking is recovered by making every entry present. The construction uses
Mathlib's infinite product measures and the countable Laplace factorization in
`TauCeti.Probability.RandomMeasure.Superposition`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
  (κ : Kernel X E)

/-- Independently mark one optional occurrence. An absent occurrence gives the
point mass at the zero measure. -/
def optionalMark : Kernel (Option X) (Measure (X × E)) where
  toFun x := x.elim (Measure.dirac 0) fun a =>
    ((Kernel.id ×ₖ κ) a).map Measure.dirac
  measurable' := Option.measurable_elim _
    ((Measure.measurable_map _ Measure.measurable_dirac).comp (Kernel.id ×ₖ κ).measurable)

@[simp]
theorem optionalMark_none : κ.optionalMark none = Measure.dirac 0 := (rfl)

@[simp]
theorem optionalMark_some (x : X) :
    κ.optionalMark (some x) = ((Kernel.id ×ₖ κ) x).map Measure.dirac := (rfl)

/-- Integration against the law of one optional marked occurrence. -/
theorem lintegral_optionalMark [IsSFiniteKernel κ] (x : Option X) {f : Measure (X × E) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ μ, f μ ∂κ.optionalMark x =
      x.elim (f 0) (fun a => ∫⁻ e, f (Measure.dirac (a, e)) ∂κ a) := by
  cases x with
  | none => simp [lintegral_dirac' _ hf]
  | some a =>
    have hfd : Measurable (fun p : X × E => f (Measure.dirac p)) :=
      hf.comp Measure.measurable_dirac
    rw [optionalMark_some, MeasureTheory.lintegral_map hf Measure.measurable_dirac,
      Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      MeasureTheory.lintegral_map hfd measurable_prodMk_left]
    -- Beta reduction identifies `hfd` composed with `Prod.mk a` with the displayed integrand.
    rfl

variable [IsMarkovKernel κ]

/-- Marking an optional occurrence is a probability kernel, also when the ground
or mark space is empty. -/
instance : IsMarkovKernel κ.optionalMark where
  isProbabilityMeasure x := by
    cases x <;> simp only [optionalMark_none, optionalMark_some] <;> infer_instance

/-- The law obtained by independently marking the present entries of an optional
tuple and superposing the results. Absent entries contribute no points. -/
def optionalTupleMarking (ι : Type*) [Countable ι] :
    Kernel (ι → Option X) (Measure (X × E)) where
  toFun x := (Measure.infinitePi fun i => κ.optionalMark (x i)).map Measure.sum
  measurable' := by
    apply (Measure.measurable_map _ MeasureTheory.Measure.measurable_sum).comp
    have hp : Measurable (fun x : ι → Option X => fun i =>
        (⟨κ.optionalMark (x i), inferInstance⟩ : ProbabilityMeasure (Measure (X × E)))) :=
      Measurable.of_eval fun i =>
        (κ.optionalMark.measurable.comp (measurable_pi_apply i)).subtype_mk
    exact TauCeti.MeasureTheory.measurable_infinitePi.comp hp

/-- Product-measure evaluation of optional tuple marking. -/
theorem optionalTupleMarking_apply {ι : Type*} [Countable ι] (x : ι → Option X) :
    κ.optionalTupleMarking ι x =
      (Measure.infinitePi fun i => κ.optionalMark (x i)).map Measure.sum := (rfl)

/-- Independent marks `yₙ` with laws `κ(xₙ, ·)`, attached to the points `xₙ` with `n < k`, give the
law of the independent marking of these points. -/
theorem map_infinitePi_eq_optionalTupleMarking (k : ℕ∞) (x : ℕ → X) :
    (Measure.infinitePi fun n ↦ κ (x n)).map (fun y ↦ Measure.sum fun n : ℕ ↦
        if (n : ℕ∞) < k then Measure.dirac (x n, y n) else 0) =
      κ.optionalTupleMarking ℕ fun n ↦ if (n : ℕ∞) < k then some (x n) else none := by
  let F (n : ℕ) (y : E) : Measure (X × E) := if (n : ℕ∞) < k then Measure.dirac (x n, y) else 0
  have hF (n : ℕ) : Measurable (F n) := by
    by_cases h : (n : ℕ∞) < k <;> simp only [F, h, ↓reduceIte] <;> fun_prop
  have hKF (n : ℕ) :
      κ.optionalMark (if (n : ℕ∞) < k then some (x n) else none) = (κ (x n)).map (F n) := by
    by_cases h : (n : ℕ∞) < k
    · ext s hs
      rw [← lintegral_indicator_one hs, κ.lintegral_optionalMark _ (measurable_one.indicator hs),
        ← lintegral_indicator_one hs,
        MeasureTheory.lintegral_map (measurable_one.indicator hs) (hF n)]
      simp [F, h]
    · simp [F, h]
  rw [optionalTupleMarking_apply, funext hKF,
    ← Measure.infinitePi_map_pi (fun n ↦ κ (x n)) hF,
    Measure.map_map Measure.measurable_sum (by fun_prop)]
  rfl

/-- Optional tuple marking is a probability kernel, including for an empty tuple. -/
instance (ι : Type*) [Countable ι] : IsMarkovKernel (κ.optionalTupleMarking ι) where
  isProbabilityMeasure x := by
    rw [optionalTupleMarking_apply]
    infer_instance

/-- Nonnegative integration against optional tuple marking is integration over the
independent optional marked occurrences followed by superposition. -/
theorem lintegral_optionalTupleMarking {ι : Type*} [Countable ι] (x : ι → Option X)
    {f : Measure (X × E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, f μ ∂κ.optionalTupleMarking ι x =
      ∫⁻ z, f (Measure.sum z) ∂Measure.infinitePi (fun i => κ.optionalMark (x i)) := by
  rw [optionalTupleMarking_apply,
    MeasureTheory.lintegral_map hf MeasureTheory.Measure.measurable_sum]

/-- Bijectively relabeling optional occurrences leaves their marked law unchanged. -/
theorem optionalTupleMarking_comp_equiv {ι ι' : Type*} [Countable ι] [Countable ι']
    (e : ι' ≃ ι) (x : ι → Option X) :
    κ.optionalTupleMarking ι' (x ∘ e) = κ.optionalTupleMarking ι x := by
  have hs : Measurable (Measure.sum : (ι' → Measure (X × E)) → Measure (X × E)) :=
    MeasureTheory.Measure.measurable_sum
  have hmap := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun i => κ.optionalMark (x i)) e.injective
  simp only [optionalTupleMarking_apply, Function.comp_apply]
  rw [← hmap, Measure.map_map hs (by fun_prop)]
  congr 1
  funext z
  exact Measure.sum_comp_equiv e z

/-- The Laplace functional is the product of the individual mark transforms.
An absent occurrence contributes one; an infinite test value contributes zero. -/
theorem lintegral_expNeg_optionalTupleMarking {ι : Type*} [Countable ι]
    (x : ι → Option X) {f : X × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, (ENNReal.expNeg (∫⁻ p, f p ∂μ) : ℝ≥0∞) ∂κ.optionalTupleMarking ι x =
      ∏' i, (x i).elim 1 (fun a =>
        ∫⁻ e, (ENNReal.expNeg (f (a, e)) : ℝ≥0∞) ∂κ a) := by
  have hL : Measurable (fun μ : Measure (X × E) =>
      (ENNReal.expNeg (∫⁻ p, f p ∂μ) : ℝ≥0∞)) := by fun_prop
  rw [lintegral_optionalTupleMarking κ x hL]
  have hind := iIndepFun_infinitePi (P := fun i => κ.optionalMark (x i))
    (X := fun _ μ => μ) (fun _ => measurable_id)
  rw [← Measure.laplaceFunctional_def,
    hind.laplaceFunctional_sum (fun i => measurable_pi_apply i) hf]
  apply tprod_congr
  intro i
  rw [Measure.laplaceFunctional_def,
    (measurePreserving_eval_infinitePi (fun i => κ.optionalMark (x i)) i).lintegral_comp hL,
    lintegral_optionalMark κ (x i) hL]
  cases x i <;> simp [lintegral_dirac' _ hf]

/-- An entirely absent tuple gives the empty configuration almost surely. -/
@[simp]
theorem optionalTupleMarking_none (ι : Type*) [Countable ι] :
    κ.optionalTupleMarking ι (fun _ => none) = Measure.dirac 0 := by
  simp [optionalTupleMarking_apply, Measure.infinitePi_dirac,
    Measure.map_dirac' MeasureTheory.Measure.measurable_sum]

/-- The intensity of optional tuple marking is the sum of the individual marked
occurrence laws. Absent entries have zero intensity. -/
theorem bind_optionalTupleMarking {ι : Type*} [Countable ι] (x : ι → Option X) :
    (κ.optionalTupleMarking ι x).bind id =
      Measure.sum (fun i => (x i).elim 0 (fun a => (Kernel.id ×ₖ κ) a)) := by
  ext s hset
  rw [Measure.bind_apply hset measurable_id.aemeasurable]
  simp only [id_eq]
  rw [lintegral_optionalTupleMarking κ x (Measure.measurable_coe hset)]
  simp only [Measure.sum_apply _ hset]
  have hm (i : ι) : Measurable (fun z : ι → Measure (X × E) => z i s) :=
    (Measure.measurable_coe hset).comp (measurable_pi_apply i)
  rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
  congr 1
  funext i
  rw [(measurePreserving_eval_infinitePi (fun i => κ.optionalMark (x i)) i).lintegral_comp
    (Measure.measurable_coe hset)]
  cases x i with
  | none => simp [lintegral_dirac' _ (Measure.measurable_coe hset)]
  | some a =>
    rw [optionalMark_some,
      MeasureTheory.lintegral_map (Measure.measurable_coe hset) Measure.measurable_dirac]
    simp [Measure.dirac_apply' _ hset, lintegral_indicator hset]

/-- Forgetting the mark of one optional occurrence recovers that occurrence. -/
@[simp]
theorem map_map_fst_optionalMark (x : Option X) :
    (κ.optionalMark x).map (fun μ => μ.map Prod.fst) =
      Measure.dirac (x.elim 0 Measure.dirac) := by
  cases x with
  | none => simp [Measure.map_dirac' (Measure.measurable_map _ measurable_fst)]
  | some a =>
    rw [optionalMark_some, Measure.map_map (Measure.measurable_map _ measurable_fst)
      Measure.measurable_dirac]
    simp only [Function.comp_def, Measure.map_dirac' measurable_fst, Option.elim_some]
    rw [← Function.comp_def Measure.dirac Prod.fst,
      ← Measure.map_map Measure.measurable_dirac measurable_fst,
      ← Kernel.fst_apply, Kernel.fst_prod, Kernel.id_apply,
      Measure.map_dirac' Measure.measurable_dirac]

/-- Forgetting every mark recovers the counting measure of the present entries,
with multiplicities and with zero contribution from absent entries. -/
@[simp]
theorem map_map_fst_optionalTupleMarking {ι : Type*} [Countable ι]
    (x : ι → Option X) :
    (κ.optionalTupleMarking ι x).map (fun μ => μ.map Prod.fst) =
      Measure.dirac (Measure.sum fun i => (x i).elim 0 Measure.dirac) := by
  have hs : Measurable (Measure.sum : (ι → Measure X) → Measure X) :=
    MeasureTheory.Measure.measurable_sum
  have ht : Measurable (Measure.sum : (ι → Measure (X × E)) → Measure (X × E)) :=
    MeasureTheory.Measure.measurable_sum
  have hm : Measurable (fun z : ι → Measure (X × E) => fun i => (z i).map Prod.fst) := by
    exact Measurable.of_eval fun i =>
      (Measure.measurable_map _ measurable_fst).comp (measurable_pi_apply i)
  rw [optionalTupleMarking_apply,
    Measure.map_map (Measure.measurable_map _ measurable_fst) ht]
  simp_rw [Function.comp_def, Measure.map_sum measurable_fst.aemeasurable]
  rw [← Function.comp_def Measure.sum
      (fun z : ι → Measure (X × E) => fun i => (z i).map Prod.fst),
    ← Measure.map_map hs hm,
    Measure.infinitePi_map_pi _ (fun _ => Measure.measurable_map _ measurable_fst)]
  simp only [map_map_fst_optionalMark, Measure.infinitePi_dirac,
    Measure.map_dirac' hs]

/-- Marking an empty tuple gives the empty configuration. -/
@[simp]
theorem optionalTupleMarking_of_isEmpty {ι : Type*} [Countable ι] [IsEmpty ι]
    (x : ι → Option X) : κ.optionalTupleMarking ι x = Measure.dirac 0 := by
  rw [Subsingleton.elim x (fun _ => none), optionalTupleMarking_none]

/-- Deterministic marking gives the point mass at the marked counting measure,
with absent entries removed. -/
@[simp]
theorem optionalTupleMarking_deterministic {ι : Type*} [Countable ι] {g : X → E}
    (hg : Measurable g) (x : ι → Option X) :
    (Kernel.deterministic g hg).optionalTupleMarking ι x =
      Measure.dirac (Measure.sum fun i => (x i).elim 0
        (fun a => Measure.dirac (a, g a))) := by
  have hs : Measurable (Measure.sum : (ι → Measure (X × E)) → Measure (X × E)) :=
    MeasureTheory.Measure.measurable_sum
  have hc (a : Option X) : (Kernel.deterministic g hg).optionalMark a =
      Measure.dirac (a.elim 0 (fun b => Measure.dirac (b, g b))) := by
    cases a <;> simp [Kernel.prod_apply, Kernel.id_apply, Kernel.deterministic_apply,
      Measure.dirac_prod_dirac, Measure.map_dirac' Measure.measurable_dirac]
  simp only [optionalTupleMarking_apply, hc, Measure.infinitePi_dirac,
    Measure.map_dirac' hs]

/-- Marking with a constant kernel `Q` is the law of the superposition of the Dirac measures at
the present occurrences, paired with an independent sequence of marks of law `Q`. This holds for
any fixed optional tuple, not only for the occurrences of a Poisson process. -/
theorem optionalTupleMarking_const {ι : Type*} [Countable ι] (Q : Measure E)
    [IsProbabilityMeasure Q] (x : ι → Option X) :
    (Kernel.const X Q).optionalTupleMarking ι x =
      (Measure.infinitePi fun _ : ι => Q).map fun g =>
        Measure.sum fun i => (x i).elim 0 fun a => Measure.dirac (a, g i) := by
  -- the marked occurrence with index `i`, as a function of its mark
  let f (i : ι) (m : E) : Measure (X × E) := (x i).elim 0 fun a => Measure.dirac (a, m)
  have hf (i : ι) : Measurable (f i) := by
    cases hi : x i with
    | none => simp [f, hi]
    | some a =>
      simpa [f, hi, Function.comp_def] using Measure.measurable_dirac.comp measurable_prodMk_left
  have hmark (i : ι) : (Kernel.const X Q).optionalMark (x i) = Q.map (f i) := by
    cases hi : x i with
    | none => simp [f, hi]
    | some a =>
      simp only [f, hi, Option.elim, optionalMark_some, Kernel.prod_apply, Kernel.id_apply,
        Kernel.const_apply, Measure.dirac_prod]
      exact Measure.map_map Measure.measurable_dirac measurable_prodMk_left
  rw [optionalTupleMarking_apply]
  simp only [hmark]
  rw [← Measure.infinitePi_map_pi (μ := fun _ : ι => Q) hf,
    Measure.map_map Measure.measurable_sum (by fun_prop)]
  rfl

/-- Exponential-integral form of the Laplace functional of optional tuple marking, expressed as an
integral against the ground counting measure of the present occurrences. -/
theorem lintegral_expNeg_optionalTupleMarking_eq_expNeg_lintegral {ι : Type*} [Countable ι]
    (x : ι → Option X) {f : X × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, (ENNReal.expNeg (∫⁻ p, f p ∂μ) : ℝ≥0∞) ∂κ.optionalTupleMarking ι x =
      (ENNReal.expNeg (∫⁻ a,
        (-ENNReal.log (∫⁻ e, (ENNReal.expNeg (f (a, e)) : ℝ≥0∞) ∂κ a)).toENNReal
        ∂Measure.sum (fun i => (x i).elim 0 Measure.dirac)) : ℝ≥0∞) := by
  rw [lintegral_expNeg_optionalTupleMarking κ x hf, lintegral_sum_measure, ENNReal.coe_expNeg_tsum]
  refine tprod_congr fun i => ?_
  cases x i with
  | none => simp
  | some a =>
    simp only [Option.elim_some]
    rw [lintegral_dirac' a ?_]
    · exact (ENNReal.coe_expNeg_toENNReal_neg_log
        (TauCeti.lintegral_coe_expNeg_le_one (μ := κ a) fun e => f (a, e))).symm
    · fun_prop

/-- Under optional tuple marking, the ground projection on any measurable set almost surely equals
the counting-measure mass of the present entries. No assumption on the ground measurable space is
required. -/
theorem ae_map_fst_apply_optionalTupleMarking {ι : Type*} [Countable ι]
    (x : ι → Option X) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ μ ∂κ.optionalTupleMarking ι x,
      μ.map Prod.fst A = (Measure.sum fun i => (x i).elim 0 Measure.dirac) A :=
  ae_of_ae_map (Measure.measurable_map _ measurable_fst).aemeasurable
    (map_map_fst_optionalTupleMarking κ x ▸ ae_eq_dirac' (Measure.measurable_coe hA))

/-- Setwise ground-projection recovery for optional tuple marking of an arbitrary random measure:
if `e` is a measurable optional occurrence enumeration of `N` almost everywhere under `P`, then on
any fixed measurable set `A`, projecting the marked realization back to `X` almost surely recovers
`N z.1 A`. Neither s-finiteness of `P`, measurability of `N`, nor any Poisson assumption is
required. -/
theorem ae_map_fst_apply_compProd_optionalTupleMarking {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {P : Measure Ω} {N : Ω → Measure X}
    {e : Ω → ι → Option X} (he : Measurable e)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i => (e ω i).elim 0 Measure.dirac))
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ z ∂(P ⊗ₘ (κ.optionalTupleMarking ι).comap e he), z.2.map Prod.fst A = N z.1 A := by
  let η := (κ.optionalTupleMarking ι).comap e he
  let S : Ω → Measure X := fun ω => Measure.sum fun i => (e ω i).elim 0 Measure.dirac
  have hS : Measurable S := TauCeti.MeasureTheory.measurable_sum_elim_dirac.comp he
  have h₁ : ∀ᵐ z ∂(P ⊗ₘ η), z.2.map Prod.fst A = S z.1 A := by
    refine Measure.ae_compProd_of_ae_ae ?_ (ae_of_all _ fun ω => ?_)
    · exact measurableSet_eq_fun
        ((Measure.measurable_coe hA).comp
          ((Measure.measurable_map _ measurable_fst).comp measurable_snd))
        ((Measure.measurable_coe hA).comp (hS.comp measurable_fst))
    · simpa only [η, Kernel.comap_apply] using κ.ae_map_fst_apply_optionalTupleMarking (e ω) hA
  filter_upwards [h₁, (Measure.quasiMeasurePreserving_fst_compProd P η).ae hae] with z hz₁ hz₂
  rw [hz₁, hz₂]

/-- Measure-level ground-projection recovery for optional tuple marking on a countably generated
ground space: if `N` is almost surely finite on each piece of a countable measurable cover of `X`,
projecting the marked realization onto the first coordinate recovers `N z.1` almost surely. -/
theorem ae_map_fst_compProd_optionalTupleMarking [MeasurableSpace.CountablyGenerated X]
    {Ω ι ι' : Type*} [MeasurableSpace Ω] [Countable ι] [Countable ι']
    {P : Measure Ω} {N : Ω → Measure X}
    {e : Ω → ι → Option X} (he : Measurable e)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i => (e ω i).elim 0 Measure.dirac))
    {s : ι' → Set X} (hs : ∀ j, MeasurableSet (s j)) (hcover : ⋃ j, s j = Set.univ)
    (hfin : ∀ j, ∀ᵐ ω ∂P, N ω (s j) ≠ ∞) :
    ∀ᵐ z ∂(P ⊗ₘ (κ.optionalTupleMarking ι).comap e he), z.2.map Prod.fst = N z.1 :=
  Measure.ae_eq_compProd_of_forall_ae_eq_of_cover hs hcover hfin fun _ hA =>
    κ.ae_map_fst_apply_compProd_optionalTupleMarking he hae hA

end ProbabilityTheory.Kernel
