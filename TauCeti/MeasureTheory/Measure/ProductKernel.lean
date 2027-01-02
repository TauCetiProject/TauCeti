/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
-- Public: `Measure.infinitePi` appears in the infinite-product statement.
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Basic
-- Non-public: `map_infinitePi_infinitePi_of_inj` is used inside the prefix-marginal and
-- block-selection proofs.
import Mathlib.Probability.Independence.InfinitePi
-- Non-public: a product of functions of independent coordinates is integrated factor by factor.
import Mathlib.Probability.Independence.Integration
-- Non-public: an infinite product with a factor that is not a probability measure is `0`.
import TauCeti.Probability.ProductMeasure
-- Non-public: `preimage_prefixProj_singleton` rewrites the prefix event in the word-mass proof.
import TauCeti.Probability.Process.PathLaw.Basic
-- Non-public: products with a factor that is not a probability measure are zero, which is used in
-- the measurability of products of arbitrary kernels.
import TauCeti.Probability.ProductMeasure

/-!
# Product probability-measure kernels

This file provides the basic theory of products of probability measures, phrased directly over
Mathlib's `ProbabilityMeasure.pi` and `Measure.infinitePi`: measurability of the product kernel —
finite and countable — and `Measure.bind`-evaluation of the mixture the finite product induces.

Measurability:
* `measurable_probabilityMeasure_pi` — the product combinator
  `ProbabilityMeasure.pi : (Π i, ProbabilityMeasure (α i)) → ProbabilityMeasure (Π i, α i)`
  is measurable.
* `measurable_probabilityMeasure_pi_toMeasure` — the measure-valued random product
  `ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure` is measurable, for measurable coordinate
  kernels `ν i`.
* `aemeasurable_probabilityMeasure_pi_toMeasure` — the same map is `AEMeasurable` from
  a.e.-measurable coordinate kernels (`∀ i, AEMeasurable (ν i) μ`).
* the constant-coordinate (`fun _ : ι ↦ ν ω`) specializations
  `measurable_probabilityMeasure_pi_const_toMeasure` and
  `aemeasurable_probabilityMeasure_pi_const_toMeasure`.
* `iidBlockKernel` — the Markov kernel sending a probability measure to its finite i.i.d.
  product law.
* `measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure` — the **joint** kernel
  `ω ↦ δ_{ν ω} ⊗ (ν ω)^{⊗ι}`, pairing the block kernel with a Dirac mass at the mixing
  measure. This is the joint-space input a conditional (joint-law) reading of the mixture
  identity needs, as opposed to the block kernel alone.
* `measurable_dirac_prod_infinitePi_const` — the parameter-tagged product kernel
  `t ↦ δ_t ⊗ (P t)^{⊗ι}` over an **arbitrary** index type, for a measurable family `P` of
  probability measures. Here the Dirac factor sits on the parameter rather than on the measure it
  selects, which is what a mixture retaining its parameter as a coordinate needs.
* `measurable_infinitePi` — the product `p ↦ ⊗ᵢ p i` over an **arbitrary** index type, of a
  dependent family of probability measures, is measurable in the measure argument;
  `measurable_infinitePi_const` is the constant-power specialization `p ↦ p^{⊗ι}`. Mathlib
  supplies `Measure.infinitePi` and its projective-limit API but not this measurability, which is
  what a mixture of such products needs for `Measure.bind_apply` and the expected evaluation of
  the mixture as an integral.
* `MeasureTheory.Measure.measurable_infinitePi_kernel_apply` — the product `x ↦ ⊗ᵢ κ i (x i)` of
  Markov kernels applied to the coordinates of `x` is measurable, over an arbitrary index type, and
  `MeasureTheory.Measure.infinitePi_bind_infinitePi` — applied to a product measure `⊗ᵢ ρ i` it
  gives the product of the laws `(ρ i).bind (κ i)`.
* `measurable_infinitePi_of_measurable` — the product `ω ↦ ⊗ᵢ ν i ω` over a **countable** index type
  is measurable for arbitrary measurable families of measures `ν i`, not assumed to be probability
  measures.
* `ProbabilityTheory.Kernel.infinitePi` — the resulting product kernel `a ↦ ⊗ᵢ κ i a` of a countable
  family of kernels, a finite kernel, and a Markov kernel when every `κ i` is one.
* `map_prefixProj_infinitePi` — the finite-prefix marginal of a countable product, its first `n`
  coordinates being the corresponding finite product, with `map_prefixProj_infinitePi_const` the
  constant-family form. Mathlib's `Measure.infinitePi_map_restrict` gives the marginal indexed by a
  coerced `Finset`; this is the `Fin n`-prefix form that prefix-marginal arguments on `ℕ → α` use.
  `infinitePi_setOf_forall_fin_eq` is the resulting probability that a path begins with a given
  word.
* `map_infinitePi_pair_block` — an **arbitrary injective finite block** of coordinates read off a
  constant power, and tagged with an arbitrary `t`: `Q^{⊗ι'}` pushed along `x ↦ (t, x ∘ k)` is
  `δ_t ⊗ Q^{⊗ι}`. This generalizes the prefix marginal above from `Fin.val` to any injective `k`,
  and pairs it with the Dirac factor, which is the form a disintegration against a directing
  measure consumes.
* `map_infinitePi_comp_injective` — reading the coordinates of `Q^{⊗ι}` along an injective map and
  applying a measurable `h` to each gives `(Q.map h)^{⊗κ}`, the form an equivariance argument for
  i.i.d. mixtures consumes.

Bind-evaluation of the mixture `μ.bind fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure`:
* `bind_probabilityMeasure_pi_apply` — evaluation on a measurable set as the integral of the product
  kernel, from a.e.-measurable coordinate kernels.
* `bind_probabilityMeasure_pi_pi` — evaluation on a measurable rectangle as the integral of the
  product of coordinate measures, with constant-coordinate forms
  `bind_probabilityMeasure_pi_const_apply` and `bind_probabilityMeasure_pi_const_pi`.
* `map_prefixProj_bind_infinitePi_pi` — the same evaluation for the *countable*-product mixture
  `π.bind (P ↦ P^{⊗ℕ})`: its finite-prefix rectangle probabilities are the mixed moments
  `∫⁻ P, ∏ i, P (B i) ∂π` of the evaluation maps. This pairs the prefix-marginal lemma above with
  bind-evaluation, and is what identifiability arguments for the mixing measure consume.

Apart from the kernels `iidBlockKernel` and `ProbabilityTheory.Kernel.infinitePi`, which bundle the
measurability statements, the lemmas live directly over Mathlib's `ProbabilityMeasure.pi` and
`Measure.infinitePi`. The file is motivated by the product-kernel layer of
`cameronfreer/exchangeability` (`MeasureKernels.lean` and the `bind_pi_apply` of
`DeFinetti/CommonEnding.lean`, pin `e0532e59ceff23edab44dda9ab0655debbc9cc22`), implemented using
Mathlib's `ProbabilityMeasure.pi`, `Measure.bind_apply`, and Giry measurability API; the combinator
generalizes Mathlib's binary `ProbabilityMeasure.measurable_fun_prod` to finite index types.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

namespace MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)] {μ : Measure Ω}

/-- The finite product combinator `ProbabilityMeasure.pi` is a measurable map
`(Π i, ProbabilityMeasure (α i)) → ProbabilityMeasure (Π i, α i)`. -/
@[fun_prop]
theorem measurable_probabilityMeasure_pi :
    Measurable (ProbabilityMeasure.pi : (∀ i, ProbabilityMeasure (α i)) → ProbabilityMeasure
      (∀ i, α i)) := by
  have hcore : Measurable fun p : ∀ i, ProbabilityMeasure (α i) ↦
      (ProbabilityMeasure.pi p).toMeasure := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := Set.pi univ '' Set.pi univ fun i ↦ {s : Set (α i) | MeasurableSet s})
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨B, hB, rfl⟩
    have hBmeas : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (mem_univ i)
    simp_rw [ProbabilityMeasure.toMeasure_pi, Measure.pi_pi]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      (Measure.measurable_coe (hBmeas i)).comp (measurable_subtypeVal.comp (measurable_pi_apply i))
  exact hcore.subtype_mk

/-- A finite product of measurable probability-measure kernels is a measurable measure-valued map:
if each `ν i : Ω → ProbabilityMeasure (α i)` is measurable, then
`ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure` is measurable. -/
@[fun_prop]
theorem measurable_probabilityMeasure_pi_toMeasure
    (ν : ∀ i, Ω → ProbabilityMeasure (α i)) (hν : ∀ i, Measurable (ν i)) :
    Measurable fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure :=
  (measurable_subtypeVal.comp measurable_probabilityMeasure_pi).comp (Measurable.of_eval hν)

/-- A finite product of a.e.-measurable probability-measure kernels is an a.e.-measurable
measure-valued map: if each `ν i : Ω → ProbabilityMeasure (α i)` is `AEMeasurable`, then so is
`ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure`. -/
@[fun_prop]
theorem aemeasurable_probabilityMeasure_pi_toMeasure
    (ν : ∀ i, Ω → ProbabilityMeasure (α i)) (hν : ∀ i, AEMeasurable (ν i) μ) :
    AEMeasurable (fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure) μ :=
  (measurable_subtypeVal.comp measurable_probabilityMeasure_pi).comp_aemeasurable
    (AEMeasurable.of_eval hν)

/-- Constant-coordinate specialization of `measurable_probabilityMeasure_pi_toMeasure`: the random
product `ω ↦ (ν ω)^{⊗ι}` over a finite index type `ι` is measurable. -/
@[fun_prop]
theorem measurable_probabilityMeasure_pi_const_toMeasure {α : Type*} [MeasurableSpace α]
    (ν : Ω → ProbabilityMeasure α) (hν : Measurable ν) :
    Measurable fun ω ↦ (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure :=
  measurable_probabilityMeasure_pi_toMeasure (fun _ ↦ ν) (fun _ ↦ hν)

/-- Constant-coordinate specialization of `aemeasurable_probabilityMeasure_pi_toMeasure`: the random
product `ω ↦ (ν ω)^{⊗ι}` over a finite index type `ι` is `AEMeasurable` from an a.e.-measurable
kernel `ν`. -/
@[fun_prop]
theorem aemeasurable_probabilityMeasure_pi_const_toMeasure {α : Type*} [MeasurableSpace α]
    (ν : Ω → ProbabilityMeasure α) (hν : AEMeasurable ν μ) :
    AEMeasurable (fun ω ↦ (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure) μ :=
  aemeasurable_probabilityMeasure_pi_toMeasure (fun _ ↦ ν) (fun _ ↦ hν)

/-- The Markov kernel taking a probability measure `P` to its i.i.d. product law `P^{⊗ι}` over a
finite index type `ι`. -/
def iidBlockKernel {α : Type*} [MeasurableSpace α] (ι : Type*) [Fintype ι] :
    ProbabilityTheory.Kernel (ProbabilityMeasure α) (ι → α) where
  toFun P := (ProbabilityMeasure.pi fun _ : ι => P).toMeasure
  measurable' := measurable_probabilityMeasure_pi_const_toMeasure id measurable_id

/-- Evaluating the finite i.i.d. block kernel gives the product measure. -/
@[simp]
theorem iidBlockKernel_apply {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) :
    iidBlockKernel ι P = (ProbabilityMeasure.pi fun _ : ι => P).toMeasure := by
  unfold iidBlockKernel
  rfl

instance instIsMarkovKernelIidBlockKernel {α : Type*} [MeasurableSpace α] :
    ProbabilityTheory.IsMarkovKernel (iidBlockKernel (α := α) ι) :=
  ⟨fun P => by rw [iidBlockKernel_apply]; infer_instance⟩

/-- **Joint-kernel measurability.** The random measure
`ω ↦ δ_{ν ω} ⊗ (ν ω)^{⊗ι}` on `ProbabilityMeasure α × (ι → α)` is measurable.

This is the joint-space companion of `measurable_probabilityMeasure_pi_const_toMeasure`: where that
one gives the block kernel alone, this one pairs it with a Dirac mass at the mixing measure itself,
which is what a conditional (joint-law) reading of the de Finetti mixture identity has to speak
about. It supplies the `Measure.bind_apply` and measure-extensionality inputs on the joint space.
No hypotheses beyond measurability of `ν`. -/
-- The product step is Mathlib's `ProbabilityMeasure.measurable_fun_prod`; all this adds is that
-- both components are measurable in `ω`. Applying it needs both presented as
-- `ProbabilityMeasure`-valued, hence the `subtype_mk` bundling of the Dirac side.
@[fun_prop]
theorem measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure {α : Type*}
    [MeasurableSpace α] (ν : Ω → ProbabilityMeasure α) (hν : Measurable ν) :
    Measurable fun ω ↦
      (Measure.dirac (ν ω)).prod (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure := by
  have hdirac : Measurable fun ω ↦
      (⟨Measure.dirac (ν ω), inferInstance⟩ : ProbabilityMeasure (ProbabilityMeasure α)) :=
    (Measure.measurable_dirac.comp hν).subtype_mk
  have hpi : Measurable fun ω ↦ ProbabilityMeasure.pi fun _ : ι ↦ ν ω :=
    measurable_probabilityMeasure_pi.comp (Measurable.of_eval fun _ ↦ hν)
  exact ProbabilityMeasure.measurable_fun_prod.comp (hdirac.prodMk hpi)

/-- **Product measurability in the measure argument.** For an arbitrary index type and a dependent
family of measurable spaces, `p ↦ ⊗ᵢ p i` is a measurable map
`(∀ i, ProbabilityMeasure (β i)) → Measure (∀ i, β i)`.

This is the arbitrary-index companion of `measurable_probabilityMeasure_pi_toMeasure`, which covers
the finite case through `ProbabilityMeasure.pi`. Mathlib supplies `Measure.infinitePi` and its
projective-limit API but not this measurability, which is what a mixture of such products needs for
`Measure.bind_apply` and for evaluating the mixture as an integral — the shape the de Finetti
mixture representation takes. -/
@[fun_prop]
theorem measurable_infinitePi {ι' : Type*} {β : ι' → Type*} [∀ i, MeasurableSpace (β i)] :
    Measurable fun p : ∀ i, ProbabilityMeasure (β i) ↦
      Measure.infinitePi fun i ↦ (p i : Measure (β i)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := measurableCylinders β) generateFrom_measurableCylinders.symm
    isSetRing_measurableCylinders.isSetSemiring.isPiSystem ?_
  intro t ht
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
  simp_rw [Measure.infinitePi_cylinder _ hS]
  simpa only [ProbabilityMeasure.toMeasure_pi, Function.comp_def] using
    (Measure.measurable_coe hS).comp
      (measurable_probabilityMeasure_pi_toMeasure
        (fun i : s ↦ fun p : ∀ j, ProbabilityMeasure (β j) ↦ p i.val)
        fun i ↦ measurable_pi_apply i.val)

/-- Constant-coordinate specialization of `measurable_infinitePi`: the power `p ↦ p^{⊗ι}` over an
arbitrary index type `ι` is measurable. -/
@[fun_prop]
theorem measurable_infinitePi_const {α ι' : Type*} [MeasurableSpace α] :
    Measurable fun p : ProbabilityMeasure α ↦
      Measure.infinitePi (fun _ : ι' ↦ (p : Measure α)) :=
  measurable_infinitePi.comp (Measurable.of_eval fun _ ↦ measurable_id)

/-- The product `ω ↦ ⊗ᵢ ν i ω` of a countable family of measurable measure-valued maps is
measurable. The `ν i ω` need not be probability measures: where one of them is not, the product
is `0`. -/
@[fun_prop]
theorem measurable_infinitePi_of_measurable {ι' : Type*} [Countable ι'] {β : ι' → Type*}
    [∀ i, MeasurableSpace (β i)] {ν : ∀ i, Ω → Measure (β i)} (hν : ∀ i, Measurable (ν i)) :
    Measurable fun ω ↦ Measure.infinitePi fun i ↦ ν i ω := by
  have hs : MeasurableSet {ω | ∀ i, IsProbabilityMeasure (ν i ω)} := by
    simp_rw [ofPred_forall]
    exact .iInter fun i ↦ hν i ProbabilityMeasure.measurableSet_isProbabilityMeasure
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · exact measurable_infinitePi.comp
      (f := fun (ω : {ω | ∀ i, IsProbabilityMeasure (ν i ω)}) i ↦
        (⟨ν i ω, ω.property i⟩ : ProbabilityMeasure (β i))) <|
      Measurable.of_eval fun i ↦ ((hν i).comp measurable_subtypeVal).subtype_mk
  · convert measurable_const (a := (0 : Measure (∀ i, β i))) using 1
    exact funext fun ω ↦ Measure.infinitePi_of_not_isProbabilityMeasure ω.property

/-- The mixture `∫ P^{⊗ι} dπ(P)` of the powers of `P` indexed by an arbitrary type `ι` has the same
total mass as the mixing measure `π`, since every infinite product of probability measures is itself
a probability measure. -/
@[simp]
theorem _root_.MeasureTheory.Measure.bind_infinitePi_univ {α ι : Type*} [MeasurableSpace α]
    (π : Measure (ProbabilityMeasure α)) :
    (π.bind fun P => Measure.infinitePi fun _ : ι => (P : Measure α)) Set.univ = π Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ measurable_infinitePi_const.aemeasurable]
  simp

/-- Applying Markov kernels `κ i` to the coordinates of `x` and taking the product of the resulting
laws depends measurably on `x`, over an arbitrary index type. -/
@[fun_prop]
theorem _root_.MeasureTheory.Measure.measurable_infinitePi_kernel_apply {ι : Type*}
    {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (κ : ∀ i, Kernel (X i) (Y i)) [∀ i, IsMarkovKernel (κ i)] :
    Measurable fun x : ∀ i, X i ↦ Measure.infinitePi fun i ↦ κ i (x i) :=
  measurable_infinitePi.comp
    (g := fun p : ∀ i, ProbabilityMeasure (Y i) ↦
      Measure.infinitePi fun i ↦ (p i : Measure (Y i)))
    (f := fun (x : ∀ i, X i) i ↦ ⟨κ i (x i), inferInstance⟩)
    (.of_eval fun i ↦ ((κ i).measurable.comp (measurable_pi_apply i)).subtype_mk)

/-- **A product of kernels applied to a product measure.** If the coordinates of `x` are
independent with laws `ρ i`, and the coordinates of `y` are drawn independently from `κ i (x i)`
given `x`, then the coordinates of `y` are independent with laws `(ρ i).bind (κ i)`. The index type
is arbitrary. -/
theorem _root_.MeasureTheory.Measure.infinitePi_bind_infinitePi {ι : Type*} {X Y : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)] (ρ : ∀ i, Measure (X i))
    (κ : ∀ i, Kernel (X i) (Y i)) [∀ i, IsMarkovKernel (κ i)] :
    (Measure.infinitePi ρ).bind (fun x ↦ Measure.infinitePi fun i ↦ κ i (x i)) =
      Measure.infinitePi fun i ↦ (ρ i).bind (κ i) := by
  classical
  by_cases hρ : ∀ i, IsProbabilityMeasure (ρ i)
  swap
  · -- Each `(ρ i).bind (κ i)` has the mass of `ρ i`, so both products are `0`.
    rw [Measure.infinitePi_of_not_isProbabilityMeasure hρ, Measure.bind_zero_left,
      Measure.infinitePi_of_not_isProbabilityMeasure]
    refine fun h ↦ hρ fun i ↦ ⟨?_⟩
    simpa [Measure.bind_apply .univ (κ i).aemeasurable] using (h i).measure_univ
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  -- Off the finite set `s` the sides of the box do not matter, so take them to be `univ`.
  let t' (i : ι) : Set (Y i) := if i ∈ s then t i else univ
  have ht' (i : ι) : MeasurableSet (t' i) := by
    by_cases hi : i ∈ s <;> simp [t', hi, ht]
  have htt (i : ι) (hi : i ∈ s) : t i = t' i := by simp [t', hi]
  have hm (i : ι) : Measurable fun y ↦ κ i y (t' i) := (κ i).measurable_coe (ht' i)
  rw [Set.pi_congr rfl htt, Measure.bind_apply (.pi s.countable_toSet fun i _ ↦ ht' i)
    (Measure.measurable_infinitePi_kernel_apply κ).aemeasurable]
  simp_rw [Measure.infinitePi_pi _ fun i (_ : i ∈ s) ↦ ht' i]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hm) fun i ↦
    (hm i).comp (measurable_pi_apply i)).trans (Finset.prod_congr rfl fun i hi ↦ ?_)
  rw [htt i hi, Measure.bind_apply (ht' i) (κ i).aemeasurable, ← Measure.infinitePi_map_eval ρ i,
    lintegral_map (hm i) (measurable_pi_apply i)]

/-- **Parameter-tagged product kernel.** For a measurable family of probability measures
`P : T → ProbabilityMeasure α`, the random measure `t ↦ δ_t ⊗ (P t)^{⊗ι}` on `T × (ι → α)` is
measurable, over an arbitrary index type `ι`.

This is the arbitrary-power companion of
`measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure`, with the Dirac factor sitting on the
*parameter* rather than on the measure it selects. It is what a mixture that retains its parameter
as a coordinate needs for `Measure.bind_apply`. -/
@[fun_prop]
theorem measurable_dirac_prod_infinitePi_const {T α ι' : Type*} [MeasurableSpace T]
    [MeasurableSpace α] (P : T → ProbabilityMeasure α) (hP : Measurable P) :
    Measurable fun t ↦
      (Measure.dirac t).prod (Measure.infinitePi fun _ : ι' ↦ (P t : Measure α)) := by
  have hdirac : Measurable fun t ↦ (⟨Measure.dirac t, inferInstance⟩ : ProbabilityMeasure T) :=
    Measure.measurable_dirac.subtype_mk
  have hpow : Measurable fun t ↦
      (⟨Measure.infinitePi fun _ : ι' ↦ (P t : Measure α), inferInstance⟩ :
        ProbabilityMeasure (ι' → α)) :=
    (measurable_infinitePi_const.comp hP).subtype_mk
  exact ProbabilityMeasure.measurable_fun_prod.comp (hdirac.prodMk hpow)

/-- **Finite-prefix marginal of a countable product.** Restricting `⊗ⱼ p j` to its first `n`
coordinates gives the finite product `⊗_{i : Fin n} p i`.

Mathlib's `Measure.infinitePi_map_restrict` gives the marginal along a `Finset.restrict`, indexed by
the coerced finite set; this is the `Fin n`-prefix form, which is what prefix-marginal arguments on
`ℕ → α` use. Stated with the bare prefix map rather than any particular prefix abbreviation, so it
stays independent of downstream conventions. -/
theorem map_prefixProj_infinitePi {α : Type*} [MeasurableSpace α] (p : ℕ → ProbabilityMeasure α)
    (n : ℕ) :
    (Measure.infinitePi fun j : ℕ ↦ (p j : Measure α)).map (fun x : ℕ → α ↦ fun i : Fin n ↦ x i)
      = Measure.pi fun i : Fin n ↦ (p i : Measure α) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

/-- **Prefix probabilities of a countable product.** Under `⊗ⱼ P j`, a path begins with the word
`w` of length `n` with probability `∏ i, P i {w i}`. -/
@[simp]
theorem infinitePi_setOf_forall_fin_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : ℕ → Measure α) [∀ j, IsProbabilityMeasure (P j)] {n : ℕ}
    (w : Fin n → α) :
    Measure.infinitePi P {x | ∀ i : Fin n, x i = w i} = ∏ i : Fin n, P i {w i} := by
  have h := map_prefixProj_infinitePi (fun j ↦ (⟨P j, inferInstance⟩ : ProbabilityMeasure α)) n
  simp only [ProbabilityMeasure.coe_mk] at h
  rw [← TauCeti.Probability.preimage_prefixProj_singleton,
    ← Measure.map_apply (TauCeti.Probability.measurable_prefixProj n) (measurableSet_singleton w),
    ← Measure.pi_singleton]
  exact congrArg (· {w}) h

/-- Constant-coordinate specialization of `map_prefixProj_infinitePi`: the first `n` coordinates of
`p^{⊗ℕ}` are distributed as `p^{⊗ Fin n}`. -/
theorem map_prefixProj_infinitePi_const {α : Type*} [MeasurableSpace α] (p : ProbabilityMeasure α)
    (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ (p : Measure α))).map (fun x : ℕ → α ↦ fun i : Fin n ↦ x i)
      = Measure.pi (fun _ : Fin n ↦ (p : Measure α)) :=
  map_prefixProj_infinitePi (fun _ ↦ p) n

/-- **Selecting a block from an i.i.d. power, tagged.** Reading an injective block `k : ι → ι'` of
coordinates, with `ι` finite, off the power `Q^{⊗ι'}` and recording a tag `t` alongside the result
gives `δ_t ⊗ Q^{⊗ι}`; injectivity is what makes the selected coordinates independent.

The tag is arbitrary and need not be `Q` itself: a mixture law carries the *parameter* `t` while
sampling from `P t`, so the two differ there. Tagging with the law itself is the instance
`map_infinitePi_pair_block Q Q`.

This is `map_prefixProj_infinitePi_const` for an arbitrary injective block rather than a prefix,
paired with a tag, which is the form a disintegration against a directing measure consumes. -/
theorem map_infinitePi_pair_block {T α ι' : Type*} [MeasurableSpace T] [MeasurableSpace α] (t : T)
    (Q : ProbabilityMeasure α) {k : ι → ι'} (hk : Function.Injective k) :
    (Measure.infinitePi fun _ : ι' ↦ (Q : Measure α)).map
        (fun x : ι' → α ↦ (t, fun i : ι ↦ x (k i)))
      = (Measure.dirac t).prod (ProbabilityMeasure.pi fun _ : ι ↦ Q).toMeasure := by
  have hblk : Measurable fun x : ι' → α ↦ fun i : ι ↦ x (k i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (k i)
  calc (Measure.infinitePi fun _ : ι' ↦ (Q : Measure α)).map
        (fun x : ι' → α ↦ (t, fun i : ι ↦ x (k i)))
      = ((Measure.infinitePi fun _ : ι' ↦ (Q : Measure α)).map
          fun x : ι' → α ↦ fun i : ι ↦ x (k i)).map (Prod.mk t) :=
        (Measure.map_map measurable_prodMk_left hblk).symm
    _ = (Measure.pi fun _ : ι ↦ (Q : Measure α)).map (Prod.mk t) := by
        rw [Measure.map_infinitePi_infinitePi_of_inj hk, Measure.infinitePi_eq_pi]
    _ = (Measure.dirac t).prod (ProbabilityMeasure.pi fun _ : ι ↦ Q).toMeasure := by
        rw [ProbabilityMeasure.toMeasure_pi, Measure.dirac_prod]

/-- **Reindexing and transforming the coordinates of an i.i.d. power.** Reading the coordinates of
`Q^{⊗ι}` along an injective `k : κ → ι` and applying a measurable `h` to each of them gives the
power `(Q.map h)^{⊗κ}`. -/
theorem map_infinitePi_comp_injective {ι κ α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : ProbabilityMeasure α) {k : κ → ι} (hk : Function.Injective k) {h : α → β}
    (hh : Measurable h) :
    (Measure.infinitePi fun _ : ι ↦ (Q : Measure α)).map (fun x i ↦ h (x (k i)))
      = Measure.infinitePi fun _ : κ ↦ (Q.map h : Measure β) := by
  have hr : Measurable fun (x : ι → α) (i : κ) ↦ x (k i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (k i)
  have hc : Measurable fun (x : κ → α) (i : κ) ↦ h (x i) :=
    Measurable.of_eval fun i ↦ hh.comp (measurable_pi_apply i)
  refine (Measure.map_map hc hr).symm.trans ?_
  rw [Measure.map_infinitePi_infinitePi_of_inj hk, Measure.infinitePi_map_pi _ fun _ ↦ hh,
    ProbabilityMeasure.toMeasure_map]

/-- **Bind-evaluation.** Evaluating the mixture
`μ.bind fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure` on a measurable set `s` gives
`∫⁻ ω, … s ∂μ`, requiring only a.e.-measurability of each coordinate kernel `ν i`. -/
theorem bind_probabilityMeasure_pi_apply
    (ν : ∀ i, Ω → ProbabilityMeasure (α i)) (hν : ∀ i, AEMeasurable (ν i) μ)
    {s : Set (∀ i, α i)} (hs : MeasurableSet s) :
    (μ.bind fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure) s
      = ∫⁻ ω, (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure s ∂μ :=
  Measure.bind_apply hs (aemeasurable_probabilityMeasure_pi_toMeasure ν hν)

-- Not `@[simp]`: `simp` unfolds `(ProbabilityMeasure.pi …).toMeasure` via `toMeasure_pi`, so the
-- `.toMeasure`-shaped (`MixedIIDWith`-shaped) LHS here is not simp-normal and a `@[simp]`
-- tag never fires; this is an explicit `rw` lemma in the shape later de Finetti code rewrites with.
/-- **Bind-evaluation on a rectangle.** On a rectangle `Set.univ.pi B`, the mixture equals
`∫⁻ ω, ∏ i, (ν i ω) (B i) ∂μ`. -/
theorem bind_probabilityMeasure_pi_pi
    (ν : ∀ i, Ω → ProbabilityMeasure (α i)) (hν : ∀ i, AEMeasurable (ν i) μ)
    (B : ∀ i, Set (α i)) (hB : ∀ i, MeasurableSet (B i)) :
    (μ.bind fun ω ↦ (ProbabilityMeasure.pi fun i ↦ ν i ω).toMeasure) (Set.univ.pi B)
      = ∫⁻ ω, ∏ i, (ν i ω : Measure (α i)) (B i) ∂μ := by
  rw [bind_probabilityMeasure_pi_apply ν hν (MeasurableSet.univ_pi hB)]
  simp_rw [ProbabilityMeasure.toMeasure_pi, Measure.pi_pi]

/-- Constant-coordinate specialization of `bind_probabilityMeasure_pi_apply`, over a finite index
type `ι`. -/
theorem bind_probabilityMeasure_pi_const_apply {α : Type*} [MeasurableSpace α]
    (ν : Ω → ProbabilityMeasure α) (hν : AEMeasurable ν μ)
    {s : Set (ι → α)} (hs : MeasurableSet s) :
    (μ.bind fun ω ↦ (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure) s
      = ∫⁻ ω, (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure s ∂μ :=
  bind_probabilityMeasure_pi_apply (fun _ ↦ ν) (fun _ ↦ hν) hs

/-- Constant-coordinate specialization of `bind_probabilityMeasure_pi_pi`, over a finite index type
`ι`: the finite-block mixture identity the de Finetti common ending consumes. -/
theorem bind_probabilityMeasure_pi_const_pi {α : Type*} [MeasurableSpace α]
    (ν : Ω → ProbabilityMeasure α) (hν : AEMeasurable ν μ)
    (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i)) :
    (μ.bind fun ω ↦ (ProbabilityMeasure.pi fun _ : ι ↦ ν ω).toMeasure) (Set.univ.pi B)
      = ∫⁻ ω, ∏ i, (ν ω : Measure α) (B i) ∂μ :=
  bind_probabilityMeasure_pi_pi (fun _ ↦ ν) (fun _ ↦ hν) B hB

/-- The mixture's finite-dimensional rectangle probabilities are the mixed moments of the
evaluation maps: pushing `π.bind (P ↦ P^{⊗ℕ})` to its first `n` coordinates and evaluating on a
rectangle `∏ i, B i` gives `∫⁻ P, ∏ i, P (B i) ∂π`. -/
theorem map_prefixProj_bind_infinitePi_pi {α : Type*} [MeasurableSpace α]
    (π : Measure (ProbabilityMeasure α)) {n : ℕ} (B : Fin n → Set α)
    (hB : ∀ i, MeasurableSet (B i)) :
    ((π.bind fun P ↦ Measure.infinitePi fun _ : ℕ ↦ (P : Measure α)).map
        (fun x : ℕ → α ↦ fun i : Fin n ↦ x i)) (Set.univ.pi B)
      = ∫⁻ P, ∏ i, (P : Measure α) (B i) ∂π := by
  have hproj : Measurable (fun x : ℕ → α ↦ fun i : Fin n ↦ x i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hmeas : AEMeasurable (fun P : ProbabilityMeasure α ↦
      (Measure.infinitePi fun _ : ℕ ↦ (P : Measure α)).map
        fun x : ℕ → α ↦ fun i : Fin n ↦ x i) π :=
    ((Measure.measurable_map _ hproj).comp measurable_infinitePi_const).aemeasurable
  rw [Measure.map_bind measurable_infinitePi_const.aemeasurable hproj.aemeasurable,
    Measure.bind_apply (MeasurableSet.univ_pi hB) hmeas]
  refine lintegral_congr fun P ↦ ?_
  rw [map_prefixProj_infinitePi_const, Measure.pi_pi]

end MeasureTheory

end TauCeti

namespace ProbabilityTheory.Kernel

variable {α ι : Type*} [MeasurableSpace α] [Countable ι] {β : ι → Type*}
  [∀ i, MeasurableSpace (β i)]

/-- The product of a countable family of kernels, sending `a` to the product measure `⊗ᵢ κ i a`. As
for `MeasureTheory.Measure.infinitePi`, this is `0` at the points `a` where some `κ i a` is not a
probability measure. -/
def infinitePi (κ : ∀ i, Kernel α (β i)) : Kernel α (∀ i, β i) where
  toFun a := Measure.infinitePi fun i ↦ κ i a
  measurable' := TauCeti.MeasureTheory.measurable_infinitePi_of_measurable fun i ↦ (κ i).measurable

/-- The value of the product kernel at `a` is the product of the measures `κ i a`. -/
@[simp]
theorem infinitePi_apply (κ : ∀ i, Kernel α (β i)) (a : α) :
    infinitePi κ a = Measure.infinitePi fun i ↦ κ i a := (rfl)

/-- The product of the image kernels is the image of the product kernel under the coordinatewise
map. The values `κ i a` need not be probability measures. No measurability is assumed, because both
sides are zero if some `f i` is not measurable. -/
theorem infinitePi_map {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)] (κ : ∀ i, Kernel α (β i))
    (f : ∀ i, β i → γ i) :
    infinitePi (fun i ↦ (κ i).map (f i)) = (infinitePi κ).map fun x i ↦ f i (x i) := by
  classical
  ext1 a
  rw [infinitePi_apply]
  by_cases hf : ∀ i, Measurable (f i)
  · rw [map_apply _ (by fun_prop), infinitePi_apply,
      TauCeti.MeasureTheory.Measure.infinitePi_map_pi' _ hf]
    simp only [map_apply _ (hf _)]
  obtain ⟨i, hi⟩ := not_forall.1 hf
  rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦ (h i).ne_zero _
    (by rw [map_of_not_measurable _ hi, zero_apply])]
  rcases isEmpty_or_nonempty (∀ i, β i) with _ | ⟨⟨x⟩⟩
  · rw [show infinitePi κ = 0 from ext fun _ ↦ Measure.eq_zero_of_isEmpty _, map_zero, zero_apply]
  · rw [map_of_not_measurable _ fun h ↦ hi ?_, zero_apply]
    simpa [Function.comp_def] using
      (measurable_pi_apply i).comp (h.comp (measurable_update x (a := i)))

instance (κ : ∀ i, Kernel α (β i)) : IsFiniteKernel (infinitePi κ) :=
  ⟨1, ENNReal.one_lt_top, fun a ↦ by rw [infinitePi_apply]; exact prob_le_one⟩

instance (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] : IsMarkovKernel (infinitePi κ) :=
  ⟨fun a ↦ by rw [infinitePi_apply]; infer_instance⟩

end ProbabilityTheory.Kernel
