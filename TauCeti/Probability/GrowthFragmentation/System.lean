/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.BranchingRandomWalk.Basic
public import TauCeti.Probability.GrowthFragmentation.Births

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Representation
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.Process.SkorokhodSpace.Complete

/-!
# The system law of a growth-fragmentation

A growth-fragmentation is built from a family `P` of laws of cells, indexed by the initial size:
the root cell has law `P x`, and given its whole path `w`, the daughters of `w`, with initial sizes
`daughter w j`, start independent copies of the whole system. We record the path in age of every
cell at its Ulam–Harris address `u : List ℕ`, child `j` of `u` being `u ++ [j]`, so that a
realisation is a field `Address → Cadlag ℝ`. Every address carries a path, including the addresses
of daughters that are never born, whose initial size `0` makes them start a fresh system from `0`.

* `TauCeti.GrowthFragmentation.graft w Y` is the field with root path `w` and the field `Y j` below
  the letter `j`. Every field is uniquely of this form
  (`TauCeti.GrowthFragmentation.graft_eval_nil_cons`, `TauCeti.GrowthFragmentation.graft_inj`).
* `TauCeti.GrowthFragmentation.graftLaw S w` is the law of `graft w Y` when the subtrees `Y j` are
  independent with laws `S (daughter w j)`.
* `TauCeti.GrowthFragmentation.IsSystem P S` states the branching recursion: `S x` is the mixture
  of the laws `graftLaw S w` over the root path `w` of law `P x`.

## Main statements

* `TauCeti.GrowthFragmentation.existsUnique_system`: for every Markov kernel `P` of cell laws,
  there is exactly one Markov kernel `S` of system laws satisfying the branching recursion.
* `TauCeti.GrowthFragmentation.IsSystem.map_eval_nil`: under `S x` the root path has law `P x`.

## Implementation notes

For existence, we represent `P` by a jointly measurable map `f x : I → Cadlag ℝ` of a uniform
variable on the unit interval (`ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`),
take one independent uniform variable `U u` per address, and define the path at `u` by recursion
on the word `u`: the root path is `f x (U [])`, and the subtree below the letter `j` is built in the
same way from the initial size `daughter (f x (U [])) j` and the uniform variables `U (j :: ·)`.
Splitting the uniform field into its root coordinate and these subfields gives the recursion.
For uniqueness, the recursion determines the probability of every finite box of paths by induction
on the length of the longest address involved, and finite boxes determine laws on the product
σ-algebra.

No property of the cell laws beyond being a Markov kernel is needed: the absorption and limiting
behaviour of cells of a growth-fragmentation play no role in the construction.

## References

* J. Bertoin, T. Budd, N. Curien and I. Kortchemski, *Martingales in self-similar
  growth-fragmentations and their connections with random planar maps*, Probab. Theory Related
  Fields 172 (2018), 663–724, §2.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.GrowthFragmentation

open BranchingRandomWalk (Address)

/-! ### Grafting subtrees -/

/-- The field with root value `w` and the field `Y j` below the letter `j`: the value at the address
`j :: u` is the value of `Y j` at `u`. For a growth-fragmentation the values are the paths of the
cells; the operation makes sense for fields with values in any type. -/
def graft {α : Type*} (w : α) (Y : ℕ → Address → α) : Address → α
  | [] => w
  | j :: u => Y j u

section Graft

variable {α : Type*}

/-- The value of a grafted field at the root is the root value. -/
@[simp] theorem graft_nil (w : α) (Y : ℕ → Address → α) : graft w Y [] = w := (rfl)

/-- The value of a grafted field at `j :: u` is the value of the subtree `Y j` at `u`. -/
@[simp] theorem graft_cons (w : α) (Y : ℕ → Address → α) (j : ℕ) (u : Address) :
    graft w Y (j :: u) = Y j u := (rfl)

/-- Every field is the graft of its subtrees below the letters onto its root value. -/
@[simp] theorem graft_eval_nil_cons (X : Address → α) :
    graft (X []) (fun j u ↦ X (j :: u)) = X := by
  funext u
  cases u <;> simp

/-- A grafted field determines its root value and its subtrees. -/
@[simp] theorem graft_inj {w w' : α} {Y Y' : ℕ → Address → α} :
    graft w Y = graft w' Y' ↔ w = w' ∧ Y = Y' := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun h [], ?_⟩, fun ⟨hw, hY⟩ ↦ by rw [hw, hY]⟩
  funext j u
  simpa using congrFun h (j :: u)

/-- Grafting is jointly measurable in the root value and the subtrees. -/
@[fun_prop]
theorem measurable_graft [MeasurableSpace α] :
    Measurable fun p : α × (ℕ → Address → α) ↦ graft p.1 p.2 := by
  refine measurable_pi_iff.2 fun u ↦ ?_
  cases u with
  | nil => exact measurable_fst
  | cons j u => exact (measurable_pi_apply u).comp ((measurable_pi_apply j).comp measurable_snd)

/-- A grafted field lies in a box exactly when its root value lies in the side at the root, if the
root is constrained, and each subtree lies in the box of its constraints. -/
theorem graft_mem_pi_iff {w : α} {Y : ℕ → Address → α} {s : Set Address} {t : Address → Set α} :
    graft w Y ∈ s.pi t ↔
      ([] ∈ s → w ∈ t []) ∧ ∀ j, Y j ∈ {u | j :: u ∈ s}.pi fun u ↦ t (j :: u) := by
  refine ⟨fun h ↦ ⟨h [], fun j u hu ↦ h (j :: u) hu⟩, fun h u hu ↦ ?_⟩
  cases u with
  | nil => exact h.1 hu
  | cons j u => exact h.2 j u hu

end Graft

/-- The law of the grafted field `graft w Y` when the subtrees `Y j` are independent with laws
`S (daughter w j)`: each daughter of the root path `w` starts an independent system from its
initial size. -/
noncomputable def graftLaw (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) (w : Cadlag ℝ) :
    Measure (Address → Cadlag ℝ) :=
  (Measure.infinitePi fun j ↦ S (daughter w j)).map (graft w)

theorem graftLaw_def (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) (w : Cadlag ℝ) :
    graftLaw S w = (Measure.infinitePi fun j ↦ S (daughter w j)).map (graft w) := (rfl)

/-- The probability that a grafted field lies in a measurable set. -/
theorem graftLaw_apply (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) (w : Cadlag ℝ)
    {B : Set (Address → Cadlag ℝ)} (hB : MeasurableSet B) :
    graftLaw S w B = Measure.infinitePi (fun j ↦ S (daughter w j)) (graft w ⁻¹' B) :=
  Measure.map_apply (measurable_graft.comp measurable_prodMk_left) hB

/-- When every system law is a probability measure, so is the law of a grafted field. -/
instance (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) [IsMarkovKernel S] (w : Cadlag ℝ) :
    IsProbabilityMeasure (graftLaw S w) := by
  unfold graftLaw
  infer_instance

/-- The product of the system laws of the daughters depends measurably on the root path. Where some
`S (daughter w j)` is not a probability measure, the product is `0`. -/
private theorem measurable_infinitePi_daughter (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) :
    Measurable fun w ↦ Measure.infinitePi fun j ↦ S (daughter w j) := by
  have hd (j : ℕ) : Measurable fun w ↦ S (daughter w j) :=
    S.measurable.comp ((measurable_pi_apply j).comp measurable_daughter)
  have hs : MeasurableSet {w | ∀ j, IsProbabilityMeasure (S (daughter w j))} := by
    simp_rw [isProbabilityMeasure_iff, ofPred_forall]
    exact .iInter fun j ↦
      (Measure.measurable_coe .univ).comp (hd j) (measurableSet_singleton 1)
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · exact TauCeti.MeasureTheory.measurable_infinitePi.comp
      (f := fun (w : {w | ∀ j, IsProbabilityMeasure (S (daughter w j))}) j ↦
        (⟨S (daughter w.val j), w.property j⟩ : ProbabilityMeasure _)) <|
      Measurable.of_eval fun j ↦ ((hd j).comp measurable_subtypeVal).subtype_mk
  · convert measurable_const (a := (0 : Measure (ℕ → Address → Cadlag ℝ))) using 1
    exact funext fun w ↦
      TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure w.property

/-- The kernel sending a root path to the law of the independent subtrees below it. -/
private noncomputable def subtreesKernel (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) :
    Kernel (Cadlag ℝ) (ℕ → Address → Cadlag ℝ) where
  toFun w := Measure.infinitePi fun j ↦ S (daughter w j)
  measurable' := measurable_infinitePi_daughter S

private theorem subtreesKernel_apply (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) (w : Cadlag ℝ) :
    subtreesKernel S w = Measure.infinitePi fun j ↦ S (daughter w j) := rfl

private theorem isFiniteKernel_subtreesKernel (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) :
    IsFiniteKernel (subtreesKernel S) := by
  refine ⟨1, ENNReal.one_lt_top, fun w ↦ ?_⟩
  rw [subtreesKernel_apply]
  by_cases h : ∀ j, IsProbabilityMeasure (S (daughter w j))
  · exact prob_le_one
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure h]

/-- The probability that the grafted field lies in a given measurable set is a measurable function
of the root path. -/
theorem measurable_graftLaw_apply (S : Kernel ℝ≥0 (Address → Cadlag ℝ))
    {B : Set (Address → Cadlag ℝ)} (hB : MeasurableSet B) :
    Measurable fun w ↦ graftLaw S w B := by
  have := isFiniteKernel_subtreesKernel S
  have h := Kernel.measurable_kernel_prodMk_left (κ := subtreesKernel S) (measurable_graft hB)
  simpa only [graftLaw_apply S _ hB, subtreesKernel_apply, preimage_preimage] using h

/-! ### The branching recursion -/

/-- The **branching recursion** of a growth-fragmentation with cell laws `P`: for every initial
size `x`, the system law `S x` is the mixture over the root path `w`, of law `P x`, of the laws
`graftLaw S w` under which the daughters of `w` start independent systems from their initial
sizes. -/
structure IsSystem (P : Kernel ℝ≥0 (Cadlag ℝ)) (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) : Prop where
  /-- The probability of a measurable set of fields is the mean over the root path of its
  probability for the grafted field. -/
  apply_eq : ∀ x B, MeasurableSet B → S x B = ∫⁻ w, graftLaw S w B ∂P x

variable {P : Kernel ℝ≥0 (Cadlag ℝ)} {S S' : Kernel ℝ≥0 (Address → Cadlag ℝ)}

/-- Under a system law, the root path has the law of a single cell. -/
theorem IsSystem.map_eval_nil [IsMarkovKernel S] (hS : IsSystem P S) (x : ℝ≥0) :
    (S x).map (fun X : Address → Cadlag ℝ ↦ X []) = P x := by
  ext A hA
  have hX : Measurable fun X : Address → Cadlag ℝ ↦ X [] := measurable_pi_apply _
  have hA' : MeasurableSet ((fun X : Address → Cadlag ℝ ↦ X []) ⁻¹' A) := hX hA
  rw [Measure.map_apply hX hA, hS.apply_eq x _ hA', ← lintegral_indicator_one hA]
  refine lintegral_congr fun w ↦ ?_
  rw [graftLaw_apply S w hA']
  by_cases hw : w ∈ A <;> simp [preimage, hw]

/-- Two system laws give the same probability to every box of paths over addresses of length less
than `n`. -/
private theorem IsSystem.apply_pi_eq [IsMarkovKernel S] [IsMarkovKernel S'] (hS : IsSystem P S)
    (hS' : IsSystem P S') (n : ℕ) :
    ∀ (x : ℝ≥0) (s : Set Address) (t : Address → Set (Cadlag ℝ)), (∀ u ∈ s, u.length < n) →
      (∀ u, MeasurableSet (t u)) → S x (s.pi t) = S' x (s.pi t) := by
  induction n with
  | zero =>
    intro x s t hs _
    rw [eq_empty_of_forall_notMem fun u hu ↦ (Nat.not_lt_zero _ (hs u hu)), empty_pi,
      measure_univ, measure_univ]
  | succ n ih =>
    intro x s t hs ht
    have hpi : MeasurableSet (s.pi t) := .pi s.to_countable fun u _ ↦ ht u
    rw [hS.apply_eq x _ hpi, hS'.apply_eq x _ hpi]
    refine lintegral_congr fun w ↦ ?_
    have hsides (j : ℕ) : MeasurableSet ({u | j :: u ∈ s}.pi fun u ↦ t (j :: u)) :=
      .pi (to_countable _) fun u _ ↦ ht (j :: u)
    rw [graftLaw_apply S w hpi, graftLaw_apply S' w hpi]
    by_cases h : [] ∈ s → w ∈ t []
    · have hpre : graft w ⁻¹' s.pi t = univ.pi fun j ↦ {u | j :: u ∈ s}.pi fun u ↦ t (j :: u) := by
        ext Y
        rw [mem_preimage, graft_mem_pi_iff, mem_univ_pi]
        exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h, h'⟩⟩
      rw [hpre, Measure.infinitePi_pi_univ _ fun j ↦ hsides j,
        Measure.infinitePi_pi_univ _ fun j ↦ hsides j]
      refine tprod_congr fun j ↦ ih _ _ _ (fun u hu ↦ ?_) fun u ↦ ht (j :: u)
      simpa using hs _ hu
    · have hpre : graft w ⁻¹' s.pi t = ∅ := by
        ext Y
        rw [mem_preimage, graft_mem_pi_iff]
        simp [h]
      simp [hpre]

/-- A Markov kernel of system laws satisfying the branching recursion is unique. -/
theorem IsSystem.eq [IsMarkovKernel S] [IsMarkovKernel S'] (hS : IsSystem P S)
    (hS' : IsSystem P S') : S = S' := by
  ext x : 1
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      fun _ ↦ by simp) ?_ (by simp)
  rintro _ ⟨F, t, ht, rfl⟩
  exact hS.apply_pi_eq hS' (F.sup List.length + 1) x _ _
    (fun u hu ↦ Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hu)) fun u ↦ ht u (mem_univ u)

/-! ### Existence -/

/-- The field built from a representation `f` of the cell laws by uniform variables and one
uniform variable at every address: the root path is `f x (U [])`, and the subtree below the letter
`j` is built in the same way from the initial size of daughter `j` and the uniform variables at the
addresses below `j`. -/
private noncomputable def field (f : ℝ≥0 → unitInterval → Cadlag ℝ) :
    ℝ≥0 → (Address → unitInterval) → Address → Cadlag ℝ
  | x, U, [] => f x (U [])
  | x, U, j :: u => field f (daughter (f x (U [])) j) (fun v ↦ U (j :: v)) u

private theorem field_eq_graft (f : ℝ≥0 → unitInterval → Cadlag ℝ) (x : ℝ≥0)
    (U : Address → unitInterval) :
    field f x U = graft (f x (U []))
      (fun j ↦ field f (daughter (f x (U [])) j) fun v ↦ U (j :: v)) :=
  -- The root path and the subtrees of `field f x U` are given by the equations defining `field`.
  (graft_eval_nil_cons (field f x U)).symm

private theorem measurable_field {f : ℝ≥0 → unitInterval → Cadlag ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ≥0 × (Address → unitInterval) ↦ field f p.1 p.2 := by
  refine measurable_pi_iff.2 fun u ↦ ?_
  induction u with
  | nil => exact hf.comp (measurable_fst.prodMk ((measurable_pi_apply []).comp measurable_snd))
  | cons j u ih =>
    have hroot : Measurable fun p : ℝ≥0 × (Address → unitInterval) ↦ f p.1 (p.2 []) :=
      hf.comp (measurable_fst.prodMk ((measurable_pi_apply []).comp measurable_snd))
    exact ih.comp ((((measurable_pi_apply j).comp measurable_daughter).comp hroot).prodMk
      (Measurable.of_eval fun v ↦ (measurable_pi_apply (j :: v)).comp measurable_snd))

/-- The law of the field built from `f` and independent uniform variables at all addresses. -/
private noncomputable def fieldKernel (f : ℝ≥0 → unitInterval → Cadlag ℝ) :
    Kernel ℝ≥0 (Address → Cadlag ℝ) :=
  (Kernel.deterministic id measurable_id ×ₖ
    Kernel.const ℝ≥0 (Measure.infinitePi fun _ : Address ↦ (volume : Measure unitInterval))).map
      fun p ↦ field f p.1 p.2

private theorem isMarkovKernel_fieldKernel {f : ℝ≥0 → unitInterval → Cadlag ℝ}
    (hf : Measurable (Function.uncurry f)) : IsMarkovKernel (fieldKernel f) :=
  Kernel.IsMarkovKernel.map _ (measurable_field hf)

private theorem fieldKernel_apply {f : ℝ≥0 → unitInterval → Cadlag ℝ}
    (hf : Measurable (Function.uncurry f)) (x : ℝ≥0) :
    fieldKernel f x = (Measure.infinitePi fun _ : Address ↦ volume).map (field f x) := by
  rw [fieldKernel, Kernel.map_apply _ (measurable_field hf), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_field hf) measurable_prodMk_left]
  rfl

/-- Given the uniform variable at the root, the fields below the letters are independent with
laws `fieldKernel f (daughter w j)`, where `w` is the root path. -/
private theorem infinitePi_preimage_field {f : ℝ≥0 → unitInterval → Cadlag ℝ}
    (hf : Measurable (Function.uncurry f)) (y : Cadlag ℝ) {B : Set (Address → Cadlag ℝ)}
    (hB : MeasurableSet B) :
    Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi fun _ : Address ↦ volume)
        {V | graft y (fun j ↦ field f (daughter y j) (V j)) ∈ B} =
      graftLaw (fieldKernel f) y B := by
  have hFx (z : ℝ≥0) : Measurable (field f z) := (measurable_field hf).comp measurable_prodMk_left
  have hsub : Measurable fun V : ℕ → Address → unitInterval ↦
      fun j ↦ field f (daughter y j) (V j) :=
    Measurable.of_eval fun j ↦ (hFx _).comp (measurable_pi_apply j)
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : Address ↦ volume).map
      (fun V j ↦ field f (daughter y j) (V j)) =
      Measure.infinitePi fun j ↦ fieldKernel f (daughter y j) := by
    rw [Measure.infinitePi_map_pi _ fun j ↦ hFx _]
    simp_rw [fieldKernel_apply hf]
  have hg : MeasurableSet (graft y ⁻¹' B) := measurable_graft.comp measurable_prodMk_left hB
  -- Both sides are the measure of the same set, written as a preimage on the right.
  rw [graftLaw_apply _ _ hB, ← hmap, Measure.map_apply hsub hg]
  rfl

/-- The field built from a representation `f` of the cell laws satisfies the branching
recursion. -/
private theorem isSystem_fieldKernel {f : ℝ≥0 → unitInterval → Cadlag ℝ}
    (hf : Measurable (Function.uncurry f)) (hfP : ∀ x, volume.map (f x) = P x) :
    IsSystem P (fieldKernel f) := by
  refine ⟨fun x B hB ↦ ?_⟩
  have hfx : Measurable (f x) := hf.comp measurable_prodMk_left
  have hF := measurable_field hf
  have hFx : Measurable (field f x) := hF.comp measurable_prodMk_left
  -- The field at `x` is a function of the uniform variable at the root and of the uniform fields
  -- below the letters, which are independent.
  set Ψ : unitInterval × (ℕ → Address → unitInterval) → Address → Cadlag ℝ := fun p ↦
    graft (f x p.1) fun j ↦ field f (daughter (f x p.1) j) (p.2 j)
  have hΨ : Measurable Ψ := by
    refine measurable_graft.comp (hfx.comp measurable_fst |>.prodMk ?_)
    refine Measurable.of_eval fun j ↦
      hF.comp (f := fun p : unitInterval × (ℕ → Address → unitInterval) ↦
        (daughter (f x p.1) j, p.2 j)) ?_
    exact (((measurable_pi_apply j).comp measurable_daughter).comp (hfx.comp measurable_fst))
      |>.prodMk ((measurable_pi_apply j).comp measurable_snd)
  have hsplit : Measurable fun U : Address → unitInterval ↦ (U [], fun j v ↦ U (j :: v)) :=
    (measurable_pi_apply []).prodMk (Measurable.of_eval fun j ↦
      Measurable.of_eval fun v ↦ measurable_pi_apply (j :: v))
  have hcomp : field f x = Ψ ∘ fun U ↦ (U [], fun j v ↦ U (j :: v)) :=
    funext fun U ↦ field_eq_graft f x U
  have := isMarkovKernel_fieldKernel hf
  rw [fieldKernel_apply hf, Measure.map_apply hFx hB, hcomp,
    preimage_comp, ← Measure.map_apply hsplit (hΨ hB),
    TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_sigma_of_injective
      (fun _ : Address ↦ (volume : Measure unitInterval))
      (f := fun p : (Σ _ : ℕ, Address) ↦ p.1 :: p.2)
      (fun p q h ↦ by obtain ⟨j, u⟩ := p; obtain ⟨k, v⟩ := q; cases h; rfl) (by simp),
    Measure.prod_apply (hΨ hB)]
  -- The section of `Ψ ⁻¹' B` at the root variable `a` is the set of the previous lemma.
  refine (lintegral_congr fun a ↦ infinitePi_preimage_field hf (f x a) hB).trans ?_
  rw [← lintegral_map (measurable_graftLaw_apply _ hB) hfx, hfP]

/-- For every Markov kernel of cell laws there is a Markov kernel of system laws satisfying the
branching recursion. -/
theorem exists_isSystem (P : Kernel ℝ≥0 (Cadlag ℝ)) [IsMarkovKernel P] :
    ∃ S : Kernel ℝ≥0 (Address → Cadlag ℝ), IsMarkovKernel S ∧ IsSystem P S := by
  have : Nonempty (Cadlag ℝ) := ⟨Cadlag.const 0⟩
  obtain ⟨f, hf, hfP⟩ := P.exists_measurable_map_eq_unitInterval
  exact ⟨fieldKernel f, isMarkovKernel_fieldKernel hf, isSystem_fieldKernel hf hfP⟩

/-- **The system law of a growth-fragmentation.** For every Markov kernel `P` of cell laws there
is exactly one Markov kernel `S` of laws of the whole genealogy satisfying the branching recursion
`TauCeti.GrowthFragmentation.IsSystem`. -/
theorem existsUnique_system (P : Kernel ℝ≥0 (Cadlag ℝ)) [IsMarkovKernel P] :
    ∃! S : Kernel ℝ≥0 (Address → Cadlag ℝ), IsMarkovKernel S ∧ IsSystem P S := by
  obtain ⟨S, hS, hSP⟩ := exists_isSystem P
  exact ⟨S, ⟨hS, hSP⟩, fun S' ⟨_, hS'⟩ ↦ hS'.eq hSP⟩

end TauCeti.GrowthFragmentation
