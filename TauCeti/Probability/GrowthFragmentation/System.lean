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
import TauCeti.Probability.Kernel.Randomization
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

The field with root path `w` and the field `Y j` below the letter `j` is
`TauCeti.BranchingRandomWalk.graft w Y`.

* `ProbabilityTheory.Kernel.graftLaw S w` is the image of the product measure of the laws
  `S (daughter w j)` under `graft w`. When `S` is a Markov kernel, it is the law of `graft w Y`
  when the subtrees `Y j` are independent with laws `S (daughter w j)`; when one of these laws is
  not a probability measure, it is the zero measure, as for `MeasureTheory.Measure.infinitePi`.
* `ProbabilityTheory.Kernel.IsSystem P S` states that `S` is a Markov kernel satisfying the
  branching recursion: `S x` is the mixture of the laws `graftLaw S w` over the root path `w` of
  law `P x`.

## Main statements

* `ProbabilityTheory.Kernel.existsUnique_system`: for every Markov kernel `P` of cell laws,
  there is exactly one kernel `S` of system laws with `IsSystem P S`.
* `ProbabilityTheory.Kernel.map_eval_nil_graftLaw`,
  `ProbabilityTheory.Kernel.map_subtrees_graftLaw`: the image of `graftLaw S w` under the root
  path is the Dirac mass at `w` when `S` is a Markov kernel, and its image under the subtrees is the
  product of the laws `S (daughter w j)`.
* `ProbabilityTheory.Kernel.isSystem_iff`: the branching recursion as the identity of measures
  `S x = (P x).bind (graftLaw S)`.
* `ProbabilityTheory.Kernel.IsSystem.map_eval_nil`: under `S x` the root path has law `P x`.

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

namespace ProbabilityTheory.Kernel

open TauCeti (Cadlag)
open TauCeti.BranchingRandomWalk (Address graft graft_mem_pi_iff measurable_graft)
open TauCeti.GrowthFragmentation (daughter measurable_daughter)

/-- The image under `graft w` of the product of the measures `S (daughter w j)`. When `S` is a
Markov kernel, this is the law of the grafted field `graft w Y` when the subtrees `Y j` are
independent with laws `S (daughter w j)`: each daughter of the root path `w` starts an independent
system from its initial size. When one of the measures `S (daughter w j)` is not a probability
measure, their product, and hence `graftLaw S w`, is the zero measure, as for
`MeasureTheory.Measure.infinitePi`. -/
noncomputable def graftLaw (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) (w : Cadlag ℝ) :
    Measure (Address → Cadlag ℝ) :=
  (Measure.infinitePi fun j ↦ S (daughter w j)).map (graft w)

theorem graftLaw_def (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) (w : Cadlag ℝ) :
    graftLaw S w = (Measure.infinitePi fun j ↦ S (daughter w j)).map (graft w) := (rfl)

/-- The measure of a measurable set under `graftLaw S w` is the product measure of its preimage
under `graft w`; when `S` is a Markov kernel, this is the probability that the grafted field lies
in the set. -/
theorem graftLaw_apply (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) (w : Cadlag ℝ)
    {B : Set (Address → Cadlag ℝ)} (hB : MeasurableSet B) :
    graftLaw S w B = Measure.infinitePi (fun j ↦ S (daughter w j)) (graft w ⁻¹' B) :=
  Measure.map_apply (measurable_graft.comp measurable_prodMk_left) hB

/-- When every system law is a probability measure, so is the law of a grafted field. -/
instance (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) [IsMarkovKernel S] (w : Cadlag ℝ) :
    IsProbabilityMeasure (graftLaw S w) := by
  unfold graftLaw
  infer_instance

/-- The root value of the grafted field is the root path. -/
@[simp]
theorem map_eval_nil_graftLaw (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) [IsMarkovKernel S]
    (w : Cadlag ℝ) :
    (graftLaw S w).map (fun X : Address → Cadlag ℝ ↦ X []) = Measure.dirac w := by
  have hw : Measurable (graft w) := measurable_graft.comp measurable_prodMk_left
  rw [graftLaw_def, Measure.map_map (measurable_pi_apply _) hw]
  simp [Function.comp_def]

/-- The image of `graftLaw S w` under the subtrees below the letters is the product of the measures
`S (daughter w j)`. When `S` is a Markov kernel, the subtrees are thus independent, with laws
`S (daughter w j)`. When one of these measures is not a probability measure, both sides are the
zero measure. -/
@[simp]
theorem map_subtrees_graftLaw (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) (w : Cadlag ℝ) :
    (graftLaw S w).map (fun X j u ↦ X (j :: u)) =
      Measure.infinitePi fun j ↦ S (daughter w j) := by
  have hw : Measurable (graft w) := measurable_graft.comp measurable_prodMk_left
  rw [graftLaw_def, Measure.map_map (by fun_prop) hw]
  simp [Function.comp_def]

/-- The law of the grafted field depends measurably on the root path. -/
@[fun_prop]
theorem measurable_graftLaw (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) : Measurable (graftLaw S) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have h := Kernel.measurable_kernel_prodMk_left
    (κ := Kernel.infinitePi fun j ↦ S.comap (fun w ↦ daughter w j)
      ((measurable_pi_apply j).comp measurable_daughter)) (measurable_graft hB)
  simpa only [graftLaw_apply S _ hB, Kernel.infinitePi_apply, Kernel.comap_apply,
    preimage_preimage] using h

/-! ### The branching recursion -/

/-- `S` is a **system law** of a growth-fragmentation with cell laws `P`: it is a Markov kernel
satisfying the **branching recursion**, that is, for every initial size `x`, the law `S x` is the
mixture over the root path `w`, of law `P x`, of the laws `graftLaw S w` under which the daughters
of `w` start independent systems from their initial sizes. The recursion alone does not force the
laws to be probability measures: the zero kernel satisfies it. -/
structure IsSystem (P : Kernel ℝ≥0 (Cadlag ℝ)) (S : Kernel ℝ≥0 (Address → Cadlag ℝ)) : Prop where
  /-- Every system law is a probability measure. -/
  isMarkovKernel : IsMarkovKernel S
  /-- The probability of a measurable set of fields is the mean over the root path of its
  probability for the grafted field. -/
  apply_eq : ∀ x B, MeasurableSet B → S x B = ∫⁻ w, graftLaw S w B ∂P x

variable {P : Kernel ℝ≥0 (Cadlag ℝ)} {S S' : Kernel ℝ≥0 (Address → Cadlag ℝ)}

/-- System laws are the Markov kernels satisfying the branching recursion as an identity of
measures: `S x` is the mixture of the laws `graftLaw S w` over the root path `w` of law `P x`. -/
theorem isSystem_iff :
    IsSystem P S ↔ IsMarkovKernel S ∧ ∀ x, S x = (P x).bind (graftLaw S) := by
  refine ⟨fun h ↦ ⟨h.isMarkovKernel, fun x ↦ ?_⟩, fun ⟨hS, h⟩ ↦ ⟨hS, fun x B hB ↦ ?_⟩⟩
  · ext B hB
    rw [h.apply_eq x B hB, Measure.bind_apply hB (measurable_graftLaw S).aemeasurable]
  · rw [h x, Measure.bind_apply hB (measurable_graftLaw S).aemeasurable]

/-- Under a system law, the root path has the law of a single cell. -/
theorem IsSystem.map_eval_nil (hS : IsSystem P S) (x : ℝ≥0) :
    (S x).map (fun X : Address → Cadlag ℝ ↦ X []) = P x := by
  have := hS.isMarkovKernel
  rw [(isSystem_iff.1 hS).2 x, Measure.map_bind (measurable_graftLaw S).aemeasurable
    (measurable_pi_apply _).aemeasurable]
  simp_rw [map_eval_nil_graftLaw]
  exact Measure.bind_dirac

/-- Two system laws give the same probability to every box of paths over addresses of length less
than `n`. -/
private theorem IsSystem.apply_pi_eq (hS : IsSystem P S) (hS' : IsSystem P S') (n : ℕ) :
    ∀ (x : ℝ≥0) (s : Set Address) (t : Address → Set (Cadlag ℝ)), (∀ u ∈ s, u.length < n) →
      (∀ u, MeasurableSet (t u)) → S x (s.pi t) = S' x (s.pi t) := by
  have := hS.isMarkovKernel
  have := hS'.isMarkovKernel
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

/-- The system law of given cell laws is unique. -/
theorem IsSystem.unique (hS : IsSystem P S) (hS' : IsSystem P S') : S = S' := by
  have := hS.isMarkovKernel
  have := hS'.isMarkovKernel
  ext x : 1
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      fun _ ↦ by simp) ?_ (by simp)
  rintro _ ⟨F, t, ht, rfl⟩
  exact hS.apply_pi_eq hS' (F.sup List.length + 1) x _ _
    (fun u hu ↦ Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hu)) fun u ↦ ht u (mem_univ u)

end ProbabilityTheory.Kernel

namespace TauCeti.GrowthFragmentation

open BranchingRandomWalk (Address graft graft_eval_nil_cons measurable_graft)
open ProbabilityTheory.Kernel (graftLaw graftLaw_apply IsSystem measurable_graftLaw)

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
  (Kernel.id ×ₖ
    Kernel.const ℝ≥0 (Measure.infinitePi fun _ : Address ↦ (volume : Measure unitInterval))).map
      fun p ↦ field f p.1 p.2

private theorem isMarkovKernel_fieldKernel {f : ℝ≥0 → unitInterval → Cadlag ℝ}
    (hf : Measurable (Function.uncurry f)) : IsMarkovKernel (fieldKernel f) :=
  Kernel.IsMarkovKernel.map _ (measurable_field hf)

private theorem fieldKernel_apply {f : ℝ≥0 → unitInterval → Cadlag ℝ}
    (hf : Measurable (Function.uncurry f)) (x : ℝ≥0) :
    fieldKernel f x = (Measure.infinitePi fun _ : Address ↦ volume).map (field f x) :=
  Kernel.map_id_prod_const_apply _ _ (measurable_field hf) x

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

/-- The laws of the field built from a representation `f` of the cell laws form a system law. -/
private theorem isSystem_fieldKernel {f : ℝ≥0 → unitInterval → Cadlag ℝ}
    (hf : Measurable (Function.uncurry f)) (hfP : ∀ x, volume.map (f x) = P x) :
    IsSystem P (fieldKernel f) := by
  refine ⟨isMarkovKernel_fieldKernel hf, fun x B hB ↦ ?_⟩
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
  rw [fieldKernel_apply hf, Measure.map_apply hFx hB, hcomp,
    preimage_comp, ← Measure.map_apply hsplit (hΨ hB),
    TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_sigma_of_injective
      (fun _ : Address ↦ (volume : Measure unitInterval))
      (f := fun p : (Σ _ : ℕ, Address) ↦ p.1 :: p.2)
      (fun p q h ↦ by obtain ⟨j, u⟩ := p; obtain ⟨k, v⟩ := q; cases h; rfl) (by simp),
    Measure.prod_apply (hΨ hB)]
  -- The section of `Ψ ⁻¹' B` at the root variable `a` is the set of the previous lemma.
  refine (lintegral_congr fun a ↦ infinitePi_preimage_field hf (f x a) hB).trans ?_
  have hG : Measurable fun w ↦ graftLaw (fieldKernel f) w B :=
    (Measure.measurable_coe hB).comp (measurable_graftLaw _)
  rw [← lintegral_map hG hfx, hfP]

end TauCeti.GrowthFragmentation

namespace ProbabilityTheory.Kernel

open TauCeti (Cadlag)
open TauCeti.BranchingRandomWalk (Address)
open TauCeti.GrowthFragmentation (fieldKernel isSystem_fieldKernel)

/-- Every Markov kernel of cell laws has a system law. -/
theorem exists_isSystem (P : Kernel ℝ≥0 (Cadlag ℝ)) [IsMarkovKernel P] :
    ∃ S : Kernel ℝ≥0 (Address → Cadlag ℝ), IsSystem P S := by
  have : Nonempty (Cadlag ℝ) := ⟨TauCeti.Cadlag.const 0⟩
  obtain ⟨f, hf, hfP⟩ := P.exists_measurable_map_eq_unitInterval
  exact ⟨fieldKernel f, isSystem_fieldKernel hf hfP⟩

/-- **The system law of a growth-fragmentation.** For every Markov kernel `P` of cell laws there
is exactly one kernel `S` of laws of the whole genealogy with
`ProbabilityTheory.Kernel.IsSystem P S`. -/
theorem existsUnique_system (P : Kernel ℝ≥0 (Cadlag ℝ)) [IsMarkovKernel P] :
    ∃! S : Kernel ℝ≥0 (Address → Cadlag ℝ), IsSystem P S := by
  obtain ⟨S, hS⟩ := exists_isSystem P
  exact ⟨S, hS, fun _ hS' ↦ hS'.unique hS⟩

end ProbabilityTheory.Kernel
