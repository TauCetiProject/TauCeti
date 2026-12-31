/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.EnergyFiltration
public import TauCeti.Topology.Algebra.Nonarchimedean.EnergyFiltration
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.SubmodulesBasis
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Energy completion of tensor words

We complete the direct sum of tensor powers, including the empty word, for the filtration
by total energy of the letters. Every completed element agrees with a finite sum of words
modulo any prescribed cutoff. In particular, infinite length support at bounded energy is
excluded. The tensor powers themselves need not be complete or separated.

The following constructions use the total energy bounds of
`TauCeti.TensorWords.energyFiltration` and the finite insertion operators
`TauCeti.TensorWords.insertions`.

* `LinearMap.energyLift` extends a semilinear map with uniform cutoff control to a complete
  Hausdorff target. `LinearMap.energyMap` extends word maps and preserves cutoff estimates.
* `hasSum_lengthProjection` and `finite_lengthProjection_notMem` describe the decomposition
  of completed words by length. `lengthProjection_energyMap` computes projections after
  extending a map that shifts word lengths by a fixed amount.
* For an exhaustive letter filtration and `a` of energy at least `ε > 0`, `insertionSeries`
  inserts arbitrarily many copies of `a`. The tail from `T` insertions onwards raises energy
  by at least `T ε`. The resulting `insertionEquiv` has inverse given by insertion of `-a`,
  as needed to conjugate bar differentials. `lengthProjection_insertionSeries` computes
  each output length by a finite sum.

The energy convention and positive insertions follow K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono,
*Lagrangian intersection Floer theory: anomaly and obstruction, Part I*, Sections 3.2 and 3.6.

The series construction adapts `TauCeti.CurvedAInfinityAlgebra.filteredTwistTaylor` and the
convergence and truncation proofs in
[FilteredTwist.lean][twist] to completed tensor words as both inputs and outputs.

[twist]: https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/Algebra/Homology/AInfinity/Curved/FilteredTwist.lean#L224-L274
-/

public section

noncomputable section

open Filter Set Topology UniformSpace

namespace TauCeti.TensorWords

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section Uniformity

variable (R) (F : ℝ → Submodule R M)

-- The discrete scalar topology imposes no extra conditions on the filtration.
private theorem energyBasis :
    let _ : TopologicalSpace R := ⊥
    SubmodulesBasis (energyFiltration R F) := by
  let _ : TopologicalSpace R := ⊥
  let _ : DiscreteTopology R := ⟨rfl⟩
  exact ⟨fun c d ↦ ⟨max c d, le_inf (energyFiltration_antitone (le_max_left c d))
    (energyFiltration_antitone (le_max_right c d))⟩, fun x c ↦ by simp [nhds_discrete]⟩

/-- The additive uniformity in which two finite sums of tensor words are close when their
difference has high total energy. -/
@[instance_reducible]
def energyUniformSpace : UniformSpace (TensorWords R M) :=
  let _ : TopologicalSpace R := ⊥
  let _ := (energyBasis R F).topology
  let _ := (energyBasis R F).toModuleFilterBasis.toAddGroupFilterBasis.isTopologicalAddGroup
  IsTopologicalAddGroup.rightUniformSpace _

instance : @IsUniformAddGroup (TensorWords R M) (energyUniformSpace R F) _ := by
  let _ : TopologicalSpace R := ⊥
  let _ := (energyBasis R F).topology
  let _ := (energyBasis R F).toModuleFilterBasis.toAddGroupFilterBasis.isTopologicalAddGroup
  exact isUniformAddGroup_of_addCommGroup

/-- Energy cutoffs give a neighbourhood basis at zero on the algebraic direct sum. -/
theorem hasBasis_nhds_zero_energyUniformSpace :
    let _ := energyUniformSpace R F
    (𝓝 (0 : TensorWords R M)).HasBasis (fun _ : ℝ ↦ True)
      fun c ↦ (energyFiltration R F c : Set _) := by
  let _ : TopologicalSpace R := ⊥
  exact (energyBasis R F).hasBasis_nhds_zero

instance : @UniformContinuousConstSMul R (TensorWords R M) (energyUniformSpace R F) _ := by
  let _ := energyUniformSpace R F
  let _ : TopologicalSpace R := ⊥
  let _ : DiscreteTopology R := ⟨rfl⟩
  have : ContinuousSMul R (TensorWords R M) := (energyBasis R F).toModuleFilterBasis.continuousSMul
  exact uniformContinuousConstSMul_of_continuousConstSMul R (TensorWords R M)

/-- The separated energy completion of the direct sum of all tensor powers. -/
abbrev EnergyCompletion := @Completion (TensorWords R M) (energyUniformSpace R F)

/-- The canonical linear map from finite words into their energy completion. -/
def toEnergyCompletion : TensorWords R M →ₗ[R] EnergyCompletion R F :=
  let _ := energyUniformSpace R F
  Completion.toComplL.toLinearMap

/-- The canonical linear map acts by Mathlib's completion coercion for the energy uniformity. -/
theorem toEnergyCompletion_apply (w : TensorWords R M) :
    let _ := energyUniformSpace R F
    toEnergyCompletion R F w = (w : Completion (TensorWords R M)) := by
  let _ := energyUniformSpace R F
  rw [toEnergyCompletion, ContinuousLinearMap.coe_coe, Completion.coe_toComplL]

/-- The uniformity on finite words is induced by the canonical map to the completion. -/
theorem isUniformInducing_toEnergyCompletion :
    let _ := energyUniformSpace R F
    IsUniformInducing (toEnergyCompletion R F) := by
  let _ := energyUniformSpace R F
  rw [funext (toEnergyCompletion_apply R F)]
  exact Completion.isUniformInducing_coe _

/-- Finite sums of words are dense in the energy completion. -/
theorem denseRange_toEnergyCompletion : DenseRange (toEnergyCompletion R F) := by
  let _ := energyUniformSpace R F
  rw [funext (toEnergyCompletion_apply R F)]
  exact Completion.denseRange_coe

/-- The completed filtration at a real cutoff. -/
def completedFiltration (c : ℝ) : Submodule R (EnergyCompletion R F) :=
  ((energyFiltration R F c).map (toEnergyCompletion R F)).topologicalClosure

theorem mem_completedFiltration_iff {c : ℝ} {x : EnergyCompletion R F} :
    x ∈ completedFiltration R F c ↔
      x ∈ closure (toEnergyCompletion R F '' (energyFiltration R F c : Set _)) := by
  rw [← SetLike.mem_coe, completedFiltration, Submodule.topologicalClosure_coe,
    Submodule.map_coe]

/-- Completion preserves and reflects every energy bound on algebraic words. -/
@[simp]
theorem toEnergyCompletion_mem_completedFiltration_iff {c : ℝ} {w : TensorWords R M} :
    toEnergyCompletion R F w ∈ completedFiltration R F c ↔ w ∈ energyFiltration R F c := by
  let _ := energyUniformSpace R F
  have hi := (isUniformInducing_toEnergyCompletion R F).isInducing
  have hc : IsClosed (energyFiltration R F c : Set (TensorWords R M)) :=
    (energyFiltration R F c).toAddSubgroup.isClosed_of_isOpen <|
      AddSubgroup.isOpen_of_mem_nhds _ <|
        (hasBasis_nhds_zero_energyUniformSpace R F).mem_of_mem (i := c) trivial
  rw [mem_completedFiltration_iff, ← mem_preimage, ← hi.closure_eq_preimage_closure_image,
    hc.closure_eq, SetLike.mem_coe]

/-- The same energy cutoffs form a basis on the completion. -/
theorem hasBasis_nhds_zero_completedFiltration :
    (𝓝 (0 : EnergyCompletion R F)).HasBasis (fun _ : ℝ ↦ True)
      fun c ↦ (completedFiltration R F c : Set _) := by
  let _ := energyUniformSpace R F
  have hi : IsDenseInducing (toEnergyCompletion R F) :=
    ⟨(isUniformInducing_toEnergyCompletion R F).isInducing, denseRange_toEnergyCompletion R F⟩
  have h := (hasBasis_nhds_zero_energyUniformSpace R F).hasBasis_of_isDenseInducing hi
  rw [map_zero] at h
  simpa only [completedFiltration, Submodule.topologicalClosure_coe, Submodule.map_coe] using h

/-- Every energy cutoff of a completed element is represented by a finite sum of words. -/
theorem exists_sub_toEnergyCompletion_mem (x : EnergyCompletion R F) (c : ℝ) :
    ∃ w, x - toEnergyCompletion R F w ∈ completedFiltration R F c := by
  have h : ∀ᶠ y in 𝓝 x, x - y ∈ completedFiltration R F c := by
    have ht := (continuous_const.sub continuous_id : Continuous fun y ↦ x - y).tendsto x
    simp only [Pi.sub_apply, sub_self] at ht
    exact ht.eventually ((hasBasis_nhds_zero_completedFiltration R F).eventually_iff.2
      ⟨c, trivial, fun _ hy ↦ hy⟩)
  obtain ⟨_, hy, w, rfl⟩ := mem_closure_iff_nhds.1 (denseRange_toEnergyCompletion R F x) _ h
  exact ⟨w, hy⟩

end Uniformity

variable {F : ℝ → Submodule R M}

/-- The completed energy filtration is decreasing. -/
theorem completedFiltration_antitone : Antitone (completedFiltration R F) :=
  fun _ _ h ↦ Submodule.topologicalClosure_mono (Submodule.map_mono (energyFiltration_antitone h))

/-- If every letter has some energy, so does every completed word. -/
theorem isEnergyFiltration_completedFiltration (hF : ∀ x, ∃ c, x ∈ F c) :
    IsEnergyFiltration fun c ↦ (completedFiltration R F c).toAddSubgroup where
  antitone _ _ h := completedFiltration_antitone h
  hasBasis_nhds_zero := hasBasis_nhds_zero_completedFiltration R F
  exists_mem x := by
    obtain ⟨w, hw⟩ := exists_sub_toEnergyCompletion_mem R F x 0
    obtain ⟨c, hc⟩ := exists_mem_energyFiltration hF w
    have h := (toEnergyCompletion_mem_completedFiltration_iff R F).2 hc
    refine ⟨min 0 c, ?_⟩
    rw [Submodule.mem_toAddSubgroup]
    simpa only [sub_add_cancel] using
      add_mem (completedFiltration_antitone (min_le_left 0 c) hw)
        (completedFiltration_antitone (min_le_right 0 c) h)

/-- Continuous semilinear maps from the completion to a Hausdorff target agree if they agree
on all finite words. -/
theorem energyCompletion_ext {S N : Type*} [Semiring S] {σ : R →+* S}
    [AddCommMonoid N] [Module S N]
    [TopologicalSpace N] [T2Space N]
    {f g : EnergyCompletion R F →SL[σ] N}
    (h : ∀ w, f (toEnergyCompletion R F w) = g (toEnergyCompletion R F w)) : f = g :=
  DFunLike.ext' ((denseRange_toEnergyCompletion R F).equalizer f.continuous g.continuous
    (funext h))

end TauCeti.TensorWords

namespace LinearMap

open TauCeti TauCeti.TensorWords

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {F : ℝ → Submodule R M}

section Lift

variable {S : Type*} [Semiring S] {σ : R →+* S}
variable {N : Type*} [AddCommGroup N] [Module S N]
  [UniformSpace N] [IsUniformAddGroup N] [UniformContinuousConstSMul S N]
  [CompleteSpace N] [T0Space N]
  (f : TensorWords R M →ₛₗ[σ] N)
  (hf : ∀ U ∈ 𝓝 (0 : N), ∃ c, ∀ w ∈ energyFiltration R F c, f w ∈ U)

/-- Extend a semilinear map with uniform cutoff control to a complete Hausdorff target. The input
cutoff for a given neighbourhood must work simultaneously for words of every length. -/
def energyLift : EnergyCompletion R F →SL[σ] N :=
  let _ := energyUniformSpace R F
  ContinuousLinearMap.fromCompletion (⟨f, continuous_of_continuousAt_zero f <| by
    rw [ContinuousAt, map_zero]
    exact (hasBasis_nhds_zero_energyUniformSpace R F).tendsto_left_iff.2 fun U hU ↦ by
      obtain ⟨c, hc⟩ := hf U hU
      exact ⟨c, trivial, hc⟩⟩ : TensorWords R M →SL[σ] N)

@[simp]
theorem energyLift_toEnergyCompletion (w : TensorWords R M) :
    energyLift f hf (toEnergyCompletion R F w) = f w := by
  let _ := energyUniformSpace R F
  rw [energyLift, toEnergyCompletion_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    ContinuousLinearMap.coe_mk']

/-- A bound into a closed set on finite words holds throughout the completed cutoff. -/
theorem energyLift_mem {c : ℝ} {s : Set N} (hS : IsClosed s)
    (h : ∀ w ∈ energyFiltration R F c, f w ∈ s)
    {x : EnergyCompletion R F} (hx : x ∈ completedFiltration R F c) :
    energyLift f hf x ∈ s := by
  rw [mem_completedFiltration_iff] at hx
  refine closure_minimal ?_ (hS.preimage (energyLift f hf).continuous) hx
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_preimage, energyLift_toEnergyCompletion]
  exact h w hw

end Lift

section Map

variable {S : Type*} [CommRing S] {σ : R →+* S}
  {N : Type*} [AddCommGroup N] [Module S N] {G : ℝ → Submodule S N}
  (f : TensorWords R M →ₛₗ[σ] TensorWords S N)
  (hf : ∀ d, ∃ c, ∀ w ∈ energyFiltration R F c, f w ∈ energyFiltration S G d)

/-- Extend a uniformly energy-continuous map between algebraic tensor words. -/
def energyMap : EnergyCompletion R F →SL[σ] EnergyCompletion S G :=
  energyLift ((toEnergyCompletion S G).comp f) fun U hU ↦ by
    obtain ⟨d, -, hd⟩ := (hasBasis_nhds_zero_completedFiltration S G).mem_iff.1 hU
    obtain ⟨c, hc⟩ := hf d
    exact ⟨c, fun w hw ↦ hd ((toEnergyCompletion_mem_completedFiltration_iff S G).2 (hc w hw))⟩

@[simp]
theorem energyMap_toEnergyCompletion (w : TensorWords R M) :
    energyMap f hf (toEnergyCompletion R F w) = toEnergyCompletion S G (f w) := by
  simp [energyMap]

/-- The extension preserves every input/output cutoff bound, including energy shifts. -/
theorem energyMap_mem {c d : ℝ}
    (h : ∀ w ∈ energyFiltration R F c, f w ∈ energyFiltration S G d)
    {x : EnergyCompletion R F} (hx : x ∈ completedFiltration R F c) :
    energyMap f hf x ∈ completedFiltration S G d := by
  rw [← SetLike.mem_coe, energyMap]
  refine energyLift_mem _ _ ?_ (fun w hw ↦ ?_) hx
  · rw [completedFiltration]
    exact Submodule.isClosed_topologicalClosure _
  exact (toEnergyCompletion_mem_completedFiltration_iff S G).2 (h w hw)

/-- Extending the identity gives the identity on the completion. -/
@[simp]
theorem energyMap_id :
    energyMap (F := F) (G := F) LinearMap.id (fun d ↦ ⟨d, fun _ hw ↦ hw⟩) =
      ContinuousLinearMap.id R (EnergyCompletion R F) := by
  apply energyCompletion_ext
  intro w
  simp

variable {T P : Type*} [CommRing T] [AddCommGroup P] [Module T P] {H : ℝ → Submodule T P}
  {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]

/-- Completion commutes with composition, independently of the cutoff bounds used. -/
theorem energyMap_comp (g : TensorWords S N →ₛₗ[τ] TensorWords T P)
    (hg : ∀ d, ∃ c, ∀ w ∈ energyFiltration S G c, g w ∈ energyFiltration T H d) :
    (energyMap g hg).comp (energyMap f hf) = energyMap (g.comp f) (fun d ↦ by
      obtain ⟨b, hb⟩ := hg d
      obtain ⟨c, hc⟩ := hf b
      exact ⟨c, fun w hw ↦ hb _ (hc w hw)⟩) := by
  apply energyCompletion_ext
  intro w
  simp

end Map

end LinearMap

namespace TauCeti.TensorWords

open LinearMap (energyMap energyMap_mem)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {F : ℝ → Submodule R M}

section Length

variable (R) (F : ℝ → Submodule R M)

/-- The continuous projection onto the completed length-`n` part, viewed in the completion. -/
def lengthProjection (n : ℕ) : EnergyCompletion R F →L[R] EnergyCompletion R F :=
  energyMap (of R M n ∘ₗ component R M n) fun c ↦ ⟨c, fun _ ↦ of_component_mem_energyFiltration n⟩

@[simp]
theorem lengthProjection_toEnergyCompletion (n : ℕ) (w : TensorWords R M) :
    lengthProjection R F n (toEnergyCompletion R F w) =
      toEnergyCompletion R F (of R M n (component R M n w)) := by
  simp [lengthProjection]

@[simp]
theorem lengthProjection_lengthProjection (n : ℕ) (x : EnergyCompletion R F) :
    lengthProjection R F n (lengthProjection R F n x) = lengthProjection R F n x := by
  suffices (lengthProjection R F n).comp (lengthProjection R F n) = lengthProjection R F n from
    DFunLike.congr_fun this x
  apply energyCompletion_ext
  intro w
  simp

@[simp]
theorem lengthProjection_lengthProjection_of_ne {m n : ℕ} (h : m ≠ n)
    (x : EnergyCompletion R F) :
    lengthProjection R F n (lengthProjection R F m x) = 0 := by
  suffices (lengthProjection R F n).comp (lengthProjection R F m) = 0 from
    DFunLike.congr_fun this x
  apply energyCompletion_ext
  intro w
  simp [component_of_of_ne R M h]

/-- Selecting a length preserves every energy bound. -/
theorem lengthProjection_mem (n : ℕ) {c : ℝ} {x : EnergyCompletion R F}
    (hx : x ∈ completedFiltration R F c) :
    lengthProjection R F n x ∈ completedFiltration R F c :=
  energyMap_mem _ _ (fun _ ↦ of_component_mem_energyFiltration n) hx

/-- Every completed word is the unconditional sum of its length components. -/
theorem hasSum_lengthProjection (x : EnergyCompletion R F) :
    HasSum (fun n ↦ lengthProjection R F n x) x := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, ← tendsto_sub_nhds_zero_iff]
  refine (hasBasis_nhds_zero_completedFiltration R F).tendsto_right_iff.2 fun c _ ↦ ?_
  obtain ⟨w, hw⟩ := exists_sub_toEnergyCompletion_mem R F x c
  filter_upwards [eventually_ge_atTop w.support] with s hs
  have he : ∑ i ∈ s, of R M i (w i) = w := by
    rw [← Finset.sum_subset hs (fun i _ hi ↦ by rw [DFinsupp.notMem_support_iff.1 hi, map_zero])]
    simpa only [of_def, DirectSum.lof_eq_of] using DirectSum.sum_support_of w
  have hsum := (completedFiltration R F c).sum_mem
    (t := s) (fun n _ ↦ lengthProjection_mem R F n hw)
  simp only [map_sub, lengthProjection_toEnergyCompletion, component_apply,
    Finset.sum_sub_distrib, ← map_sum, he] at hsum
  simpa only [SetLike.mem_coe, sub_sub_sub_cancel_right] using sub_mem hsum hw

/-- Only finitely many lengths contribute below any fixed cutoff. -/
theorem finite_lengthProjection_notMem (x : EnergyCompletion R F) (c : ℝ) :
    {n | lengthProjection R F n x ∉ completedFiltration R F c}.Finite :=
  (hasSum_lengthProjection R F x).summable.tendsto_cofinite_zero.eventually
    ((hasBasis_nhds_zero_completedFiltration R F).mem_of_mem (i := c) trivial)

end Length

/-- If a map raises word lengths by `t`, only input length `n - t` can contribute to
output length `n` on the completion. For `n < t` there is no contribution. -/
theorem lengthProjection_energyMap {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {G : ℝ → Submodule S N} {f : TensorWords R M →ₛₗ[σ] TensorWords S N}
    {hf : ∀ d, ∃ c, ∀ w ∈ energyFiltration R F c, f w ∈ energyFiltration S G d}
    {t : ℕ} (h : ∀ {k w}, w ∈ LinearMap.range (of R M k) →
      f w ∈ LinearMap.range (of S N (k + t))) (n : ℕ) (x : EnergyCompletion R F) :
    lengthProjection S G n (f.energyMap hf x) =
      if t ≤ n then f.energyMap hf (lengthProjection R F (n - t) x) else 0 := by
  suffices (lengthProjection S G n).comp (f.energyMap hf) =
      if t ≤ n then (f.energyMap hf).comp (lengthProjection R F (n - t)) else 0 by
    split_ifs at this ⊢ <;> exact DFunLike.congr_fun this x
  apply energyCompletion_ext
  intro w
  induction w using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | of k z =>
    rw [← DirectSum.lof_eq_of R, ← of_def]
    obtain ⟨y, hy⟩ := h (k := k) (w := of R M k z) ⟨z, rfl⟩
    by_cases hk : k + t = n
    · subst n
      simp [← hy]
    rw [ContinuousLinearMap.comp_apply, LinearMap.energyMap_toEnergyCompletion,
      lengthProjection_toEnergyCompletion, ← hy, component_of_of_ne S N hk, map_zero, map_zero]
    split_ifs with ht
    · simp [component_of_of_ne R M (show k ≠ n - t by omega)]
    · simp

section Insertions

variable (hF : ∀ x, ∃ c, x ∈ F c) {a : M} {ε : ℝ} (ha : a ∈ F ε)

/-- Insert exactly `t` copies of a letter at all possible positions in a completed word.
The energy bound may have either sign for a fixed number of insertions. -/
def completedInsertions (t : ℕ) : EnergyCompletion R F →L[R] EnergyCompletion R F :=
  energyMap (insertions R a t) fun c ↦ ⟨c - t * ε, fun _ hw ↦ by
    simpa only [sub_add_cancel] using insertions_mem_energyFiltration ha t hw⟩

@[simp]
theorem completedInsertions_toEnergyCompletion (t : ℕ) (w : TensorWords R M) :
    completedInsertions ha t (toEnergyCompletion R F w) =
      toEnergyCompletion R F (insertions R a t w) := by
  simp [completedInsertions]

@[simp]
theorem completedInsertions_zero :
    completedInsertions ha 0 = ContinuousLinearMap.id R (EnergyCompletion R F) := by
  apply energyCompletion_ext
  intro w
  simp

/-- A positive number of insertions of the zero letter gives zero. -/
@[simp]
theorem zero_completedInsertions {t : ℕ} (ht : t ≠ 0) :
    completedInsertions (F ε).zero_mem t = 0 := by
  apply energyCompletion_ext
  intro w
  simp [ht]

/-- The extension of a fixed insertion count is independent of the energy bound. -/
theorem completedInsertions_eq {δ : ℝ} (ha' : a ∈ F δ) (t : ℕ) :
    completedInsertions ha t = completedInsertions ha' t := by
  apply energyCompletion_ext
  intro w
  simp

/-- Each inserted copy raises the lower energy bound by `ε`. -/
theorem completedInsertions_mem (t : ℕ) {c : ℝ} {x : EnergyCompletion R F}
    (hx : x ∈ completedFiltration R F c) :
    completedInsertions ha t x ∈ completedFiltration R F (c + t * ε) :=
  energyMap_mem _ _ (fun _ ↦ insertions_mem_energyFiltration ha t) hx

/-- At output length `n ≥ t`, inserting `t` letters only uses input length `n - t`. -/
theorem lengthProjection_completedInsertions {n t : ℕ} (ht : t ≤ n) (x : EnergyCompletion R F) :
    lengthProjection R F n (completedInsertions ha t x) =
      completedInsertions ha t (lengthProjection R F (n - t) x) := by
  rw [completedInsertions, lengthProjection_energyMap (insertions_mem_range_of a t),
    ite_eq_left ht]

/-- Inserting `t` letters cannot produce a word of length less than `t`. -/
@[simp]
theorem lengthProjection_completedInsertions_of_lt {n t : ℕ} (ht : n < t)
    (x : EnergyCompletion R F) :
    lengthProjection R F n (completedInsertions ha t x) = 0 := by
  rw [completedInsertions, lengthProjection_energyMap (insertions_mem_range_of a t),
    ite_eq_right ht.not_ge]

variable (hε : 0 < ε)

include hF hε in
/-- The series over all insertion counts converges unconditionally on completed inputs. -/
theorem summable_completedInsertions (x : EnergyCompletion R F) :
    Summable fun t ↦ completedInsertions ha t x := by
  have h := isEnergyFiltration_completedFiltration hF
  obtain ⟨c, hc⟩ := h.exists_mem x
  refine h.summable_of_mem (e := fun t : ℕ ↦ c + t * ε)
    (fun t ↦ completedInsertions_mem ha t hc) ?_
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_atTop_add_const_left _ c
    (Tendsto.atTop_mul_const hε tendsto_natCast_atTop_atTop)

private theorem insertion_sum_mem (h : 0 ≤ ε) {c : ℝ} {x : EnergyCompletion R F}
    (hx : x ∈ completedFiltration R F c) (T : ℕ) :
    (∑' t, completedInsertions ha (t + T) x) ∈ completedFiltration R F (c + T * ε) := by
  have hc : IsClosed (completedFiltration R F (c + T * ε) : Set (EnergyCompletion R F)) := by
    rw [completedFiltration]
    exact Submodule.isClosed_topologicalClosure _
  refine tsum_mem hc fun t ↦
    completedFiltration_antitone ?_ (completedInsertions_mem ha (t + T) hx)
  push_cast
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (Nat.cast_nonneg t)) h) _

/-- The continuous sum of insertions of a positive-energy letter on the completed tensor words.
In particular, its value on the empty word includes every tensor power of the letter. -/
def insertionSeries : EnergyCompletion R F →L[R] EnergyCompletion R F := by
  let f : EnergyCompletion R F →ₗ[R] EnergyCompletion R F :=
    linearMapOfTendsto (fun x ↦ ∑' t, completedInsertions ha t x)
      (fun n ↦ ∑ t ∈ Finset.range n, (completedInsertions ha t).toLinearMap)
      (l := atTop) <| tendsto_pi_nhds.mpr fun x ↦ by
        simpa only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe] using
          (summable_completedInsertions hF ha hε x).hasSum.tendsto_sum_nat
  have h := isEnergyFiltration_completedFiltration hF
  refine ⟨f, h.continuous_of_forall_mem h f.toAddMonoidHom (fun c x hx ↦ ?_)⟩
  simpa only [add_zero, Nat.cast_zero, zero_mul, Submodule.mem_toAddSubgroup, f,
    LinearMap.toAddMonoidHom_coe, linearMapOfTendsto_apply] using
    insertion_sum_mem ha hε.le (x := x) (c := c) hx 0

/-- The sum defining the insertion operator, on an arbitrary completed input. -/
theorem hasSum_insertionSeries (x : EnergyCompletion R F) :
    HasSum (fun t ↦ completedInsertions ha t x) (insertionSeries hF ha hε x) := by
  rw [← ContinuousLinearMap.coe_coe]
  dsimp only [insertionSeries]
  rw [linearMapOfTendsto_apply]
  exact (summable_completedInsertions hF ha hε x).hasSum

/-- At length `n`, the full insertion series is a finite sum with at most `n` insertions. -/
theorem lengthProjection_insertionSeries (n : ℕ) (x : EnergyCompletion R F) :
    lengthProjection R F n (insertionSeries hF ha hε x) =
      ∑ t ∈ Finset.range (n + 1), completedInsertions ha t (lengthProjection R F (n - t) x) := by
  rw [← ((hasSum_insertionSeries hF ha hε x).mapL (lengthProjection R F n)).tsum_eq,
    tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact lengthProjection_completedInsertions ha (Nat.le_of_lt_succ (Finset.mem_range.mp ht)) x
  intro t ht
  rw [Finset.mem_range] at ht
  exact lengthProjection_completedInsertions_of_lt ha (by omega) x

/-- Omitting insertion counts at least `T` costs only terms of energy at least `c + T ε`. -/
theorem insertionSeries_sub_sum_mem (T : ℕ) {c : ℝ} {x : EnergyCompletion R F}
    (hx : x ∈ completedFiltration R F c) :
    insertionSeries hF ha hε x - ∑ t ∈ Finset.range T, completedInsertions ha t x ∈
      completedFiltration R F (c + T * ε) := by
  rw [← (hasSum_insertionSeries hF ha hε x).tsum_eq,
    ← (summable_completedInsertions hF ha hε x).sum_add_tsum_nat_add T, add_sub_cancel_left]
  exact insertion_sum_mem ha hε.le hx T

/-- Positive insertion preserves every cutoff. -/
theorem insertionSeries_mem {c : ℝ} {x : EnergyCompletion R F}
    (hx : x ∈ completedFiltration R F c) :
    insertionSeries hF ha hε x ∈ completedFiltration R F c := by
  simpa using insertionSeries_sub_sum_mem hF ha hε 0 hx

/-- The zero letter acts by the identity. -/
@[simp]
theorem zero_insertionSeries :
    insertionSeries hF (F ε).zero_mem hε = ContinuousLinearMap.id R (EnergyCompletion R F) := by
  ext x
  rw [← (hasSum_insertionSeries hF (F ε).zero_mem hε x).tsum_eq, tsum_eq_single 0]
  · simp
  intro t ht
  simp [ht]

/-- The insertion operator is independent of the chosen positive lower bound. -/
theorem insertionSeries_eq {δ : ℝ} (ha' : a ∈ F δ) (hδ : 0 < δ) :
    insertionSeries hF ha hε = insertionSeries hF ha' hδ := by
  ext x
  apply (hasSum_insertionSeries hF ha hε x).unique
  simpa only [completedInsertions_eq ha ha'] using hasSum_insertionSeries hF ha' hδ x

end Insertions

section Inverse

variable (hF : ∀ x, ∃ c, x ∈ F c)

/-- Prepend a letter in the energy completion, linearly in the letter. -/
def completedCons : M →ₗ[R] EnergyCompletion R F →L[R] EnergyCompletion R F where
  toFun x := energyMap (cons R M x) (exists_cons_mem_energyFiltration (hF x))
  map_add' x y := by
    apply energyCompletion_ext
    intro w
    simp
  map_smul' r x := by
    apply energyCompletion_ext
    intro w
    simp

@[simp]
theorem completedCons_toEnergyCompletion (x : M) (w : TensorWords R M) :
    completedCons hF x (toEnergyCompletion R F w) =
      toEnergyCompletion R F (cons R M x w) := by
  simp [completedCons]

/-- Prepending a letter shifts the lower bound by its energy. -/
theorem completedCons_mem {x : M} {d : ℝ} (hx : x ∈ F d) {c : ℝ}
    {w : EnergyCompletion R F} (hw : w ∈ completedFiltration R F c) :
    completedCons hF x w ∈ completedFiltration R F (d + c) :=
  energyMap_mem _ (exists_cons_mem_energyFiltration (hF x))
    (fun _ ↦ cons_mem_energyFiltration hx) hw

/-- Prepending a letter has no empty-word component. -/
@[simp]
theorem lengthProjection_zero_completedCons (x : M) (w : EnergyCompletion R F) :
    lengthProjection R F 0 (completedCons hF x w) = 0 := by
  simp only [completedCons, LinearMap.coe_mk, AddHom.coe_mk]
  rw [lengthProjection_energyMap (cons_mem_range_of x), ite_eq_right (by decide)]

/-- Prepending a letter shifts each length component up by one. -/
@[simp]
theorem lengthProjection_succ_completedCons (n : ℕ) (x : M) (w : EnergyCompletion R F) :
    lengthProjection R F (n + 1) (completedCons hF x w) =
      completedCons hF x (lengthProjection R F n w) := by
  simp only [completedCons, LinearMap.coe_mk, AddHom.coe_mk]
  rw [lengthProjection_energyMap (cons_mem_range_of x), ite_eq_left (by omega),
    Nat.add_sub_cancel]

variable {a : M} {ε : ℝ} (ha : a ∈ F ε) (hε : 0 < ε)

private theorem hasSum_insertion_tail (w : EnergyCompletion R F) :
    HasSum (fun t : ℕ ↦ completedInsertions ha (t + 1) w) (insertionSeries hF ha hε w - w) := by
  simpa only [Finset.sum_range_one, completedInsertions_zero, ContinuousLinearMap.id_apply] using
    (hasSum_nat_add_iff' 1).2 (hasSum_insertionSeries hF ha hε w)

/-- Removing the terms with a leading inserted letter from the series on the empty word
leaves just the empty word. -/
theorem insertionSeries_one_sub :
    insertionSeries hF ha hε (toEnergyCompletion R F 1) -
      completedCons hF a (insertionSeries hF ha hε (toEnergyCompletion R F 1)) =
      toEnergyCompletion R F 1 := by
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
  apply (hasSum_insertion_tail hF ha hε _).unique
  simpa only [completedInsertions_toEnergyCompletion, insertions_apply_one,
    completedCons_toEnergyCompletion, pow_succ', mul_apply_eq_comp] using
    (hasSum_insertionSeries hF ha hε (toEnergyCompletion R F 1)).mapL (completedCons hF a)

/-- In an insertion into `x w`, the first letter is either the original `x` or an inserted
copy of `a`. This recursion is valid also for infinite sums of words. -/
theorem insertionSeries_cons_sub (x : M) (w : EnergyCompletion R F) :
    insertionSeries hF ha hε (completedCons hF x w) -
      completedCons hF a (insertionSeries hF ha hε (completedCons hF x w)) =
      completedCons hF x (insertionSeries hF ha hε w) := by
  let I := insertionSeries hF ha hε
  let C := completedCons hF
  suffices I.comp (C x) = (C x).comp I + (C a).comp (I.comp (C x)) from
    sub_eq_iff_eq_add.mpr (DFunLike.congr_fun this w)
  apply energyCompletion_ext
  intro u
  have step (t : ℕ) :
      insertions R a (t + 1) (cons R M x u) =
        cons R M x (insertions R a (t + 1) u) +
        cons R M a (insertions R a t (cons R M x u)) := by
    rw [insertions_cons, Finset.Nat.sum_antidiagonal_succ, insertions_cons, map_sum]
    simp only [pow_zero, one_apply_eq_self, pow_succ', mul_apply_eq_comp]
  have h := (hasSum_insertion_tail hF ha hε (toEnergyCompletion R F u)).mapL (C x)
  have k := (hasSum_insertionSeries hF ha hε (toEnergyCompletion R F (cons R M x u))).mapL (C a)
  have he := (hasSum_insertion_tail hF ha hε (toEnergyCompletion R F (cons R M x u))).unique
    (by simpa only [C, completedInsertions_toEnergyCompletion, completedCons_toEnergyCompletion,
      step, map_add] using h.add k : HasSum _ (C x (I (toEnergyCompletion R F u) -
        toEnergyCompletion R F u) + C a (I (toEnergyCompletion R F (cons R M x u)))))
  simp only [map_sub, C, completedCons_toEnergyCompletion, I] at he
  rw [sub_add_eq_add_sub, sub_left_inj] at he
  simpa [C, I] using he

/-- Insertion by opposite letters cancels. In the first-letter recursion the two possible
leading inserted letters contribute opposite terms. -/
theorem insertionSeries_comp_of_add_eq_zero {b : M} (hb : b ∈ F ε) (hab : a + b = 0) :
    (insertionSeries hF ha hε).comp (insertionSeries hF hb hε) =
      ContinuousLinearMap.id R (EnergyCompletion R F) := by
  let I := insertionSeries hF ha hε
  let J := insertionSeries hF hb hε
  let C := completedCons hF
  -- Delete the leading inserted letter in both series. These two deletions cancel.
  let K := I - (C a).comp I
  have hKcons (x : M) (y : EnergyCompletion R F) : K (C x y) = C x (I y) :=
    insertionSeries_cons_sub hF ha hε x y
  have hK (y : EnergyCompletion R F) : K (y - C b y) = I y := by
    have hc : C b = -C a := by
      rw [eq_neg_of_add_eq_zero_right hab, map_neg]
    rw [map_sub, hKcons, hc]
    simp [K]
  have he : (I.toLinearMap ∘ₗ J.toLinearMap) ∘ₗ toEnergyCompletion R F =
      toEnergyCompletion R F := by
    refine linearMap_ext_cons' ?_ (fun x u hu ↦ ?_)
    · exact (hK (J (toEnergyCompletion R F 1))).symm.trans <| by
        have hJ : J (toEnergyCompletion R F 1) - C b (J (toEnergyCompletion R F 1)) =
            toEnergyCompletion R F 1 := insertionSeries_one_sub hF hb hε
        rw [hJ]
        exact insertionSeries_one_sub hF ha hε
    · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at hu ⊢
      rw [← completedCons_toEnergyCompletion hF, ← hK]
      have hJ : J (C x (toEnergyCompletion R F u)) - C b (J (C x (toEnergyCompletion R F u))) =
          C x (J (toEnergyCompletion R F u)) := insertionSeries_cons_sub hF hb hε x _
      rw [hJ, hKcons, hu]
  exact energyCompletion_ext fun w ↦ LinearMap.congr_fun he w

/-- Insertion by a positive-energy letter as a continuous linear automorphism. Its inverse
inserts the negative letter. -/
def insertionEquiv : EnergyCompletion R F ≃L[R] EnergyCompletion R F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (insertionSeries hF ha hε)
    (insertionSeries hF (neg_mem ha) hε)
    (insertionSeries_comp_of_add_eq_zero hF ha hε (neg_mem ha) (add_neg_cancel a))
    (insertionSeries_comp_of_add_eq_zero hF (neg_mem ha) hε ha (neg_add_cancel a))

-- Leave both application laws out of simp so that the generic inverse laws still fire.
theorem insertionEquiv_apply (x : EnergyCompletion R F) :
    insertionEquiv hF ha hε x = insertionSeries hF ha hε x := by
  simp [insertionEquiv]

theorem insertionEquiv_symm_apply (x : EnergyCompletion R F) :
    (insertionEquiv hF ha hε).symm x = insertionSeries hF (neg_mem ha) hε x := by
  simp [insertionEquiv]

end Inverse

end TauCeti.TensorWords
