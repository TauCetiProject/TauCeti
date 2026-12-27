/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure

/-!
# Finite-volume Gibbs measures on the configurations of all sites

Let `J` be a coupling on a set `V` of sites, which may be infinite, and `ρ` a single-site measure.
The Gibbs measure in a finite volume `Λ ⊆ V` with free boundary conditions is `gibbsMeasure` for
the restriction of `J` to `Λ`. To compare different volumes, configurations on `Λ` are extended by
zero to `V` with `Function.extend`, so that all these measures live on the one space `V → ℝ`.

## Main declarations

* `TauCeti.LatticeFieldTheory.finiteVolumeGibbs J ρ Λ`: the free-boundary Gibbs measure in the
  volume `Λ`, as a measure on the configurations of `V`. Its restriction to `Λ` is the Gibbs
  measure on `Λ` (`finiteVolumeGibbs_map_restrict`). At each site off `Λ` almost every
  configuration vanishes (`ae_finiteVolumeGibbs_apply_eq_zero`), and when `V` is countable almost
  every configuration vanishes at all of these sites
  (`ae_finiteVolumeGibbs_forall_notMem_eq_zero`). For a stable triple, that is, when the partition
  function on `Λ` is finite, it has the same null sets as the product measure `ρ^Λ`, extended by
  zero (`ae_finiteVolumeGibbs_iff`). For a probability measure `ρ` it is that measure without
  coupling (`finiteVolumeGibbs_zero_left`). Expectations of almost everywhere strongly measurable
  functions are computed by `integral_finiteVolumeGibbs`.
* `TauCeti.LatticeFieldTheory.finiteVolumeGibbs_map_comp_equiv`: relabelling the sites. Hence the
  measure is invariant under the permutations of the sites that preserve the volume and the coupling
  (`measurePreserving_comp_perm_finiteVolumeGibbs`). For an even single-site measure it is invariant
  under the spin flip (`isNegInvariant_finiteVolumeGibbs`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [DecidableEq V]

/-- The free-boundary Gibbs measure in the finite volume `Λ` of a coupling `J` on `V`, as a measure
on the configurations of `V`: the image under extension by zero of the Gibbs measure on `Λ` of the
restriction of `J` to `Λ`. -/
def finiteVolumeGibbs (J : Sym2 V → ℝ) (ρ : Measure ℝ) (Λ : Finset V) : Measure (V → ℝ) :=
  (gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) ρ).map fun φ ↦ Function.extend Subtype.val φ 0

variable (J : Sym2 V → ℝ) (ρ : Measure ℝ) (Λ : Finset V)

/-- The Gibbs measure in a finite volume as the image of the Gibbs measure on that volume under
extension by zero. -/
theorem finiteVolumeGibbs_def :
    finiteVolumeGibbs J ρ Λ =
      (gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) ρ).map
        fun φ ↦ Function.extend Subtype.val φ (0 : V → ℝ) := by
  rw [finiteVolumeGibbs]

/-- Restricted to the volume, `finiteVolumeGibbs` is the Gibbs measure on the volume. -/
theorem finiteVolumeGibbs_map_restrict :
    (finiteVolumeGibbs J ρ Λ).map Λ.restrict = gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) ρ := by
  rw [finiteVolumeGibbs_def, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  ext φ x
  simp

variable {Λ}

/-- Almost every configuration for the Gibbs measure in a finite volume vanishes at a given site
off the volume. For countably many sites this holds simultaneously at all of them, see
`ae_finiteVolumeGibbs_forall_notMem_eq_zero`. -/
theorem ae_finiteVolumeGibbs_apply_eq_zero {x : V} (hx : x ∉ Λ) :
    ∀ᵐ ω ∂finiteVolumeGibbs J ρ Λ, ω x = 0 := by
  rw [finiteVolumeGibbs_def,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  exact ae_of_all _ fun φ ↦ Function.extend_val_apply' hx

variable (Λ) in
/-- On countably many sites, almost every configuration for the Gibbs measure in a finite volume
vanishes off the volume. -/
theorem ae_finiteVolumeGibbs_forall_notMem_eq_zero [Countable V] :
    ∀ᵐ ω ∂finiteVolumeGibbs J ρ Λ, ∀ x ∉ Λ, ω x = 0 :=
  ae_all_iff.mpr fun _ ↦ ae_all_iff.mpr fun hx ↦ ae_finiteVolumeGibbs_apply_eq_zero J ρ hx

variable (Λ) in
/-- For the Gibbs measure in the volume `Λ`, the sum of the spins over a finite set `S` is almost
surely the sum over the part of `S` in `Λ`. -/
theorem ae_finiteVolumeGibbs_sum_eq_sum_inter (S : Finset V) :
    ∀ᵐ ω ∂finiteVolumeGibbs J ρ Λ, ∑ x ∈ S, ω x = ∑ x ∈ S ∩ Λ, ω x := by
  have h : ∀ᵐ ω ∂finiteVolumeGibbs J ρ Λ, ∀ x ∈ S \ Λ, ω x = 0 :=
    (ae_ball_iff (S \ Λ).countable_toSet).mpr fun x hx ↦
      ae_finiteVolumeGibbs_apply_eq_zero J ρ (Finset.mem_sdiff.mp hx).2
  filter_upwards [h] with ω hω
  refine (Finset.sum_subset Finset.inter_subset_left fun x hx hx' ↦ hω x ?_).symm
  exact Finset.mem_sdiff.mpr ⟨hx, fun hΛ ↦ hx' (Finset.mem_inter.mpr ⟨hx, hΛ⟩)⟩

/-- Expectations under the Gibbs measure in a finite volume, as a measure on the configurations of
all sites, are expectations under the Gibbs measure on the volume. -/
theorem integral_finiteVolumeGibbs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (V → ℝ) → E} (hF : AEStronglyMeasurable F (finiteVolumeGibbs J ρ Λ)) :
    ∫ ω, F ω ∂finiteVolumeGibbs J ρ Λ =
      ∫ φ, F (Function.extend Subtype.val φ 0)
        ∂gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) ρ := by
  rw [finiteVolumeGibbs_def] at hF ⊢
  exact integral_map (by fun_prop) hF

variable {J ρ}

variable (Λ) in
/-- Without coupling, the Gibbs measure in a finite volume is the law of independent spins with law
`ρ` on the volume, extended by zero. -/
theorem finiteVolumeGibbs_zero_left [IsProbabilityMeasure ρ] :
    finiteVolumeGibbs 0 ρ Λ =
      (Measure.pi fun _ : Λ ↦ ρ).map fun φ ↦ Function.extend Subtype.val φ (0 : V → ℝ) := by
  rw [finiteVolumeGibbs_def, Pi.zero_comp, gibbsMeasure_zero_left]

/-- For a stable triple, a measurable property holds almost surely for the Gibbs measure in a finite
volume exactly when it holds almost surely for the extension by zero of independent spins with law
`ρ` on the volume. -/
theorem ae_finiteVolumeGibbs_iff
    (hZ : partitionFunction (J ∘ Sym2.map ((↑) : Λ → V)) ρ ≠ ∞)
    {p : (V → ℝ) → Prop} (hp : MeasurableSet {ω | p ω}) :
    (∀ᵐ ω ∂finiteVolumeGibbs J ρ Λ, p ω) ↔
      ∀ᵐ φ ∂Measure.pi fun _ : Λ ↦ ρ, p (Function.extend Subtype.val φ 0) := by
  rw [finiteVolumeGibbs_def, ae_map_iff (by fun_prop) hp, gibbsMeasure_def]
  exact ⟨fun h ↦ (absolutelyContinuous_tilted (partitionFunction_ne_top_iff.mp hZ)).ae_le h,
    fun h ↦ (tilted_absolutelyContinuous _ _).ae_le h⟩

/-- If the spins of the Gibbs measure on a finite volume have a finite `p`-th moment, so do all the
spins of the Gibbs measure in that volume as a measure on the configurations of all sites. -/
theorem memLp_apply_finiteVolumeGibbs {p : ℝ≥0∞}
    (h : ∀ x : Λ, MemLp (fun φ : Λ → ℝ ↦ φ x) p (gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) ρ))
    (x : V) :
    MemLp (fun ω ↦ ω x) p (finiteVolumeGibbs J ρ Λ) := by
  by_cases hx : x ∈ Λ
  · rw [finiteVolumeGibbs_def]
    refine (memLp_map_measure_iff (g := fun ω : V → ℝ ↦ ω x)
      (measurable_pi_apply x).aestronglyMeasurable (by fun_prop)).mpr ?_
    exact (h ⟨x, hx⟩).ae_eq (ae_of_all _ fun φ ↦ (Function.extend_val_apply hx).symm)
  · exact MemLp.zero.ae_eq ((ae_finiteVolumeGibbs_apply_eq_zero J ρ hx).mono fun ω hω ↦ hω.symm)

/-- For a stable triple and a nonzero σ-finite single-site measure, the Gibbs measure in a finite
volume is a probability measure. -/
theorem isProbabilityMeasure_finiteVolumeGibbs [SigmaFinite ρ] [NeZero ρ]
    (hZ : partitionFunction (J ∘ Sym2.map ((↑) : Λ → V)) ρ ≠ ∞) :
    IsProbabilityMeasure (finiteVolumeGibbs J ρ Λ) := by
  have := isProbabilityMeasure_gibbsMeasure hZ
  rw [finiteVolumeGibbs_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr this

/-- For an admissible nonzero single-site measure, the Gibbs measure in every finite volume is a
probability measure. -/
theorem IsAdmissible.isProbabilityMeasure_finiteVolumeGibbs (hρ : IsAdmissible ρ) [NeZero ρ]
    (J : Sym2 V → ℝ) (Λ : Finset V) : IsProbabilityMeasure (finiteVolumeGibbs J ρ Λ) := by
  have := hρ.isFiniteMeasure
  exact LatticeFieldTheory.isProbabilityMeasure_finiteVolumeGibbs (hρ.partitionFunction_ne_top _)

/-! ### Relabelling and symmetries -/

variable {W : Type*} [DecidableEq W]

/-- The Gibbs measure in a finite volume depends only on the coupling between distinct sites of the
volume. -/
theorem finiteVolumeGibbs_congr {J' : Sym2 V → ℝ}
    (h : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → J s(x, y) = J' s(x, y)) :
    finiteVolumeGibbs J ρ Λ = finiteVolumeGibbs J' ρ Λ := by
  rw [finiteVolumeGibbs_def, finiteVolumeGibbs_def, gibbsMeasure_congr fun x y hxy ↦ ?_]
  exact h x x.property y y.property (Subtype.coe_injective.ne hxy)

/-- **Relabelling.** For a bijection `e : W ≃ V`, the image of the Gibbs measure in the volume `Λ`
under `ω ↦ ω ∘ e` is the Gibbs measure in the volume `e⁻¹ Λ` of the coupling `J ∘ Sym2.map e`. -/
theorem finiteVolumeGibbs_map_comp_equiv (e : W ≃ V) (J : Sym2 V → ℝ) (ρ : Measure ℝ)
    (Λ : Finset V) :
    (finiteVolumeGibbs J ρ Λ).map (fun ω ↦ ω ∘ e) =
      finiteVolumeGibbs (J ∘ Sym2.map e) ρ (Λ.map e.symm.toEmbedding) := by
  let e' : Λ.map e.symm.toEmbedding ≃ Λ := e.subtypeEquiv fun x ↦ by simp
  have hJ : (J ∘ Sym2.map e) ∘ Sym2.map ((↑) : Λ.map e.symm.toEmbedding → W) =
      (J ∘ Sym2.map ((↑) : Λ → V)) ∘ Sym2.map e' := by
    funext z
    simp [e', Function.comp_def, Sym2.map_map]
  rw [finiteVolumeGibbs_def, finiteVolumeGibbs_def, hJ, ← gibbsMeasure_map_comp_equiv,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext φ x
  by_cases hx : e x ∈ Λ
  · have hx' : x ∈ Λ.map e.symm.toEmbedding := by simpa using hx
    simp only [Function.comp_apply]
    rw [Function.extend_val_apply hx, Function.extend_val_apply hx', Function.comp_apply,
      Equiv.subtypeEquiv_apply]
  · have hx' : x ∉ Λ.map e.symm.toEmbedding := by simpa using hx
    simp only [Function.comp_apply]
    rw [Function.extend_val_apply' hx, Function.extend_val_apply' hx', Pi.zero_apply, Pi.zero_apply]

/-- **Symmetries.** The Gibbs measure in a finite volume is invariant under every permutation of
the sites that preserves the volume and the coupling between distinct sites of the volume. -/
theorem measurePreserving_comp_perm_finiteVolumeGibbs (e : Equiv.Perm V)
    (hJ : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → J s(e x, e y) = J s(x, y)) (hΛ : ∀ x, e x ∈ Λ ↔ x ∈ Λ) :
    MeasurePreserving (fun ω : V → ℝ ↦ ω ∘ e) (finiteVolumeGibbs J ρ Λ)
      (finiteVolumeGibbs J ρ Λ) := by
  refine ⟨by fun_prop, ?_⟩
  have hmap : Λ.map e.symm.toEmbedding = Λ := by
    ext x
    simpa using hΛ x
  rw [finiteVolumeGibbs_map_comp_equiv, hmap]
  exact finiteVolumeGibbs_congr hJ

/-- **Spin flip.** For an even single-site measure, the Gibbs measure in every finite volume is
invariant under `ω ↦ -ω`. -/
instance isNegInvariant_finiteVolumeGibbs [SigmaFinite ρ] [ρ.IsNegInvariant] (J : Sym2 V → ℝ)
    (Λ : Finset V) : (finiteVolumeGibbs J ρ Λ).IsNegInvariant := by
  constructor
  have hflip : Neg.neg ∘ (fun φ : Λ → ℝ ↦ Function.extend Subtype.val φ (0 : V → ℝ)) =
      (fun φ ↦ Function.extend Subtype.val φ (0 : V → ℝ)) ∘ Neg.neg := by
    funext φ x
    by_cases hx : x ∈ Λ
    · simp [Function.extend_val_apply hx]
    · simp [Function.extend_val_apply' hx]
  rw [Measure.neg_def, finiteVolumeGibbs_def, Measure.map_map measurable_neg (by fun_prop), hflip,
    ← Measure.map_map (by fun_prop) measurable_neg, Measure.map_neg_eq_self]

end TauCeti.LatticeFieldTheory
