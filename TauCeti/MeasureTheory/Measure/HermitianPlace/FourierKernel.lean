/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Pi.SolvedMeasure
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Plancherel

/-!
# Fourier kernels between solved measures at a place

Let `A` be a place (`TauCeti.HermitianPlace`), and let `ρ`, `ρ'` be measures on `A^κ` solved in
blocks `blk : B → κ` and `blk' : B' → κ` with bounds `M`, `M'` on the boxes of `R`, `R'`
(`TauCeti.IsSolvedIn`), where `R'` is measurable. Let `inner : ι → κ` be coordinates such that
`inner`, `blk'` and `blk` together are injective, and let the rows of the matrix `J` at `inner` and
at `blk'` be those of the identity. Then for a unit `ξ` the kernel `ψ(ξ · v*Jy)` multiplies square
norms from the box of `R` with `ρ` to the box of `R'` with `ρ'` by at most

`vol(R')^(|κ| - |ι| - |B'|) · M' · vol(R)^(|κ| - |ι| - |B|) · M · (c_A / mod ξ)^|ι|`

(`TauCeti.IsSolvedIn.fourierSqNormLe`).

The coordinates of `v` and of `y` fall into three groups (`TauCeti.IsSolvedIn.exists_inner_chart`):
the inner ones, those of the block, and the remaining outer ones. As the rows of `J` at `inner` and
at `blk'` are those of the identity and the blocks are disjoint, `v*Jy` is the sum of a term in the
block of `v` and the outer coordinates of `y`, the product of the inner coordinates, and a term in
the outer coordinates of `v`. The Cauchy–Schwarz inequality in the outer coordinates of `y`
(`TauCeti.HermitianPlace.eNorm_integral_sq_le_of_measurePreserving`) leaves the volume of a box;
then Plancherel's inequality in the inner coordinates and the Cauchy–Schwarz inequality in the
block of `y` (`TauCeti.HermitianPlace.lintegral_lintegral_eNorm_integral_kernel_sq_le`) bound the
rest; the block of `v` contributes `M'`, and its outer coordinates the volume of a box.

## Main results

* `TauCeti.IsSolvedIn.fourierSqNormLe`: the kernel bound between two measures solved in disjoint
  blocks.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), folder `grh`,
file `src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean`:
`New.Floors.Place.IsSolvedIn.fourierSqNormLe`, with its auxiliary lemmas
`New.Floors.Place.star_blockChart_dotProduct_mulVec`,
`New.Floors.Place.setLIntegral_le_of_le_comp_fst` and
`New.Floors.Place.exists_inl_inl_eq_of_injective`, here private. The changes from grh-lean are:
the statement is for `TauCeti.HermitianPlace.FourierSqNormLe`, whose measures are in the order
source, target; the box is `Set.pi`; the rows of `J` at `inner` and `blk'` are given as rows; the
charts come from `TauCeti.IsSolvedIn.exists_inner_chart`; and the bound over the box of `R'` goes
through `TauCeti.setLIntegral_pi_le_of_inner_chart`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal

universe u

namespace TauCeti

variable {A : Type*} {κ : Type u} {ι B B' : Type*}

/-- The vector with outer coordinates `p.1.1`, inner coordinates `p.1.2` and block coordinates
`p.2`, joined along `e`. -/
private def join {η : Type*} (e : (η ⊕ ι) ⊕ B ≃ κ) (p : ((η → A) × (ι → A)) × (B → A)) :
    κ → A :=
  Sum.elim (Sum.elim p.1.1 p.1.2) p.2 ∘ e.symm

/-- The map `join e`, written out as in `TauCeti.IsSolvedIn.exists_inner_chart`. -/
private theorem join_eq {η : Type*} (e : (η ⊕ ι) ⊕ B ≃ κ) :
    join (A := A) e = fun p ↦ Sum.elim (Sum.elim p.1.1 p.1.2) p.2 ∘ e.symm := by
  funext p
  rw [join]

/-- The product `v*Jy` for `v = join e' p'` and `y = join e p`, two charts with the same inner
coordinates, when the rows of `J` at the inner coordinates and at the block of `v` are those of the
identity and `out` locates the block of `v` among the outer coordinates of `y`: it is the product
of the block of `v` with outer coordinates of `y`, plus that of the inner coordinates, plus a term
in the outer coordinates of `v`. -/
private theorem star_join_dotProduct_mulVec [NonAssocSemiring A] [Star A] [Fintype κ]
    [DecidableEq κ] [Fintype ι] [Fintype B'] {η η' : Type*} [Fintype η']
    (e : (η ⊕ ι) ⊕ B ≃ κ) (e' : (η' ⊕ ι) ⊕ B' ≃ κ) {J : Matrix κ κ A} {out : B' → η}
    (h_inner : e' ∘ Sum.inl ∘ Sum.inr = e ∘ Sum.inl ∘ Sum.inr)
    (h_out : ∀ i, e (.inl (.inl (out i))) = e' (.inr i))
    (hJ : ∀ i, J (Sum.elim (e ∘ Sum.inl ∘ Sum.inr) (e' ∘ Sum.inr) i) =
      (1 : Matrix κ κ A) (Sum.elim (e ∘ Sum.inl ∘ Sum.inr) (e' ∘ Sum.inr) i))
    (p' : ((η' → A) × (ι → A)) × (B' → A)) (p : ((η → A) × (ι → A)) × (B → A)) :
    star (join e' p') ⬝ᵥ J *ᵥ join e p =
      star p'.2 ⬝ᵥ p.1.1 ∘ out + (star p'.1.2 ⬝ᵥ p.1.2 +
        star p'.1.1 ⬝ᵥ (J *ᵥ join e p) ∘ e' ∘ Sum.inl ∘ Sum.inl) := by
  have h_row {k : κ} (hk : J k = (1 : Matrix κ κ A) k) (x : κ → A) : (J *ᵥ x) k = x k := by
    simp only [mulVec, hk]
    exact congrFun (one_mulVec x) k
  have h_inner_entry (i : ι) : (J *ᵥ join e p) (e' (.inl (.inr i))) = p.1.2 i := by
    have h_eq : e' (.inl (.inr i)) = e (.inl (.inr i)) := congrFun h_inner i
    rw [h_eq, h_row (k := e (.inl (.inr i))) (hJ (.inl i))]
    simp [join]
  have h_block_entry (i : B') : (J *ᵥ join e p) (e' (.inr i)) = p.1.1 (out i) := by
    rw [h_row (k := e' (.inr i)) (hJ (.inr i))]
    simp [join, ← h_out]
  have h_star : star (join e' p') =
      Sum.elim (Sum.elim (star p'.1.1) (star p'.1.2)) (star p'.2) ∘ e'.symm := by
    ext k
    simp [join, ← Function.star_sumElim]
  have h_mulVec : (J *ᵥ join e p) ∘ e' =
      Sum.elim (Sum.elim ((J *ᵥ join e p) ∘ e' ∘ Sum.inl ∘ Sum.inl) p.1.2) (p.1.1 ∘ out) := by
    ext ((k | k) | k) <;> simp [h_inner_entry, h_block_entry]
  rw [h_star, comp_equiv_symm_dotProduct, h_mulVec, sumElim_dotProduct_sumElim,
    sumElim_dotProduct_sumElim]
  abel

/-- If the inner coordinates and the blocks of two charts are together injective, each coordinate
of the block of `e'` is an outer coordinate of `e`. -/
private theorem exists_outer_eq {η η' : Type*} (e : (η ⊕ ι) ⊕ B ≃ κ) (e' : (η' ⊕ ι) ⊕ B' ≃ κ)
    (h_inj : Function.Injective
      (Sum.elim (e ∘ Sum.inl ∘ Sum.inr) (Sum.elim (e' ∘ Sum.inr) (e ∘ Sum.inr)))) (i : B') :
    ∃ k, e (.inl (.inl k)) = e' (.inr i) := by
  obtain ⟨(k | k) | k, hk⟩ := e.surjective (e' (.inr i))
  · exact ⟨k, hk⟩
  · exact absurd (h_inj (a₁ := .inl k) (a₂ := .inr (.inl i)) hk) Sum.inl_ne_inr
  · exact absurd (h_inj (a₁ := .inr (.inr k)) (a₂ := .inr (.inl i)) hk) (by simp)

/-- Let the measure of `A` be σ-finite. Let `ρ'` be the image under `join e'` of `(dy' × dw') ⊗ ζ'`,
where `ζ'` is an s-finite kernel and `ζ'_q` has mass at most `M'` on the box of a measurable `R'`.
Let `T` and `H` have values in `ℝ≥0∞`, with `H` measurable. If `T(join e' p') ≤ K · H(p'.1)` for all
`p'` and `∫ H(y', w') dw' ≤ D` for all `y'`, then the integral of `T` over the box of `R'` is at
most `K · M' · D · vol(R')^|η'|`. -/
private theorem setLIntegral_le_of_join [MeasureSpace A] [SigmaFinite (volume : Measure A)]
    [Finite κ] [Fintype ι] {η' : Type*} [Fintype η'] (e' : (η' ⊕ ι) ⊕ B' ≃ κ)
    {ζ' : Kernel ((η' → A) × (ι → A)) (B' → A)} [IsSFiniteKernel ζ'] {ρ' : Measure (κ → A)}
    (h_chart' : MeasurePreserving (join e') ((volume.prod volume) ⊗ₘ ζ') ρ') {R' : Set A}
    {M' : ℝ≥0∞} (hR' : MeasurableSet R') (h_mass' : ∀ q, ζ' q (univ.pi fun _ ↦ R') ≤ M')
    {T : (κ → A) → ℝ≥0∞} {H : (η' → A) × (ι → A) → ℝ≥0∞} (hH : Measurable H)
    {K D : ℝ≥0∞} (hTH : ∀ p', T (join e' p') ≤ K * H p'.1)
    (hD : ∀ y', ∫⁻ w', H (y', w') ≤ D) :
    ∫⁻ v in univ.pi fun _ ↦ R', T v ∂ρ' ≤ K * (M' * (D * volume R' ^ Fintype.card η')) := by
  simp only [join_eq] at h_chart' hTH
  refine (setLIntegral_pi_le_of_inner_chart e' h_chart' hR' (.of_forall h_mass')
    (hH.const_mul K) hTH).trans ?_
  calc M' * ∫⁻ q' in (univ.pi fun _ ↦ R') ×ˢ (univ.pi fun _ ↦ R'), K * H q' ∂(volume.prod volume)
      ≤ M' * ∫⁻ q' in (univ.pi fun _ ↦ R') ×ˢ univ, K * H q' ∂(volume.prod volume) := by
        gcongr
        exact subset_univ _
    _ = M' * (K * ∫⁻ y' in univ.pi fun _ ↦ R', ∫⁻ w', H (y', w')) := by
        rw [lintegral_const_mul K hH, setLIntegral_prod _ hH.aemeasurable, Measure.restrict_univ]
    _ ≤ M' * (K * ∫⁻ _ in univ.pi fun _ ↦ R', D) := by
        gcongr with y'
        exact hD y'
    _ = _ := by
        simp only [setLIntegral_const, volume_pi_pi, Finset.prod_const, Finset.card_univ]
        ring

variable [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)

variable [ContinuousStar A] [SecondCountableTopology A] [BorelSpace A]
  [(volume : Measure A).IsAddHaarMeasure] [Fintype κ] [Fintype ι]

/-- The kernel bound between two solved measures, in their charts `join e` and `join e'`. -/
private theorem fourierSqNormLe_of_join [DecidableEq κ] {η η' : Type*}
    [Fintype η] [Fintype η'] {e : (η ⊕ ι) ⊕ B ≃ κ} {e' : (η' ⊕ ι) ⊕ B' ≃ κ}
    {ζ : Kernel ((η → A) × (ι → A)) (B → A)} {ζ' : Kernel ((η' → A) × (ι → A)) (B' → A)}
    [IsSFiniteKernel ζ] [IsSFiniteKernel ζ'] {ρ ρ' : Measure (κ → A)} {R R' : Set A}
    {M M' : ℝ≥0∞} (h_chart : MeasurePreserving (join e) ((volume.prod volume) ⊗ₘ ζ) ρ)
    (h_chart' : MeasurePreserving (join e') ((volume.prod volume) ⊗ₘ ζ') ρ')
    (h_mass : ∀ q, ζ q (univ.pi fun _ ↦ R) ≤ M) (h_mass' : ∀ q, ζ' q (univ.pi fun _ ↦ R') ≤ M')
    (hR' : MeasurableSet R') (h_inner : e' ∘ Sum.inl ∘ Sum.inr = e ∘ Sum.inl ∘ Sum.inr)
    {out : B' → η} (h_out : ∀ i, e (.inl (.inl (out i))) = e' (.inr i)) {J : Matrix κ κ A}
    (hJ : ∀ i, J (Sum.elim (e ∘ Sum.inl ∘ Sum.inr) (e' ∘ Sum.inr) i) =
      (1 : Matrix κ κ A) (Sum.elim (e ∘ Sum.inl ∘ Sum.inr) (e' ∘ Sum.inr) i)) (ξ : Aˣ) :
    P.FourierSqNormLe J ξ ρ ρ' (univ.pi fun _ ↦ R) (univ.pi fun _ ↦ R')
      (volume R' ^ Fintype.card η' * M' * (volume R ^ Fintype.card η * M) *
        (P.plancherelConst / distribHaarChar A ξ) ^ Fintype.card ι) := by
  have : Finite B' := .of_injective _ (e'.injective.comp Sum.inr_injective)
  have := Fintype.ofFinite B'
  refine P.fourierSqNormLe_iff.mpr fun φ hφm _ hφS ↦ ?_
  have hφR (p) (hp : p ∉ ((univ.pi fun _ ↦ R) ×ˢ (univ.pi fun _ ↦ R)) ×ˢ univ.pi fun _ ↦ R) :
      φ (join e p) = 0 :=
    hφS _ (by simpa [join, e.surjective.forall, Sum.forall] using hp)
  -- The term of `v*Jy` in the outer coordinates `y'` of `v`, and `φ` times its phase.
  set u : ((η → A) × (ι → A)) × (B → A) → η' → A := fun p ↦ (J *ᵥ join e p) ∘ e' ∘ .inl ∘ .inl
  set f : (η' → A) → ((η → A) × (ι → A)) × (B → A) → ℂ :=
    fun y' p ↦ (P.ψ (ξ * (star y' ⬝ᵥ u p)) : ℂ) * φ (join e p)
  have hJm : Measurable fun x : κ → A ↦ J *ᵥ x :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hψ := (P.continuous_ψ_mul_dotProduct (ι := η') (ξ : A)).measurable
  have hu : Measurable u := Measurable.of_eval fun _ ↦
    (measurable_pi_apply _).comp (hJm.comp h_chart.measurable)
  have hf : Measurable fun r : (η' → A) × (((η → A) × (ι → A)) × (B → A)) ↦ f r.1 r.2 :=
    (hψ.comp (measurable_fst.prodMk (hu.comp measurable_snd))).fun_mul
      (hφm.comp (h_chart.measurable.comp measurable_snd))
  refine (setLIntegral_le_of_join e' h_chart' hR' h_mass'
    (P.measurable_lintegral_eNorm_integral_kernel (μ := volume) (ζ := ζ) ξ hf)
    (K := volume (univ.pi fun _ : η ↦ R)) (D := (P.plancherelConst / distribHaarChar A ξ) ^
      Fintype.card ι * (M * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂ρ)) (fun p' ↦ ?_) fun y' ↦ ?_).trans_eq ?_
  · -- Cauchy–Schwarz in the outer coordinates of `y`.
    exact P.eNorm_integral_sq_le_of_measurePreserving h_chart
      (.of_forall fun p hp ↦ hφR p fun h ↦ hp h.1.1) ξ _ p'.1.2 (b := fun y ↦ star p'.2 ⬝ᵥ y ∘ out)
      (a := fun p ↦ star p'.1.1 ⬝ᵥ u p)
      (star_join_dotProduct_mulVec e e' h_inner h_out hJ p')
  · -- Plancherel's inequality in the inner coordinates, Cauchy–Schwarz in the block of `y`.
    refine (P.lintegral_lintegral_eNorm_integral_kernel_sq_le ξ
      (hf.comp (measurable_const.prodMk measurable_id))
      (.of_forall fun p hp ↦ by simp [f, hφR p fun h ↦ hp h.2]) (.of_forall h_mass)).trans_eq ?_
    rw [← h_chart.lintegral_comp (hφm.eNorm.pow_const 2)]
    simp [f, eNorm_mul]
  · simp only [volume_pi_pi, Finset.prod_const, Finset.card_univ]
    ring

/-- **Fourier kernels between solved measures.** Let `ρ` be solved in the block `blk` with bound
`M` on the box of `R`, and `ρ'` in the block `blk'` with bound `M'` on the box of a measurable
`R'`. Let `inner : ι → κ` be such that `inner`, `blk'` and `blk` together are injective, and let the
rows of `J` at `inner` and at `blk'` be those of the identity. Then for a unit `ξ` the kernel
`ψ(ξ · v*Jy)` multiplies square norms from the box of `R` with `ρ` to the box of `R'` with `ρ'` by
at most `vol(R')^(|κ| - |ι| - |B'|) · M' · vol(R)^(|κ| - |ι| - |B|) · M · (c_A / mod ξ)^|ι|`. -/
theorem IsSolvedIn.fourierSqNormLe [DecidableEq κ] [Fintype B] [Fintype B'] {blk : B → κ}
    {blk' : B' → κ} {inner : ι → κ} {ρ ρ' : Measure (κ → A)} {R R' : Set A} {M M' : ℝ≥0∞}
    (h : IsSolvedIn blk ρ R M) (h' : IsSolvedIn blk' ρ' R' M') (hR' : MeasurableSet R')
    (h_inj : Function.Injective (Sum.elim inner (Sum.elim blk' blk))) {J : Matrix κ κ A}
    (hJ : ∀ i, J (Sum.elim inner blk' i) = (1 : Matrix κ κ A) (Sum.elim inner blk' i))
    (ξ : Aˣ) :
    P.FourierSqNormLe J ξ ρ ρ' (univ.pi fun _ ↦ R) (univ.pi fun _ ↦ R')
      (volume R' ^ (Fintype.card κ - Fintype.card ι - Fintype.card B') * M' *
        (volume R ^ (Fintype.card κ - Fintype.card ι - Fintype.card B) * M) *
          (P.plancherelConst / distribHaarChar A ξ) ^ Fintype.card ι) := by
  have h_inj' : Function.Injective (Sum.elim inner blk') := by
    simpa [Sum.elim_comp_map] using
      h_inj.comp (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩)
  have h_inj_blk : Function.Injective (Sum.elim inner blk) := by
    simpa [Sum.elim_comp_map] using
      h_inj.comp (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩)
  obtain ⟨η', _, e', ζ', h_inner, rfl, _, h_chart', h_mass'⟩ := h'.exists_inner_chart h_inj'
  obtain ⟨η, _, e, ζ, rfl, rfl, _, h_chart, h_mass⟩ := h.exists_inner_chart h_inj_blk
  choose out h_out using exists_outer_eq e e' h_inj
  have h_card : Fintype.card κ - Fintype.card ι - Fintype.card B = Fintype.card η := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]
    omega
  have h_card' : Fintype.card κ - Fintype.card ι - Fintype.card B' = Fintype.card η' := by
    rw [← Fintype.card_congr e', Fintype.card_sum, Fintype.card_sum]
    omega
  rw [h_card, h_card']
  rw [← join_eq] at h_chart h_chart'
  exact fourierSqNormLe_of_join P h_chart h_chart' h_mass h_mass' hR' h_inner h_out hJ ξ

end TauCeti
