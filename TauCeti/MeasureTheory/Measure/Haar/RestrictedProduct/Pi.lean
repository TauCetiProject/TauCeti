/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Integral
public import TauCeti.Topology.Algebra.RestrictedProduct.Pi
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Finite powers of restricted products of Haar measures

Let `Πʳ i, [G i, B i]` be the restricted product of locally compact second countable groups with
respect to open subgroups `B i`, with the restricted product `restrictedHaar B μ` of local Haar
measures `μ i` normalized by `μ i (B i) = 1` for all but finitely many `i`. For a finite type `n`,
the swap of coordinates `(n → Πʳ i, [G i, B i]) ≃ Πʳ i, [n → G i, B iⁿ]`
(`TauCeti.piRestrictedProductContinuousMulEquiv`) carries the product measure
`Measure.pi fun _ ↦ restrictedHaar B μ` to the restricted product of the local product measures
`Measure.pi fun _ ↦ μ i` with respect to `B iⁿ`
(`TauCeti.measurePreserving_piRestrictedProductContinuousMulEquiv`). Consequently the integral of a
product `x ↦ ∏ᶠ i, f i (x_i)` over `(Πʳ i, [G i, B i])ⁿ`, with `f i : G iⁿ → 𝕜` the indicator of
`B iⁿ` for all but finitely many `i`, is the product of the local integrals
(`TauCeti.integral_pi_restrictedHaar_finprod`).

Everything is also stated for additive groups (`restrictedAddHaar`).

## References

* A. Weil, *Basic Number Theory*, Chapter II, §3 and Chapter IV, §1.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure RestrictedProduct Set
open scoped ENNReal RestrictedProduct

namespace TauCeti

variable {ι n : Type*} [Countable ι] [Fintype n]
variable {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
variable {K : ι → Type*} [∀ i, SetLike (K i) (G i)] [∀ i, SubgroupClass (K i) (G i)]

variable (B : ∀ i, K i) [hBopen : Fact (∀ i, IsOpen (B i : Set (G i)))]
  (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure] (hμB : ∀ᶠ i in cofinite, μ i (B i) = 1)

omit [Countable ι] [∀ i, BorelSpace (G i)] hBopen in
include hμB in
/-- If `μ i (B i) = 1` for all but finitely many `i`, then the product measure of `B iⁿ` is `1` for
all but finitely many `i`. -/
@[to_additive eventually_pi_addSubgroupPi_eq_one
/-- If `μ i (B i) = 1` for all but finitely many `i`, then the product measure of
`B iⁿ` is `1` for all but finitely many `i`. -/]
theorem eventually_pi_subgroupPi_eq_one :
    ∀ᶠ i in cofinite, Measure.pi (fun _ : n ↦ μ i)
      ((Subgroup.pi univ fun _ : n ↦ Subgroup.ofClass (B i) : Subgroup (n → G i)) :
        Set (n → G i)) = 1 :=
  hμB.mono fun i hi ↦ by
    rw [Subgroup.coe_pi, Measure.pi_pi]
    simp only [Subgroup.coe_ofClass, hi, Finset.prod_const_one]

/-- **The power of a restricted product of Haar measures.** For a finite type `n`, the swap
`(n → Πʳ i, [G i, B i]) ≃ Πʳ i, [n → G i, B iⁿ]` carries the product of `n` copies of
`restrictedHaar B μ` to the restricted product of the local product measures
`Measure.pi fun _ ↦ μ i` with respect to `B iⁿ`. -/
@[to_additive measurePreserving_addPiRestrictedProductContinuousAddEquiv
/-- **The power of a restricted product of additive Haar measures.** For a finite
type `n`, the swap `(n → Πʳ i, [G i, B i]) ≃ Πʳ i, [n → G i, B iⁿ]` carries the product of `n`
copies of `restrictedAddHaar B μ` to the restricted product of the local product measures
`Measure.pi fun _ ↦ μ i` with respect to `B iⁿ`. -/]
theorem measurePreserving_piRestrictedProductContinuousMulEquiv :
    MeasurePreserving
      (piRestrictedProductContinuousMulEquiv (n := n) (fun _ ↦ B) fun _ ↦ hBopen.out)
      (Measure.pi fun _ : n ↦ restrictedHaar B μ hμB)
      (restrictedHaar (fun i ↦ Subgroup.pi univ fun _ : n ↦ Subgroup.ofClass (B i))
        (fun i ↦ Measure.pi fun _ : n ↦ μ i) (eventually_pi_subgroupPi_eq_one B μ hμB)) := by
  classical
  set Φ := piRestrictedProductContinuousMulEquiv (n := n) (fun _ ↦ B) fun _ ↦ hBopen.out
  set B' : ∀ i, Subgroup (n → G i) := fun i ↦ Subgroup.pi univ fun _ ↦ Subgroup.ofClass (B i)
  have hB' (i : ι) : (B' i : Set (n → G i)) = univ.pi fun _ ↦ (B i : Set (G i)) := by
    simp only [B', Subgroup.coe_pi, Subgroup.coe_ofClass]
  have _ : SecondCountableTopology (Πʳ i, [G i, B i]) :=
    secondCountableTopology_of_cofinite (.of_forall hBopen.out)
  have _ : SecondCountableTopology (Πʳ i, [n → G i, B' i]) :=
    secondCountableTopology_of_cofinite (.of_forall (fact_isOpen_subgroupPi (n := n)).out)
  have _ : LocallyCompactSpace (Πʳ i, [n → G i, B' i]) :=
    locallyCompactSpace_restrictedProduct_of_measure_ne_top_of_isMulLeftInvariant
      (fun i ↦ Measure.pi fun _ : n ↦ μ i)
      ((eventually_pi_subgroupPi_eq_one B μ hμB).mono fun _ hi ↦ hi ▸ ENNReal.one_ne_top)
  -- a box `D` of positive finite mass, equal to `B` off a finite set `T` outside which
  -- `μ i (B i) = 1`
  set T : Finset ι := (mem_cofinite.mp hμB).toFinset
  have hT (i : ι) (hi : i ∉ T) : μ i (B i) = 1 :=
    Classical.byContradiction fun h ↦ hi ((Set.Finite.mem_toFinset _).mpr h)
  obtain ⟨D, -, hDm, hDT, -, hpos, hlt⟩ := exists_compact_measurable_one_mem_interior B T μ
  have hDB : ∀ᶠ i in cofinite, D i = B i :=
    Eventually.mono T.finite_toSet.compl_mem_cofinite fun i hi ↦ hDT i (Finset.mem_coe.not.mp hi)
  have hsupp : Function.mulSupport (fun i ↦ μ i (D i)) ⊆ T := fun i hi ↦
    Classical.byContradiction fun hiT ↦ hi (by dsimp only; rw [hDT i hiT, hT i hiT])
  have hfin : Function.HasFiniteMulSupport fun i ↦ μ i (D i) := T.finite_toSet.subset hsupp
  have hDprod : ∏ᶠ i, μ i (D i) = ∏ i ∈ T, μ i (D i) :=
    finprod_eq_prod_of_mulSupport_subset _ hsupp
  -- the box `Π i, D iⁿ` and its preimage `(Π i, D i)ⁿ`
  have hD'B : ∀ᶠ i in cofinite, (univ.pi fun _ : n ↦ D i) = B' i :=
    hDB.mono fun i hi ↦ by rw [hB', hi]
  have hpre : Φ ⁻¹' box (fun i ↦ univ.pi fun _ : n ↦ D i) = univ.pi fun _ ↦ box D := by
    ext x
    simp only [mem_preimage, mem_box, mem_univ_pi, Φ, coe_piRestrictedProductContinuousMulEquiv,
      piRestrictedProduct_apply]
    exact forall_comm
  have hmeas : MeasurableSet (box fun i ↦ univ.pi fun _ : n ↦ D i :
      Set (Πʳ i, [n → G i, B' i])) :=
    measurableSet_box fun i ↦ MeasurableSet.univ_pi fun _ ↦ hDm i
  have hval : restrictedHaar B' (fun i ↦ Measure.pi fun _ : n ↦ μ i)
      (eventually_pi_subgroupPi_eq_one B μ hμB) (box fun i ↦ univ.pi fun _ : n ↦ D i) =
        (∏ᶠ i, μ i (D i)) ^ Fintype.card n := by
    rw [restrictedHaar_box_eq_finprod _ _ _ hD'B, finprod_pow hfin]
    simp only [Measure.pi_pi, Finset.prod_const, Finset.card_univ]
  refine ⟨(map_continuous Φ).measurable, isMulLeftInvariant_eq_of_apply_eq _ _
    (s := box fun i ↦ univ.pi fun _ : n ↦ D i) (by rw [hval, hDprod]; exact pow_ne_zero _ hpos.ne')
    (by rw [hval, hDprod]; exact ENNReal.pow_ne_top hlt.ne) ?_⟩
  rw [hval, map_apply (map_continuous Φ).measurable hmeas, hpre, Measure.pi_pi,
    restrictedHaar_box_eq_finprod _ _ _ hDB, Finset.prod_const, Finset.card_univ]

/-- **Integral of a product over the indices on a power of a restricted product.** Let
`f i : G iⁿ → 𝕜` be functions with `f i` the indicator of `B iⁿ` for all but finitely many `i`.
The integral of `x ↦ ∏ᶠ i, f i ((x j i)_j)` over `(Πʳ i, [G i, B i])ⁿ` for the product of `n`
copies of `restrictedHaar B μ` is the product of the integrals of the `f i` for the local product
measures. -/
@[to_additive (dont_translate := 𝕜) integral_pi_restrictedAddHaar_finprod
/-- **Integral of a product over the indices on a power of a restricted product.** Let
`f i : G iⁿ → 𝕜` be functions with `f i` the indicator of `B iⁿ` for all but finitely many `i`.
The integral of `x ↦ ∏ᶠ i, f i ((x j i)_j)` over `(Πʳ i, [G i, B i])ⁿ` for the product of `n`
copies of `restrictedAddHaar B μ` is the product of the integrals of the `f i` for the local
product measures. -/]
theorem integral_pi_restrictedHaar_finprod {𝕜 : Type*} [RCLike 𝕜] {f : ∀ i, (n → G i) → 𝕜}
    (hf : ∀ᶠ i in cofinite, f i = (univ.pi fun _ : n ↦ (B i : Set (G i))).indicator 1) :
    ∫ x, ∏ᶠ i, f i (fun j ↦ x j i) ∂Measure.pi (fun _ : n ↦ restrictedHaar B μ hμB) =
      ∏ᶠ i, ∫ y, f i y ∂Measure.pi fun _ : n ↦ μ i := by
  have _ : SecondCountableTopology (Πʳ i, [G i, B i]) :=
    secondCountableTopology_of_cofinite (.of_forall hBopen.out)
  set Φ := piRestrictedProductContinuousMulEquiv (n := n) (fun _ ↦ B) fun _ ↦ hBopen.out
  have h := (measurePreserving_piRestrictedProductContinuousMulEquiv B μ hμB).integral_comp
    Φ.toHomeomorph.measurableEmbedding fun y ↦ ∏ᶠ i, f i (y i)
  refine (integral_congr_ae (ae_of_all _ fun x ↦ finprod_congr fun i ↦
    congrArg (f i) (funext fun j ↦ ?_))).trans (h.trans (integral_restrictedHaar_finprod _ _ _ ?_))
  · rw [coe_piRestrictedProductContinuousMulEquiv, piRestrictedProduct_apply]
  · simpa only [Subgroup.coe_pi, Subgroup.coe_ofClass] using hf

end TauCeti
