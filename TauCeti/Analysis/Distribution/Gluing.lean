/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.Compact
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Gluing distributions and currents on an open cover

Let `Ω` be an open subset of a real normed space `E`, covered by open sets
`U i`. Suppose that for every `i` a continuous linear map `T i : 𝓓^{n}(U i, F) →L[ℝ] V` is given,
with values in a locally convex space `V`, and that these maps are compatible: `T i` and `T j`
agree on tests supported in `U i ∩ U j`. Then there is a unique continuous linear map
`S : 𝓓^{n}(Ω, F) →L[ℝ] V` whose restriction to each `U i` is `T i`
(`Distribution.existsUnique_gluing`). Restriction to an open subset is precomposition with the
extension by zero `TestFunction.monoCLM`.

With `F = ℝ` this glues distributions; with `F = E [⋀^Fin k]→L[ℝ] ℝ` and `V = ℝ` it glues
`k`-currents. The cover is arbitrary: it need not be locally finite or countable.

The glued map is `S φ = ∑ i ∈ s, T i (χ i • φ)` for finitely many smooth cutoffs `χ i`, supported in
`U i`, whose sum is one on the support of `φ`
(`IsCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one`). Compatibility shows that this
value does not depend on the cutoffs: for a second family `χ'`, both sums equal
`∑ i, ∑ j, T (χ i • χ' j • φ)`. Using one family of cutoffs for all tests supported in a fixed
compact set gives continuity for the LF topology. Uniqueness is the localization principle
`AddMonoidHom.eq_zero_of_locally_vanishing`. On an infinite-dimensional space every test function
is zero (`TestFunction.eq_zero_of_not_finiteDimensional`), and the glued map is zero.

The same cutoffs glue integral representations: if `T φ = ∫ φ • f` for real tests supported in
each member of an open cover of a set `W`, with one `f` locally integrable on `W`, then this holds
for every real test supported in `W` (`Distribution.apply_eq_integral_of_locally`). The set `W`
need not be open. Local continuous representatives agree on overlaps, since a continuous function
on an open set is determined by its integrals against the tests supported there
(`IsOpen.eqOn_of_integral_smul_eq`).

## Main declarations

* `Distribution.eq_of_forall_comp_monoCLM_eq`: continuous linear maps on tests on `Ω` which agree
  after restriction to every member of an open cover are equal.
* `Distribution.eq_of_forall_restrictCLM_eq`: the same for distributions, through their
  restrictions.
* `Distribution.existsUnique_gluing`: compatible continuous linear maps on the members of an open
  cover glue to a unique continuous linear map on the union.
* `Distribution.existsUnique_gluing_of_isScalarTower`: the glued map of compatible `𝕜`-linear
  maps is `𝕜`-linear, for instance complex linear on complex test functions.
* `Distribution.continuous_of_forall_restrictCLM`: a map into the distributions on `Ω` is
  continuous when its restrictions to the members of an open cover are.
* `IsOpen.eqOn_of_integral_smul_eq`: two functions continuous on an open set with the same
  integrals against the tests supported there agree on it.
* `Distribution.apply_eq_integral_of_locally`: local integral representations by one locally
  integrable function glue.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §2.2 (Localization),
  Theorem 2.2.4.
-/

public section

open Set TopologicalSpace TestFunction
open scoped Distributions ContDiff

namespace Distribution

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {Ω : Opens E} {n : ℕ∞} {ι : Type*} {U : ι → Opens E} {T : ∀ i, 𝓓^{n}(U i, F) →L[ℝ] V}

/-- Compatible local maps take the same value on tests on `U i` and `U j` that coincide as
functions. -/
private theorem apply_eq_apply_of_coe_eq
    (hT : ∀ i j (φ : 𝓓^{n}(U i ⊓ U j, F)), T i (monoCLM ℝ φ) = T j (monoCLM ℝ φ))
    {i j : ι} {φ : 𝓓^{n}(U i, F)} {ψ : 𝓓^{n}(U j, F)} (h : ⇑φ = ⇑ψ) : T i φ = T j ψ := by
  let θ : 𝓓^{n}(U i ⊓ U j, F) := ⟨φ, φ.contDiff, φ.hasCompactSupport,
    subset_inter φ.tsupport_subset (h ▸ ψ.tsupport_subset)⟩
  have hφ : monoCLM ℝ θ = φ := TestFunction.ext fun x ↦ by simp [θ]
  have hψ : monoCLM ℝ θ = ψ := TestFunction.ext fun x ↦ by simp [θ, h]
  rw [← hφ, ← hψ, hT]

/-- The value `∑ i ∈ s, T i (χ i • φ)` does not depend on the family of cutoffs `χ i`, supported
in `U i`, as long as they sum to one on the support of `φ`. -/
private theorem sum_cutoffCLM_eq
    (hT : ∀ i j (φ : 𝓓^{n}(U i ⊓ U j, F)), T i (monoCLM ℝ φ) = T j (monoCLM ℝ φ))
    {s s' : Finset ι} {χ χ' : ι → E → ℝ} (hχ : ∀ i, ContDiff ℝ n (χ i))
    (hχ' : ∀ i, ContDiff ℝ n (χ' i)) (hχU : ∀ i, tsupport (χ i) ∩ Ω ⊆ U i)
    (hχ'U : ∀ i, tsupport (χ' i) ∩ Ω ⊆ U i) (φ : 𝓓^{n}(Ω, F))
    (hs : ∀ x ∈ tsupport φ, ∑ i ∈ s, χ i x = 1) (hs' : ∀ x ∈ tsupport φ, ∑ j ∈ s', χ' j x = 1) :
    ∑ i ∈ s, T i (TestFunction.cutoffCLM (hχ i) (hχU i) φ) =
      ∑ j ∈ s', T j (TestFunction.cutoffCLM (hχ' j) (hχ'U j) φ) := by
  -- Both sides equal the double sum of `T (χ i • χ' j • φ)`, evaluated on `U i` or on `U j`.
  have hprod (i j : ι) : ContDiff ℝ n (χ i * χ' j) := (hχ i).mul (hχ' j)
  have hprodl (i j : ι) : tsupport (χ i * χ' j) ∩ Ω ⊆ U i :=
    (inter_subset_inter_left _ (tsupport_mul_subset_left)).trans (hχU i)
  have hprodr (i j : ι) : tsupport (χ i * χ' j) ∩ Ω ⊆ U j :=
    (inter_subset_inter_left _ (tsupport_mul_subset_right)).trans (hχ'U j)
  -- A cutoff `g` equals the sum of its products with a family summing to one near `tsupport φ`.
  have hsplit {W : Opens E} {g : E → ℝ} {t : Finset ι} {c : ι → E → ℝ} (hg : ContDiff ℝ n g)
      (hgW : tsupport g ∩ Ω ⊆ W) (hc : ∀ i, ContDiff ℝ n (c i * g))
      (hcW : ∀ i, tsupport (c i * g) ∩ Ω ⊆ W) (ht : ∀ x ∈ tsupport φ, ∑ i ∈ t, c i x = 1) :
      TestFunction.cutoffCLM hg hgW φ = ∑ i ∈ t, TestFunction.cutoffCLM (hc i) (hcW i) φ := by
    ext x
    by_cases hx : x ∈ tsupport φ
    · simp [← Finset.sum_smul, ht x hx, mul_smul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  calc ∑ i ∈ s, T i (TestFunction.cutoffCLM (hχ i) (hχU i) φ)
      = ∑ i ∈ s, ∑ j ∈ s', T i (TestFunction.cutoffCLM (hprod i j) (hprodl i j) φ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsplit (hχ i) (hχU i) (c := χ') (fun j ↦ (hχ' j).mul (hχ i))
          (fun j ↦ by simpa only [mul_comm] using hprodl i j) hs', map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg (T i) (TestFunction.ext fun x ↦ by
          simp [mul_comm])
    _ = ∑ i ∈ s, ∑ j ∈ s', T j (TestFunction.cutoffCLM (hprod i j) (hprodr i j) φ) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          apply_eq_apply_of_coe_eq hT (by ext x; simp)
    _ = ∑ j ∈ s', T j (TestFunction.cutoffCLM (hχ' j) (hχ'U j) φ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsplit (hχ' j) (hχ'U j) (c := χ) (fun i ↦ hprod i j) (fun i ↦ hprodr i j) hs, map_sum]

/-- **Locality.** Two continuous linear maps on tests on `Ω` are equal if their restrictions to
every member of an open cover `U` of `Ω` are equal. -/
theorem eq_of_forall_comp_monoCLM_eq (hU : ⨆ i, U i = Ω) {S S' : 𝓓^{n}(Ω, F) →L[ℝ] V}
    (h : ∀ i, S ∘L (monoCLM ℝ : 𝓓^{n}(U i, F) →L[ℝ] 𝓓^{n}(Ω, F)) = S' ∘L monoCLM ℝ) :
    S = S' := by
  have hzero := AddMonoidHom.eq_zero_of_locally_vanishing
    ((S : 𝓓^{n}(Ω, F) →+ V) - (S' : 𝓓^{n}(Ω, F) →+ V)) fun x hx ↦ ?_
  · ext φ
    simpa [sub_eq_zero] using DFunLike.congr_fun hzero φ
  · obtain ⟨i, hi⟩ : ∃ i, x ∈ U i := by
      simpa [← SetLike.mem_coe, ← hU, Opens.coe_iSup] using hx
    refine ⟨U i, (U i).isOpen, hi, fun φ hφ ↦ ?_⟩
    -- A test on `Ω` supported in `U i` is the extension of a test on `U i`.
    obtain ⟨ψ, rfl⟩ := exists_monoCLM_eq_of_tsupport_subset ℝ (hU ▸ le_iSup U i) hφ
    simpa [sub_eq_zero] using DFunLike.congr_fun (h i) ψ

/-- **Locality of distributions.** Two distributions on `Ω` are equal if their restrictions to
every member of an open cover `U` of `Ω` are equal. -/
theorem eq_of_forall_restrictCLM_eq [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (hU : ⨆ i, U i = Ω) {T T' : 𝓓'^{n}(Ω, V)}
    (h : ∀ i, (restrictCLM T : 𝓓'^{n}(U i, V)) = restrictCLM T') : T = T' := by
  have hzero := AddMonoidHom.eq_zero_of_locally_vanishing
    ((T : 𝓓^{n}(Ω, ℝ) →+ V) - (T' : 𝓓^{n}(Ω, ℝ) →+ V)) fun x hx ↦ ?_
  · ext φ
    simpa [sub_eq_zero] using DFunLike.congr_fun hzero φ
  · obtain ⟨i, hi⟩ : ∃ i, x ∈ U i := by
      simpa [← SetLike.mem_coe, ← hU, Opens.coe_iSup] using hx
    refine ⟨U i, (U i).isOpen, hi, fun φ hφ ↦ ?_⟩
    -- A test on `Ω` supported in `U i` is the extension of a test on `U i`.
    obtain ⟨ψ, rfl⟩ := exists_monoCLM_eq_of_tsupport_subset ℝ (hU ▸ le_iSup U i) hφ
    simpa [sub_eq_zero] using DFunLike.congr_fun (h i) ψ

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]

/-- **Gluing of distributions and currents.** Let the open sets `U i` cover `Ω`. Continuous linear
maps `T i` on tests on `U i` which agree on tests on every overlap `U i ⊓ U j` are the
restrictions of a unique continuous linear map on tests on `Ω`. -/
theorem existsUnique_gluing (hU : ⨆ i, U i = Ω)
    (hT : ∀ i j (φ : 𝓓^{n}(U i ⊓ U j, F)), T i (monoCLM ℝ φ) = T j (monoCLM ℝ φ)) :
    ∃! S : 𝓓^{n}(Ω, F) →L[ℝ] V, ∀ i, S ∘L monoCLM ℝ = T i := by
  classical
  by_cases hE : FiniteDimensional ℝ E
  swap
  · refine ⟨0, fun i ↦ ?_, fun S _ ↦ ?_⟩ <;> ext φ <;>
      simp [eq_zero_of_not_finiteDimensional φ hE]
  have hUΩ (i : ι) : U i ≤ Ω := hU ▸ le_iSup U i
  -- Finitely many smooth cutoffs subordinate to the cover summing to one on each compact `K ⊆ Ω`.
  choose s χ hχ' _ _ hsum using fun (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) ↦
    hK.exists_contDiff_tsupport_subset_finset_sum_eq_one (fun i ↦ (U i).isOpen)
      (by rwa [← Opens.coe_iSup, hU])
  have hχ K hK hKΩ i : ContDiff ℝ n (χ K hK hKΩ i) := (hχ' K hK hKΩ i).1.of_le (by simp)
  have hχU K hK hKΩ i : tsupport (χ K hK hKΩ i) ∩ Ω ⊆ U i :=
    inter_subset_left.trans (hχ' K hK hKΩ i).2.2
  -- The glued value on `φ`, computed with the cutoffs chosen for `tsupport φ`.
  let S₀ : 𝓓^{n}(Ω, F) → V := fun φ ↦
    ∑ i ∈ s _ φ.hasCompactSupport φ.tsupport_subset,
      T i (TestFunction.cutoffCLM (hχ _ φ.hasCompactSupport φ.tsupport_subset i)
        (hχU _ φ.hasCompactSupport φ.tsupport_subset i) φ)
  -- With cutoffs summing to one on `tsupport φ`, the sum computes `S₀ φ`.
  have hS₀ (φ : 𝓓^{n}(Ω, F)) (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
      (hφK : tsupport φ ⊆ K) :
      S₀ φ = ∑ i ∈ s K hK hKΩ, T i (TestFunction.cutoffCLM (hχ K hK hKΩ i) (hχU K hK hKΩ i) φ) :=
    sum_cutoffCLM_eq hT _ _ _ _ φ (hsum _ _ _) fun x hx ↦ hsum K hK hKΩ x (hφK hx)
  let S : 𝓓^{n}(Ω, F) →L[ℝ] V := TestFunction.limitCLM ℝ S₀
    (fun K hKΩ ↦ ∑ i ∈ s K K.isCompact hKΩ,
      T i ∘L TestFunction.cutoffCLM (hχ K K.isCompact hKΩ i) (hχU K K.isCompact hKΩ i) ∘L
        ofSupportedInCLM ℝ hKΩ)
    (fun K hKΩ f ↦ by
      simpa using hS₀ (ofSupportedIn hKΩ f) K K.isCompact hKΩ f.tsupport_subset)
  have hSapply (φ : 𝓓^{n}(Ω, F)) : S φ = S₀ φ := TestFunction.limitCLM_apply ..
  have hglue (i : ι) : S ∘L monoCLM ℝ = T i := by
    -- On a test `ψ` on `U i`, replace each cutoff on `U j` by the same cutoff on `U i`.
    ext ψ
    have hψΩ : ⇑(monoCLM ℝ ψ : 𝓓^{n}(Ω, F)) = ψ := by simp [hUΩ i]
    have hK : IsCompact (tsupport ψ) := ψ.hasCompactSupport
    have hKΩ : tsupport ψ ⊆ Ω := ψ.tsupport_subset.trans (hUΩ i)
    have hloc (j : ι) : tsupport (χ _ hK hKΩ j) ∩ U i ⊆ U i := inter_subset_right
    rw [ContinuousLinearMap.comp_apply, hSapply, hS₀ _ _ hK hKΩ (by rw [hψΩ])]
    calc ∑ j ∈ s _ hK hKΩ,
          T j (TestFunction.cutoffCLM (hχ _ hK hKΩ j) (hχU _ hK hKΩ j) (monoCLM ℝ ψ))
        = ∑ j ∈ s _ hK hKΩ, T i (TestFunction.cutoffCLM (hχ _ hK hKΩ j) (hloc j) ψ) :=
          Finset.sum_congr rfl fun j _ ↦
            apply_eq_apply_of_coe_eq hT (by ext x; simp [hψΩ])
      _ = T i ψ := by
          rw [← map_sum]
          congr 1
          ext x
          by_cases hx : x ∈ tsupport ψ
          · simp [← Finset.sum_smul, hsum _ hK hKΩ x hx]
          · simp [image_eq_zero_of_notMem_tsupport hx]
  exact ⟨S, hglue, fun S' hS' ↦
    eq_of_forall_comp_monoCLM_eq hU fun i ↦ (hS' i).trans (hglue i).symm⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [Module 𝕜 V] [IsScalarTower ℝ 𝕜 V] [ContinuousConstSMul 𝕜 V]

/-- **Gluing of `𝕜`-linear maps.** Let the open sets `U i` cover `Ω`. Continuous `𝕜`-linear maps
`L i` on tests on `U i` which agree on tests on every overlap `U i ⊓ U j` are the restrictions of a
unique continuous `𝕜`-linear map on tests on `Ω`. -/
theorem existsUnique_gluing_of_isScalarTower (hU : ⨆ i, U i = Ω)
    {L : ∀ i, 𝓓^{n}(U i, F) →L[𝕜] V}
    (hL : ∀ i j (φ : 𝓓^{n}(U i ⊓ U j, F)), L i (monoCLM 𝕜 φ) = L j (monoCLM 𝕜 φ)) :
    ∃! S : 𝓓^{n}(Ω, F) →L[𝕜] V, ∀ i, S ∘L monoCLM 𝕜 = L i := by
  obtain ⟨S, hS, -⟩ := existsUnique_gluing (T := fun i ↦ (L i).restrictScalars ℝ) hU hL
  have hSL (i : ι) (ψ : 𝓓^{n}(U i, F)) : S (monoCLM 𝕜 ψ) = L i ψ := DFunLike.congr_fun (hS i) ψ
  -- The real-linear glued map is `𝕜`-linear, since its restrictions `L i` are.
  have hsmul (c : 𝕜) (φ : 𝓓^{n}(Ω, F)) : S (c • φ) = c • S φ := by
    -- Multiplication by `c` on tests, as a continuous real-linear map.
    have hc {W : Opens E} (ψ : 𝓓^{n}(W, F)) :
        postcompCLM (c • ContinuousLinearMap.id 𝕜 F) ψ = c • ψ :=
      TestFunction.ext fun _ ↦ by simp
    have h := eq_of_forall_comp_monoCLM_eq hU
      (S := S ∘L (postcompCLM (c • ContinuousLinearMap.id 𝕜 F)).restrictScalars ℝ)
      (S' := (c • ContinuousLinearMap.id 𝕜 V).restrictScalars ℝ ∘L S) fun i ↦ by
        ext ψ
        have h := hSL i (c • ψ)
        rw [map_smul (monoCLM 𝕜), map_smul (L i), ← hSL i ψ] at h
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hc]
        exact h
    simpa [hc] using DFunLike.congr_fun h φ
  let S𝕜 : 𝓓^{n}(Ω, F) →L[𝕜] V :=
    { toFun := S
      map_add' := map_add S
      map_smul' := hsmul
      cont := S.continuous }
  refine ⟨S𝕜, fun i ↦ ContinuousLinearMap.ext (hSL i), fun S' hS' ↦ ?_⟩
  have h := eq_of_forall_comp_monoCLM_eq hU (S := S'.restrictScalars ℝ) (S' := S) fun i ↦
    ContinuousLinearMap.ext fun ψ ↦ (DFunLike.congr_fun (hS' i) ψ).trans (hSL i ψ).symm
  exact ContinuousLinearMap.ext fun φ ↦ DFunLike.congr_fun h φ

/-! ### Continuity is local -/

section Continuity

open Filter
open scoped Topology

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℝ W] [FiniteDimensional ℝ E]

/-- **Continuity into distributions is local.** Let the open sets `U i` cover `Ω`. A map into the
distributions on `Ω`, with their topology of uniform convergence on compact sets of tests, is
continuous when its restrictions to all the `U i` are. On the tests supported in a compact set `K`,
a distribution `T` is `∑ i, T|_{U i} (χ i •)` for finitely many smooth cutoffs `χ i` supported in
`U i` and summing to one on `K`, and the right-hand side depends continuously on the
restrictions. -/
theorem continuous_of_forall_restrictCLM {X : Type*} [TopologicalSpace X] (hU : ⨆ i, U i = Ω)
    {g : X → 𝓓'^{n}(Ω, W)}
    (hg : ∀ i, Continuous fun x ↦ (restrictCLM (g x) : 𝓓'^{n}(U i, W))) : Continuous g := by
  have hUΩ (i : ι) : U i ≤ Ω := hU ▸ le_iSup U i
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine CompactConvergenceCLM.hasBasis_nhds_zero.tendsto_right_iff.2 fun ⟨Q, N⟩ ⟨hQ, hN⟩ ↦ ?_
  -- Cutoffs subordinate to the cover summing to one on a compact set containing the supports of
  -- the tests of `Q`.
  obtain ⟨K, hKΩ, hQK⟩ := exists_compacts_forall_tsupport_subset_of_isCompact hQ
  obtain ⟨s, χ, hχ, -, -, hsum⟩ := K.isCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one
    (fun i ↦ (U i).isOpen) (by rwa [← Opens.coe_iSup, hU])
  have hχn (i : ι) : ContDiff ℝ n (χ i) := (hχ i).1.of_le (by simp)
  have hχU (i : ι) : tsupport (χ i) ∩ Ω ⊆ U i := inter_subset_left.trans (hχ i).2.2
  -- Reassembling a distribution on `Ω` from its restrictions, by these cutoffs.
  let L : 𝓓'^{n}(Ω, W) → 𝓓'^{n}(Ω, W) := fun T ↦ ∑ i ∈ s,
    (TestFunction.cutoffCLM (F := ℝ) (hχn i) (hχU i)).precompCompactConvergenceCLM W
      (restrictCLM T)
  -- It does not change distributions on the tests supported in `K`.
  have hL (T : 𝓓'^{n}(Ω, W)) {φ : 𝓓^{n}(Ω, ℝ)} (hφ : tsupport φ ⊆ K) : L T φ = T φ := by
    have hφs : ∑ i ∈ s, monoCLM ℝ (TestFunction.cutoffCLM (hχn i) (hχU i) φ : 𝓓^{n}(U i, ℝ)) =
        φ := by
      ext x
      by_cases hx : x ∈ tsupport φ
      · simp [hUΩ, ← Finset.sum_mul, hsum x (hφ hx)]
      · simp [hUΩ, image_eq_zero_of_notMem_tsupport hx]
    have hLφ : L T φ = ∑ i ∈ s, T (monoCLM ℝ (TestFunction.cutoffCLM (hχn i) (hχU i) φ :
        𝓓^{n}(U i, ℝ))) := by
      rw [sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ restrictCLM_apply T _
    rw [hLφ, ← map_sum, hφs]
  have hcont : Continuous fun x ↦ L (g x) :=
    continuous_finsetSum _ fun i _ ↦ (ContinuousLinearMap.continuous _).comp (hg i)
  have h := (tendsto_sub_nhds_zero_iff.2 (hcont.tendsto x₀)).eventually
    ((CompactConvergenceCLM.hasBasis_nhds_zero (σ := RingHom.id ℝ)).mem_of_mem (i := (Q, N))
      ⟨hQ, hN⟩)
  filter_upwards [h] with x hx φ hφ
  have := hx φ hφ
  rwa [sub_apply, hL _ (hQK φ hφ), hL _ (hQK φ hφ), ← sub_apply] at this

end Continuity

end Distribution

/-! ### Gluing integral representations -/

section Integral

open MeasureTheory Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {μ : Measure E}

/-- Two functions continuous on an open set `U ⊆ Ω` that give the same integral with respect to
`μ` against every real test function supported in `U` agree on `U`, when `μ` is locally finite
and charges every nonempty open set. -/
theorem IsOpen.eqOn_of_integral_smul_eq [FiniteDimensional ℝ E] [CompleteSpace F]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) {f g : E → F} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → ∫ y, φ y • f y ∂μ = ∫ y, φ y • g y ∂μ) :
    EqOn f g U := by
  let U' : Opens E := ⟨U, hU⟩
  have hUΩ' : U' ≤ Ω := hUΩ
  have hfU := hf.locallyIntegrableOn (μ := μ) hU.measurableSet
  have hgU := hg.locallyIntegrableOn (μ := μ) hU.measurableSet
  refine Measure.eqOn_open_of_ae_eq (ofFun_injective (Ω := U') (n := ⊤) hfU hgU ?_) hU hf hg
  -- A test function on `U` is a test function on `Ω` supported in `U`.
  ext ψ
  have hψ : (TestFunction.monoCLM ℝ ψ : 𝓓(Ω, ℝ)) = (ψ : E → ℝ) := by
    simp [TestFunction.monoCLM_apply, hUΩ']
  rw [ofFun_apply hfU, ofFun_apply hgU, ← hψ]
  exact h _ (hψ ▸ ψ.tsupport_subset)

namespace Distribution

omit [BorelSpace E] in
/-- **Integral representations glue.** If `f` is locally integrable on a set `W` and every point
of `W` has an open neighbourhood on whose supported real test functions `T` is integration against
`f` with respect to `μ`, then `T φ = ∫ φ • f ∂μ` for every real test function `φ` supported in
`W`. The set `W` need not be open. -/
theorem apply_eq_integral_of_locally [OpensMeasurableSpace E] {n : ℕ∞} {T : 𝓓'^{n}(Ω, F)}
    {W : Set E} {f : E → F} (hf : LocallyIntegrableOn f W μ)
    (h : ∀ x ∈ W, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ φ : 𝓓^{n}(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y ∂μ)
    {φ : 𝓓^{n}(Ω, ℝ)} (hφ : tsupport φ ⊆ W) : T φ = ∫ y, φ y • f y ∂μ := by
  classical
  choose U hU hxU hT using fun x : W ↦ h x x.property
  obtain ⟨s, ψ, hψ, hsum, hψφ⟩ := φ.exists_sum_subordinate U hU
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hφ hy⟩, hxU _⟩
  -- Each piece vanishes where `φ` does, so it is supported in `tsupport φ ⊆ W`.
  have hψW (i : s) : tsupport (ψ i) ⊆ W :=
    (closure_minimal (fun x hx ↦ subset_tsupport φ <| norm_pos_iff.1 <|
      (norm_pos_iff.2 hx).trans_le (hψφ i x)) (isClosed_tsupport φ)).trans hφ
  have hint (i : s) : Integrable (fun y ↦ ψ i y • f y) μ :=
    hf.integrable_smul_left_of_hasCompactSupport (ψ i).continuous.continuousOn
      (ψ i).hasCompactSupport (hψW i)
  rw [← hsum, map_sum,
    Finset.sum_congr rfl fun (i : s) _ ↦ hT i (ψ i) (hψ i),
    ← integral_finsetSum _ fun i _ ↦ hint i]
  simp [Finset.sum_smul]

end Distribution

end Integral
