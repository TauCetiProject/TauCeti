/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Existence
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Operators modulo order `-∞` as compatible families of full symbols

Let `M` be a manifold modelled on `ℝⁿ` and `eᵢ` a family of charts of its maximal atlas. A family
`aᵢ` of classical symbols of order `m` is **compatible** (`TauCeti.compatibleChartSymbols`) when
`aᵢ` in `eᵢ` and `aⱼ` in `eⱼ` agree on every chart overlap modulo order `-∞`
(`TauCeti.IsChartSymbolCompatible`). The compatible families form a complex vector space, and they
contain the **smoothing families** (`TauCeti.smoothingChartSymbols`), whose chart quantizations all
have order `-∞`. The full symbols of one operator in the charts `eᵢ` form a compatible family.

Fix cutoffs `φᵢ` in the charts whose pullbacks add up to `1` and cutoffs `ψᵢ` equal to `1` near
the supports of the `φᵢ`, with locally finite chart preimages. The patched quantization
`Q(a) = ∑ᵢ φᵢ Op_{eᵢ}(aᵢ) ψᵢ` (`TauCeti.patchedQuantization`) is linear in the family
(`TauCeti.patchedQuantizationLinearMap`), and this file shows that it identifies compatible
families modulo smoothing families with classical pseudodifferential operators of order `m` modulo
operators of order `-∞`, the composition of operators corresponding to the composition `#` of
symbols chart by chart:

* `forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators`
  (in the namespace `TauCeti`): a compatible family is the family of full symbols of an
  operator `P` exactly when `P - Q(a)` has order `-∞`;
* `TauCeti.patchedQuantization_mem_smoothingPseudodifferentialOperators_iff`: for a compatible
  family `a`, the operator `Q(a)` has order `-∞` exactly when `a` is a smoothing family;
* `TauCeti.patchedQuantizationQuotientEquiv`: if every operator of order `m` has a full symbol in
  each chart `eᵢ`, as it does in charts relatively compact in larger charts
  (`TauCeti.exists_hasChartFullSymbol`), then `Q` induces a linear equivalence from the compatible
  families modulo the smoothing families onto `Ψ^m / Ψ^{-∞}`, whose inverse sends the class of an
  operator to the class of its full symbols
  (`TauCeti.patchedQuantizationQuotientEquiv_symm_mk`);
* `exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasChartFullSymbol`, in the
  namespace `TauCeti`: on a σ-compact manifold, such charts and cutoffs exist;
* `patchedQuantization_comp_patchedQuantization_sub_mem_smoothingPseudodifferentialOperators`, in
  the namespace `TauCeti`: if `a` and `b` are compatible and `cᵢ ∼ ∑ₖ sharpTerm aᵢ bᵢ k` in each
  chart, then `c` is compatible and `Q(a) ∘ Q(b) - Q(c)` has order `-∞`. So the composition of
  operators modulo order `-∞` is the chartwise composition `#` of full symbols.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 and Definition 18.1.20.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2.
-/

public section

noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {m m' : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-! ### Compatible and smoothing families -/

/-- The **compatible families** of classical symbols of order `m` in the charts `eᵢ`: the families
`aᵢ` such that `aᵢ` in `eᵢ` and `aⱼ` in `eⱼ` are compatible (`TauCeti.IsChartSymbolCompatible`)
for all `i` and `j`. -/
def compatibleChartSymbols (m : ℝ) : Submodule ℂ (ι → ClassicalSymbol n ℂ ℂ m) where
  carrier := {a | ∀ i j, IsChartSymbolCompatible (he i) (a i) (he j) (a j)}
  zero_mem' i j :=
    (hasChartFullSymbol_zero (he i)).isChartSymbolCompatible (hasChartFullSymbol_zero (he j))
  add_mem' ha hb i j := (ha i j).add (hb i j)
  smul_mem' c _ ha i j := (ha i j).smul c

theorem mem_compatibleChartSymbols_iff {a : ι → ClassicalSymbol n ℂ ℂ m} :
    a ∈ compatibleChartSymbols he m ↔
      ∀ i j, IsChartSymbolCompatible (he i) (a i) (he j) (a j) :=
  Iff.rfl

/-- The full symbols of one operator in the charts `eᵢ` form a compatible family. -/
theorem mem_compatibleChartSymbols_of_forall_hasChartFullSymbol {a : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ i, HasChartFullSymbol P (he i) (a i)) : a ∈ compatibleChartSymbols he m :=
  fun i j ↦ (ha i).isChartSymbolCompatible (ha j)

/-- The **smoothing families** of classical symbols of order `m` in the charts `eᵢ`: the families
`aᵢ` all of whose chart quantizations `φ Op_{eᵢ}(aᵢ) ψ` have order `-∞`, that is, the families of
full symbols of the zero operator
(`TauCeti.mem_smoothingChartSymbols_iff_forall_hasChartFullSymbol`). -/
def smoothingChartSymbols (m : ℝ) : Submodule ℂ (ι → ClassicalSymbol n ℂ ℂ m) where
  carrier := {a | ∀ i φ ψ, (e i).chartQuantization (he i) φ ψ (a i) ∈
    smoothingPseudodifferentialOperators}
  zero_mem' i := hasChartFullSymbol_zero_iff.1 (hasChartFullSymbol_zero (he i))
  add_mem' {a b} ha hb i := hasChartFullSymbol_zero_iff.1 (by
    simpa only [add_zero, Pi.add_apply] using
      (hasChartFullSymbol_zero_iff.2 (ha i)).add (hasChartFullSymbol_zero_iff.2 (hb i)))
  smul_mem' c a ha i := hasChartFullSymbol_zero_iff.1 (by
    simpa only [smul_zero, Pi.smul_apply] using (hasChartFullSymbol_zero_iff.2 (ha i)).smul c)

theorem mem_smoothingChartSymbols_iff {a : ι → ClassicalSymbol n ℂ ℂ m} :
    a ∈ smoothingChartSymbols he m ↔ ∀ i φ ψ,
      (e i).chartQuantization (he i) φ ψ (a i) ∈ smoothingPseudodifferentialOperators :=
  Iff.rfl

/-- A family is smoothing exactly when it is the family of full symbols of the zero operator. -/
theorem mem_smoothingChartSymbols_iff_forall_hasChartFullSymbol
    {a : ι → ClassicalSymbol n ℂ ℂ m} :
    a ∈ smoothingChartSymbols he m ↔ ∀ i, HasChartFullSymbol 0 (he i) (a i) :=
  forall_congr' fun _ ↦ hasChartFullSymbol_zero_iff.symm

/-- Smoothing families are compatible. -/
theorem smoothingChartSymbols_le_compatibleChartSymbols :
    smoothingChartSymbols he m ≤ compatibleChartSymbols he m := fun _ ha ↦
  mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he
    ((mem_smoothingChartSymbols_iff_forall_hasChartFullSymbol he).1 ha)

/-! ### The patched quantization of compatible families -/

variable (φ ψ : (i : ι) → 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))

/-- The patched quantization `a ↦ ∑ᵢ φᵢ Op_{eᵢ}(aᵢ) ψᵢ` (`TauCeti.patchedQuantization`) of
families of classical symbols of order `m`, as a complex-linear map. -/
def patchedQuantizationLinearMap (m : ℝ) :
    (ι → ClassicalSymbol n ℂ ℂ m) →ₗ[ℂ]
      (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) where
  toFun a := patchedQuantization he φ ψ a hS
  map_add' a b := patchedQuantization_eq_add he φ ψ (a + b) hS fun i ↦ by
    rw [Pi.add_apply, ClassicalSymbol.toSymbol_add, Symbol.coefficient_add]
  map_smul' c a := patchedQuantization_eq_smul he φ ψ (c • a) c hS fun i ↦ by
    rw [Pi.smul_apply, ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul]

@[simp]
theorem patchedQuantizationLinearMap_apply (a : ι → ClassicalSymbol n ℂ ℂ m) :
    patchedQuantizationLinearMap he φ ψ hS m a = patchedQuantization he φ ψ a hS :=
  (rfl)

variable {φ ψ} [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
  (hψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
include hφ hψ

/-- **The operators with given full symbols.** Let `φᵢ` be chart cutoffs whose pullbacks add up to
`1` and `ψᵢ` cutoffs equal to `1` near their supports, with locally finite chart preimages. A
compatible family `aᵢ` of classical symbols of order `m` is the family of full symbols in the
charts `eᵢ` of a classical pseudodifferential operator `P` of order `m` exactly when `P` differs
from the patched quantization `∑ᵢ φᵢ Op_{eᵢ}(aᵢ) ψᵢ` by an operator of order `-∞`. -/
theorem
    forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) {a : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : a ∈ compatibleChartSymbols he m) :
    (∀ i, HasChartFullSymbol P (he i) (a i)) ↔
      P - patchedQuantization he φ ψ a hS ∈ smoothingPseudodifferentialOperators := by
  have hQ (i : ι) : HasChartFullSymbol (patchedQuantization he φ ψ a hS) (he i) (a i) :=
    hasChartFullSymbol_patchedQuantization he φ ψ a hS hφ hψ (he i) fun j ↦ ha j i
  refine ⟨fun hPa ↦ (sub_mem_smoothingPseudodifferentialOperators_iff_hasChartFullSymbol hP
    (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ a hS) he
    (exists_mem_source_of_finsum_complexCutoffPullback_eq_one he φ hφ) hPa).2 hQ,
    fun h i ↦ (hQ i).of_sub_mem ?_⟩
  rw [← neg_sub]
  exact neg_mem h

/-- **The kernel of the patched quantization.** For a compatible family `a`, the patched
quantization `∑ᵢ φᵢ Op_{eᵢ}(aᵢ) ψᵢ` has order `-∞` exactly when `a` is a smoothing family. -/
theorem patchedQuantization_mem_smoothingPseudodifferentialOperators_iff
    {a : ι → ClassicalSymbol n ℂ ℂ m} (ha : a ∈ compatibleChartSymbols he m) :
    patchedQuantization he φ ψ a hS ∈ smoothingPseudodifferentialOperators ↔
      a ∈ smoothingChartSymbols he m := by
  rw [mem_smoothingChartSymbols_iff_forall_hasChartFullSymbol,
    forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
      he hS hφ hψ (zero_mem _) ha,
    zero_sub, neg_mem_iff]

/-- **The composition of compatible families.** Let `a` and `b` be compatible families of
classical symbols of orders `m'` and `m`, and `cᵢ ∼ ∑ₖ sharpTerm aᵢ bᵢ k` an asymptotic sum of the
terms of the composition expansion in each chart. Then `cᵢ` is a full symbol in `eᵢ` of the
composition of the patched quantizations of `a` and `b`. -/
theorem hasChartFullSymbol_patchedQuantization_comp_patchedQuantization
    {a : ι → ClassicalSymbol n ℂ ℂ m'} {b : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : a ∈ compatibleChartSymbols he m') (hb : b ∈ compatibleChartSymbols he m)
    {c : ι → ClassicalSymbol n ℂ ℂ (m' + m)}
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (c i).toSymbol) ((a i).toSymbol.sharpTerm (b i).toSymbol))
    (i : ι) :
    HasChartFullSymbol (patchedQuantization he φ ψ a hS ∘ₗ patchedQuantization he φ ψ b hS) (he i)
      (c i) :=
  (hasChartFullSymbol_patchedQuantization he φ ψ a hS hφ hψ (he i) fun j ↦ ha j i).comp
    (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ a hS)
    (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ b hS)
    (hasChartFullSymbol_patchedQuantization he φ ψ b hS hφ hψ (he i) fun j ↦ hb j i) (hc i)

include hS in
/-- The chartwise composition `#` of two compatible families is compatible: if `a` and `b` are
compatible families of classical symbols of orders `m'` and `m`, then so is every family `c` with
`cᵢ ∼ ∑ₖ sharpTerm aᵢ bᵢ k` in each chart, for charts `eᵢ` carrying cutoffs as above. -/
theorem mem_compatibleChartSymbols_of_forall_isAsymptoticSum_sharpTerm
    {a : ι → ClassicalSymbol n ℂ ℂ m'} {b : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : a ∈ compatibleChartSymbols he m') (hb : b ∈ compatibleChartSymbols he m)
    {c : ι → ClassicalSymbol n ℂ ℂ (m' + m)}
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (c i).toSymbol) ((a i).toSymbol.sharpTerm (b i).toSymbol)) :
    c ∈ compatibleChartSymbols he (m' + m) :=
  mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he
    (hasChartFullSymbol_patchedQuantization_comp_patchedQuantization he hS hφ hψ ha hb hc)

/-- **Composition is the chartwise composition of full symbols.** Let `a` and `b` be compatible
families of classical symbols of orders `m'` and `m`, and `cᵢ ∼ ∑ₖ sharpTerm aᵢ bᵢ k` in each
chart. Then the composition of the patched quantizations of `a` and `b` differs from the patched
quantization of `c` by an operator of order `-∞`. -/
theorem patchedQuantization_comp_patchedQuantization_sub_mem_smoothingPseudodifferentialOperators
    {a : ι → ClassicalSymbol n ℂ ℂ m'} {b : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : a ∈ compatibleChartSymbols he m') (hb : b ∈ compatibleChartSymbols he m)
    {c : ι → ClassicalSymbol n ℂ ℂ (m' + m)}
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (c i).toSymbol) ((a i).toSymbol.sharpTerm (b i).toSymbol)) :
    patchedQuantization he φ ψ a hS ∘ₗ patchedQuantization he φ ψ b hS -
        patchedQuantization he φ ψ c hS ∈ smoothingPseudodifferentialOperators :=
  (forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
    he hS hφ hψ (comp_mem_classicalPseudodifferentialOperators
      (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ a hS)
      (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ b hS))
    (mem_compatibleChartSymbols_of_forall_isAsymptoticSum_sharpTerm he hS hφ hψ ha hb hc)).1
    (hasChartFullSymbol_patchedQuantization_comp_patchedQuantization he hS hφ hψ ha hb hc)

omit hφ hψ in
/-- On a σ-compact manifold, charts in which every operator has full symbols carry cutoffs as in
`TauCeti.patchedQuantizationQuotientEquiv`. -/
theorem exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasChartFullSymbol
    [SigmaCompactSpace M] :
    ∃ (κ : Type u) (e : κ → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ : (i : κ) → 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      (LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) ∧
        (∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1) ∧
        (∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1) ∧
        ∀ (m : ℝ) (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
          P ∈ classicalPseudodifferentialOperators m → ∀ i,
            ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P (he i) a := by
  obtain ⟨e₀, he₀, hx, hfull⟩ := exists_forall_hasChartFullSymbol (n := n) (M := M)
  obtain ⟨κ, c, ρ, W, hW, hWf, hρ⟩ :=
    exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source e₀ he₀ hx
  -- Cutoffs `χᵢ` equal to `1` near the supports of the `ρᵢ`, supported in the `Wᵢ`.
  choose χ _ hχ hχW using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e₀ (c i)).target, (e₀ (c i)).open_target⟩) (ρ i).hasCompactSupport.isCompact
    (hW i).1 (hW i).2.1 (hW i).2.2
  refine ⟨κ, fun i ↦ e₀ (c i), fun i ↦ he₀ (c i), ρ, χ,
    hWf.subset fun i ↦ image_mono (union_subset (hW i).2.1 (hχW i)), fun x ↦ ?_, hχ,
    fun m P hP i ↦ hfull m P hP (c i)⟩
  rw [finsum_complexCutoffPullback_one_apply (fun i ↦ he₀ (c i)), hρ x, Complex.ofReal_one]

/-! ### Operators modulo order `-∞` -/

omit hφ hψ in
/-- The patched quantization of compatible families, followed by the projection to operators
modulo order `-∞`, as a linear map to the classes of the operators of order `m`. -/
private def patchedQuantizationMkQ :
    compatibleChartSymbols he m →ₗ[ℂ] (classicalPseudodifferentialOperators (M := M) m).map
      (smoothingPseudodifferentialOperators (n := n) (M := M)).mkQ :=
  ((smoothingPseudodifferentialOperators (n := n) (M := M)).mkQ ∘ₗ
    patchedQuantizationLinearMap he φ ψ hS m ∘ₗ (compatibleChartSymbols he m).subtype).codRestrict _
      fun a ↦ by
        simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
          patchedQuantizationLinearMap_apply] using Submodule.mem_map_of_mem
            (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ
              (a : ι → ClassicalSymbol n ℂ ℂ m) hS)

private theorem ker_patchedQuantizationMkQ :
    LinearMap.ker (patchedQuantizationMkQ he hS (m := m)) =
      (smoothingChartSymbols he m).comap (compatibleChartSymbols he m).subtype := by
  refine Submodule.ext fun a ↦ ?_
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    ← patchedQuantization_mem_smoothingPseudodifferentialOperators_iff he hS hφ hψ a.property,
    ← Submodule.Quotient.mk_eq_zero, ← Subtype.coe_inj, patchedQuantizationMkQ,
    LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, patchedQuantizationLinearMap_apply, Submodule.mkQ_apply,
    Submodule.coe_zero]

private theorem surjective_patchedQuantizationMkQ
    (hfull : ∀ i, ∀ P ∈ classicalPseudodifferentialOperators m,
      ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P (he i) a) :
    Function.Surjective (patchedQuantizationMkQ he hS (m := m)) := by
  rintro ⟨_, P, hP, rfl⟩
  choose a ha using fun i ↦ hfull i P hP
  have hac := mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he ha
  refine ⟨⟨a, hac⟩, Subtype.ext ((Submodule.Quotient.eq _).2 ?_)⟩
  rw [← neg_mem_iff, neg_sub]
  refine Iff.mp ?_ ha
  exact
    forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
      he hS hφ hψ hP hac

/-- **Operators modulo order `-∞` are compatible families of full symbols modulo smoothing
families.** Let `eᵢ` be charts in which every classical pseudodifferential operator of order `m`
has a full symbol, as relatively compact charts do (`TauCeti.exists_hasChartFullSymbol`), with
cutoffs `φᵢ` whose pullbacks add up to `1` and cutoffs `ψᵢ` equal to `1` near their supports, with
locally finite chart preimages. The patched quantization `a ↦ ∑ᵢ φᵢ Op_{eᵢ}(aᵢ) ψᵢ` induces a
linear equivalence from the compatible families of classical symbols of order `m` modulo the
smoothing families onto the classes modulo order `-∞` of the classical pseudodifferential
operators of order `m`. Its inverse sends the class of an operator to the class of the family of
its full symbols (`TauCeti.patchedQuantizationQuotientEquiv_symm_mk`). -/
def patchedQuantizationQuotientEquiv
    (hfull : ∀ i, ∀ P ∈ classicalPseudodifferentialOperators m,
      ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P (he i) a) :
    (compatibleChartSymbols he m ⧸
        (smoothingChartSymbols he m).comap (compatibleChartSymbols he m).subtype) ≃ₗ[ℂ]
      (classicalPseudodifferentialOperators (M := M) m).map
        (smoothingPseudodifferentialOperators (n := n) (M := M)).mkQ :=
  (Submodule.quotEquivOfEq _ _ (ker_patchedQuantizationMkQ he hS hφ hψ).symm).trans
    ((patchedQuantizationMkQ he hS).quotKerEquivOfSurjective
      (surjective_patchedQuantizationMkQ he hS hφ hψ hfull))

variable (hfull : ∀ i, ∀ P ∈ classicalPseudodifferentialOperators m,
  ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P (he i) a)

/-- The class of a compatible family goes to the class of its patched quantization. -/
@[simp]
theorem coe_patchedQuantizationQuotientEquiv_mk (a : compatibleChartSymbols he m) :
    (patchedQuantizationQuotientEquiv he hS hφ hψ hfull (Submodule.Quotient.mk a) :
        (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ⧸ smoothingPseudodifferentialOperators) =
      Submodule.Quotient.mk (patchedQuantization he φ ψ (a : ι → ClassicalSymbol n ℂ ℂ m) hS) := by
  rw [patchedQuantizationQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, patchedQuantizationMkQ,
    LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, patchedQuantizationLinearMap_apply, Submodule.mkQ_apply]

/-- The class of an operator goes to the class of the family of its full symbols. -/
theorem patchedQuantizationQuotientEquiv_symm_mk (hP : P ∈ classicalPseudodifferentialOperators m)
    {a : ι → ClassicalSymbol n ℂ ℂ m} (ha : ∀ i, HasChartFullSymbol P (he i) (a i)) :
    (patchedQuantizationQuotientEquiv he hS hφ hψ hfull).symm
        ⟨Submodule.Quotient.mk P, Submodule.mem_map_of_mem hP⟩ =
      Submodule.Quotient.mk ⟨a, mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he ha⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [coe_patchedQuantizationQuotientEquiv_mk, Submodule.Quotient.eq]
  refine Iff.mp ?_ ha
  exact
    forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
      he hS hφ hψ hP (mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he ha)

end TauCeti
