/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Restrict
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import TauCeti.Algebra.Homology.Embedding.Restriction.Sequence
import TauCeti.Algebra.Category.ModuleCat.Basic

/-!
# The critical-value filtration of the Bott complex

A Morse–Bott function `f` gives Bott chain data (`TauCeti.BottChainData`): the critical
components `C`, with chains `M C` graded by `S C`, and the pushforwards `P_CD` along the Bott
trajectories from `C` to `D`, out of which the Bott complex is built
(`TauCeti.BottChainData.chainComplex`). Every nonconstant trajectory strictly lowers `f`, so for
the values `v C = f(C)` a nonzero pushforward strictly lowers the value:
`v C ≤ v D → P_CD = 0` (the hypothesis `hv` below, which also excludes self-pushforwards). The
Bott complex is therefore filtered by critical values. Building on the restriction of the Bott
complex to sets of components (`TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Restrict`), this
file constructs this filtration and studies its spectral sequence, for any such data.

* **Values in a set.** For an order-connected set `s` of values, no broken trajectory between two
  components with value in `s` escapes `s`, which gives the Bott complex
  `TauCeti.BottChainData.complexOn` of the components with value in `s`. For `a ≤ b` the
  sublevel `Iic a`, the sublevel `Iic b` and the band `Ioc a b` give the short exact sequence
  `0 → C(Iic a) → C(Iic b) → C(Ioc a b) → 0` (`TauCeti.BottChainData.bandSequence_shortExact`),
  and two adjacent bands give the short exact sequence
  `0 → C(Ioc a b) → C(Ioc a c) → C(Ioc b c) → 0`
  (`TauCeti.BottChainData.adjacentBandSequence_shortExact`).
* **The critical-value spectral sequence.** For a monotone sequence `a : ℤ → ℝ` of cut values,
  the complexes of the sublevels `Iic (a q)` form an increasing filtration of the Bott complex
  (`TauCeti.BottChainData.filtration`), regraded as a cochain complex along `n ↦ -n`. On the
  first page of its spectral sequence (`TauCeti.BottChainData.spectralSequence`; numbered `2` in
  the indexing of `CochainComplex.spectralSequence`), the object at `(p, q)` with `p + q = -n` is
  the homology in total degree `n` of the band `Ioc (a q) (a (q + 1))`
  (`TauCeti.BottChainData.spectralSequenceFirstPageXIso`). If some `a q` lies below and some
  `a q'` above all critical values, the filtration is finite and the spectral sequence converges
  strongly to the homology of the Bott complex: on late enough pages the object at `(p, q)` is
  the graded piece of the induced filtration of the homology in total degree `-(p + q)`
  (`TauCeti.BottChainData.spectralSequencePageXIsoGraded`, with abutment
  `TauCeti.BottChainData.filtrationAbutmentIso`). The extension data of this filtration of the
  homology are kept: no splitting is asserted.

The decomposition of bands with a single critical value into their components is in
`TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Component`. The same construction for the Morse
complex, whose components are the critical points, is
`TauCeti.MorseBoundaryCoeffs.spectralSequence`. Identifying the abutment with the singular homology
of the manifold, and comparing this spectral sequence with that of the filtration of the manifold
by sublevel sets, are not attempted here.

## Main declarations

* `TauCeti.BottChainData.complexOn`: the Bott complex of the components with value in an
  order-connected set.
* `TauCeti.BottChainData.bandSequence_shortExact`,
  `TauCeti.BottChainData.adjacentBandSequence_shortExact`: the short exact sequences of two
  sublevels and the band between them, and of two adjacent bands.
* `TauCeti.BottChainData.filtration`, `TauCeti.BottChainData.spectralSequence`: the
  critical-value filtration of the Bott complex and its spectral sequence.
* `TauCeti.BottChainData.spectralSequenceFirstPageXIso`: its first page.
* `TauCeti.BottChainData.isZero_spectralSequence_page_two_X_of_forall_eq_zero`: its first page
  vanishes in the total degrees in which the Bott complex vanishes.
* `TauCeti.BottChainData.filtrationAbutmentIso`,
  `TauCeti.BottChainData.spectralSequencePageXIsoGraded`: its convergence to the homology of the
  Bott complex.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 (the spectral sequence of a filtered complex).
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {ι : Type*} {M : ι → Type*} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] [Fintype ι] (B : BottChainData R ι M)

/-! ### Chains with critical values in a set -/

section Value

open Set

variable (v : ι → ℝ) (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)

include hv in
/-- **No broken trajectory leaves an order-connected set of values.** If every nonzero pushforward
strictly lowers the value `v`, a composite of nonzero pushforwards from a component with value in
the order-connected set `s` to another one passes through a component with value in `s`. -/
theorem pushforward_comp_pushforward_eq_zero_of_ordConnected (s : Set ℝ) [s.OrdConnected]
    (C E D : ι) (hC : v C ∈ s) (hD : v D ∈ s) (hE : v E ∉ s) :
    B.pushforward E D ∘ₗ B.pushforward C E = 0 := by
  by_cases h₁ : v C ≤ v E
  · rw [hv C E h₁, LinearMap.comp_zero]
  by_cases h₂ : v E ≤ v D
  · rw [hv E D h₂, LinearMap.zero_comp]
  exact absurd (Set.OrdConnected.out ‹_› hD hC ⟨(not_le.1 h₂).le, (not_le.1 h₁).le⟩) hE

include hv in
/-- **No pushforward leaves a sublevel**: a pushforward from a component with value at most `b` to
one with value above `b` vanishes. -/
theorem pushforward_eq_zero_of_mem_Iic_of_notMem_Iic {b : ℝ} {C D : ι} (hC : v C ∈ Iic b)
    (hD : v D ∉ Iic b) : B.pushforward C D = 0 :=
  hv C D (le_trans (mem_Iic.1 hC) (not_le.1 hD).le)

variable {S : ∀ C, ℤ → Submodule R (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))

/-- **The Bott complex of the critical components with value in `s`**, for an order-connected set
`s` of values: the Bott complex of the components `C` with `v C ∈ s`. -/
noncomputable abbrev complexOn (s : Set ℝ) [s.OrdConnected] [DecidablePred (· ∈ s)] :
    ChainComplex (ModuleCat R) ℤ :=
  B.chainComplexOn (fun C ↦ v C ∈ s)
    (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv s) hboundary hpushforward

/-- **The sublevel–band sequence.** For `a ≤ b`, the short complex `C(Iic a) → C(Iic b) →
C(Ioc a b)` including the Bott complex of the components with value at most `a` into that of the
components with value at most `b`, and restricting the latter to the components in the band
between them. -/
noncomputable abbrev bandSequence {a b : ℝ} (hab : a ≤ b) :
    ShortComplex (ChainComplex (ModuleCat R) ℤ) :=
  B.chainComplexOnShortComplex (fun C ↦ v C ∈ Iic a)
    (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _) hboundary hpushforward
    (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Iic b))
    (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Ioc a b))
    (fun _ hC ↦ mem_Iic.2 (le_trans (mem_Iic.1 hC) hab)) (fun _ hC ↦ mem_Iic.2 hC.2)
    (fun _ hC ↦ ⟨fun h ↦ not_le.2 h.1, fun h ↦ ⟨not_le.1 h, hC⟩⟩)
    (fun _ _ hC _ hD ↦ B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD)

/-- **The sublevel–band sequence is short exact.** -/
theorem bandSequence_shortExact {a b : ℝ} (hab : a ≤ b) :
    (B.bandSequence v hv hboundary hpushforward hab).ShortExact :=
  B.chainComplexOnShortComplex_shortExact ..

/-- The inclusion of the Bott complex of the components with value at most `b` into the Bott
complex, both regraded as cochain complexes along `n ↦ -n`. -/
noncomputable def filtrationι (b : ℝ) :
    (B.complexOn v hv hboundary hpushforward (Iic b)).restriction
        ComplexShape.embeddingUpIntDownInt ⟶
      (B.chainComplex hboundary hpushforward).restriction ComplexShape.embeddingUpIntDownInt :=
  restrictionMap (B.chainComplexOnι _ _ hboundary hpushforward
    fun _ _ hC hD ↦ B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD) _

/-- The regraded inclusion of the components with value at most `b` is the restriction along
`n ↦ -n` of the inclusion of their Bott complex into the Bott complex. -/
theorem filtrationι_def (b : ℝ) :
    B.filtrationι v hv hboundary hpushforward b =
      restrictionMap (B.chainComplexOnι _ _ hboundary hpushforward
        fun _ _ hC hD ↦ B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD) _ := (rfl)

instance mono_filtrationι (b : ℝ) : Mono (B.filtrationι v hv hboundary hpushforward b) :=
  mono_of_mono_f _ fun k ↦
    inferInstanceAs (Mono ((B.chainComplexOnι _ _ hboundary hpushforward
      fun _ _ hC hD ↦ B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD).f (-k)))

/-- **The critical-value filtration of the Bott complex.** For cut values `a : ℤ → ℝ`, the `q`th
stage is the Bott complex of the components with value at most `a q`, as a subcomplex of the Bott
complex regraded as a cochain complex along `n ↦ -n`. -/
noncomputable def filtration (a : ℤ → ℝ) (q : ℤ) :
    Subobject ((B.chainComplex hboundary hpushforward).restriction
      ComplexShape.embeddingUpIntDownInt) :=
  Subobject.mk (B.filtrationι v hv hboundary hpushforward (a q))

theorem filtration_eq_mk (a : ℤ → ℝ) (q : ℤ) :
    B.filtration v hv hboundary hpushforward a q =
      Subobject.mk (B.filtrationι v hv hboundary hpushforward (a q)) :=
  (rfl)

/-- The inclusion of the Bott complex of the components with value at most `b` into that of the
components with value at most `c ≥ b`. -/
noncomputable abbrev sublevelInclusion {b c : ℝ} (hbc : b ≤ c) :
    B.complexOn v hv hboundary hpushforward (Iic b) ⟶
      B.complexOn v hv hboundary hpushforward (Iic c) :=
  B.chainComplexOnInclusion _ _ hboundary hpushforward _
    (fun _ hC ↦ mem_Iic.2 (le_trans (mem_Iic.1 hC) hbc))
    (fun _ _ hC _ hD ↦ B.pushforward_eq_zero_of_mem_Iic_of_notMem_Iic v hv hC hD)

/-- For `b ≤ c`, the regraded inclusion of the components with value at most `b` into the Bott
complex factors through the components with value at most `c`. -/
@[reassoc (attr := simp)]
theorem restrictionMap_sublevelInclusion_comp_filtrationι {b c : ℝ} (hbc : b ≤ c) :
    restrictionMap (B.sublevelInclusion v hv hboundary hpushforward hbc)
        ComplexShape.embeddingUpIntDownInt ≫ B.filtrationι v hv hboundary hpushforward c =
      B.filtrationι v hv hboundary hpushforward b := by
  rw [filtrationι, filtrationι, ← restrictionMap_comp, chainComplexOnInclusion_comp_chainComplexOnι]

section AdjacentBands

variable {b₀ b₁ b₂ : ℝ} (h₀₁ : b₀ ≤ b₁) (h₁₂ : b₁ ≤ b₂)

/-- **The sequence of two adjacent bands.** For `b₀ ≤ b₁ ≤ b₂`, the short complex
`C(Ioc b₀ b₁) → C(Ioc b₀ b₂) → C(Ioc b₁ b₂)` including the Bott complex of the components with
value in the lower band into that of the components with value in the union of the two bands, and
restricting the latter to the components with value in the upper band. -/
noncomputable abbrev adjacentBandSequence :
    ShortComplex (ChainComplex (ModuleCat R) ℤ) :=
  B.chainComplexOnShortComplex (fun C ↦ v C ∈ Ioc b₀ b₁)
    (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _) hboundary hpushforward
    (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Ioc b₀ b₂))
    (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Ioc b₁ b₂))
    (fun _ hC ↦ ⟨hC.1, hC.2.trans h₁₂⟩) (fun _ hC ↦ ⟨h₀₁.trans_lt hC.1, hC.2⟩)
    (fun _ hC ↦ ⟨fun h h' ↦ not_le.2 h.1 h'.2, fun h ↦ ⟨not_le.1 fun h' ↦ h ⟨hC.1, h'⟩, hC.2⟩⟩)
    (fun C D hC hD hD' ↦ hv C D (hC.2.trans (not_le.1 fun h ↦ hD' ⟨hD.1, h⟩).le))

/-- **The sequence of two adjacent bands is short exact.** -/
theorem adjacentBandSequence_shortExact :
    (B.adjacentBandSequence v hv hboundary hpushforward h₀₁ h₁₂).ShortExact :=
  B.chainComplexOnShortComplex_shortExact ..

/-- Restricting the chains with value at most `b₁` to the band `Ioc b₀ b₁` and including them into
the union `Ioc b₀ b₂` of two adjacent bands is restricting them to the union. -/
theorem bandSequence_g_comp_adjacentBandSequence_f :
    (B.bandSequence v hv hboundary hpushforward h₀₁).g ≫
        (B.adjacentBandSequence v hv hboundary hpushforward h₀₁ h₁₂).f =
      B.sublevelInclusion v hv hboundary hpushforward h₁₂ ≫
        (B.bandSequence v hv hboundary hpushforward (h₀₁.trans h₁₂)).g := by
  ext k x : 3
  refine Subtype.ext (funext fun C ↦ ?_)
  rw [comp_f, comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply]
  refine (congrFun (((congrArg Subtype.val
      (B.chainComplexOnInclusion_f_apply (fun C ↦ v C ∈ Ioc b₀ b₁) _ hboundary hpushforward
        (q := fun C ↦ v C ∈ Ioc b₀ b₂) _ _ _ k _)).trans (Submodule.coe_inclusion _ _)).trans
        (B.chainComplexOnRestriction_f_apply_coe (fun C ↦ v C ∈ Ioc b₀ b₁) _ hboundary hpushforward
          (q := fun C ↦ v C ∈ Iic b₁) _ _ _ k x)) C).trans ?_
  refine Eq.trans ?_ (congrFun ((B.chainComplexOnRestriction_f_apply_coe (fun C ↦ v C ∈ Ioc b₀ b₂) _
    hboundary hpushforward (q := fun C ↦ v C ∈ Iic b₂) _ _ _ k _).trans
      (congrArg (restrictProj R _) ((congrArg Subtype.val
        (B.chainComplexOnInclusion_f_apply (fun C ↦ v C ∈ Iic b₁) _ hboundary hpushforward
          (q := fun C ↦ v C ∈ Iic b₂) _ _ _ k x)).trans (Submodule.coe_inclusion _ _)))) C).symm
  by_cases hC : v C ≤ b₁
  · simp [hC, hC.trans h₁₂]
  · simp [hC, B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property hC]

/-- Restricting the chains with value at most `b₂` to the union `Ioc b₀ b₂` of two adjacent bands,
and then to the upper band `Ioc b₁ b₂`, is restricting them to the upper band. -/
theorem bandSequence_g_comp_adjacentBandSequence_g :
    (B.bandSequence v hv hboundary hpushforward (h₀₁.trans h₁₂)).g ≫
        (B.adjacentBandSequence v hv hboundary hpushforward h₀₁ h₁₂).g =
      (B.bandSequence v hv hboundary hpushforward h₁₂).g := by
  ext k x : 3
  refine Subtype.ext (funext fun C ↦ ?_)
  rw [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (congrFun ((B.chainComplexOnRestriction_f_apply_coe _ _ hboundary hpushforward _ _ _ k
      _).trans (congrArg (restrictProj R _)
        (B.chainComplexOnRestriction_f_apply_coe _ _ hboundary hpushforward _ _ _ k x))) C).trans ?_
  refine Eq.trans ?_
    (congrFun (B.chainComplexOnRestriction_f_apply_coe _ _ hboundary hpushforward _ _ _ k x) C).symm
  by_cases hC : v C ∈ Ioc b₁ b₂
  · simp only [restrictProj_apply, hC, ite_true,
      show v C ∈ Ioc b₀ b₂ from ⟨h₀₁.trans_lt hC.1, hC.2⟩]
  · simp only [restrictProj_apply, hC, ite_false]

/-- Restricting the chains with value at most `b₀` to the union `Ioc b₀ b₂` of two bands above
`b₀` gives zero. -/
theorem sublevelInclusion_comp_bandSequence_g_eq_zero :
    B.sublevelInclusion v hv hboundary hpushforward h₀₁ ≫
        B.sublevelInclusion v hv hboundary hpushforward h₁₂ ≫
          (B.bandSequence v hv hboundary hpushforward (h₀₁.trans h₁₂)).g = 0 := by
  ext k x : 3
  refine Subtype.ext (funext fun C ↦ ?_)
  rw [comp_f, comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
  refine (congrFun ((B.chainComplexOnRestriction_f_apply_coe (fun C ↦ v C ∈ Ioc b₀ b₂) _ hboundary
    hpushforward (q := fun C ↦ v C ∈ Iic b₂) _ _ _ k _).trans (congrArg (restrictProj R _)
      (((congrArg Subtype.val (B.chainComplexOnInclusion_f_apply (fun C ↦ v C ∈ Iic b₁) _ hboundary
        hpushforward (q := fun C ↦ v C ∈ Iic b₂) _ _ _ k _)).trans
        (Submodule.coe_inclusion _ _)).trans
        ((congrArg Subtype.val (B.chainComplexOnInclusion_f_apply (fun C ↦ v C ∈ Iic b₀) _ hboundary
          hpushforward (q := fun C ↦ v C ∈ Iic b₁) _ _ _ k x)).trans
          (Submodule.coe_inclusion _ _))))) C).trans ?_
  change _ = 0
  by_cases hC : v C ≤ b₀
  · simp [hC]
  · simp [B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property hC]

end AdjacentBands

variable {a : ℤ → ℝ}

/-- The critical-value filtration grows with the cut values. -/
theorem filtration_mono {q q' : ℤ} (hqq' : a q ≤ a q') :
    B.filtration v hv hboundary hpushforward a q ≤ B.filtration v hv hboundary hpushforward a q' :=
  Subobject.mk_le_mk_of_comm _ (B.restrictionMap_sublevelInclusion_comp_filtrationι v hv
    hboundary hpushforward hqq')

/-- For monotone cut values, the critical-value filtration is increasing. -/
theorem monotone_filtration (ha : Monotone a) :
    Monotone (B.filtration v hv hboundary hpushforward a) :=
  fun _ _ hqq' ↦ B.filtration_mono v hv hboundary hpushforward (ha hqq')

/-- Below all critical values, the critical-value filtration is zero. -/
theorem filtration_eq_bot {q : ℤ} (hq : ∀ C, a q < v C) :
    B.filtration v hv hboundary hpushforward a q = ⊥ := by
  refine Subobject.mk_eq_bot_iff_zero.2 (IsZero.eq_of_src ?_ _ _)
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun k ↦ ?_)
  -- every chain on the components with value at most `a q` vanishes, as there are none
  have hsub : ∀ j, Subsingleton ((B.restrict (fun C ↦ v C ∈ Iic (a q))
      (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Iic (a q)))).totalDegree
        (restrictGrading (fun C ↦ v C ∈ Iic (a q)) S) j) := fun j ↦
    ⟨fun x y ↦ Subtype.ext <| funext fun C ↦ by
      have hC : ¬v C ∈ Iic (a q) := not_le.2 (hq C)
      rw [B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property hC,
        B.apply_eq_zero_of_mem_restrict_totalDegree _ _ y.property hC]⟩
  have := hsub (ComplexShape.embeddingUpIntDownInt.f k)
  -- The term of the regraded complex at `k` is, by `TauCeti.BottChainData.chainComplexOn_X`, the
  -- module of chains of total degree `embeddingUpIntDownInt.f k` on these components, which is a
  -- subsingleton; the placeholder in `ModuleCat.of R _` is solved by unfolding to it.
  exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of R _)).eq_of_src _ _

/-- Above all critical values, the critical-value filtration is everything. -/
theorem filtration_eq_top {q : ℤ} (hq : ∀ C, v C ≤ a q) :
    B.filtration v hv hboundary hpushforward a q = ⊤ := by
  have := B.isIso_chainComplexOnι_of_forall _
    (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Iic (a q))) hboundary hpushforward
    fun C ↦ mem_Iic.2 (hq C)
  exact Subobject.mk_eq_top_of_isIso -- `filtrationι_def`: `filtrationι` is this image of the iso
    (f := (ComplexShape.embeddingUpIntDownInt.restrictionFunctor (ModuleCat R)).map _)

/-- **Two stages with the same components agree.** If no critical component has value in
`Ioc (a i) (a j)`, the stages `a i ≤ a j` of the critical-value filtration are equal. -/
theorem filtration_eq_of_forall_notMem_Ioc {i j : ℤ} (hij : a i ≤ a j)
    (h : ∀ C, v C ∉ Ioc (a i) (a j)) :
    B.filtration v hv hboundary hpushforward a i = B.filtration v hv hboundary hpushforward a j :=
  le_antisymm (B.filtration_mono v hv hboundary hpushforward hij) <| by
    rw [filtration_eq_mk, filtration_eq_mk]
    refine Subobject.mk_le_mk_of_comm (restrictionMap (B.chainComplexOnInclusion _
      (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Iic (a j))) hboundary
      hpushforward (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Iic (a i)))
      (fun C hC ↦ not_lt.1 fun h' ↦ h C ⟨h', hC⟩)
      (fun _ _ _ hD hD' ↦ absurd (le_trans (mem_Iic.1 hD) hij) hD'))
      ComplexShape.embeddingUpIntDownInt) ?_
    rw [filtrationι_def, filtrationι_def, ← restrictionMap_comp,
      chainComplexOnInclusion_comp_chainComplexOnι]

variable (ha : Monotone a)

/-- The stage `m` of the critical-value filtration, as an object of the functor of the filtration,
is the regraded Bott complex of the components with value at most `a m`. -/
noncomputable abbrev stageIso (m : ℤ) :=
  CochainComplex.filtrationFunctorObjIsoOfEqMk _
    (B.monotone_filtration v hv hboundary hpushforward ha)
    (B.filtrationι v hv hboundary hpushforward (a m))
    (B.filtration_eq_mk v hv hboundary hpushforward a m)

/-- Under `TauCeti.BottChainData.stageIso`, the transition maps of the functor of the filtration are
the inclusions of sublevel complexes. -/
@[reassoc]
theorem filtrationFunctor_map_comp_stageIso_hom {i j : ℤ} (hij : i ≤ j) :
    (CochainComplex.filtrationFunctor _ (B.monotone_filtration v hv hboundary hpushforward ha)).map
        (eIntHomOfLE hij) ≫ (B.stageIso v hv hboundary hpushforward ha j).hom =
      (B.stageIso v hv hboundary hpushforward ha i).hom ≫
        restrictionMap (B.sublevelInclusion v hv hboundary hpushforward (ha hij))
          ComplexShape.embeddingUpIntDownInt :=
  CochainComplex.filtrationFunctor_map_comp_objIsoOfEqMk_hom _ _ _
    (B.filtration_eq_mk v hv hboundary hpushforward a) hij _
    (B.restrictionMap_sublevelInclusion_comp_filtrationι v hv hboundary hpushforward _)

/-- If no critical component has value in `Ioc (a i) (a j)`, the transition map from the stage
`a i` to the stage `a j` of the functor of the filtration is an isomorphism. -/
theorem isIso_filtrationFunctor_map {i j : ℤ} (hij : i ≤ j) (h : ∀ C, v C ∉ Ioc (a i) (a j)) :
    IsIso ((CochainComplex.filtrationFunctor _
      (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hij)) :=
  CochainComplex.isIso_filtrationFunctor_map_of_eq _ _ (eIntHomOfLE hij) (by
    rw [CochainComplex.filtrationEInt_coe, CochainComplex.filtrationEInt_coe]
    exact B.filtration_eq_of_forall_notMem_Ioc v hv hboundary hpushforward (ha hij) h)

/-- **The quotient of two stages of the critical-value filtration is a band complex.** For `i ≤ j`,
the quotient of the stage `a j` of the filtration by the stage `a i`, as the cokernel of a
transition map of the functor `CochainComplex.filtrationFunctor` of the filtration, is the
regraded Bott complex of the components with value in `Ioc (a i) (a j)`. The isomorphism is
induced by restricting chains to the band. For `j = i + 1` these are the graded pieces of the
filtration. -/
noncomputable def filtrationCokernelIsoOfLE {i j : ℤ} (hij : i ≤ j) :
    cokernel ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hij)) ≅
      (B.complexOn v hv hboundary hpushforward (Ioc (a i) (a j))).restriction
        ComplexShape.embeddingUpIntDownInt :=
  CochainComplex.cokernelFiltrationFunctorMapIsoOfIsColimit _ _
    (fun q ↦ B.filtrationι v hv hboundary hpushforward (a q))
    (B.filtration_eq_mk v hv hboundary hpushforward a) hij _
    (B.restrictionMap_sublevelInclusion_comp_filtrationι v hv hboundary hpushforward (ha hij)) _ _
    ((B.bandSequence_shortExact v hv hboundary hpushforward (ha hij)).restriction
      ComplexShape.embeddingUpIntDownInt).gIsCokernel

/-- The identification of the quotient of two stages with the band complex restricts chains to the
band: under the identification of the stage `a j` with the sublevel chains, the cokernel projection
is the restriction to the band `Ioc (a i) (a j)`. -/
@[reassoc (attr := simp)]
theorem π_filtrationCokernelIsoOfLE_hom {i j : ℤ} (hij : i ≤ j) :
    cokernel.π _ ≫ (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hij).hom =
      (B.stageIso v hv hboundary hpushforward ha j).hom ≫
        restrictionMap (B.bandSequence v hv hboundary hpushforward (ha hij)).g
          ComplexShape.embeddingUpIntDownInt :=
  CochainComplex.π_cokernelFiltrationFunctorMapIsoOfIsColimit_hom _ _ _ _ _ _ _ _ _ _

/-- **The critical-value spectral sequence of the Bott complex.** For monotone cut values
`a : ℤ → ℝ`, the spectral sequence of the filtration of the Bott complex by the components with
value at most `a q`, in the cohomological indexing of `CochainComplex.spectralSequence`: chains of
total degree `n` sit in degree `-n`. -/
noncomputable abbrev spectralSequence :=
  CochainComplex.spectralSequence
    (CochainComplex.filtrationFunctor _ (B.monotone_filtration v hv hboundary hpushforward ha))

/-- **The first page of the critical-value spectral sequence.** The object at `(p, q)` on the
first page (numbered `2`, as in `CochainComplex.spectralSequence`) is the homology in total degree
`n` of the Bott complex of the components with value in the band `Ioc (a q) (a (q + 1))`, where
`p + q = -n`. -/
noncomputable def spectralSequenceFirstPageXIso (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n) :
    ((B.spectralSequence v hv hboundary hpushforward ha).page 2).X pq ≅
      (B.complexOn v hv hboundary hpushforward (Ioc (a pq.2) (a (pq.2 + 1)))).homology n :=
  CochainComplex.spectralSequenceFirstPageXIsoCokernel _ pq pq.2 (pq.2 + 1) rfl rfl _ rfl ≪≫
    (homologyFunctor _ _ _).mapIso (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha
      (Int.le_add_one le_rfl : pq.2 ≤ pq.2 + 1)) ≪≫
    HomologicalComplex.restrictionHomologyIso _ _ (pq.1 + pq.2 - 1) (pq.1 + pq.2)
      (pq.1 + pq.2 + 1) (by simp) (by simp) (i' := n + 1) (k' := n - 1) (by simp; omega)
      (by simp; omega) (by simp; omega) (by simp) (by simp)

/-- The identification of the first page of the critical-value spectral sequence with the homology
of a band is that of the first page of a filtered complex with the homology of its graded piece
(`CochainComplex.spectralSequenceFirstPageXIsoCokernel`), followed by the identification of the
graded piece with the band complex (`TauCeti.BottChainData.filtrationCokernelIsoOfLE`) and the
regrading along `n ↦ -n`. -/
theorem spectralSequenceFirstPageXIso_def (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n) :
    B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha pq n hn =
      CochainComplex.spectralSequenceFirstPageXIsoCokernel _ pq pq.2 (pq.2 + 1) rfl rfl _ rfl ≪≫
        (homologyFunctor _ _ _).mapIso
          (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha
            (Int.le_add_one le_rfl : pq.2 ≤ pq.2 + 1)) ≪≫
        HomologicalComplex.restrictionHomologyIso _ _ (pq.1 + pq.2 - 1) (pq.1 + pq.2)
          (pq.1 + pq.2 + 1) (by simp) (by simp) (i' := n + 1) (k' := n - 1) (by simp; omega)
          (by simp; omega) (by simp; omega) (by simp) (by simp) :=
  (rfl)

/-- **The first page vanishes where the Bott complex does.** If the only chain of total degree `n`
is zero, then on the first page of the critical-value spectral sequence the object at every
`(p, q)` with `p + q = -n` vanishes, since the band complexes are subcomplexes of the Bott complex.
-/
theorem isZero_spectralSequence_page_two_X_of_forall_eq_zero (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n) (h : ∀ x ∈ B.totalDegree S n, x = 0) :
    IsZero (((B.spectralSequence v hv hboundary hpushforward ha).page 2).X pq) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _ (ModuleCat.isZero_of_forall_mem_eq_zero
    fun _ hx ↦ h _ (B.restrict_totalDegree_le_totalDegree _ _ n hx))).of_iso
    (B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha pq n hn)

/-- **The abutment of the critical-value spectral sequence** in degree `-n` is the homology in
total degree `n` of the Bott complex. -/
noncomputable def filtrationAbutmentIso (n : ℤ) :
    (CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha))).abutment (-n) ≅
      (B.chainComplex hboundary hpushforward).homology n :=
  CochainComplex.filtrationAbutmentIso _ _ _ ≪≫
    HomologicalComplex.restrictionHomologyIso _ _ (-n - 1) (-n) (-n + 1) (by simp) (by simp)
      (i' := n + 1) (k' := n - 1) (by simp; omega) (by simp) (by simp; omega) (by simp) (by simp)

/-- The identification of the abutment with the homology of the Bott complex is that of the
abutment of a filtered complex with its cohomology (`CochainComplex.filtrationAbutmentIso`),
followed by the regrading along `n ↦ -n`. -/
theorem filtrationAbutmentIso_def (n : ℤ) :
    B.filtrationAbutmentIso v hv hboundary hpushforward ha n =
      CochainComplex.filtrationAbutmentIso _ _ _ ≪≫
        HomologicalComplex.restrictionHomologyIso _ _ (-n - 1) (-n) (-n + 1) (by simp) (by simp)
          (i' := n + 1) (k' := n - 1) (by simp; omega) (by simp) (by simp; omega) (by simp)
          (by simp) :=
  (rfl)

/-- **Strong convergence of the critical-value spectral sequence.** If `a q₀` lies below and
`a q₁` above all critical values, then on every page `r ≥ 2` with `q - r + 2 ≤ q₀` and
`q₁ ≤ q + r - 1`, the object at `(p, q)` is the graded piece `F_{q+1} H / F_q H` of the
filtration of the abutment in degree `p + q`, which is the homology of the Bott complex in total
degree `-(p + q)` by `TauCeti.BottChainData.filtrationAbutmentIso`. -/
noncomputable def spectralSequencePageXIsoGraded {q₀ q₁ : ℤ} (h₀ : ∀ C, a q₀ < v C)
    (h₁ : ∀ C, v C ≤ a q₁) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hr₀ : pq.2 - r + 2 ≤ q₀)
    (hr₁ : q₁ ≤ pq.2 + r - 1) :
    ((B.spectralSequence v hv hboundary hpushforward ha).page r).X pq ≅
      cokernel ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha))).abutmentFiltrationMap pq.2
          (pq.1 + pq.2)) :=
  CochainComplex.filtrationSpectralSequencePageXIsoGradedOfFinite _ _
    (B.filtration_eq_bot v hv hboundary hpushforward h₀)
    (B.filtration_eq_top v hv hboundary hpushforward h₁) r hr pq hr₀ hr₁

end Value

end BottChainData

end TauCeti
