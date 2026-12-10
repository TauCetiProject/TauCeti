/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Order.Filter.AtTopBot

/-!
# Extending local smooth data to global smooth maps

Vector-valued data on a closed subset of a smooth manifold extend globally if they
extend smoothly near every point of that subset. The extension can have topological
support inside any prescribed open neighbourhood. This is the partition-of-unity
step in extending velocities from an embedded submanifold to its ambient manifold.

The construction reduces to Mathlib's `exists_contMDiffMap_forall_mem_convex_of_local`, applied
to singleton constraints on the closed set and zero constraints off an open neighbourhood whose
closure lies in the prescribed one.

On a Hausdorff `C^n` manifold with finite-dimensional real model, a vector-valued `C^n` map
on an open neighbourhood of a compact set has a compactly supported global `C^n` representative
near that set (`IsCompact.exists_contMDiffMap_hasCompactSupport_eventuallyEq_nhdsSet`). The
pointwise germ extension is the singleton case
(`ContMDiffOn.exists_contMDiffMap_eventuallyEq`); neither requires sigma-compactness.
A smooth map on an open subset, extended arbitrarily outside it, stays smooth on that subset
(`ContMDiffMap.contMDiffOn_extend`), and therefore agrees near any point of the open subset with
the restriction of a global smooth map
(`ContMDiff.exists_contMDiffMap_eventuallyEq_comp_subtype_val`), or of a globally smooth positive
function when its value at that point is positive
(`ContMDiff.exists_contMDiffMap_pos_eventuallyEq_comp_subtype_val`).
For manifold-valued maps on an open star-convex subset of a finite-dimensional real space,
`ContMDiffOn.exists_contMDiff_eventuallyEq_of_starConvex` gives a global map agreeing near
any set closed in the ambient real space and contained in the domain.
A closed set inside an open set has a smooth `[0, 1]`-valued cutoff equal to one exactly on the
closed set, with topological support in the open set
(`IsClosed.exists_contMDiff_tsupport_subset_eq_one_iff`).
On a Hausdorff sigma-compact `C^n` manifold with finite-dimensional real model, a sequence of maps
into a real normed vector space whose regularity holds eventually near each compact set admits
compactly supported global `C^n` representatives agreeing with the original maps near each compact
set on a tail
([TauCeti.exists_contMDiffMap_hasCompactSupport_eventually_eventuallyEq_nhdsSet_of_eventually_contMDiffAt](https://taucetiproject.org/docs/TauCeti/Geometry/Manifold/ContMDiffMap/Extension.html#TauCeti.exists_contMDiffMap_hasCompactSupport_eventually_eventuallyEq_nhdsSet_of_eventually_contMDiffAt)).
These representatives let problems local on compact sets use results for globally `C^n` maps.

Multiplying by a cutoff with topological support in an open subset `U` turns a smooth map on `U`,
extended by zero, into a smooth map on the whole manifold (`ContMDiffMap.cutoffExtend`).
Reference: M. Hirsch, *Differential Topology*, Chapter 2, §2, and Chapter 8, §1.
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {𝕜 E E' H H' M M' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M'] {n : ℕ∞ω}

/-- Extending a smooth map on an open subset arbitrarily outside that subset gives a map that is
smooth on the subset. -/
theorem contMDiffOn_extend (U : TopologicalSpace.Opens M) (f : C^n⟮I, U; I', M'⟯) (g : M → M') :
    ContMDiffOn I I' n (Function.extend Subtype.val f g) U := fun x hx ↦ by
  refine (contMDiffAt_subtype_iff (x := ⟨x, hx⟩)).mp ?_ |>.contMDiffWithinAt
  rw [show (fun z : U ↦ extend Subtype.val f g z) = f from extend_comp Subtype.val_injective _ _]
  exact f.contMDiff _

end ContMDiffMap

section Cutoff

variable {𝕜 E E' F H H' M P : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- A product `ψ • g` is `C^n` on the whole manifold when `ψ` and `g` are `C^n` on an open set `s`
containing the topological support of `ψ`: multiplying by a cutoff `ψ` globalizes a vector-valued
map defined on `s`. -/
theorem ContMDiffOn.contMDiff_smul_of_tsupport_subset {ψ : M → 𝕜} {g : M → F} {s : Set M}
    (hg : ContMDiffOn I 𝓘(𝕜, F) n g s) (hs : IsOpen s)
    (hψ : ContMDiffOn I 𝓘(𝕜) n ψ s) (hψs : tsupport ψ ⊆ s) :
    ContMDiff I 𝓘(𝕜, F) n (fun x ↦ ψ x • g x) := by
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  have hxs : x ∈ s := hψs (tsupport_smul_subset_left ψ g hx)
  exact (hψ.contMDiffAt (hs.mem_nhds hxs)).smul (hg.contMDiffAt (hs.mem_nhds hxs))

/-- A product `(x, p) ↦ ψ x • g (x, p)` is `C^n` on the product manifold `M × P` when `ψ` is `C^n`
on an open set `s ⊆ M` containing `tsupport ψ` and `g` is `C^n` on `s ×ˢ univ`: multiplying by a
cutoff on the base globalizes a parameterized family defined on `s ×ˢ univ`. -/
theorem ContMDiffOn.contMDiff_smul_fst_of_tsupport_subset
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    [TopologicalSpace P] [ChartedSpace H' P]
    {ψ : M → 𝕜} {g : M × P → F} {s : Set M}
    (hg : ContMDiffOn (I.prod J) 𝓘(𝕜, F) n g (s ×ˢ univ)) (hs : IsOpen s)
    (hψ : ContMDiffOn I 𝓘(𝕜) n ψ s) (hψs : tsupport ψ ⊆ s) :
    ContMDiff (I.prod J) 𝓘(𝕜, F) n (fun p : M × P ↦ ψ p.1 • g p) := by
  refine hg.contMDiff_smul_of_tsupport_subset (hs.prod isOpen_univ)
    (hψ.comp contMDiff_fst.contMDiffOn mapsTo_fst_prod) ?_
  exact (closure_minimal (t := tsupport ψ ×ˢ (univ : Set P))
    (fun p hp ↦ ⟨subset_tsupport ψ hp, mem_univ p.2⟩)
    ((isClosed_tsupport ψ).prod isClosed_univ)).trans (prod_mono hψs subset_rfl)

namespace ContMDiffMap

variable {U : TopologicalSpace.Opens M} {σ : M → 𝕜}

/-- **Extension by a cutoff.** For a cutoff `σ` that is `C^n` on an open subset `U` and has
topological support in `U`, the product of `σ` with a `C^n` map `f` on `U` extended by zero off
`U`, as a `C^n` map on the whole manifold. -/
noncomputable def cutoffExtend (hσ : ContMDiffOn I 𝓘(𝕜) n σ U) (hσU : tsupport σ ⊆ U)
    (f : C^n⟮I, U; 𝓘(𝕜, F), F⟯) : C^n⟮I, M; 𝓘(𝕜, F), F⟯ :=
  ⟨fun x ↦ σ x • extend Subtype.val f 0 x,
    (contMDiffOn_extend U f 0).contMDiff_smul_of_tsupport_subset U.isOpen hσ hσU⟩

/-- The extension by a cutoff `σ` is `σ` times the extension by zero. -/
theorem coe_cutoffExtend (hσ : ContMDiffOn I 𝓘(𝕜) n σ U) (hσU : tsupport σ ⊆ U)
    (f : C^n⟮I, U; 𝓘(𝕜, F), F⟯) :
    ⇑(cutoffExtend hσ hσU f) = σ • extend Subtype.val f 0 := by
  rfl

/-- On `U`, the extension of `f` by a cutoff `σ` is `σ • f`. -/
@[simp]
theorem cutoffExtend_apply_val (hσ : ContMDiffOn I 𝓘(𝕜) n σ U) (hσU : tsupport σ ⊆ U)
    (f : C^n⟮I, U; 𝓘(𝕜, F), F⟯) (x : U) :
    cutoffExtend hσ hσU f x = σ x • f x := by
  simp [cutoffExtend]

/-- Off `U`, the extension by a cutoff vanishes. -/
@[simp]
theorem cutoffExtend_apply_of_notMem (hσ : ContMDiffOn I 𝓘(𝕜) n σ U) (hσU : tsupport σ ⊆ U)
    (f : C^n⟮I, U; 𝓘(𝕜, F), F⟯) {x : M} (hx : x ∉ U) :
    cutoffExtend hσ hσU f x = 0 := by
  simp [cutoffExtend, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hσU h)]

end ContMDiffMap

end Cutoff

/-- A manifold-valued `C^n` map on an open star-convex subset of a finite-dimensional real
space agrees near any set closed in the ambient space and contained in the domain with a
globally `C^n` map. -/
theorem ContMDiffOn.exists_contMDiff_eventuallyEq_of_starConvex
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ∞}
    {γ : F → M} {U K : Set F} {c : F} (hγ : ContMDiffOn 𝓘(ℝ, F) I n γ U)
    (hU : IsOpen U) (hstar : StarConvex ℝ c U)
    (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ f : F → M, ContMDiff 𝓘(ℝ, F) I n f ∧ ∀ t ∈ K, f =ᶠ[𝓝 t] γ := by
  rcases U.eq_empty_or_nonempty with rfl | hU₀
  · exact ⟨fun _ ↦ γ c, contMDiff_const, fun t ht ↦ (hKU ht).elim⟩
  have hc : c ∈ U := hstar.mem hU₀
  obtain ⟨ρ, hρ1, hρ0, hρI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, F) hK (by rwa [hU.interior_eq]) (n := n)
  have hφU (x : F) : c + ρ x • (x - c) ∈ U := by
    by_cases hx : x ∈ U
    · exact hstar.add_smul_sub_mem hx (hρI x).1 (hρI x).2
    · simp [hρ0 x hx, hc]
  refine ⟨fun x ↦ γ (c + ρ x • (x - c)), fun x ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hγ.contMDiffAt (hU.mem_nhds (hφU x))).comp x
      (contMDiff_const.add (ρ.contMDiff.smul (contMDiff_id.sub contMDiff_const))).contMDiffAt
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hρ1 t ht] with x hx
    simp [hx]

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ∞}

/-- A vector-valued `C^n` map on an open neighbourhood of a compact set has a compactly
supported global `C^n` representative with the same germ near that set, with no
sigma-compactness assumption. -/
theorem IsCompact.exists_contMDiffMap_hasCompactSupport_eventuallyEq_nhdsSet
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ∞} [IsManifold I n M]
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : M → F} (hf : ContMDiffOn I 𝓘(ℝ, F) n f U) :
    ∃ g : C^n⟮I, M; 𝓘(ℝ, F), F⟯, HasCompactSupport (g : M → F) ∧
      (g : M → F) =ᶠ[𝓝ˢ K] f := by
  obtain ⟨ρ, hρ, hρ1, hρc, hρsupp, -⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset (n := n) I hU hKU
  refine ⟨⟨fun x ↦ ρ x • f x,
    hf.contMDiff_smul_of_tsupport_subset hU hρ.contMDiffOn hρsupp⟩, hρc.smul_right, ?_⟩
  filter_upwards [hρ1] with x hx
  simp [hx]

omit [IsManifold I ∞ M] in
/-- A vector-valued `C^n` germ at a point extends to a global `C^n` map. -/
theorem ContMDiffOn.exists_contMDiffMap_eventuallyEq [IsManifold I n M]
    {U : Set M} {g : M → F} {x : M}
    (hg : ContMDiffOn I 𝓘(ℝ, F) n g U) (hU : U ∈ 𝓝 x) :
    ∃ G : C^n⟮I, M; 𝓘(ℝ, F), F⟯, (G : M → F) =ᶠ[𝓝 x] g := by
  obtain ⟨G, -, hG⟩ :=
    isCompact_singleton.exists_contMDiffMap_hasCompactSupport_eventuallyEq_nhdsSet
      isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hU))
      (hg.mono interior_subset)
  exact ⟨G, by simpa only [nhdsSet_singleton] using hG⟩

omit [IsManifold I ∞ M] in
/-- **Smooth germ extension from an open submanifold.** A `C^n` vector-valued function on an open
submanifold `U` agrees near any point `x : U` with the restriction `G ∘ Subtype.val` of a globally
`C^n` map `G : C^n⟮I, M; 𝓘(ℝ, F), F⟯`. -/
theorem ContMDiff.exists_contMDiffMap_eventuallyEq_comp_subtype_val [IsManifold I n M]
    {U : TopologicalSpace.Opens M} {φ : U → F} {x : U} (hφ : ContMDiff I 𝓘(ℝ, F) n φ) :
    ∃ G : C^n⟮I, M; 𝓘(ℝ, F), F⟯, ((G : M → F) ∘ Subtype.val) =ᶠ[𝓝 x] φ := by
  obtain ⟨G, hG_eq⟩ := (ContMDiffMap.contMDiffOn_extend U ⟨φ, hφ⟩
    0).exists_contMDiffMap_eventuallyEq (U.isOpen.mem_nhds x.property)
  refine ⟨G, ((continuous_subtypeVal.tendsto x).eventually hG_eq).mono fun y hy ↦ ?_⟩
  simpa [Subtype.val_injective.extend_apply] using hy

omit [IsManifold I ∞ M] in
/-- **Positive smooth germ extension from an open submanifold.** A `C^n` function on an open
submanifold `U` whose value at `x : U` is positive agrees near `x` with the restriction
`G ∘ Subtype.val` of a globally positive `C^n` function `G : C^n⟮I, M; 𝓘(ℝ), ℝ⟯`. -/
theorem ContMDiff.exists_contMDiffMap_pos_eventuallyEq_comp_subtype_val [IsManifold I n M]
    {U : TopologicalSpace.Opens M} {φ : U → ℝ} {x : U}
    (hφ : ContMDiff I 𝓘(ℝ) n φ) (hφ_pos : 0 < φ x) :
    ∃ G : C^n⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ y, 0 < G y) ∧ ((G : M → ℝ) ∘ Subtype.val) =ᶠ[𝓝 x] φ := by
  -- Take the logarithm of an arbitrary extension of `φ` near `x`, and extend that germ once.
  let f : M → ℝ := extend Subtype.val φ 0
  have hf : ContMDiffOn I 𝓘(ℝ) n f U := ContMDiffMap.contMDiffOn_extend U ⟨φ, hφ⟩ 0
  have hfx : 0 < f x := by simpa [f, Subtype.val_injective.extend_apply] using hφ_pos
  have hV : (U : Set M) ∩ {y | 0 < f y} ∈ 𝓝 (x : M) :=
    Filter.inter_mem (U.isOpen.mem_nhds x.property)
      (continuousAt_const.eventually_lt
        (hf.continuousOn.continuousAt (U.isOpen.mem_nhds x.property)) hfx)
  have hlog : ContMDiffOn I 𝓘(ℝ) n (fun y ↦ Real.log (f y)) ((U : Set M) ∩ {y | 0 < f y}) :=
    fun y hy ↦ ((hf.contMDiffAt (U.isOpen.mem_nhds hy.1)).log hy.2.ne').contMDiffWithinAt
  obtain ⟨H, hH_eq⟩ := hlog.exists_contMDiffMap_eventuallyEq hV
  refine ⟨⟨fun y ↦ Real.exp (H y), Real.contDiff_exp.comp_contMDiff H.contMDiff⟩,
    fun y ↦ Real.exp_pos _, ?_⟩
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually (hH_eq.and hV)] with y hy
  simp only [ContMDiffMap.coeFn_mk, Function.comp_apply]
  rw [hy.1, Real.exp_log hy.2.2]
  exact Subtype.val_injective.extend_apply _ _ _

/-- Locally smoothly extendible vector-valued data on a closed set have a global
`C^n` extension supported inside any prescribed open neighbourhood of that set.
No regularity is required of the original function away from the closed set. -/
theorem IsClosed.exists_contMDiffMap_eqOn [SigmaCompactSpace M] {s U : Set M} (hs : IsClosed s)
    {g : M → F} (hU : IsOpen U) (hsU : s ⊆ U)
    (hloc : ∀ x ∈ s, ∃ V ∈ 𝓝 x, ∃ g' : M → F, ContMDiffOn I 𝓘(ℝ, F) n g' V ∧ EqOn g' g (s ∩ V)) :
    ∃ G : C^n⟮I, M; 𝓘(ℝ, F), F⟯, EqOn G g s ∧ tsupport G ⊆ U := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- Ask for the value of `g` on `s`, anything on `W`, and zero off `W`, where `closure W ⊆ U`.
  obtain ⟨W, hWo, hsW, hWU⟩ := normal_exists_closure_subset hs hU hsU
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := n) I
    (t := fun y ↦ if y ∈ s then {g y} else if y ∈ W then univ else {0})
    (fun y ↦ by split_ifs <;> first | exact convex_singleton _ | exact convex_univ) fun x ↦ by
      by_cases hx : x ∈ s
      · obtain ⟨V, hV, g', hg', heq⟩ := hloc x hx
        refine ⟨V ∩ W, Filter.inter_mem hV (hWo.mem_nhds (hsW hx)), g',
          hg'.mono inter_subset_left, ?_⟩
        rintro y ⟨hyV, hyW⟩
        split_ifs with hys
        exacts [heq ⟨hys, hyV⟩, mem_univ _]
      · refine ⟨sᶜ, hs.isOpen_compl.mem_nhds hx, 0, contMDiffOn_const, fun y hy ↦ ?_⟩
        split_ifs <;> simp_all
  refine ⟨G, fun x hx ↦ by simpa [hx] using hG x, (closure_mono fun x hx ↦ ?_).trans hWU⟩
  by_contra hxW
  have hxs : x ∉ s := fun h ↦ hxW (hsW h)
  exact mem_support.mp hx (by simpa [hxs, hxW] using hG x)

/-- **Smooth cutoffs.** A closed set inside an open set of a Hausdorff sigma-compact manifold has
a smooth cutoff with values in `[0, 1]`, topological support in the open set, and equal to one
exactly on the closed set. -/
theorem IsClosed.exists_contMDiff_tsupport_subset_eq_one_iff [SigmaCompactSpace M] {A U : Set M}
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc 0 1) ∧ tsupport ρ ⊆ U ∧
      ∀ x, x ∈ A ↔ ρ x = 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- Take Mathlib's cutoff with support an open `V` whose closure lies in `U`.
  obtain ⟨V, hV, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨ρ, hsρ, hrange, hsupp, hone⟩ := exists_contMDiff_support_eq_eq_one_iff I hV hA hAV
  refine ⟨ρ, hsρ, fun x ↦ hrange (mem_range_self x), ?_, hone⟩
  rw [tsupport, hsupp]
  exact hVU

section Exhaustion

namespace TauCeti

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  {n : ℕ∞} [IsManifold I n M]

/-- If the terms of a sequence of maps into a real normed vector space are eventually `C^n` near
each compact set, the sequence admits compactly supported global `C^n` representatives which agree
with it near each compact set on a tail. The diagonal selector
`TauCeti.exists_tendsto_atTop_of_forall_eventually` chooses, for each term, a stage of a compact
exhaustion on which that term is regular, with the stages tending to infinity. -/
theorem
    exists_contMDiffMap_hasCompactSupport_eventually_eventuallyEq_nhdsSet_of_eventually_contMDiffAt
    (f : ℕ → M → F)
    (h : ∀ K : Set M, IsCompact K → ∀ᶠ i : ℕ in Filter.atTop, ∀ x ∈ K,
      ContMDiffAt I 𝓘(ℝ, F) n (f i) x) :
    ∃ g : ℕ → C^n⟮I, M; 𝓘(ℝ, F), F⟯, (∀ i, HasCompactSupport (g i : M → F)) ∧
      ∀ K : Set M, IsCompact K → ∀ᶠ i : ℕ in Filter.atTop, (g i : M → F) =ᶠ[𝓝ˢ K] f i := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let L := CompactExhaustion.choice M
  let regular (i j : ℕ) := ∀ x ∈ L (j + 1), ContMDiffAt I 𝓘(ℝ, F) n (f i) x
  obtain ⟨κ, hκ, hreg⟩ := TauCeti.exists_tendsto_atTop_of_forall_eventually
    (P := fun j i ↦ regular i j) (fun j ↦ h (L (j + 1)) (L.isCompact _))
  have hext (i : ℕ) : ∃ g : C^n⟮I, M; 𝓘(ℝ, F), F⟯, HasCompactSupport (g : M → F) ∧
      (regular i (κ i) → (g : M → F) =ᶠ[𝓝ˢ (L (κ i))] f i) := by
    by_cases hj : regular i (κ i)
    · let j := κ i
      have hf : ContMDiffOn I 𝓘(ℝ, F) n (f i) (interior (L (j + 1))) :=
        fun x hx ↦ (hj x (interior_subset hx)).contMDiffWithinAt
      obtain ⟨g, hgc, hge⟩ :=
        (L.isCompact j).exists_contMDiffMap_hasCompactSupport_eventuallyEq_nhdsSet
          isOpen_interior (L.subset_interior_succ j) hf
      exact ⟨g, hgc, fun _ ↦ hge⟩
    · exact ⟨⟨0, contMDiff_const⟩, HasCompactSupport.zero, fun hi ↦ (hj hi).elim⟩
  choose g hgc hge using hext
  refine ⟨g, hgc, fun K hK ↦ ?_⟩
  obtain ⟨j, hj⟩ := L.exists_superset_of_isCompact hK
  filter_upwards [hκ.eventually_ge_atTop j, hreg] with i hi hri
  exact (hge i hri).filter_mono (nhdsSet_mono (hj.trans (L.subset hi)))

end TauCeti

end Exhaustion
