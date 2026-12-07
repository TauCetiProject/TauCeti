/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Analysis.Complex.Cousin
import TauCeti.Analysis.Complex.ReImTopology
import Mathlib.Topology.Separation.Regular

/-!
# One-dimensional hyperfunctions as boundary values of holomorphic functions

In one variable, Sato's hyperfunctions on an open set `U ⊆ ℝ` can be written as differences of
boundary values of holomorphic functions. Put `W(U) = ℂ ∖ (ℝ ∖ U)`, the largest open subset of
`ℂ` whose intersection with `ℝ` is `U`. A hyperfunction on `U` is represented by
a holomorphic function `f` on `ℂ ∖ ℝ`, that is, by a pair of holomorphic functions on the upper
and the lower half-plane, and two representatives give the same hyperfunction when their
difference extends holomorphically across `U`, i.e. to all of `W(U)`. The space of hyperfunctions
on `U` is the quotient `O(ℂ ∖ ℝ) / O(W(U))`. Restriction to a smaller open `V ⊆ U` keeps the
representative: a function extending across `U` also extends across `V`.

## Encoding

Holomorphic functions on an open `U ⊆ ℂ` are encoded as genuine functions `ℂ → ℂ` that are
complex differentiable on `U` and vanish outside `U`
(`TauCeti.Hyperfunction.holomorphicSections`). The extension by zero is only a device for using
one ambient module of functions; no continuity across the boundary of `U` is imposed or used.
Restriction to a smaller open multiplies by the indicator function
(`TauCeti.Hyperfunction.holomorphicRestrict`). A section over `U` is a restriction from `V ⊇ U`
exactly when it agrees on `U` with a section over `V`
(`TauCeti.Hyperfunction.mem_range_holomorphicRestrict_iff`).

## Main declarations

* `TauCeti.Hyperfunction.nonRealOpen`: the open set `ℂ ∖ ℝ`, which is dense
  (`TauCeti.Hyperfunction.dense_nonRealOpen`);
* `TauCeti.Hyperfunction.complexNeighborhood U`: the open set `W(U) = ℂ ∖ (ℝ ∖ U)`;
* `TauCeti.Hyperfunction.realAxis`: the real axis as a closed subset of `ℂ`, whose complement is
  `ℂ ∖ ℝ` (`TauCeti.Hyperfunction.compl_realAxis`);
* `TauCeti.Hyperfunction.throughReal U`: the holomorphic functions on `ℂ ∖ ℝ` that extend
  holomorphically to `W(U)`;
* `TauCeti.Hyperfunction.OneDimBoundaryQuotient U`: the quotient `O(ℂ ∖ ℝ) / O(W(U))`, and
  `TauCeti.Hyperfunction.oneDimBoundaryPresheaf` the presheaf of complex vector spaces
  `U ↦ O(ℂ ∖ ℝ) / O(W(U))` on `ℝ`. All its restriction maps are surjective
  (`TauCeti.Hyperfunction.oneDimBoundaryRestrict_surjective`).

## Main results

* `TauCeti.Hyperfunction.throughReal_iSup`: a holomorphic function on `ℂ ∖ ℝ` extends across
  `⋃ i, U i` exactly when it extends across every `U i`. The local extensions agree on the real
  points of the overlaps, because they are continuous there and agree on the dense set `ℂ ∖ ℝ`, so
  they glue.
* `TauCeti.Hyperfunction.oneDimBoundaryPresheaf_isSeparated`: consequently the presheaf
  `U ↦ O(ℂ ∖ ℝ) / O(W(U))` is separated: a section that vanishes locally vanishes. This is the
  uniqueness half of the sheaf property.
* `TauCeti.Hyperfunction.oneDimBoundaryPresheaf_isSheaf`: the boundary quotient is a sheaf.
  Every family of boundary quotient classes agreeing on pairwise overlaps glues uniquely over
  the union; existence follows from the additive Cousin theorem
  `TauCeti.exists_differentiableOn_sub_eq_of_cocycle`.
* `TauCeti.Hyperfunction.eq_of_forall_oneDimBoundaryRestrict_eq`: a one-dimensional hyperfunction
  on `U` is determined by its restrictions to the open sets whose closure is a compact subset
  of `U`.

## References

* M. Sato, *Theory of hyperfunctions I*, J. Fac. Sci. Univ. Tokyo Sect. I 8 (1959), 139–193.
* H. Komatsu, *An introduction to the theory of hyperfunctions*, in *Hyperfunctions and
  pseudo-differential equations*, Lecture Notes in Mathematics 287 (1973), 3–40.
* L. Hörmander, *The analysis of linear partial differential operators I*, §9.1.
-/

public section

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace

namespace TauCeti.Hyperfunction

/-! ### Holomorphic sections -/

/-- The holomorphic functions on an open set `U ⊆ ℂ`, encoded as the functions `ℂ → ℂ` that are
complex differentiable on `U` and vanish outside `U`. -/
def holomorphicSections (U : Opens ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | DifferentiableOn ℂ f U ∧ ∀ z, z ∉ U → f z = 0}
  zero_mem' := ⟨differentiableOn_const 0, fun _ _ => rfl⟩
  add_mem' hf hg :=
    ⟨hf.1.add hg.1, fun z hz => by simp [hf.2 z hz, hg.2 z hz]⟩
  smul_mem' c _ hf :=
    ⟨hf.1.const_smul c, fun z hz => by simp [hf.2 z hz]⟩

theorem mem_holomorphicSections_iff {U : Opens ℂ} {f : ℂ → ℂ} :
    f ∈ holomorphicSections U ↔ DifferentiableOn ℂ f U ∧ ∀ z, z ∉ U → f z = 0 :=
  Iff.rfl

/-- The indicator function of `U` turns a function holomorphic on `U` into a holomorphic section
over `U`. -/
theorem indicator_mem_holomorphicSections_of_differentiableOn {U : Opens ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) : (U : Set ℂ).indicator f ∈ holomorphicSections U :=
  ⟨hf.congr fun _ hz => indicator_of_mem hz f, fun _ hz => indicator_of_notMem hz f⟩

/-- The indicator function of a smaller open set restricts holomorphic sections. -/
theorem indicator_mem_holomorphicSections {U V : Opens ℂ} (h : U ≤ V) {f : ℂ → ℂ}
    (hf : f ∈ holomorphicSections V) : (U : Set ℂ).indicator f ∈ holomorphicSections U :=
  indicator_mem_holomorphicSections_of_differentiableOn (hf.1.mono h)

/-- Restriction of holomorphic sections to a smaller open set. -/
def holomorphicRestrict {U V : Opens ℂ} (h : U ≤ V) :
    holomorphicSections V →ₗ[ℂ] holomorphicSections U where
  toFun f := ⟨(U : Set ℂ).indicator f, indicator_mem_holomorphicSections h f.property⟩
  map_add' f g := Subtype.ext <| funext fun z => by by_cases hz : z ∈ U <;> simp [hz]
  map_smul' c f := Subtype.ext <| funext fun z => by by_cases hz : z ∈ U <;> simp [hz]

@[simp]
theorem coe_holomorphicRestrict {U V : Opens ℂ} (h : U ≤ V) (f : holomorphicSections V) :
    (holomorphicRestrict h f : ℂ → ℂ) = (U : Set ℂ).indicator f :=
  (rfl)

/-- The restriction to `U` agrees with the section at points of `U`. -/
theorem holomorphicRestrict_apply_of_mem {U V : Opens ℂ} (h : U ≤ V) (f : holomorphicSections V)
    {z : ℂ} (hz : z ∈ U) : (holomorphicRestrict h f : ℂ → ℂ) z = (f : ℂ → ℂ) z :=
  indicator_of_mem hz (f : ℂ → ℂ)

/-- The restriction to `U` vanishes at points outside `U`. -/
theorem holomorphicRestrict_apply_of_notMem {U V : Opens ℂ} (h : U ≤ V)
    (f : holomorphicSections V) {z : ℂ} (hz : z ∉ U) : (holomorphicRestrict h f : ℂ → ℂ) z = 0 :=
  indicator_of_notMem hz (f : ℂ → ℂ)

@[simp]
theorem holomorphicRestrict_self (U : Opens ℂ) (f : holomorphicSections U) :
    holomorphicRestrict le_rfl f = f :=
  Subtype.ext <| (coe_holomorphicRestrict _ f).trans <|
    indicator_eq_self.mpr <| Function.support_subset_iff'.mpr f.property.2

@[simp]
theorem holomorphicRestrict_holomorphicRestrict {U V W : Opens ℂ} (h₁ : U ≤ V) (h₂ : V ≤ W)
    (f : holomorphicSections W) :
    holomorphicRestrict h₁ (holomorphicRestrict h₂ f) = holomorphicRestrict (h₁.trans h₂) f :=
  Subtype.ext <| by
    simp [indicator_indicator, inter_eq_left.mpr (SetLike.coe_subset_coe.mpr h₁)]

/-- A holomorphic section over `U` is the restriction of a holomorphic section over `V ⊇ U`
exactly when it agrees on `U` with a holomorphic section over `V`. -/
theorem mem_range_holomorphicRestrict_iff {U V : Opens ℂ} (h : U ≤ V)
    {f : holomorphicSections U} :
    f ∈ LinearMap.range (holomorphicRestrict h) ↔ ∃ g ∈ holomorphicSections V, EqOn g f U := by
  refine ⟨fun ⟨g, hg⟩ => ⟨g, g.property, fun z hz => ?_⟩, fun ⟨g, hg, hgf⟩ => ⟨⟨g, hg⟩, ?_⟩⟩
  · rw [← hg, holomorphicRestrict_apply_of_mem h g hz]
  · refine Subtype.ext (funext fun z => ?_)
    by_cases hz : z ∈ U
    · exact (holomorphicRestrict_apply_of_mem h _ hz).trans (hgf hz)
    · exact (holomorphicRestrict_apply_of_notMem h _ hz).trans (f.property.2 z hz).symm

/-- Restriction along a commuting square of inclusions `U' ≤ U`, `V' ≤ V`, `U ≤ V`, `U' ≤ V'`
maps the restrictions from `V` to `U` into the restrictions from `V'` to `U'`. -/
theorem range_holomorphicRestrict_le_comap {U U' V V' : Opens ℂ} (hUV : U ≤ V) (hUV' : U' ≤ V')
    (hU : U' ≤ U) (hV : V' ≤ V) :
    LinearMap.range (holomorphicRestrict hUV) ≤
      (LinearMap.range (holomorphicRestrict hUV')).comap (holomorphicRestrict hU) := by
  rintro _ ⟨g, rfl⟩
  exact ⟨holomorphicRestrict hV g, by simp only [holomorphicRestrict_holomorphicRestrict]⟩

/-! ### The open sets `ℂ ∖ ℝ` and `W(U)` -/

/-- The open set `ℂ ∖ ℝ`, the union of the upper and the lower half-plane. -/
def nonRealOpen : Opens ℂ :=
  ⟨{z | z.im ≠ 0}, isOpen_ne_fun Complex.continuous_im continuous_const⟩

@[simp]
theorem mem_nonRealOpen_iff {z : ℂ} : z ∈ nonRealOpen ↔ z.im ≠ 0 :=
  Iff.rfl

/-- The non-real complex numbers are dense in `ℂ`. -/
theorem dense_nonRealOpen : Dense (nonRealOpen : Set ℂ) :=
  Complex.dense_setOf_im_ne_zero

/-- The open set `W(U) = ℂ ∖ (ℝ ∖ U)` attached to an open set `U ⊆ ℝ`: the non-real complex
numbers together with the points of `U`. -/
def complexNeighborhood (U : Opens ℝ) : Opens ℂ :=
  nonRealOpen ⊔ ⟨Complex.re ⁻¹' U, U.isOpen.preimage Complex.continuous_re⟩

@[simp]
theorem mem_complexNeighborhood_iff {U : Opens ℝ} {z : ℂ} :
    z ∈ complexNeighborhood U ↔ z.im ≠ 0 ∨ z.re ∈ U :=
  Iff.rfl

/-- The complex neighborhood of an intersection is the intersection of the complex
neighborhoods. -/
@[simp]
theorem complexNeighborhood_inf {U V : Opens ℝ} :
    complexNeighborhood (U ⊓ V) = complexNeighborhood U ⊓ complexNeighborhood V := by
  refine SetLike.ext fun z => ?_
  simp only [Opens.mem_inf, mem_complexNeighborhood_iff, or_and_left]

/-- The set `W(U)` contains `ℂ ∖ ℝ`. -/
theorem nonRealOpen_le_complexNeighborhood (U : Opens ℝ) :
    nonRealOpen ≤ complexNeighborhood U :=
  le_sup_left

/-- The set `W(U)` grows with `U`. -/
theorem complexNeighborhood_mono : Monotone complexNeighborhood := fun _ _ h =>
  sup_le_sup_left (fun _ hz => h hz) _

/-- The real axis `{z | z.im = 0}`, as a closed subset of `ℂ`. -/
def realAxis : Closeds ℂ :=
  ⟨{z | z.im = 0}, isClosed_eq Complex.continuous_im continuous_const⟩

@[simp]
theorem mem_realAxis_iff {z : ℂ} : z ∈ realAxis ↔ z.im = 0 :=
  Iff.rfl

/-- The complement of the real axis is `ℂ ∖ ℝ`. -/
theorem compl_realAxis : realAxis.compl = nonRealOpen := by
  ext z
  simp [Closeds.compl]

/-- Removing the real axis from `W(U) = ℂ ∖ (ℝ ∖ U)` leaves `ℂ ∖ ℝ`. -/
theorem complexNeighborhood_inf_compl_realAxis (U : Opens ℝ) :
    complexNeighborhood U ⊓ realAxis.compl = nonRealOpen := by
  rw [compl_realAxis]
  exact inf_eq_right.2 (nonRealOpen_le_complexNeighborhood U)

/-- An open set `W ⊆ ℂ` lies in `W(U) = ℂ ∖ (ℝ ∖ U)` exactly when its real points lie in `U`. -/
theorem le_complexNeighborhood_iff {U : Opens ℝ} {W : Opens ℂ} :
    W ≤ complexNeighborhood U ↔ ((↑) : ℝ → ℂ) ⁻¹' (W : Set ℂ) ⊆ U := by
  refine ⟨fun h x hx ↦ ?_, fun h z hz ↦ ?_⟩
  · simpa using h hx
  · refine mem_complexNeighborhood_iff.2 (or_iff_not_imp_left.2 fun him ↦ ?_)
    lift z to ℝ using not_not.1 him
    simpa using h hz

/-- The open set `W(U) = ℂ ∖ (ℝ ∖ U)` lies in `W ∪ (ℂ ∖ ℝ)` exactly when every point of `U` lies
in `W`. -/
theorem complexNeighborhood_le_sup_compl_realAxis_iff {U : Opens ℝ} {W : Opens ℂ} :
    complexNeighborhood U ≤ W ⊔ realAxis.compl ↔ (U : Set ℝ) ⊆ ((↑) : ℝ → ℂ) ⁻¹' (W : Set ℂ) := by
  refine ⟨fun h x hx ↦ ?_, fun h z hz ↦ ?_⟩
  · simpa [Opens.mem_sup, compl_realAxis] using
      h (mem_complexNeighborhood_iff.2 (Or.inr (by simpa using hx)) : (x : ℂ) ∈ _)
  · rw [Opens.mem_sup, compl_realAxis, mem_nonRealOpen_iff]
    refine or_iff_not_imp_right.2 fun him ↦ ?_
    lift z to ℝ using not_not.1 him
    exact h (by simpa using (mem_complexNeighborhood_iff.1 hz).resolve_left him)

/-! ### Functions extending across a real open set -/

/-- The holomorphic functions on `ℂ ∖ ℝ` that extend holomorphically across the open set
`U ⊆ ℝ`, that is, that are restrictions of holomorphic functions on `W(U)`. -/
def throughReal (U : Opens ℝ) : Submodule ℂ (holomorphicSections nonRealOpen) :=
  LinearMap.range (holomorphicRestrict (nonRealOpen_le_complexNeighborhood U))

/-- A holomorphic function on `ℂ ∖ ℝ` extends across `U` exactly when it agrees on `ℂ ∖ ℝ` with
a holomorphic function on `W(U)`. -/
theorem mem_throughReal_iff {U : Opens ℝ} {f : holomorphicSections nonRealOpen} :
    f ∈ throughReal U ↔
      ∃ g ∈ holomorphicSections (complexNeighborhood U), EqOn g f nonRealOpen :=
  mem_range_holomorphicRestrict_iff _

/-- A function extending across `V` extends across every smaller `U`. -/
theorem throughReal_antitone : Antitone throughReal := fun _ _ h f hf => by
  have := range_holomorphicRestrict_le_comap _ (nonRealOpen_le_complexNeighborhood _) le_rfl
    (complexNeighborhood_mono h) hf
  rwa [Submodule.mem_comap, holomorphicRestrict_self] at this

/-- Two functions continuous on open sets containing `ℂ ∖ ℝ` that agree on `ℂ ∖ ℝ` agree on the
intersection of the two open sets: the real points there are limits of non-real ones. -/
theorem eqOn_inf_of_eqOn_nonRealOpen {V₁ V₂ : Opens ℂ} {g₁ g₂ : ℂ → ℂ}
    (h₁ : ContinuousOn g₁ V₁) (h₂ : ContinuousOn g₂ V₂) (hV₁ : nonRealOpen ≤ V₁)
    (hV₂ : nonRealOpen ≤ V₂) (h : EqOn g₁ g₂ nonRealOpen) : EqOn g₁ g₂ (V₁ ⊓ V₂ : Opens ℂ) :=
  h.of_subset_closure (h₁.mono inter_subset_left) (h₂.mono inter_subset_right)
    (subset_inter hV₁ hV₂) (by simp [dense_nonRealOpen.closure_eq])

/-- **Extension across a union.** A holomorphic function on `ℂ ∖ ℝ` extends holomorphically
across `⋃ i, U i` exactly when it extends holomorphically across every `U i`. -/
theorem throughReal_iSup {ι : Sort*} (U : ι → Opens ℝ) :
    throughReal (⨆ i, U i) = ⨅ i, throughReal (U i) := by
  classical
  refine le_antisymm (le_iInf fun i => throughReal_antitone (le_iSup U i)) fun f hf => ?_
  rw [Submodule.mem_iInf] at hf
  choose g hg hgf using fun i => mem_throughReal_iff.mp (hf i)
  -- The glued function: `f` off the real line, and the extension `g i` at a real point of `U i`.
  let G : ℂ → ℂ := fun z =>
    if z.im = 0 then (if h : ∃ i, z.re ∈ U i then g h.choose z else 0) else (f : ℂ → ℂ) z
  -- Off the real line, the glued function is `f`.
  have hGf : EqOn G f nonRealOpen := fun z hz => by simp [G, mem_nonRealOpen_iff.mp hz]
  -- On `W(U i)`, the glued function is the extension `g i`.
  have hG : ∀ i, EqOn G (g i) (complexNeighborhood (U i)) := by
    intro i z hz
    by_cases him : z.im = 0
    · have hex : ∃ j, z.re ∈ U j :=
        ⟨i, (mem_complexNeighborhood_iff.mp hz).resolve_left fun h => h him⟩
      simp only [G, him, hex, ite_true, dite_true]
      refine eqOn_inf_of_eqOn_nonRealOpen (hg _).1.continuousOn (hg i).1.continuousOn
        (nonRealOpen_le_complexNeighborhood _) (nonRealOpen_le_complexNeighborhood _)
        (fun w hw => (hgf _ hw).trans (hgf i hw).symm) ⟨Or.inr hex.choose_spec, hz⟩
    · exact (hGf him).trans (hgf i him).symm
  refine mem_throughReal_iff.mpr ⟨G, ⟨fun z hz => ?_, fun z hz => ?_⟩, hGf⟩
  · rcases mem_complexNeighborhood_iff.mp hz with him | hre
    · exact ((f.property.1.congr hGf).differentiableAt
        (nonRealOpen.isOpen.mem_nhds him)).differentiableWithinAt
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hre
      exact (((hg i).1.congr (hG i)).differentiableAt
        ((complexNeighborhood (U i)).isOpen.mem_nhds (Or.inr hi))).differentiableWithinAt
  · simp only [mem_complexNeighborhood_iff, Opens.mem_iSup, not_or, not_not, not_exists] at hz
    simp [G, hz]

/-- A holomorphic function on `ℂ ∖ ℝ` that extends across every member of a cover of `V` extends
across `V`. -/
theorem mem_throughReal_of_le_iSup {ι : Sort*} {U : ι → Opens ℝ} {V : Opens ℝ}
    (hV : V ≤ ⨆ i, U i) {f : holomorphicSections nonRealOpen} (hf : ∀ i, f ∈ throughReal (U i)) :
    f ∈ throughReal V :=
  throughReal_antitone hV <| (throughReal_iSup U).ge (Submodule.mem_iInf _ |>.mpr hf)

/-! ### The presheaf `U ↦ O(ℂ ∖ ℝ) / O(W(U))` -/

/-- The space `O(ℂ ∖ ℝ) / O(W(U))` of one-dimensional hyperfunctions on an open set `U ⊆ ℝ`,
represented by holomorphic functions on `ℂ ∖ ℝ` modulo those extending holomorphically across
`U`. -/
abbrev OneDimBoundaryQuotient (U : Opens ℝ) :=
  holomorphicSections nonRealOpen ⧸ throughReal U

/-- Restriction of one-dimensional hyperfunctions to a smaller open set, keeping the holomorphic
representative on `ℂ ∖ ℝ`. -/
def oneDimBoundaryRestrict {U V : Opens ℝ} (h : U ≤ V) :
    OneDimBoundaryQuotient V →ₗ[ℂ] OneDimBoundaryQuotient U :=
  Submodule.factor (throughReal_antitone h)

@[simp]
theorem oneDimBoundaryRestrict_mk {U V : Opens ℝ} (h : U ≤ V)
    (f : holomorphicSections nonRealOpen) :
    oneDimBoundaryRestrict h (Submodule.Quotient.mk f) = Submodule.Quotient.mk f :=
  (rfl)

@[simp]
theorem oneDimBoundaryRestrict_self (U : Opens ℝ) (q : OneDimBoundaryQuotient U) :
    oneDimBoundaryRestrict le_rfl q = q :=
  Submodule.Quotient.induction_on _ q fun _ => rfl

@[simp]
theorem oneDimBoundaryRestrict_oneDimBoundaryRestrict {U V W : Opens ℝ} (h₁ : U ≤ V)
    (h₂ : V ≤ W) (q : OneDimBoundaryQuotient W) :
    oneDimBoundaryRestrict h₁ (oneDimBoundaryRestrict h₂ q) =
      oneDimBoundaryRestrict (h₁.trans h₂) q :=
  Submodule.factor_comp_apply (throughReal_antitone h₂) (throughReal_antitone h₁) q

/-- Every one-dimensional hyperfunction on a smaller open set is the restriction of one on a
larger open set. -/
theorem oneDimBoundaryRestrict_surjective {U V : Opens ℝ} (h : U ≤ V) :
    Function.Surjective (oneDimBoundaryRestrict h) :=
  Submodule.factor_surjective (throughReal_antitone h)

/-- **Locality.** A one-dimensional hyperfunction on `V` whose restrictions to the members of a
cover of `V` all vanish is zero. -/
theorem eq_zero_of_oneDimBoundaryRestrict_eq_zero {ι : Sort*} {U : ι → Opens ℝ} {V : Opens ℝ}
    (hUV : ∀ i, U i ≤ V) (hV : V ≤ ⨆ i, U i) {q : OneDimBoundaryQuotient V}
    (hq : ∀ i, oneDimBoundaryRestrict (hUV i) q = 0) : q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H f =>
    simp only [oneDimBoundaryRestrict_mk, Submodule.Quotient.mk_eq_zero] at hq ⊢
    exact mem_throughReal_of_le_iSup hV hq

/-- **Locality.** Two one-dimensional hyperfunctions on `V` with the same restrictions to the
members of a cover of `V` are equal. -/
theorem eq_of_oneDimBoundaryRestrict_eq {ι : Sort*} {U : ι → Opens ℝ} {V : Opens ℝ}
    (hUV : ∀ i, U i ≤ V) (hV : V ≤ ⨆ i, U i) {q₁ q₂ : OneDimBoundaryQuotient V}
    (hq : ∀ i, oneDimBoundaryRestrict (hUV i) q₁ = oneDimBoundaryRestrict (hUV i) q₂) :
    q₁ = q₂ :=
  sub_eq_zero.mp <| eq_zero_of_oneDimBoundaryRestrict_eq_zero hUV hV fun i => by
    rw [map_sub, hq i, sub_self]

/-- **Hyperfunctions are determined on relatively compact open sets.** Two one-dimensional
hyperfunctions on `U` with the same restrictions to all open sets whose closure is a compact
subset of `U` are equal. -/
theorem eq_of_forall_oneDimBoundaryRestrict_eq {U : Opens ℝ} {q₁ q₂ : OneDimBoundaryQuotient U}
    (h : ∀ (V : Opens ℝ) (hVU : V ≤ U), IsCompact (closure (V : Set ℝ)) →
      closure (V : Set ℝ) ⊆ U → oneDimBoundaryRestrict hVU q₁ = oneDimBoundaryRestrict hVU q₂) :
    q₁ = q₂ := by
  let ι := {V : Opens ℝ // IsCompact (closure (V : Set ℝ)) ∧ closure (V : Set ℝ) ⊆ U}
  have hle (V : ι) : V.val ≤ U := fun _ hx ↦ V.property.2 (subset_closure hx)
  refine eq_of_oneDimBoundaryRestrict_eq (U := fun V : ι ↦ V.val) hle (fun x hx ↦ ?_)
    fun V ↦ h V.val (hle V) V.property.1 V.property.2
  obtain ⟨V, hV, hxV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton U.isOpen
      (singleton_subset_iff.2 hx)
  exact Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, hVc, hVU⟩, hxV rfl⟩

/-- The presheaf of complex vector spaces `U ↦ O(ℂ ∖ ℝ) / O(W(U))` on `ℝ`, whose sections are the
one-dimensional hyperfunctions. -/
-- Exposed so that the sections over `U` are, definitionally, `OneDimBoundaryQuotient U`: the
-- statements below about elements of these sections need it.
@[expose]
def oneDimBoundaryPresheaf : TopCat.Presheaf (ModuleCat ℂ) (TopCat.of ℝ) where
  obj U := ModuleCat.of ℂ (OneDimBoundaryQuotient U.unop)
  map f := ModuleCat.ofHom (oneDimBoundaryRestrict (leOfHom f.unop))
  map_id U := ModuleCat.hom_ext <| LinearMap.ext <| oneDimBoundaryRestrict_self U.unop
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun q =>
    (oneDimBoundaryRestrict_oneDimBoundaryRestrict _ _ q).symm

@[simp]
theorem oneDimBoundaryPresheaf_map_apply {U V : (Opens (TopCat.of ℝ))ᵒᵖ} (f : U ⟶ V)
    (q : OneDimBoundaryQuotient U.unop) :
    oneDimBoundaryPresheaf.map f q = oneDimBoundaryRestrict (leOfHom f.unop) q :=
  (rfl)

/-- **The presheaf of one-dimensional hyperfunctions is separated**: a section that vanishes on
the members of an open cover vanishes. -/
theorem oneDimBoundaryPresheaf_isSeparated :
    Presheaf.IsSeparated (Opens.grothendieckTopology (TopCat.of ℝ)) oneDimBoundaryPresheaf := by
  intro V S hS q₁ q₂ hq
  let ι := {p : Σ W : Opens (TopCat.of ℝ), W ⟶ V // S p.2}
  refine eq_of_oneDimBoundaryRestrict_eq (U := fun p : ι => p.val.1) (fun p => leOfHom p.val.2)
    (fun x hx => ?_) fun p => hq _ p.val.2 p.property
  obtain ⟨W, f, hf, hxW⟩ := hS x hx
  exact Opens.mem_iSup.mpr ⟨⟨⟨W, f⟩, hf⟩, hxW⟩

/-- Compatible boundary quotient classes glue to a class on the union of the opens `U i`. -/
theorem exists_oneDimBoundaryRestrict_eq {ι : Type*} {U : ι → Opens ℝ}
    (q : ∀ i, OneDimBoundaryQuotient (U i))
    (h : ∀ i j, oneDimBoundaryRestrict (inf_le_left : U i ⊓ U j ≤ U i) (q i) =
      oneDimBoundaryRestrict (inf_le_right : U i ⊓ U j ≤ U j) (q j)) :
    ∃ s : OneDimBoundaryQuotient (⨆ i, U i),
      ∀ i, oneDimBoundaryRestrict (le_iSup U i) s = q i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, isEmptyElim⟩
  · -- Choose representatives and extend their differences across the overlaps.
    choose f hf using fun i => Submodule.Quotient.mk_surjective (throughReal (U i)) (q i)
    let W := fun i => complexNeighborhood (U i)
    have hext (i j) : f i - f j ∈ throughReal (U i ⊓ U j) := by
      simpa only [← hf i, ← hf j, oneDimBoundaryRestrict_mk, Submodule.Quotient.eq] using h i j
    choose c hc hc_eq using fun i j => mem_throughReal_iff.mp (hext i j)
    have hc_diff (i j) : DifferentiableOn ℂ (c i j) (W i ⊓ W j : Opens ℂ) := by
      simpa only [W, complexNeighborhood_inf] using (hc i j).1
    have hnon (i) : nonRealOpen ≤ W i := nonRealOpen_le_complexNeighborhood _
    -- The cocycle sum telescopes off the real axis, hence vanishes on the triple overlap.
    have hcocycle (i j k) : ∀ z ∈ (W i : Set ℂ) ∩ W j ∩ W k,
        c i j z + c j k z + c k i z = 0 := by
      let S : Opens ℂ := W i ⊓ W j ⊓ W k
      have hsum : ContinuousOn (fun z => c i j z + c j k z + c k i z) S := by
        refine (((hc_diff i j).continuousOn.mono ?_).add
          ((hc_diff j k).continuousOn.mono ?_)).add ((hc_diff k i).continuousOn.mono ?_)
        all_goals intro z hz; simp only [SetLike.mem_coe, S, Opens.mem_inf] at hz ⊢; tauto
      have hzero : EqOn (fun z => c i j z + c j k z + c k i z) (fun _ => 0) nonRealOpen := by
        intro z hz
        simp only [hc_eq i j hz, hc_eq j k hz, hc_eq k i hz, Submodule.coe_sub, Pi.sub_apply]
        ring
      have hS : nonRealOpen ≤ S := le_inf (le_inf (hnon i) (hnon j)) (hnon k)
      exact fun z hz => eqOn_inf_of_eqOn_nonRealOpen hsum continuousOn_const hS hS hzero ⟨hz, hz⟩
    -- Solve the Cousin problem and subtract the corrections to obtain the glued class.
    obtain ⟨b, hb, hb_eq⟩ :=
      TauCeti.exists_differentiableOn_sub_eq_of_cocycle (fun i => (W i).isOpen) hc_diff hcocycle
    let s : holomorphicSections nonRealOpen :=
      ⟨(nonRealOpen : Set ℂ).indicator (fun z => (f i₀ : ℂ → ℂ) z - b i₀ z),
        indicator_mem_holomorphicSections_of_differentiableOn
          ((f i₀).property.1.sub ((hb i₀).mono (hnon i₀)))⟩
    refine ⟨Submodule.Quotient.mk s, fun i => ?_⟩
    rw [oneDimBoundaryRestrict_mk, ← hf i, Submodule.Quotient.eq]
    refine mem_throughReal_iff.mpr ⟨(W i : Set ℂ).indicator (fun z => -b i z),
      indicator_mem_holomorphicSections_of_differentiableOn (hb i).neg, fun z hz => ?_⟩
    have hdiff := (hb_eq i₀ i z ⟨hnon i₀ hz, hnon i hz⟩).trans (hc_eq i₀ i hz)
    simp only [s, Submodule.coe_sub, Pi.sub_apply, indicator_of_mem hz,
      indicator_of_mem (hnon i hz)] at hdiff ⊢
    linear_combination hdiff

/-- Every family of boundary quotient classes agreeing on pairwise overlaps glues uniquely over
the union. -/
theorem oneDimBoundaryPresheaf_isSheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of ℝ)) oneDimBoundaryPresheaf := by
  apply oneDimBoundaryPresheaf.isSheaf_iff_isSheafUniqueGluing.mpr
  intro ι U q h
  obtain ⟨s, hs⟩ := exists_oneDimBoundaryRestrict_eq q h
  exact ⟨s, hs, fun t ht =>
    eq_of_oneDimBoundaryRestrict_eq (le_iSup U) le_rfl (fun i => (ht i).trans (hs i).symm)⟩

end TauCeti.Hyperfunction
