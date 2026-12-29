/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LowDimTopology.Heegaard.CurveSystem.Regions
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.ArcNeighborhood
import TauCeti.Geometry.Manifold.LocallyContractible
import TauCeti.Topology.Algebra.Module.LocallyContractible

/-!
# Boundaries of domains in a closed Heegaard surface

Let a Heegaard region system `H` be drawn on a compact oriented surface `Σ`, with the regions of `H`
the connected components of `Σ ∖ (α ∪ β)`
(`TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition`), and let every curve carry an
intersection point. A domain `D` is an integer combination of regions. This file realizes it by a
singular `2`-chain of `Σ`: there is a chain that covers the points of each region `D r` times, up to
a sign depending only on the orientations, and whose boundary is exactly the `1`-chain of arcs
that `H` records as the boundary of `D`
(`TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.exists_d_eq_arcChain_domainBoundary`).

Hence the boundaries of domains are null-homologous in `Σ`. Together with the converse
(`TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing.mem_range_domainBoundary`), the
null-homologous cycles of `α ∪ β` are exactly the boundaries of domains, and `CurveHomology` embeds
in `H₁(Σ; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩`. If `Σ` is connected, only the multiples of the whole surface have no
boundary, so for one basepoint the periodic domains are the relations
`∑ aᵢ [αᵢ] + ∑ bⱼ [βⱼ] = 0` between the attaching circles in `H₁(Σ; ℤ)`.

Every curve must carry an intersection point: an arc of `H` starts at an intersection point, so `H`
does not see a circle without one, and such a circle may be part of the boundary of a region.

## The argument

The closure of a region need not be a surface with boundary, and no triangulation is used. Local
homology along compact sets gives a chain `b₀` with degree `D r` on the part of each region outside
a small neighbourhood `U` of the curves
(`TauCeti.HomologicalOrientation.exists_forall_chainDegree_eq`). Its boundary is a cycle in `U`, so
it is homologous to a combination of the arcs
(`TauCeti.HurewiczOne.exists_isOpen_forall_exists_d_eq_sub_sum`), through a chain `w` that misses a
chosen point of each region. The boundary of `b₀ - w` runs along the arcs, and its degree at the
chosen points is still given by `D`. The degree of such a chain jumps across an arc by the
coefficient of the arc
(`TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing.exists_domainBoundary_eq_of_d_eq`),
so its boundary is the one recorded for `D`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition`: subsets of the surface are the
  components of the complement of the curves, lying on the recorded sides of the arcs.

## Main results

* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.arcClass_domainBoundary`: the
  boundary of a domain is null-homologous in the surface.
* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.curveHomologyMap_injective`: curve
  homology embeds in the first homology of the surface modulo the attaching circles.
* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.domainBoundary_eq_zero_iff`: the
  domains without boundary are the constant ones.
* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.exists_periodicDomains_addEquiv_ker`:
  the periodic domains are the relations between the attaching circles.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (domains, periodic domains and
  Proposition 2.15).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.3 (orientations and local
  homology).
-/

public section

noncomputable section

open Module Set TauCeti.HurewiczOne unitInterval

namespace TauCeti

namespace HeegaardRegionSystem

namespace Drawing

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {p : ℝ} [Fact (0 < p)] {X : Type}
  [TopologicalSpace X] (d : H.Drawing p X)

variable [T2Space X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X]

/-- **A decomposition of the surface into regions.** The subsets `R r` of the oriented surface `X`
realize the regions of the region system `H` drawn by `d` (`IsRegionDrawing`), and they are the
connected components of the complement of the curves: they are open, nonempty and pairwise disjoint,
and their union is the complement of the curves. -/
structure IsRegionDecomposition (o : HomologicalOrientation X E 2) (R : Region → Set X) : Prop
    extends d.IsRegionDrawing o R where
  /-- The regions are open. -/
  isOpen (r : Region) : IsOpen (R r)
  /-- The regions are nonempty. -/
  nonempty (r : Region) : (R r).Nonempty
  /-- Distinct regions are disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint R)
  /-- The regions make up the complement of the curves. -/
  iUnion_eq_compl : ⋃ r, R r = (d.curves.alpha.support ∪ d.curves.beta.support)ᶜ

namespace IsRegionDecomposition

variable {d} {o : HomologicalOrientation X E 2} {R : Region → Set X}

/-- There is a function on the surface that is continuous off the curves and has a given value on
each region. -/
private theorem exists_continuousOn (hR : d.IsRegionDecomposition o R) (m : Region → ℤ) :
    ∃ f : X → ℤ, ContinuousOn f (⋃ r, R r) ∧ ∀ r, ∀ x ∈ R r, f x = m r := by
  classical
  let f (x : X) : ℤ := if h : ∃ r, x ∈ R r then m h.choose else 0
  have hf (r x) (hx : x ∈ R r) : f x = m r := by
    have h : ∃ r, x ∈ R r := ⟨r, hx⟩
    simp only [f, dite_eq_left h]
    refine congrArg m ?_
    by_contra hne
    exact disjoint_left.1 (hR.pairwise_disjoint hne) h.choose_spec hx
  refine ⟨f, fun x hx ↦ ?_, hf⟩
  obtain ⟨r, hr⟩ := mem_iUnion.1 hx
  exact ((continuousAt_const (y := m r)).congr (Filter.eventually_of_mem ((hR.isOpen r).mem_nhds hr)
    fun y hy ↦ (hf r y hy).symm)).continuousWithinAt

/-- **Every domain is the domain of a chain bounded by arcs.** Let a region system be drawn on a
compact oriented surface decomposed into its regions, and let every curve carry an intersection
point. There is a sign `κ` such that for every domain `D` some singular `2`-chain of the surface has
degree `κ * D r` at the points of each region `R r`, and its boundary is the chain of arcs that the
region system records as the boundary of `D`. -/
theorem exists_d_eq_arcChain_domainBoundary [CompactSpace X]
    (hR : d.IsRegionDecomposition o R) (hE : finrank ℝ E = 2)
    (hα : Function.Surjective H.alpha) (hβ : Function.Surjective H.beta) :
    ∃ κ : ℤˣ, ∀ D : Region → ℤ, ∃ b : ((singularChains ℤ).obj (TopCat.of X)).X 2,
      ((singularChains ℤ).obj (TopCat.of X)).d 2 1 b = d.arcChain (H.domainBoundary D) ∧
        ∀ r, ∀ x ∈ R r, ∃ hb : b ∈ singularRelativeCycles ℤ ({x}ᶜ : Set X) 2,
          o.chainDegree (n := 1) hE x ⟨b, hb⟩ = κ * D r := by
  have : Finite Point := .of_equiv _ d.pointEquiv.symm
  let := Fintype.ofFinite Point
  have := H.finite_region
  have := ChartedSpace.stronglyLocallyContractibleSpace E X
  obtain ⟨κ, hκ⟩ := hR.exists_domainBoundary_eq_of_d_eq hE
  refine ⟨κ, fun D ↦ ?_⟩
  -- Remove a point of each region: chains in the complement `G` have degree zero there.
  choose x hx using hR.nonempty
  let G : Set X := (range x)ᶜ
  have hG : IsOpen G := (finite_range x).isClosed.isOpen_compl
  have harc (a t) : d.curveArc a t ∉ ⋃ r, R r := by
    rw [hR.iUnion_eq_compl, notMem_compl_iff, ← d.iUnion_range_curveArc hα hβ]
    exact mem_iUnion.2 ⟨a, mem_range_self t⟩
  obtain ⟨U, hUG, hU, hγU, hUy⟩ := exists_isOpen_forall_exists_d_eq_sub_sum ℤ d.curveArc
    (fun _ _ _ _ h₀ h₁ ↦ (d.curveArc_eq_curveArc_iff h₀ h₁).1) hG fun a t ⟨r, hr⟩ ↦
      harc a t (mem_iUnion.2 ⟨r, hr ▸ hx r⟩)
  -- A chain with the right degrees off `U`; its boundary lies near the curves.
  have hUR : Uᶜ ⊆ ⋃ r, R r := by
    rw [hR.iUnion_eq_compl, ← d.iUnion_range_curveArc hα hβ, compl_subset_compl]
    exact iUnion_subset fun a ↦ range_subset_iff.2 (hγU a)
  obtain ⟨f, hf, hfr⟩ := hR.exists_continuousOn fun r ↦ κ * D r
  obtain ⟨b₀, hb₀, hdeg⟩ := o.exists_forall_chainDegree_eq (n := 1) hE hU.isClosed_compl.isCompact
    (hf.mono hUR)
  rw [compl_compl] at hb₀
  obtain ⟨c, w, hw, hdw⟩ := hUy _ (mem_singularRelativeCycles_iff.1 hb₀) (by
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]; rfl)
  -- Correct it near the curves, so that its boundary runs along the arcs.
  have hdb : ((singularChains ℤ).obj (TopCat.of X)).d 2 1 (b₀ - w) =
      d.arcChain (c ∘ Sum.inl, c ∘ Sum.inr) := by
    rw [map_sub, hdw, sub_sub_cancel, d.arcChain_eq_sum_curveArc, Sum.elim_comp_inl_inr]
    exact Finset.sum_congr rfl fun a _ ↦ int_smul_eq_zsmul _ _ _
  obtain ⟨D', hD', hdeg'⟩ := hκ _ _ hdb
  -- The degrees at the chosen points are unchanged, so the domain is the given one.
  obtain rfl : D' = D := funext fun r ↦ by
    obtain ⟨hb, h⟩ := hdeg' r (x r) (hx r)
    have hxU : x r ∈ Uᶜ := fun h ↦ hUG h (mem_range_self r)
    have hwx : w ∈ singularChainsIn ℤ ({x r}ᶜ : Set X) 2 :=
      singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 (mem_range_self r))) 2 hw
    have h₀ := hdeg (x r) hxU
    rw [hfr r _ (hx r)] at h₀
    have hsub := map_sub (o.chainDegree (n := 1) hE (x r)) ⟨b₀, singularRelativeCycles_mono
      (subset_compl_singleton_iff.2 (notMem_compl_iff.1 fun h ↦ h hxU)) 2 hb₀⟩
      ⟨w, singularChainsIn_le_singularRelativeCycles _ 2 hwx⟩
    rw [o.chainDegree_eq_zero_of_mem_singularChainsIn (n := 1) hE ⟨w, _⟩ hwx, sub_zero] at hsub
    exact mul_left_cancel₀ κ.ne_zero (h.symm.trans (hsub.trans h₀))
  exact ⟨_, hD' ▸ hdb, hdeg'⟩

/-- **Boundaries of domains are null-homologous in the surface**, for a compact oriented surface
decomposed into the regions of the drawn region system, on which every curve carries an intersection
point. -/
theorem arcClass_domainBoundary (hR : d.IsRegionDecomposition o R) [CompactSpace X]
    (hE : finrank ℝ E = 2) (hα : Function.Surjective H.alpha) (hβ : Function.Surjective H.beta)
    (D : Region → ℤ) : d.arcClass ⟨_, H.domainBoundary_mem_arcCycles D⟩ = 0 := by
  obtain ⟨κ, hκ⟩ := hR.exists_d_eq_arcChain_domainBoundary hE hα hβ
  obtain ⟨b, hb, -⟩ := hκ D
  rw [arcClass_apply, EmbeddingLike.map_eq_zero_iff, H₁.mk_eq_zero_iff]
  exact mem_boundaries₁ b hb

/-- **The null-homologous cycles of `α ∪ β` are the boundaries of domains.** -/
theorem arcClass_eq_zero_iff (hR : d.IsRegionDecomposition o R) [CompactSpace X]
    (hE : finrank ℝ E = 2) (hα : Function.Surjective H.alpha) (hβ : Function.Surjective H.beta)
    {c : H.arcCycles} : d.arcClass c = 0 ↔ c.val ∈ H.domainBoundary.range := by
  refine ⟨hR.mem_range_domainBoundary hE, ?_⟩
  rintro ⟨D, hD⟩
  obtain rfl : (⟨_, H.domainBoundary_mem_arcCycles D⟩ : H.arcCycles) = c := Subtype.ext hD
  exact hR.arcClass_domainBoundary hE hα hβ D

/-- **Curve homology embeds in the first homology of a closed surface modulo the attaching
circles.** If the surface is compact and decomposed into the regions of the drawn region system, and
every `α`- and every `β`-curve carries an intersection point, then
`CurveHomology → H₁(X; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩` is defined and injective. -/
theorem curveHomologyMap_injective (hR : d.IsRegionDecomposition o R) [CompactSpace X]
    (hE : finrank ℝ E = 2) (hα : Function.Surjective H.alpha) (hβ : Function.Surjective H.beta) :
    Function.Injective (d.curveHomologyMap (hR.arcClass_domainBoundary hE hα hβ)) :=
  hR.toIsRegionDrawing.curveHomologyMap_injective hE _ hα hβ

/-- **Only multiples of the surface have no boundary.** On a connected closed surface, the domains
with zero boundary are the constant ones. -/
theorem domainBoundary_eq_zero_iff (hR : d.IsRegionDecomposition o R) [CompactSpace X]
    [PreconnectedSpace X] (hE : finrank ℝ E = 2) (hα : Function.Surjective H.alpha)
    (hβ : Function.Surjective H.beta) {D : Region → ℤ} :
    H.domainBoundary D = 0 ↔ ∀ r r', D r = D r' := by
  refine ⟨fun hD r r' ↦ ?_, fun hD ↦ Prod.ext (funext fun q ↦ ?_) (funext fun q ↦ ?_)⟩
  · obtain ⟨κ, hκ⟩ := hR.exists_d_eq_arcChain_domainBoundary hE hα hβ
    obtain ⟨b, hb, hdeg⟩ := hκ D
    obtain ⟨x, hx⟩ := hR.nonempty r
    obtain ⟨x', hx'⟩ := hR.nonempty r'
    obtain ⟨_, h⟩ := hdeg r x hx
    obtain ⟨_, h'⟩ := hdeg r' x' hx'
    -- The chain is a cycle, so it has the same degree everywhere.
    have hb₀ : b ∈ singularRelativeCycles ℤ (∅ : Set X) 2 := by
      rw [mem_singularRelativeCycles_iff, hb, hD, map_zero]
      exact zero_mem _
    exact mul_left_cancel₀ κ.ne_zero (h.symm.trans ((o.chainDegree_eq_of_isPreconnected (n := 1) hE
      isClosed_empty isPreconnected_univ (disjoint_empty _) hb₀ (mem_univ x) (mem_univ x')).trans
        h'))
  · simp [hD (H.alphaLeft q) (H.alphaRight q)]
  · simp [hD (H.betaLeft q) (H.betaRight q)]

/-! ### Periodic domains -/

/-- The multiplicities `(a, b)` of the attaching curves in the boundary `∑ aᵢ αᵢ + ∑ bⱼ βⱼ` of a
periodic domain, read off at one intersection point on each curve. -/
private def curveMultiplicity (H : HeegaardRegionSystem n Point Region Basepoint)
    (hα : Function.Surjective H.alpha) (hβ : Function.Surjective H.beta) :
    H.periodicDomains →+ (Fin n → ℤ) × (Fin n → ℤ) where
  toFun P := (fun i ↦ H.alphaBoundary P (Function.surjInv hα i),
    fun j ↦ H.betaBoundary P (Function.surjInv hβ j))
  map_zero' := by ext <;> simp
  map_add' P Q := by ext <;> simp [add_sub_add_comm]

private theorem domainBoundary_eq_curveMultiplicity (hα : Function.Surjective H.alpha)
    (hβ : Function.Surjective H.beta) (P : H.periodicDomains) :
    H.domainBoundary P = ((curveMultiplicity H hα hβ P).1 ∘ H.alpha,
      (curveMultiplicity H hα hβ P).2 ∘ H.beta) := by
  obtain ⟨-, h₁, h₂⟩ := mem_periodicDomains_iff.1 P.property
  obtain ⟨a, ha⟩ := (H.alphaArcBoundary_eq_zero_iff _).1 h₁
  obtain ⟨b, hb⟩ := (H.betaArcBoundary_eq_zero_iff _).1 h₂
  rw [domainBoundary_apply]
  exact Prod.ext
    (funext fun q ↦ (ha q).trans ((congrArg a (Function.surjInv_eq hα _)).symm.trans (ha _).symm))
    (funext fun q ↦ (hb q).trans ((congrArg b (Function.surjInv_eq hβ _)).symm.trans (hb _).symm))

omit [T2Space X] in
/-- The cycle `∑ aᵢ αᵢ + ∑ bⱼ βⱼ` is null-homologous exactly when `(a, b)` is a relation between the
classes of the circles. -/
private theorem arcClass_eq_zero_iff_mem_ker (hα : Function.Surjective H.alpha)
    (hβ : Function.Surjective H.beta) {a b : Fin n → ℤ} {c : H.arcCycles}
    (hc : c.val = (a ∘ H.alpha, b ∘ H.beta)) :
    d.arcClass c = 0 ↔ (a, b) ∈ LinearMap.ker
      ((Fintype.linearCombination ℤ d.alphaClass).coprod
        (Fintype.linearCombination ℤ d.betaClass)) := by
  rw [d.arcClass_eq_sum hα hβ (fun q ↦ congrFun (congrArg Prod.fst hc) q)
    (fun q ↦ congrFun (congrArg Prod.snd hc) q), LinearMap.mem_ker, LinearMap.coprod_apply,
    Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  exact Iff.of_eq (congrArg (· = 0) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ (int_smul_eq_zsmul _ _ _).symm)
    (Finset.sum_congr rfl fun _ _ ↦ (int_smul_eq_zsmul _ _ _).symm)))

/-- A domain whose boundary consists of whole curves is periodic, for a diagram with one basepoint,
after subtracting a multiple of the surface. -/
private theorem exists_periodicDomains_domainBoundary_eq [Subsingleton Basepoint]
    [Nonempty Basepoint] {D : Region → ℤ} (hD : H.domainBoundary D ∈ H.curveCycles) :
    ∃ P : H.periodicDomains, H.domainBoundary P = H.domainBoundary D := by
  obtain ⟨z⟩ := ‹Nonempty Basepoint›
  have h : H.domainBoundary (D - D (H.basepoint z) • 1) = H.domainBoundary D := by
    rw [map_sub, map_zsmul, H.domainBoundary_apply 1, alphaBoundary_one, betaBoundary_one,
      Prod.mk_zero_zero, smul_zero, sub_zero]
  have hP := h ▸ hD
  rw [domainBoundary_apply, mem_curveCycles_iff] at hP
  refine ⟨⟨_, mem_periodicDomains_iff.2 ⟨fun z' ↦ ?_, hP⟩⟩, h⟩
  simp [Subsingleton.elim z' z]

/-- **Periodic domains are the relations between the attaching circles.** Let a region system with
one basepoint be drawn on a connected closed oriented surface, decomposed into its regions, and let
every curve carry an intersection point. Sending a periodic domain with boundary
`∑ aᵢ αᵢ + ∑ bⱼ βⱼ` to `(a, b)` is an isomorphism from the periodic domains onto the relations
`∑ aᵢ [αᵢ] + ∑ bⱼ [βⱼ] = 0` in the first homology of the surface. -/
theorem exists_periodicDomains_addEquiv_ker (hR : d.IsRegionDecomposition o R) [CompactSpace X]
    [PreconnectedSpace X] [Subsingleton Basepoint] [Nonempty Basepoint] (hE : finrank ℝ E = 2)
    (hα : Function.Surjective H.alpha) (hβ : Function.Surjective H.beta) :
    ∃ e : H.periodicDomains ≃+ LinearMap.ker ((Fintype.linearCombination ℤ d.alphaClass).coprod
        (Fintype.linearCombination ℤ d.betaClass)),
      ∀ P : H.periodicDomains, H.domainBoundary P =
        ((e P).val.1 ∘ H.alpha, (e P).val.2 ∘ H.beta) := by
  let m := curveMultiplicity H hα hβ
  have hm := domainBoundary_eq_curveMultiplicity hα hβ
  let F := m.codRestrict (LinearMap.ker ((Fintype.linearCombination ℤ d.alphaClass).coprod
      (Fintype.linearCombination ℤ d.betaClass))) fun P ↦
    (arcClass_eq_zero_iff_mem_ker hα hβ (hm P)).1 (hR.arcClass_domainBoundary hE hα hβ P)
  suffices hF : Function.Bijective F from ⟨AddEquiv.ofBijective F hF, hm⟩
  refine ⟨(injective_iff_map_eq_zero F).2 fun P hP ↦ Subtype.ext (funext fun r ↦ ?_), ?_⟩
  · -- A periodic domain without boundary is constant, and it vanishes at the basepoint.
    have hP₀ : H.domainBoundary P = 0 := by
      have hP' : m P = 0 := congrArg Subtype.val hP
      rw [hm P, hP']
      rfl
    obtain ⟨z⟩ := ‹Nonempty Basepoint›
    exact ((hR.domainBoundary_eq_zero_iff hE hα hβ).1 hP₀ r (H.basepoint z)).trans
      (basepoint_eq_zero_of_mem_periodicDomains P.property z)
  · rintro ⟨⟨a, b⟩, hab⟩
    have hcurve : (a ∘ H.alpha, b ∘ H.beta) ∈ H.curveCycles :=
      mem_curveCycles_iff_exists.2 ⟨⟨a, fun _ ↦ rfl⟩, b, fun _ ↦ rfl⟩
    have hc : (a ∘ H.alpha, b ∘ H.beta) ∈ H.arcCycles := by
      rw [mem_arcCycles_iff, (mem_curveCycles_iff.1 hcurve).1, (mem_curveCycles_iff.1 hcurve).2,
        add_zero]
    obtain ⟨D, hD⟩ := hR.mem_range_domainBoundary hE (c := ⟨_, hc⟩)
      ((arcClass_eq_zero_iff_mem_ker hα hβ rfl).2 hab)
    have hDc : H.domainBoundary D ∈ H.curveCycles := hD.symm ▸ hcurve
    obtain ⟨P, hP⟩ := exists_periodicDomains_domainBoundary_eq hDc
    have h := (hm P).symm.trans (hP.trans hD)
    exact ⟨P, Subtype.ext (Prod.ext
      (hα.injective_comp_right (congrArg Prod.fst h))
      (hβ.injective_comp_right (congrArg Prod.snd h)))⟩

end IsRegionDecomposition

end Drawing

end HeegaardRegionSystem

end TauCeti
