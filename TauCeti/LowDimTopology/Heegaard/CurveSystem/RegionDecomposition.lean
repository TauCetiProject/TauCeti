/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CurveSystem.Regions
public import TauCeti.Topology.Connected.Component.Family
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.ArcNeighborhood
import TauCeti.Geometry.Manifold.LocallyContractible
import TauCeti.LowDimTopology.Heegaard.Periodic.Lattice
import TauCeti.LowDimTopology.Heegaard.Swap.Basic
import TauCeti.Topology.Algebra.Module.LocallyContractible

/-!
# Boundaries of domains in a closed Heegaard surface

Let a Heegaard region system `H` be drawn on a compact oriented surface `Σ`, with the regions of `H`
the connected components of `Σ ∖ (α ∪ β)`
(`TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition`), and let every curve carry an
intersection point. A domain `D` is an integer combination of regions. This file realizes it by a
singular `2`-chain of `Σ`: there is a chain that covers the points of each region `D r` times, up to
one sign, the same for all domains and all regions of the drawing, and whose boundary is exactly the
`1`-chain of arcs that `H` records as the boundary of `D`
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
homology along compact sets gives a chain `b₀` with degree `κ * D r` on the part of each region `r`
outside a small neighbourhood `U` of the curves, where `κ = ±1` is one sign for all domains and all
regions
(`TauCeti.HomologicalOrientation.exists_forall_chainDegree_eq`). Its boundary is a cycle in `U`, so
it is homologous to a combination of the arcs
(`TauCeti.HurewiczOne.exists_isOpen_forall_exists_d_eq_sub_sum`), through a chain `w` that misses a
chosen point of each region. The boundary of `b₀ - w` is a combination `∑ c a • a` of the arcs, and
its degree at the chosen point of `r` is still `κ * D r`. The degree of such a chain jumps by
`κ * c a` across the arc `a`
(`TauCeti.HeegaardRegionSystem.Drawing.IsRegionDrawing.exists_domainBoundary_eq_of_d_eq`),
so the two signs cancel: the jump of `D` across `a` is `c a`, and the boundary of `b₀ - w` is the
one recorded for `D`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition`: subsets of the surface are the
  components of the complement of the curves, lying on the recorded sides of the arcs.

## Main results

* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.isComponentFamily`: the regions are
  the family of connected components of the complement of the curves.
* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.arcClass_domainBoundary`: the
  boundary of a domain is null-homologous in the surface.
* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.curveHomologyMap_injective`: curve
  homology embeds in the first homology of the surface modulo the attaching circles.
* `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.domainBoundary_eq_zero_iff`: on a
  connected surface, the domains without boundary are the constant ones.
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

/-- **The regions are the connected components of the complement of the curves.** -/
theorem isComponentFamily (hR : d.IsRegionDecomposition o R) :
    IsComponentFamily (d.curves.alpha.support ∪ d.curves.beta.support)ᶜ R :=
  hR.iUnion_eq_compl ▸ isComponentFamily_iUnion_of_isOpen hR.isOpen
    (fun r ↦ ⟨hR.nonempty r, hR.isPreconnected r⟩) hR.pairwise_disjoint

/-- There is a function on the surface that is continuous off the curves and has a given value on
each region. -/
private theorem exists_continuousOn (hR : d.IsRegionDecomposition o R) (m : Region → ℤ) :
    ∃ f : X → ℤ, ContinuousOn f (⋃ r, R r) ∧ ∀ r, ∀ x ∈ R r, f x = m r := by
  classical
  let f (x : X) : ℤ := if h : ∃ r, x ∈ R r then m h.choose else 0
  have hf (r x) (hx : x ∈ R r) : f x = m r := by
    have h : ∃ r, x ∈ R r := ⟨r, hx⟩
    simp only [f, dite_eq_left h]
    exact congrArg m (subsingleton_setOfPred_mem_iff_pairwise_disjoint.mpr hR.pairwise_disjoint x
      h.choose_spec hx)
  exact ⟨f, ContinuousOn.iUnion_of_isOpen (fun r ↦ continuousOn_const.congr (hf r)) hR.isOpen, hf⟩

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
  obtain ⟨c, w, hw, hdw⟩ := hUy _ (mem_singularRelativeCycles_iff.1 hb₀)
    (HomologicalComplex.d_comp_d_apply _ _ _ _ _)
  -- Correct it near the curves, so that its boundary runs along the arcs.
  have hdb : ((singularChains ℤ).obj (TopCat.of X)).d 2 1 (b₀ - w) =
      d.arcChain (c ∘ Sum.inl, c ∘ Sum.inr) := by
    rw [map_sub, hdw, sub_sub_cancel, d.arcChain_eq_sum_curveArc, Sum.elim_comp_inl_inr]
    -- The sum in `hdw` uses the `ℤ`-module structure of the chains and `arcChain_eq_sum_curveArc`
    -- the integer multiples of the additive group: the two actions agree only propositionally.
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

/-- **The null-homologous cycles of `α ∪ β` are the boundaries of domains**, for a compact oriented
surface decomposed into the regions of the drawn region system, on which every curve carries an
intersection point. -/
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

/-- **Only multiples of the surface have no boundary.** On a connected closed surface decomposed
into the regions of the drawn region system, on which every curve carries an intersection point, the
domains with zero boundary are the constant ones. -/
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
  -- The multiplicities `(a, b)`, read off at one intersection point on each curve.
  let m : H.periodicDomains →+ (Fin n → ℤ) × (Fin n → ℤ) :=
    ((H.alphaMultiplicity (Function.surjInv hα)).prod
      (H.swap.alphaMultiplicity (Function.surjInv hβ))).comp H.periodicDomains.subtype
  have hm (P : H.periodicDomains) :
      H.domainBoundary P = ((m P).1 ∘ H.alpha, (m P).2 ∘ H.beta) := by
    have hb (q : Point) : H.betaBoundary P q =
        H.swap.alphaMultiplicity (Function.surjInv hβ) P (H.beta q) := by
      simpa only [alphaBoundary_swap, swap_alpha] using
        alphaBoundary_eq_alphaMultiplicity_alpha (H := H.swap) (s := Function.surjInv hβ)
          (by simpa only [swap_alpha] using Function.surjInv_eq hβ)
          (P := P) (by simp only [periodicDomains_swap, P.property]) q
    rw [domainBoundary_apply]
    exact Prod.ext (funext (alphaBoundary_eq_alphaMultiplicity_alpha (Function.surjInv_eq hα)
      P.property)) (funext hb)
  let F := m.codRestrict (LinearMap.ker ((Fintype.linearCombination ℤ d.alphaClass).coprod
      (Fintype.linearCombination ℤ d.betaClass))) fun P ↦
    (d.arcClass_eq_zero_iff_mem_ker hα hβ (hm P)).1 (hR.arcClass_domainBoundary hE hα hβ P)
  suffices hF : Function.Bijective F from ⟨AddEquiv.ofBijective F hF, hm⟩
  refine ⟨(injective_iff_map_eq_zero F).2 fun P hP ↦ Subtype.ext (funext fun r ↦ ?_), ?_⟩
  · -- A periodic domain without boundary is constant, and it vanishes at the basepoint.
    have hP₀ : H.domainBoundary P = 0 := by
      have hP' : m P = 0 := congrArg Subtype.val hP
      rw [hm P, hP', Prod.fst_zero, Prod.snd_zero, Pi.zero_comp, Pi.zero_comp, Prod.mk_zero_zero]
    obtain ⟨z⟩ := ‹Nonempty Basepoint›
    exact ((hR.domainBoundary_eq_zero_iff hE hα hβ).1 hP₀ r (H.basepoint z)).trans
      (basepoint_eq_zero_of_mem_periodicDomains P.property z)
  · rintro ⟨⟨a, b⟩, hab⟩
    have hcurve : (a ∘ H.alpha, b ∘ H.beta) ∈ H.curveCycles :=
      mem_curveCycles_iff_exists.2 ⟨⟨a, fun _ ↦ rfl⟩, b, fun _ ↦ rfl⟩
    have hc := H.arcRelations_le_arcCycles (H.curveCycles_le_arcRelations hcurve)
    obtain ⟨D, hD⟩ := hR.mem_range_domainBoundary hE (c := ⟨_, hc⟩)
      ((d.arcClass_eq_zero_iff_mem_ker hα hβ rfl).2 hab)
    have hDc : H.domainBoundary D ∈ H.curveCycles := hD.symm ▸ hcurve
    -- Subtract a multiple of the surface, to make the domain vanish at the basepoint.
    obtain ⟨z⟩ := ‹Nonempty Basepoint›
    let P : H.periodicDomains := ⟨_, (sub_smul_one_mem_periodicDomains_iff z).2 hDc⟩
    have h := (hm P).symm.trans ((H.domainBoundary_sub_smul_one D _).trans hD)
    exact ⟨P, Subtype.ext (Prod.ext
      (hα.injective_comp_right (congrArg Prod.fst h))
      (hβ.injective_comp_right (congrArg Prod.snd h)))⟩

end IsRegionDecomposition

end Drawing

end HeegaardRegionSystem

end TauCeti
