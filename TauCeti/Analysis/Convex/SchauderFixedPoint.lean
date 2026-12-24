/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Analysis.Normed.Operator.Compact.Nonlinear
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Schauder's fixed-point theorem

**The Schauder–Tychonoff theorem** (`TauCeti.schauder_tychonoff`): a continuous map from a nonempty
convex subset `C` of a real Hausdorff locally convex space to a compact `K ⊆ C` has a fixed point.

**Schauder's fixed-point theorem**: let `C` be a nonempty closed convex subset of such a
space and let `f` be a continuous self-map of `C` whose image `f '' C` has compact closure. Then
`f` has a fixed point (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`). Neither
boundedness of `C` nor completeness of the space is needed: the closure of the image does the
work of both. In particular every continuous self-map of a nonempty compact convex set has a
fixed point (`TauCeti.schauderFixedPoint_compactConvex`), whatever the dimension of the ambient
space.

The proof is Schauder's. For a convex neighbourhood `V` of `0`, finitely many `x i + interior V`,
`x i ∈ C`, cover `K`. A subordinate partition of unity maps `K` to a simplex, and Brouwer's theorem
there (`TauCeti.brouwerFixedPoint_compactConvex`) gives `x ∈ C` with `f x - x ∈ V`
(`TauCeti.exists_sub_mem_of_isCompact`). In a Hausdorff locally convex space, as `V` shrinks to `0`,
a cluster point in `K` of the points `f x` is a fixed point.

The **Leray–Schauder** form replaces the invariance of a set by a condition on the boundary of a
ball: if `T` is continuous on the closed ball of radius `R > 0` with relatively compact image,
and no `u` with `‖u‖ = R` solves `u = θ • T u` for `0 < θ < 1`, then `T` has a fixed point in
the ball (`TauCeti.leraySchauderFixedPoint_closedBall`). The proof applies Schauder's theorem to
`T` followed by the radial retraction onto the ball. **Schaefer's theorem** is the a priori
estimate form used for nonlinear elliptic equations: a continuous map sending bounded sets to
relatively compact sets, whose solutions of `u = θ • T u`, `0 < θ < 1`, form a bounded set, has
a fixed point (`TauCeti.schaeferFixedPoint`). When the whole range of `T` is relatively compact,
the solutions of `u = θ • T u` with `θ` in a compact set of parameters form a compact set
(`TauCeti.isCompact_setOf_eq_smul`).

## Main results

* `TauCeti.exists_sub_mem_of_isCompact`: approximate fixed points, up to a convex neighbourhood of
  `0`, in a real topological vector space, for a continuous map from a nonempty convex set `C` to a
  compact subset of the closure of `C`.
* `TauCeti.schauder_tychonoff`: the Schauder–Tychonoff theorem in a real Hausdorff locally convex
  space, for a continuous map from a nonempty convex set `C` to a compact subset of `C`.
* `TauCeti.schauderFixedPoint_closedConvex_continuousOn`: Schauder's theorem for a function of
  the ambient space.
* `TauCeti.schauderFixedPoint_closedConvex`: Schauder's theorem for a bundled self-map.
* `TauCeti.schauderFixedPoint_compactConvex`: Schauder's theorem for compact convex sets.
* `TauCeti.exists_sum_smul_apply_apply_eq_self`: if `g` maps a closed convex set `C` into a
  compact set covered by the preimages of the interior of `C` under finitely many maps `f i`,
  then some `x ∈ C` is a convex combination of the points `f i (g x)`.
* `TauCeti.leraySchauderFixedPoint_closedBall`: the Leray–Schauder boundary condition on a ball.
* `TauCeti.schaeferFixedPoint`: Schaefer's a priori bound form.
* `TauCeti.isCompact_setOf_eq_smul`: compactness of the solutions of `u = θ • T u` over a compact
  set of parameters `θ`, for `T` with relatively compact range.

## References

* J. Schauder, *Der Fixpunktsatz in Funktionalräumen*, Studia Math. 2 (1930), 171–180.
* A. Tychonoff, *Ein Fixpunktsatz*, Math. Ann. 111 (1935), 767–776.
* S. A. Morris and E. S. Noussair, *The Schauder–Tychonoff fixed point theorem and applications*,
  Matematický časopis 25 (1975), 165–172, Theorem 2.6.
* H. Schaefer, *Über die Methode der a priori-Schranken*, Math. Ann. 129 (1955), 415–416.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 11.1 and 11.3 and Corollary 11.2.
-/

public section

open Filter Function Metric Set Topology

namespace TauCeti

/-- **Approximate fixed points**: let `C` be a nonempty convex subset of a real topological vector
space, `K` a compact subset of the closure of `C`, and `f` continuous on `C` with `f '' C ⊆ K`. Then
for every convex neighbourhood `V` of `0` some `x ∈ C` satisfies `f x - x ∈ V`. -/
theorem exists_sub_mem_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C K V : Set E} (hC : Convex ℝ C)
    (hne : C.Nonempty) (hK : IsCompact K) (hKC : K ⊆ closure C) {f : E → E}
    (hf : ContinuousOn f C) (hfK : MapsTo f C K) (hV : Convex ℝ V) (hV₀ : V ∈ 𝓝 0) :
    ∃ x ∈ C, f x - x ∈ V := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- Finitely many translates `c + interior V` with `c ∈ C` cover `K`; `ρ` is subordinate to them.
  let U (c : C) : Set K := (fun y ↦ (y : E) - c) ⁻¹' interior V
  have hU (c : C) : IsOpen (U c) := isOpen_interior.preimage (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun ⟨y, hy⟩ _ ↦ by
    obtain ⟨c, hcV, hcC⟩ := mem_closure_iff.1 (hKC hy) ((fun c ↦ y - c) ⁻¹' interior V)
      (isOpen_interior.preimage (by fun_prop)) (by simpa using mem_interior_iff_mem_nhds.2 hV₀)
    exact mem_iUnion.2 ⟨⟨c, hcC⟩, hcV⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t ↦ U i)
    (fun i ↦ hU i) (by simpa only [iUnion_subtype] using ht)
  -- `P` maps `K` to the simplex `D` of `t → ℝ` with coordinates `ρ i`, and `L` maps `D` to `C`.
  -- `D` is written as a convex hull, because the set `stdSimplex ℝ t` is deprecated in Mathlib.
  let D : Set (t → ℝ) := convexHull ℝ (range fun i ↦ Pi.single i 1)
  have hsum y : ∑ i, ρ i y = 1 := by rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ y)]
  let P (y : K) : D := ⟨∑ i, ρ i y • Pi.single i 1, (convex_convexHull ℝ _).sum_mem
    (fun i _ ↦ ρ.nonneg i y) (hsum y) fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i)⟩
  let L : (t → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ fun i : t ↦ ((i : C) : E)
  have hPc : Continuous P := Continuous.subtype_mk (by fun_prop) _
  have hL : MapsTo L D C := convexHull_min (range_subset_iff.2 (by simp [L])) (hC.linear_preimage L)
  have h y : ∑ᶠ i, ρ i y • ((y : E) - (i : C)) = y - L (P y) := by
    simp [P, L, finsum_eq_sum_of_fintype, smul_sub, ← Finset.sum_smul, hsum, -Finset.univ_eq_attach]
  -- Brouwer's theorem on `D` gives a fixed point `w` of `P ∘ f ∘ L`.
  let F := (hfK.comp hL).restrict (f ∘ L) D K
  obtain ⟨w, hw⟩ := brouwerFixedPoint_compactConvex ((finite_range _).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) ⟨_, (P ⟨_, hfK hne.some_mem⟩).property⟩
    ⟨P ∘ F, hPc.comp ((hf.comp L.continuous_on_pi.continuousOn hL).mapsToRestrict _)⟩
  replace hw : P (F w) = w := by simpa only [ContinuousMap.coe_mk, comp_apply] using hw.eq
  have hF : f (L w) = F w := (MapsTo.val_restrict_apply (hfK.comp hL) w).symm
  exact ⟨_, hL w.prop, by simpa only [h, hw, hF] using (ρ.finsum_smul_mem_convex (mem_univ (F w))
    (g := fun i y ↦ (y : E) - i) (fun i hi ↦ interior_subset (hρ i (subset_tsupport _ hi))) hV)⟩

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] {C : Set E}

/-- **The Schauder–Tychonoff fixed-point theorem**: let `C` be a nonempty convex subset of a
Hausdorff locally convex real topological vector space, and let `K ⊆ C` be compact. Then every
function `f` that is continuous on `C` and maps `C` into `K` has a fixed point in `C`. -/
theorem schauder_tychonoff {K : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) (hK : IsCompact K)
    (hKC : K ⊆ C) {f : E → E} (hf : ContinuousOn f C) (hfK : MapsTo f C K) :
    ∃ x ∈ C, IsFixedPt f x := by
  -- By approximate fixed points, some ultrafilter `u` on `C` satisfies `f x - x → 0`.
  obtain ⟨u, hu⟩ : ∃ u : Ultrafilter E, ↑u ≤ comap (fun x ↦ f x - x) (𝓝 0) ⊓ 𝓟 C :=
    exists_ultrafilter_iff.2 <| ((LocallyConvexSpace.convex_basis_zero ℝ E).comap
      _).inf_principal_neBot_iff.2 fun _ hV ↦ (exists_sub_mem_of_isCompact hC hne hK
        (hKC.trans subset_closure) hf hfK hV.2 hV.1).imp fun _ h ↦ ⟨h.2, h.1⟩
  rw [le_inf_iff, ← tendsto_iff_comap, le_principal_iff] at hu
  -- By compactness of `K`, `f` converges along `u` to some `z ∈ K`; hence so does the identity.
  obtain ⟨z, hz, hfz⟩ := hK.ultrafilter_le_nhds' (u.map f)
    (Ultrafilter.mem_map.2 (Ultrafilter.mem_coe.1 (mem_of_superset hu.2 hfK.subset_preimage)))
  replace hfz : Tendsto f u (𝓝 z) := by rwa [Tendsto, ← Ultrafilter.coe_map]
  have huz : Tendsto id u (𝓝[C] z) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [Function.id_def] using hfz.sub hu.1, eventually_mem_set.2 hu.2⟩
  exact ⟨z, hKC hz, tendsto_nhds_unique ((hf z (hKC hz)).tendsto.comp huz) hfz⟩

/-- **Schauder's fixed-point theorem**: a continuous self-map `f` of a nonempty closed convex set
`C` in a real Hausdorff locally convex space, whose image has compact closure, has a fixed point. -/
theorem schauderFixedPoint_closedConvex_continuousOn (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C) (hfC : MapsTo f C C)
    (hK : IsCompact (closure (f '' C))) : ∃ x ∈ C, IsFixedPt f x :=
  schauder_tychonoff hconv hne hK (closure_minimal (image_subset_iff.2 hfC) hC) hf
    ((mapsTo_image f C).mono_right subset_closure)

/-- **Schauder's fixed-point theorem**: a continuous self-map of a nonempty closed convex set `C`
in a real Hausdorff locally convex space, whose range has compact closure, has a fixed point. -/
theorem schauderFixedPoint_closedConvex (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) (f : C(C, C)) (hK : IsCompact (closure (range fun x ↦ (f x : E)))) :
    ∃ x, IsFixedPt f x := by
  classical
  -- Extend `f` to the ambient space by the identity off `C`.
  let g : E → E := fun x ↦ if hx : x ∈ C then f ⟨x, hx⟩ else x
  have hg : ∀ x : C, g x = f x := fun x ↦ by simp [g]
  have hgC : MapsTo g C C := fun x hx ↦ (hg ⟨x, hx⟩).symm ▸ (f ⟨x, hx⟩).property
  have hgc : ContinuousOn g C := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp f.continuous).congr fun x ↦ (hg x).symm
  have himage : g '' C = range fun x ↦ (f x : E) := by
    rw [image_eq_range]
    exact congrArg range (funext hg)
  obtain ⟨x, hx, hfx⟩ :=
    schauderFixedPoint_closedConvex_continuousOn hC hconv hne hgc hgC (himage ▸ hK)
  exact ⟨⟨x, hx⟩, Subtype.ext ((hg ⟨x, hx⟩).symm.trans hfx)⟩

/-- **Schauder's fixed-point theorem for compact convex sets**: every continuous self-map of a
nonempty compact convex subset of a real Hausdorff locally convex space has a fixed point. Unlike
`TauCeti.brouwerFixedPoint_compactConvex_finiteSpan`, the set need not lie in a
finite-dimensional subspace. -/
theorem schauderFixedPoint_compactConvex (hC : IsCompact C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) (f : C(C, C)) : ∃ x, IsFixedPt f x :=
  schauderFixedPoint_closedConvex hC.isClosed hconv hne f <| hC.of_isClosed_subset
    isClosed_closure (closure_minimal (range_subset_iff.2 fun x ↦ (f x).property) hC.isClosed)

end LocallyConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- **Convex-combination fixed points**: let `g` map a nonempty closed convex set `C`
continuously into a compact set `S`, and let `f i` be finitely many continuous maps such that each
point of `S` is sent into the interior of `C` by some `f i`. Then some `x ∈ C` is a convex
combination of the points `f i (g x)`. This is the fixed-point step of Lomonosov's lemma. -/
theorem exists_sum_smul_apply_apply_eq_self {ι : Type*} [Fintype ι] (hC : IsClosed C)
    (hconv : Convex ℝ C) (hne : C.Nonempty) {f : ι → E → E} (hf : ∀ i, Continuous (f i))
    {g : E → E} (hg : ContinuousOn g C) {S : Set E} (hS : IsCompact S) (hgS : MapsTo g C S)
    (hcover : S ⊆ ⋃ i, f i ⁻¹' interior C) :
    ∃ x ∈ C, ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ ∑ i, c i • f i (g x) = x := by
  -- A partition of unity `w` on `S` subordinate to the cover averages the `f i` into a
  -- continuous self-map `Ψ` of `C`.
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate hS.isClosed
    (fun i ↦ f i ⁻¹' interior C) (fun i ↦ isOpen_interior.preimage (hf i)) hcover
  set Ψ : E → E := fun x ↦ ∑ᶠ i, w i (g x) • f i (g x)
  have hΨc : ContinuousOn Ψ C :=
    (w.continuous_finsum_smul fun i _ _ ↦ (hf i).continuousAt).comp_continuousOn hg
  have hΨC : MapsTo Ψ C C := fun x hx ↦
    w.finsum_smul_mem_convex (hgS hx) (fun i hi ↦ interior_subset (hw i (subset_tsupport _ hi)))
      hconv
  -- The image of `Ψ` lies in the compact image of `[0, 1]^ι × S` under `F`.
  set F : (ι → ℝ) × E → E := fun p ↦ ∑ i, p.1 i • f i p.2
  have hΨK : IsCompact (closure (Ψ '' C)) := by
    have hcpt : IsCompact (F '' (univ.pi (fun _ : ι ↦ Icc (0 : ℝ) 1) ×ˢ S)) :=
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod hS).image (by fun_prop)
    refine hcpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcpt.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(fun i ↦ w i (g x), g x), ⟨fun i _ ↦ ⟨w.nonneg i _, w.le_one i _⟩, hgS hx⟩,
      (finsum_eq_sum_of_fintype _).symm⟩
  obtain ⟨x, hxC, hfix⟩ := schauderFixedPoint_closedConvex_continuousOn hC hconv hne hΨc hΨC hΨK
  refine ⟨x, hxC, fun i ↦ w i (g x), fun i ↦ w.nonneg i _, ?_, ?_⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact w.sum_eq_one (hgS hxC)
  · rw [← finsum_eq_sum_of_fintype]
    exact hfix

/-- **The Leray–Schauder fixed-point theorem** on a ball: let `T` be continuous on the closed
ball of radius `R > 0` about the origin, with image of compact closure. If no `u` with
`‖u‖ = R` solves `u = θ • T u` for `0 < θ < 1`, then `T` has a fixed point in the ball. -/
theorem leraySchauderFixedPoint_closedBall {R : ℝ} (hR : 0 < R) {T : E → E}
    (hT : ContinuousOn T (closedBall 0 R)) (hK : IsCompact (closure (T '' closedBall 0 R)))
    (hbd : ∀ u, ‖u‖ = R → ∀ θ ∈ Ioo (0 : ℝ) 1, u ≠ θ • T u) :
    ∃ u ∈ closedBall 0 R, IsFixedPt T u := by
  -- Apply Schauder's theorem to `T` followed by the radial retraction onto the ball.
  have hr : Continuous (radialRetraction (E := E) R) :=
    (lipschitzWith_radialRetraction hR.le).continuous
  have hK' : IsCompact (closure ((radialRetraction R ∘ T) '' closedBall 0 R)) := by
    refine (hK.image hr).of_isClosed_subset isClosed_closure (closure_minimal ?_
      (hK.image hr).isClosed)
    rw [image_comp]
    exact image_mono subset_closure
  obtain ⟨v, hv, hfix⟩ := schauderFixedPoint_closedConvex_continuousOn isClosed_closedBall
    (convex_closedBall 0 R) (nonempty_closedBall.2 hR.le) (hr.comp_continuousOn hT)
    (fun x _ ↦ mapsTo_radialRetraction hR.le (mem_univ (T x))) hK'
  have hRv : radialRetraction R (T v) = v := hfix.eq
  refine ⟨v, hv, ?_⟩
  by_cases hTv : ‖T v‖ ≤ R
  · rwa [radialRetraction_of_norm_le hTv] at hRv
  -- Otherwise `v` is the retraction of `T v` to the sphere, which the boundary condition excludes.
  replace hTv := not_le.1 hTv
  have hpos : 0 < ‖T v‖ := hR.trans hTv
  have hv' : v = (R / ‖T v‖) • T v := by
    rw [radialRetraction_def, min_eq_right ((div_le_one hpos).2 hTv.le)] at hRv
    exact hRv.symm
  have hnorm : ‖v‖ = R := by
    rw [← hRv, norm_radialRetraction hR.le, min_eq_right hTv.le]
  exact absurd hv' (hbd v hnorm _ ⟨div_pos hR hpos, (div_lt_one hpos).2 hTv⟩)

/-- **Schaefer's fixed-point theorem**: a compact map `T` of a real normed space (continuous,
sending bounded sets to sets with compact closure; `TauCeti.IsCompactMap`) has a fixed point,
provided the solutions `u` of `u = θ • T u` with `0 < θ < 1` form a bounded set. The classical
a priori bound over `0 ≤ θ ≤ 1` implies this hypothesis. -/
theorem schaeferFixedPoint {T : E → E} (hT : IsCompactMap T)
    (hbd : Bornology.IsBounded {u | ∃ θ ∈ Ioo (0 : ℝ) 1, u = θ • T u}) :
    ∃ u, IsFixedPt T u := by
  obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall 0
  set R := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  obtain ⟨u, -, hu⟩ := leraySchauderFixedPoint_closedBall hR hT.continuous.continuousOn
    (hT.isCompact_closure_image isBounded_closedBall) fun u hu θ hθ hθu ↦ by
      have : ‖u‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hR₀ ⟨θ, hθ, hθu⟩)
      linarith [le_max_left R₀ 0]
  exact ⟨u, hu⟩

/-- **Compactness of the deformed fixed points**: let `T` be a continuous map of a real normed
space with relatively compact range. For every compact set `s` of parameters, the solutions `u`
of `u = θ • T u` with `θ ∈ s` form a compact set. For `s = Icc 0 1` this gives the a priori bound
of Schaefer's theorem (`TauCeti.schaeferFixedPoint`). -/
theorem isCompact_setOf_eq_smul {T : E → E} (hT : Continuous T)
    (hK : IsCompact (closure (range T))) {s : Set ℝ} (hs : IsCompact s) :
    IsCompact {u | ∃ θ ∈ s, u = θ • T u} := by
  -- The pairs `(θ, u)` form a closed subset of a compact set, since `u = θ • T u` lies in the
  -- image of `s ×ˢ closure (range T)` under scalar multiplication.
  have hP : IsCompact {p : ℝ × E | p.1 ∈ s ∧ p.2 = p.1 • T p.2} := by
    refine (hs.prod ((hs.prod hK).image continuous_smul)).of_isClosed_subset
      ((hs.isClosed.preimage continuous_fst).inter
        (isClosed_eq continuous_snd (continuous_fst.smul (hT.comp continuous_snd)))) ?_
    rintro ⟨θ, u⟩ ⟨hθ, hu⟩
    exact ⟨hθ, (θ, T u), ⟨hθ, subset_closure (mem_range_self u)⟩, hu.symm⟩
  convert hP.image continuous_snd using 1
  ext u
  constructor
  · rintro ⟨θ, hθ, hu⟩
    exact ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩
  · rintro ⟨⟨θ, w⟩, ⟨hθ, hw⟩, rfl⟩
    exact ⟨θ, hθ, hw⟩

end TauCeti
