/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Geometry.Manifold.Instances.Icc.Boundary
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
import TauCeti.Geometry.Manifold.Topology

/-!
# Circle-valued maps vanishing near a connected set form a contractible space

Let `M` be a compact, simply connected manifold, possibly with boundary or corners, and let `s` be
a nonempty connected subset of `M`. This file shows that the `C^n` maps `g : M → AddCircle T`,
`n ≤ ∞`, which vanish on a neighbourhood of `s` form a contractible space for the weak Whitney
topology (`ContMDiffMap.contractibleSpace_nhdsZeroAddSubgroup_addCircle`). These maps form an
additive subgroup of the group of `C^n` maps into the circle
(`ContMDiffMap.nhdsZeroAddSubgroup`), defined for any additive Lie group as target.

For `M` the square `[0, 1]²` and `s` its boundary, these maps are the angle functions `g` of the
unit vector fields `v = (cos (2π g / T), sin (2π g / T))` on the square equal to `∂ₓ` near the
boundary. In Smale's proof that the diffeomorphisms of the square equal to the identity near the
boundary form a contractible space, the space of such unit vector fields is the base of the map
sending a diffeomorphism `f` to the normalized field `f_* ∂ₓ / |f_* ∂ₓ|`, whose fibre over `∂ₓ`
consists of the diffeomorphisms preserving the horizontal lines; its contractibility is the
statement proved here, read through the angle functions.

**The contraction.** Fix `x₀ ∈ s`. Since `M` is simply connected and the projection
`ℝ → AddCircle T` is a covering map and a local diffeomorphism, every `C^n` map `g` vanishing near
`s` has a unique continuous real lift `G` with `G x₀ = 0`, and `G` is `C^n`
(`IsCoveringMap.exists_contMDiff_lift`). On the connected component at `x₀` of
the interior of `{g = 0}`, which contains `s` because `s` is connected, `G` is a continuous lift of
`0` vanishing at `x₀`, hence vanishes; so `G` vanishes near `s` too. The contraction is

`(t, g) ↦ [(1 - t) G]`,

which is `g` at `t = 0`, `0` at `t = 1`, and vanishes near `s` at all times.

**Continuity.** Everything is a composition of continuous operations of the weak Whitney topology
(pairing, postcomposition with a fixed smooth map, constant maps, addition) once the lift `g ↦ G`
is known to be continuous. Near `g₀`, a map `g` is uniformly close to `g₀` because `M` is compact,
so `g - g₀` takes values in a small ball around `0 : AddCircle T`. There a fixed smooth real
function `σ` on the circle is a section of the projection
(`AddCircle.exists_contMDiff_coe_eq_of_norm_lt`), and

`G = G₀ + σ ∘ (g - g₀) - σ 0`,

by uniqueness of lifts, which is continuous in `g`. The section `σ` is `C^∞` but not analytic: an
analytic function on the circle which is a section near `0` would, by analytic continuation, be a
section on the whole circle, which does not exist. This is why the argument assumes `n ≤ ∞`.

Both hypotheses on `s` are needed. For `s` empty all maps are allowed, and their space is homotopy
equivalent to the circle. For `s` two distinct points `a` and `b` of the square, the difference
`G b - G a ∈ T ℤ` of the lifts is locally constant in `g` and takes every value in `T ℤ`, so the
space is disconnected. Simple connectivity of `M` is needed as well: on `M = AddCircle T` with `s`
a point, the degree of a map is locally constant and takes every integer value.

## Main declarations

* `ContMDiffMap.nhdsZeroAddSubgroup`: the `C^n` maps into an additive Lie group vanishing on a
  neighbourhood of a set.
* `ContMDiffMap.contractibleSpace_nhdsZeroAddSubgroup_addCircle`: the `C^n` circle-valued maps
  vanishing near a nonempty connected subset of a compact simply connected manifold form a
  contractible space.
* `ContMDiffMap.contractibleSpace_nhdsZeroAddSubgroup_boundary_Icc_prod`: the `C^n` circle-valued
  maps on a rectangle vanishing near its boundary form a contractible space.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626, proof of
  Theorem B.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Proposition 1.33 (lifting
  criterion) and Proposition 1.34 (uniqueness of lifts).
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

section Subgroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {G : Type*} [AddGroup G] [TopologicalSpace G] [ChartedSpace H' G] {n : ℕ∞ω} [LieAddGroup I' n G]

/-- The `C^n` maps into an additive Lie group `G` which vanish on a neighbourhood of `s`. For the
circle as target, the square as source and its boundary as `s`, these are the angle functions of
the unit vector fields on the square equal to `∂ₓ` near the boundary. -/
def nhdsZeroAddSubgroup (s : Set M) : AddSubgroup C^n⟮I, M; I', G⟯ where
  carrier := {f | ∀ᶠ x in 𝓝ˢ s, f x = 0}
  zero_mem' := by
    simp only [mem_ofPred_eq]
    exact Eventually.of_forall fun _ ↦ rfl
  add_mem' {f g} hf hg := by
    simp only [mem_ofPred_eq] at hf hg ⊢
    filter_upwards [hf, hg] with x hfx hgx
    simp [hfx, hgx]
  neg_mem' {f} hf := by
    simp only [mem_ofPred_eq] at hf ⊢
    filter_upwards [hf] with x hfx
    simp [hfx]

/-- A map lies in `nhdsZeroAddSubgroup s` when it vanishes on a neighbourhood of `s`. -/
@[simp]
theorem mem_nhdsZeroAddSubgroup_iff {s : Set M} {f : C^n⟮I, M; I', G⟯} :
    f ∈ nhdsZeroAddSubgroup s ↔ ∀ᶠ x in 𝓝ˢ s, f x = 0 := by
  simp only [nhdsZeroAddSubgroup]
  rfl

/-- Vanishing near a larger set gives a smaller subgroup. -/
theorem nhdsZeroAddSubgroup_antitone {s t : Set M} (hst : s ⊆ t) :
    nhdsZeroAddSubgroup (I := I) (I' := I') (G := G) (n := n) t ≤ nhdsZeroAddSubgroup s :=
  fun _ hf ↦ mem_nhdsZeroAddSubgroup_iff.2
    ((mem_nhdsZeroAddSubgroup_iff.1 hf).filter_mono (nhdsSet_mono hst))

/-- Every map vanishes near the empty set. -/
@[simp]
theorem nhdsZeroAddSubgroup_empty :
    nhdsZeroAddSubgroup (I := I) (I' := I') (G := G) (n := n) (∅ : Set M) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ by simp

end Subgroup

end ContMDiffMap

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {T : ℝ} [Fact (0 < T)] {s : Set M} {x₀ : M}

/-- Every map vanishing near `s` has a `C^n` real lift vanishing at a point `x₀ ∈ s`, chosen for
all maps at once. -/
private theorem exists_angleLift [SimplyConnectedSpace M] (hx₀ : x₀ ∈ s) :
    ∃ L : nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s →
        C^n⟮I, M; 𝓘(ℝ), ℝ⟯,
      (∀ g x, (L g x : AddCircle T) = (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) x) ∧ ∀ g, L g x₀ = 0 := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have h (g : nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s) :
      ∃ G : C^n⟮I, M; 𝓘(ℝ), ℝ⟯,
        (∀ x, (G x : AddCircle T) = (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) x) ∧ G x₀ = 0 := by
    have h0 : ((0 : ℝ) : AddCircle T) = (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) x₀ := by
      rw [(mem_nhdsZeroAddSubgroup_iff.1 g.property).self_of_nhdsSet x₀ hx₀, AddCircle.coe_zero]
    obtain ⟨G, hG, hGg, hG₀⟩ := (AddCircle.isCoveringMap_coe T).exists_contMDiff_lift
      (AddCircle.isLocalDiffeomorph_coe T n) (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯).contMDiff x₀ h0
    exact ⟨⟨G, hG⟩, congrFun hGg, hG₀⟩
  choose L hL using h
  exact ⟨L, fun g ↦ (hL g).1, fun g ↦ (hL g).2⟩

variable {L : nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s →
    C^n⟮I, M; 𝓘(ℝ), ℝ⟯}

/-- Uniqueness of the normalized lift among continuous lifts vanishing at `x₀`. -/
private theorem eq_angleLift [PreconnectedSpace M]
    (hL : ∀ g x, (L g x : AddCircle T) = (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) x)
    (hL₀ : ∀ g, L g x₀ = 0)
    (g : nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s)
    {F : M → ℝ} (hF : Continuous F)
    (hFg : ∀ x, (F x : AddCircle T) = (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) x) (hF₀ : F x₀ = 0) :
    F = L g := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  refine (AddCircle.isCoveringMap_coe T).eq_of_comp_eq hF ((L g).contMDiff.continuous)
    (funext fun x ↦ ?_) x₀ (by rw [hF₀, hL₀])
  simp only [Function.comp_apply, hFg, hL]

/-- The normalized lift vanishes near `s`, because `s` is connected. -/
private theorem angleLift_eventually_eq_zero
    (hL : ∀ g x, (L g x : AddCircle T) = (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) x)
    (hL₀ : ∀ g, L g x₀ = 0) (hs : IsPreconnected s) (hx₀ : x₀ ∈ s)
    (g : nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s) :
    ∀ᶠ x in 𝓝ˢ s, L g x = 0 := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  -- Work on the connected component at `x₀` of the interior of the zero set of `g`.
  set U := interior {x | (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) x = 0}
  have hsU : s ⊆ U := subset_interior_iff_mem_nhdsSet.2 (mem_nhdsZeroAddSubgroup_iff.1 g.property)
  have hsC : s ⊆ connectedComponentIn U x₀ := hs.subset_connectedComponentIn hx₀ hsU
  refine mem_of_superset ((isOpen_interior.connectedComponentIn).mem_nhdsSet.2 hsC) fun x hx ↦ ?_
  -- On that component both the lift and `0` lift the zero map, and they agree at `x₀`.
  refine (AddCircle.isCoveringMap_coe T).eqOn_of_comp_eqOn isPreconnected_connectedComponentIn
    ((L g).contMDiff.continuous).continuousOn continuousOn_const (fun y hy ↦ ?_)
    (mem_connectedComponentIn (hsU hx₀)) (hL₀ g) hx
  simp only [Function.comp_apply, hL, AddCircle.coe_zero]
  exact interior_subset (connectedComponentIn_subset _ _ hy)

variable [LocallyCompactSpace E] [IsManifold I n M] [CompactSpace M]

/-- The normalized lift depends continuously on the map, for `n ≤ ∞`. Near `g₀` it is
`G₀ + σ ∘ (g - g₀) - σ 0` for a smooth local section `σ` of the projection `ℝ → AddCircle T`. -/
private theorem continuous_angleLift [PreconnectedSpace M]
    (hL : ∀ g x, (L g x : AddCircle T) = (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) x)
    (hL₀ : ∀ g, L g x₀ = 0) (hn : n ≤ ∞) (hx₀ : x₀ ∈ s) :
    Continuous L := by
  obtain ⟨σ, hσ, δ, hδ, hσδ⟩ := AddCircle.exists_contMDiff_coe_eq_of_norm_lt (T := T)
  let σn : C^n⟮𝓘(ℝ), AddCircle T; 𝓘(ℝ), ℝ⟯ := ⟨σ, hσ.of_le hn⟩
  let sub : C^n⟮𝓘(ℝ).prod 𝓘(ℝ), AddCircle T × AddCircle T; 𝓘(ℝ), AddCircle T⟯ :=
    ⟨fun p ↦ p.1 - p.2, contMDiff_fst.sub contMDiff_snd⟩
  have hσ0 : (σ 0 : AddCircle T) = 0 := hσδ 0 (by simpa using hδ)
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  set f₀ : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ := (g₀ : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯)
  have hf₀ : f₀ x₀ = 0 := (mem_nhdsZeroAddSubgroup_iff.1 g₀.property).self_of_nhdsSet x₀ hx₀
  -- Near `g₀` the lift is `G₀ + σ ∘ (g - g₀) - σ 0`, a continuous expression in `g`.
  let F : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ → C^n⟮I, M; 𝓘(ℝ), ℝ⟯ := fun f ↦
    L g₀ + σn.comp (sub.comp (f.prodMk f₀)) - const (σ 0)
  have hFapply (f : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) (x : M) :
      F f x = L g₀ x + σ (f x - f₀ x) - σ 0 :=
    rfl
  have hF : Continuous F :=
    (continuous_const.add ((continuous_postcomp_manifoldWeakWhitney σn).comp
      ((continuous_postcomp_manifoldWeakWhitney sub).comp
        (continuous_prodMk_manifoldWeakWhitney.comp
          (continuous_id.prodMk continuous_const))))).sub continuous_const
  have hnear : ∀ᶠ f in 𝓝 f₀, ∀ x ∈ (univ : Set M), dist (f x) (f₀ x) < δ :=
    eventually_forall_dist_lt f₀ isCompact_univ continuous_const fun _ _ ↦ hδ
  refine (hF.continuousAt.comp continuous_subtypeVal.continuousAt).congr ?_
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds hnear] with g hg
  refine (DFunLike.coe_injective
    (eq_angleLift hL hL₀ g (F g).contMDiff.continuous (fun x ↦ ?_) ?_))
  · have hx := hσδ _ (by simpa [dist_eq_norm] using hg x (mem_univ x))
    rw [Function.comp_apply, hFapply, AddCircle.coe_sub, AddCircle.coe_add, hL, hx, hσ0,
      sub_zero, add_sub_cancel]
  · have hg₀ : (g : C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯) x₀ = 0 :=
      (mem_nhdsZeroAddSubgroup_iff.1 g.property).self_of_nhdsSet x₀ hx₀
    rw [Function.comp_apply, hFapply, hL₀, hg₀, hf₀, sub_zero, zero_add, sub_self]

/-- **Circle-valued maps vanishing near a connected set form a contractible space.** Let `M` be a
compact, simply connected manifold, possibly with boundary or corners, and `s` a nonempty
connected subset of `M`. For `n ≤ ∞`, the `C^n` maps `M → AddCircle T` which vanish on a
neighbourhood of `s` form a contractible space for the weak Whitney topology. For the square and
its boundary, these maps are the angle functions of the unit vector fields on the square equal to
`∂ₓ` near the boundary, the base of the fibration in Smale's proof that the diffeomorphisms of the
square equal to the identity near the boundary form a contractible space. -/
theorem contractibleSpace_nhdsZeroAddSubgroup_addCircle [SimplyConnectedSpace M] (hn : n ≤ ∞)
    (hs : IsConnected s) :
    ContractibleSpace
      (nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s) := by
  obtain ⟨x₀, hx₀⟩ := hs.nonempty
  obtain ⟨L, hL, hL₀⟩ := exists_angleLift (I := I) (T := T) (n := n) hx₀
  let q : C^n⟮𝓘(ℝ).prod 𝓘(ℝ), ℝ × ℝ; 𝓘(ℝ), AddCircle T⟯ :=
    ⟨fun p ↦ (((1 - p.1) * p.2 : ℝ) : AddCircle T),
      (AddCircle.contMDiff_coe T n).comp ((contMDiff_const.sub contMDiff_fst).mul contMDiff_snd)⟩
  -- The contraction `(t, g) ↦ [(1 - t) G]` for the normalized lift `G` of `g`.
  let K : unitInterval × nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s →
      C^n⟮I, M; 𝓘(ℝ), AddCircle T⟯ := fun p ↦
    q.comp ((const (p.1 : ℝ)).prodMk (L p.2))
  have hKapply (p) (x : M) : K p x = (((1 - p.1) * L p.2 x : ℝ) : AddCircle T) :=
    rfl
  have hKs (p) : K p ∈ nhdsZeroAddSubgroup (I := I) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := n) s :=
    mem_nhdsZeroAddSubgroup_iff.2 <|
      (angleLift_eventually_eq_zero hL hL₀ hs.isPreconnected hx₀ p.2).mono fun x hx ↦ by
        rw [hKapply, hx, mul_zero, AddCircle.coe_zero]
  have hK : Continuous K :=
    (continuous_postcomp_manifoldWeakWhitney q).comp
      (continuous_prodMk_manifoldWeakWhitney.comp
        ((continuous_const_manifoldWeakWhitney.comp
          (continuous_subtypeVal.comp continuous_fst)).prodMk
          ((continuous_angleLift hL hL₀ hn hx₀).comp continuous_snd)))
  refine (contractible_iff_id_nullhomotopic _).2 ⟨0, ⟨
    { toFun := fun p ↦ ⟨K p, hKs p⟩
      continuous_toFun := hK.subtype_mk hKs
      map_zero_left := fun g ↦ Subtype.ext <| ContMDiffMap.ext fun x ↦ by
        rw [hKapply]
        simp [hL]
      map_one_left := fun g ↦ Subtype.ext <| ContMDiffMap.ext fun x ↦ by
        rw [hKapply]
        simp }⟩⟩

/-- **Angle functions on a rectangle vanishing near its boundary.** For `n ≤ ∞`, the `C^n` maps
`[a, b] × [c, d] → AddCircle T` which vanish on a neighbourhood of the boundary of the rectangle
form a contractible space for the weak Whitney topology. These are the angle functions of the unit
vector fields on the rectangle equal to `∂ₓ` near its boundary. -/
theorem contractibleSpace_nhdsZeroAddSubgroup_boundary_Icc_prod {a b c d : ℝ} [Fact (a < b)]
    [Fact (c < d)] (hn : n ≤ ∞) :
    ContractibleSpace (nhdsZeroAddSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (I' := 𝓘(ℝ))
      (G := AddCircle T) (n := n) (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d))) := by
  have : ContractibleSpace (Icc a b) :=
    (convex_Icc a b).contractibleSpace (nonempty_Icc.2 (Fact.out : a < b).le)
  have : ContractibleSpace (Icc c d) :=
    (convex_Icc c d).contractibleSpace (nonempty_Icc.2 (Fact.out : c < d).le)
  exact contractibleSpace_nhdsZeroAddSubgroup_addCircle hn TauCeti.isConnected_boundary_Icc_prod

end ContMDiffMap
