/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Topology

/-!
# Extreme points maximizing a continuous linear functional, and Milman's converse

In a Hausdorff locally convex real space, a continuous linear functional `l` attains its maximum
on a nonempty compact set `s` at an extreme point of `s`
(`IsCompact.exists_mem_extremePoints_isMaxOn`), and likewise its minimum
(`IsCompact.exists_mem_extremePoints_isMinOn`). The maximizers of `l` form a compact exposed
subset of `s`, which has an extreme point by the Krein–Milman lemma
(`IsCompact.extremePoints_nonempty`), and extreme points of an extreme subset are extreme points
of `s`.

For a polytope this says that a linear functional is minimized at a vertex. This is what makes the
normal cones at the vertices of a polytope cover the whole space.

Milman's converse to the Krein–Milman theorem
(`TauCeti.extremePoints_closure_convexHull_subset_closure`): if the closed convex hull of a set `F`
is compact, every extreme point of it lies in the closure of `F`. Mathlib's
`closure_convexHull_extremePoints` says that a compact convex set is the closed convex hull of its
extreme points; the converse says that the closure of the extreme points is the smallest closed set
whose closed convex hull is the given set. In representation theory it shows that an extreme point
of a compact convex set of positive-definite functions, approximated by convex combinations of a
family of such functions, is approximated by single members of the family.

An upper semicontinuous function on a compact convex set has continuous affine majorants whose
values at a given extreme point are arbitrarily close to that of the function
(`IsCompact.exists_affine_ge_of_mem_extremePoints`). At a point that is not extreme this fails for
every strictly convex function.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 32 (maxima of
  convex functions at extreme points, in finite dimension).
* R. R. Phelps, *Lectures on Choquet's Theorem*, second edition, Lecture Notes in Mathematics 1757,
  Springer, 2001, Proposition 1.5 (Milman's converse).
* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press,
  2008, proof of Proposition F.1.4.
-/

public section

open Set
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {s : Set E}

/-- A continuous linear functional attains its maximum on a nonempty compact set at an extreme
point of the set. -/
theorem IsCompact.exists_mem_extremePoints_isMaxOn (hs : IsCompact s) (hne : s.Nonempty)
    (l : StrongDual ℝ E) : ∃ x ∈ s.extremePoints ℝ, IsMaxOn l s x := by
  obtain ⟨x₀, hx₀, hmax⟩ := hs.exists_isMaxOn hne l.continuous.continuousOn
  -- The maximizers of `l` form a nonempty compact exposed subset of `s`.
  have hexp : IsExposed ℝ s (l.toExposed s) := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨x, hx⟩ := (hexp.isCompact hs).extremePoints_nonempty ⟨x₀, hx₀, fun w hw ↦ hmax hw⟩
  exact ⟨x, hexp.isExtreme.extremePoints_subset_extremePoints hx,
    fun w hw ↦ (extremePoints_subset hx).2 w hw⟩

/-- A continuous linear functional attains its minimum on a nonempty compact set at an extreme
point of the set. -/
theorem IsCompact.exists_mem_extremePoints_isMinOn (hs : IsCompact s) (hne : s.Nonempty)
    (l : StrongDual ℝ E) : ∃ x ∈ s.extremePoints ℝ, IsMinOn l s x := by
  obtain ⟨x, hx, hmax⟩ := hs.exists_mem_extremePoints_isMaxOn hne (-l)
  exact ⟨x, hx, fun w hw ↦ by simpa using hmax hw⟩

namespace TauCeti

/-- **Milman's converse to the Krein–Milman theorem**: in a Hausdorff locally convex real space, if
the closed convex hull of a set `F` is compact, then every extreme point of that closed convex hull
lies in the closure of `F`.

Compactness cannot be dropped: in `ℓ²` the closed convex hull of the standard basis vectors
contains `0` as an extreme point, but `0` is not in the closure of the basis vectors. -/
theorem extremePoints_closure_convexHull_subset_closure {F : Set E}
    (hF : IsCompact (closure (convexHull ℝ F))) :
    (closure (convexHull ℝ F)).extremePoints ℝ ⊆ closure F := by
  set C := closure (convexHull ℝ F)
  set K := closure F
  have hCconv : Convex ℝ C := (convex_convexHull ℝ F).closure
  have hKC : K ⊆ C := closure_mono (subset_convexHull ℝ F)
  intro x hx
  by_contra hxK
  -- A closed convex neighbourhood `U` of `0` with `x ∉ K + U`.
  have hW : {u : E | x - u ∉ K} ∈ 𝓝 (0 : E) :=
    (isClosed_closure.isOpen_compl.preimage (by fun_prop)).mem_nhds (by simpa using hxK)
  obtain ⟨V, hV, hVclosed, hVW⟩ := exists_mem_nhds_isClosed_subset hW
  obtain ⟨U₀, ⟨hU₀, hU₀conv⟩, hU₀V⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.1 hV
  set U := closure U₀
  have hUW : U ⊆ {u : E | x - u ∉ K} := (closure_minimal hU₀V hVclosed).trans hVW
  -- Cover `K` by finitely many translates `y + U` with `y ∈ K`.
  set T : E → Set E := fun y ↦ (fun z ↦ z - y) ⁻¹' U
  have hTnhds : ∀ y, T y ∈ 𝓝 y := fun y ↦
    (continuous_sub_right y).continuousAt.preimage_mem_nhds (by
      simpa using Filter.mem_of_superset hU₀ subset_closure)
  have hTclosed : ∀ y, IsClosed (T y) := fun y ↦ isClosed_closure.preimage (by fun_prop)
  have hTconv : ∀ y, Convex ℝ (T y) := fun y ↦ by
    simpa only [T, sub_eq_add_neg] using hU₀conv.closure.translate_preimage_left (-y)
  obtain ⟨t, htK, hKt⟩ := (hF.of_isClosed_subset isClosed_closure hKC).elim_nhds_subcover T
    fun y _ ↦ hTnhds y
  -- The closed convex hulls of the pieces `K ∩ (y + U)` are compact convex subsets of `C`.
  set D : E → Set E := fun y ↦ closure (convexHull ℝ (K ∩ T y))
  have hDC : ∀ y, D y ⊆ C := fun y ↦ closure_minimal
    (convexHull_min (inter_subset_left.trans hKC) hCconv) isClosed_closure
  have hDT : ∀ y, D y ⊆ T y := fun y ↦
    closure_minimal (convexHull_min inter_subset_right (hTconv y)) (hTclosed y)
  have hDconv : ∀ y, Convex ℝ (D y) := fun y ↦ (convex_convexHull ℝ _).closure
  -- The convex hull of their union is compact, hence closed, so it is all of `C`.
  have hcomp : IsCompact (convexHull ℝ (⋃ y ∈ t, D y)) :=
    t.isCompact_convexHull_biUnion fun y _ ↦ by
      rw [(hDconv y).convexHull_eq]
      exact hF.of_isClosed_subset isClosed_closure (hDC y)
  have hFD : F ⊆ convexHull ℝ (⋃ y ∈ t, D y) := fun f hf ↦ by
    obtain ⟨y, hy, hfy⟩ := mem_iUnion₂.1 (hKt (subset_closure hf))
    exact subset_convexHull ℝ _ (mem_iUnion₂.2
      ⟨y, hy, subset_closure (subset_convexHull ℝ _ ⟨subset_closure hf, hfy⟩)⟩)
  have hxD : x ∈ convexHull ℝ (⋃ y ∈ t, D y) :=
    closure_minimal (convexHull_min hFD (convex_convexHull ℝ _)) hcomp.isClosed hx.1
  have hDC' : convexHull ℝ (⋃ y ∈ t, D y) ⊆ C :=
    convexHull_min (iUnion₂_subset fun y _ ↦ hDC y) hCconv
  -- An extreme point of the convex hull of the union lies in one of the pieces.
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hDC' ⟨hxD, hx⟩))
  exact hUW (hDT y hxy) (by simpa using htK y hy)

omit [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] in
/-- If `x` is an extreme point of `s` and `(x, r)` is the highest point over `x` of a set `C` lying
over `s`, then `(x, r)` is an extreme point of `C`. -/
private theorem mk_mem_extremePoints_of_forall_le {C : Set (E × ℝ)} {x : E} {r : ℝ}
    (hx : x ∈ s.extremePoints ℝ) (hCs : ∀ p ∈ C, p.1 ∈ s)
    (hr : (x, r) ∈ C) (hmax : ∀ t, (x, t) ∈ C → t ≤ r) : (x, r) ∈ C.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨hr, ?_⟩
  rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ ⟨a, b, ha, hb, hab, h⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul] at h
  obtain ⟨rfl, rfl⟩ := (mem_extremePoints.1 hx).2 y₁ (hCs _ h₁) y₂ (hCs _ h₂)
    ⟨a, b, ha, hb, hab, h.1⟩
  have h₁' := hmax r₁ h₁
  have h₂' := hmax r₂ h₂
  obtain rfl : r₁ = r := by
    refine le_antisymm h₁' ?_
    obtain rfl : b = 1 - a := by linarith
    nlinarith
  rfl

omit [T2Space E] in
/-- If `(x, a)` lies above a point `(x, b)` of `G` but not in the closed convex hull of `G`, then
some continuous affine function with value `a` at `x` lies above `G`. -/
private theorem exists_forall_snd_le_of_notMem_closure_convexHull {G : Set (E × ℝ)} {x : E}
    {a b : ℝ} (hb : (x, b) ∈ G) (hba : b < a) (ha : (x, a) ∉ closure (convexHull ℝ G)) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ p ∈ G, p.2 ≤ l p.1 + c) ∧ l x + c = a := by
  obtain ⟨L, u, hLG, hLa⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ G).closure isClosed_closure ha
  replace hLG (p : E × ℝ) (hp : p ∈ G) : L p < L (x, a) :=
    (hLG p (subset_closure (subset_convexHull ℝ G hp))).trans hLa
  set m : ℝ := L (0, 1)
  have hL (y : E) (t : ℝ) : L (y, t) = L (y, 0) + t * m := by
    rw [show (y, t) = (y, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul]
  -- The separating hyperplane is not vertical.
  have hm : 0 < m := by
    have h := hLG _ hb
    rw [hL x b, hL x a] at h
    nlinarith
  refine ⟨-(m⁻¹ • L.comp (.inl ℝ E ℝ)), a + m⁻¹ * L (x, 0), fun ⟨y, t⟩ hp ↦ ?_, by simp⟩
  have h := hLG _ hp
  rw [hL y t, hL x a] at h
  have key : t ≤ m⁻¹ * (L (x, 0) + a * m - L (y, 0)) := by
    rw [le_inv_mul_iff₀ hm]
    linarith
  have hexp : m⁻¹ * (L (x, 0) + a * m - L (y, 0)) = -(m⁻¹ * L (y, 0)) + (a + m⁻¹ * L (x, 0)) := by
    field_simp
    ring
  simpa [hexp] using key

/-- **Affine majorants at an extreme point.** Let `f` be an upper semicontinuous function on a
compact convex set `s` and `x` an extreme point of `s`. For every `a > f x` there is a continuous
affine function `l + c` with `f ≤ l + c` on `s` and `l x + c = a`. In other words the upper envelope
of `f`, the infimum of its continuous affine majorants, agrees with `f` at the extreme points of
`s`. -/
theorem _root_.IsCompact.exists_affine_ge_of_mem_extremePoints (hs : IsCompact s)
    (hsc : Convex ℝ s) {f : E → ℝ} (hf : UpperSemicontinuousOn f s) {x : E}
    (hx : x ∈ s.extremePoints ℝ) {a : ℝ} (ha : f x < a) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ y ∈ s, f y ≤ l y + c) ∧ l x + c = a := by
  have hxs : x ∈ s := hx.1
  obtain ⟨z, -, hz⟩ := hf.exists_isMaxOn ⟨x, hxs⟩ hs
  -- `G` is the part of the hypograph of `max f (f x)` above the height `f x`. It is compact.
  set G : Set (E × ℝ) := {p | p.1 ∈ s ∧ f x ≤ p.2 ∧ (p.2 ≤ f p.1 ∨ p.2 ≤ f x)}
  have hGs : G ⊆ s ×ˢ Icc (f x) (f z) := by
    rintro ⟨y, r⟩ ⟨hy, hr, h⟩
    exact ⟨hy, hr, h.elim (fun h ↦ h.trans (hz hy)) (fun h ↦ h.trans (hz hxs))⟩
  have hcomp : IsCompact (s ×ˢ Icc (f x) (f z)) := hs.prod isCompact_Icc
  have hGclosed : IsClosed G := by
    have h₁ := (upperSemicontinuousOn_iff_isClosed_hypograph hs.isClosed).1 hf
    have h₂ : IsClosed (s ×ˢ Iic (f x)) := hs.isClosed.prod isClosed_Iic
    have h₃ : IsClosed {p : E × ℝ | f x ≤ p.2} := isClosed_le continuous_const continuous_snd
    convert (h₁.union h₂).inter h₃ using 1
    ext p
    simp only [G, mem_ofPred_eq, mem_inter_iff, mem_union, mem_prod, mem_Iic]
    tauto
  have hCs : closure (convexHull ℝ G) ⊆ s ×ˢ Icc (f x) (f z) :=
    closure_minimal (convexHull_min hGs (hsc.prod (convex_Icc _ _))) hcomp.isClosed
  have hC : IsCompact (closure (convexHull ℝ G)) := hcomp.of_isClosed_subset isClosed_closure hCs
  have hxG : (x, f x) ∈ G := ⟨hxs, le_rfl, Or.inr le_rfl⟩
  -- The highest point `(x, r)` of the closed convex hull over `x` is extreme, so it lies in `G`.
  obtain ⟨⟨x', r⟩, ⟨hrC, rfl⟩, hr⟩ := (hC.inter_right
    (isClosed_singleton.preimage continuous_fst : IsClosed {p : E × ℝ | p.1 = x})).exists_isMaxOn
      ⟨(x, f x), subset_closure (subset_convexHull ℝ G hxG), rfl⟩ continuousOn_snd
  have hrG : (x', r) ∈ G := by
    have h := extremePoints_closure_convexHull_subset_closure hC
      (mk_mem_extremePoints_of_forall_le hx (fun p hp ↦ (hCs hp).1) hrC fun t ht ↦ hr ⟨ht, rfl⟩)
    rwa [hGclosed.closure_eq] at h
  have hrle : r ≤ f x' := hrG.2.2.elim id id
  -- So `(x, a)` is not in the closed convex hull.
  obtain ⟨l, c, hl, hlx⟩ := exists_forall_snd_le_of_notMem_closure_convexHull hxG ha
    fun h ↦ (ha.trans_le (hr ⟨h, rfl⟩ : a ≤ r)).not_ge hrle
  exact ⟨l, c, fun y hy ↦ (le_max_left _ (f x')).trans
    (hl (y, max (f y) (f x')) ⟨hy, le_max_right _ _, le_max_iff.1 le_rfl⟩), hlx⟩

end TauCeti
