/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Simplicial
public import TauCeti.Geometry.Convex.Cone.Face.Map
public import TauCeti.Geometry.Convex.Cone.Face.Simplicial
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

/-!
# Cones in one dimension higher and their projection

A lattice `i : N →+ V` lifts to the lattice `N × ℤ` in `V × ℝ` (`TauCeti.Toric.liftLattice`).
Cones there are compared with cones of `V` through the projection `π = LinearMap.fst ℝ V ℝ`, and
the vertical vector `v₀ = (0, 1)` spans its kernel. This is the setting of the cobordisms of fans
of Morelli and Włodarczyk: a cobordism between two fans of `N` is a fan of `N × ℤ`, its lower
and upper boundaries project onto the two fans, and its π-dependent cones record the passage
from one to the other.

A cone `τ` of `V × ℝ` is

* *π-strictly convex* (`PointedCone.IsPiStrictlyConvex`) when two of its points with opposite
  projections are both zero; equivalently, its projection is salient and it meets the vertical
  line `0 × ℝ` only in `0` (`PointedCone.isPiStrictlyConvex_iff_salient_map_fst`);
* *π-independent* (`PointedCone.IsPiIndependent`) when `v₀` is not in its real span, that is,
  when π is injective on that span (`PointedCone.isPiIndependent_iff_injOn_fst`); it is
  *π-dependent* otherwise;
* a *circuit* (`PointedCone.IsCircuit`) when it is π-dependent and all its proper faces are
  π-independent.

A π-independent cone is carried by π isomorphically onto its image: faces correspond to faces
(`PointedCone.IsPiIndependent.isFaceOf_map_fst_iff`) and dimensions agree
(`PointedCone.IsPiIndependent.finrank_span_map_fst`). The image of a toric π-strictly convex cone
of `N × ℤ` is a toric cone of `N` (`PointedCone.IsPiStrictlyConvex.isToricCone_map_fst`).

For a simplicial cone spanned by a linearly independent family `v`, the vertical vector has a
unique expression `v₀ = ∑ⱼ cⱼ vⱼ` when the cone is π-dependent. A face spanned by a subfamily is
π-dependent exactly when the subfamily contains the support of `c`
(`PointedCone.isPiIndependent_hull_image_iff`), so the face spanned by that support is the unique
circuit among the faces (`PointedCone.isCircuit_iff_eq_hull_image_support`), and it lies in every
π-dependent face. Intrinsically: a simplicial π-dependent cone has exactly one circuit among its
faces (`PointedCone.IsSimplicial.existsUnique_isFaceOf_isCircuit`), and a face is π-independent
exactly when it does not contain that circuit
(`PointedCone.IsSimplicial.isPiIndependent_iff_not_le`).

## Examples

The vertical ray is not π-strictly convex (`PointedCone.not_isPiStrictlyConvex_hull_vertical`).
Over `V = ℝ`, the cone spanned by `(1, 0)` and `(1, 1)`
is a π-strictly convex circuit (`PointedCone.isPiStrictlyConvex_hull_one_zero_one_one`,
`PointedCone.isCircuit_hull_one_zero_one_one`); the cone spanned by `(1, 0)` and `(-1, 1)` is
π-dependent but not π-strictly convex (`PointedCone.not_isPiIndependent_hull_one_zero_neg_one_one`,
`PointedCone.not_isPiStrictlyConvex_hull_one_zero_neg_one_one`), its two generators projecting to
opposite points.

## References

* R. Morelli, *The birational geometry of toric varieties*, J. Algebraic Geom. 5 (1996),
  751–782.
* D. Abramovich, K. Matsuki, S. Rashid, *A note on the factorization theorem of toric birational
  maps after Morelli and its toroidal extension*, Tohoku Math. J. 51 (1999), (2.2.1) and
  Definition 3.1.
* J. Włodarczyk, *Simple constructive weak factorization*, in Algebraic geometry, Seattle 2005,
  Proc. Sympos. Pure Math. 80, Part 2 (2009), Definitions 3.1.1, 3.1.2 and Lemma 3.1.3.
-/

public section

namespace TauCeti.Toric

section LiftLattice

variable {N V : Type*} [AddZeroClass N] [AddZeroClass V]

/-- The lattice `N × ℤ` in `V × ℝ` lifting a lattice `i : N →+ V`, mapped componentwise. -/
def liftLattice (i : N →+ V) : N × ℤ →+ V × ℝ :=
  i.prodMap (Int.castAddHom ℝ)

@[simp]
theorem liftLattice_apply (i : N →+ V) (n : N × ℤ) :
    liftLattice i n = (i n.1, (n.2 : ℝ)) := (rfl)

end LiftLattice

/-- The lift of an integral lattice is an integral lattice. -/
theorem IsIntegralLattice.liftLattice {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) :
    IsIntegralLattice (Toric.liftLattice i) :=
  hi.prod isIntegralLattice_castAddHom

end TauCeti.Toric

namespace PointedCone

open TauCeti.Toric

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {σ τ F : PointedCone ℝ (V × ℝ)}

/-! ### π-strictly convex cones -/

/-- A cone of `V × ℝ` is *π-strictly convex* when two of its points with opposite projections to
`V` are both zero (Abramovich–Matsuki–Rashid, (2.2.1)). Such a cone contains no vertical
vector other than `0`. -/
def IsPiStrictlyConvex (τ : PointedCone ℝ (V × ℝ)) : Prop :=
  ∀ x ∈ τ, ∀ y ∈ τ, x.1 = -y.1 → x = 0 ∧ y = 0

theorem isPiStrictlyConvex_iff :
    τ.IsPiStrictlyConvex ↔ ∀ x ∈ τ, ∀ y ∈ τ, x.1 = -y.1 → x = 0 ∧ y = 0 := (Iff.rfl)

namespace IsPiStrictlyConvex

/-- A subcone of a π-strictly convex cone is π-strictly convex. -/
theorem mono (hτ : τ.IsPiStrictlyConvex) (hστ : σ ≤ τ) : σ.IsPiStrictlyConvex :=
  fun x hx y hy hxy ↦ hτ x (hστ hx) y (hστ hy) hxy

/-- The only point of a π-strictly convex cone projecting to `0` is `0`. -/
theorem eq_zero_of_fst_eq_zero (hτ : τ.IsPiStrictlyConvex) {x : V × ℝ} (hx : x ∈ τ)
    (hx1 : x.1 = 0) : x = 0 :=
  (hτ x hx x hx (by simp [hx1])).1

/-- A π-strictly convex cone contains a vertical vector `(0, t)` only for `t = 0`. -/
theorem eq_zero_of_mk_zero_mem (hτ : τ.IsPiStrictlyConvex) {t : ℝ} (ht : ((0 : V), t) ∈ τ) :
    t = 0 :=
  congrArg Prod.snd (hτ.eq_zero_of_fst_eq_zero ht rfl)

/-- A π-strictly convex cone does not contain the vertical vector `v₀ = (0, 1)`. -/
theorem vertical_notMem (hτ : τ.IsPiStrictlyConvex) : ((0 : V), (1 : ℝ)) ∉ τ :=
  fun h ↦ one_ne_zero (hτ.eq_zero_of_mk_zero_mem h)

/-- A π-strictly convex cone does not contain the vector `-v₀ = (0, -1)`. -/
theorem neg_vertical_notMem (hτ : τ.IsPiStrictlyConvex) : ((0 : V), (-1 : ℝ)) ∉ τ :=
  fun h ↦ neg_ne_zero.2 one_ne_zero (hτ.eq_zero_of_mk_zero_mem h)

/-- The projection to `V` of a π-strictly convex cone is salient. -/
theorem salient_map_fst (hτ : τ.IsPiStrictlyConvex) :
    (τ.map (LinearMap.fst ℝ V ℝ) : ConvexCone ℝ V).Salient := by
  rintro _ ⟨x, hx, rfl⟩ hx0 ⟨y, hy, hyx⟩
  refine hx0 ?_
  have hxy : x.1 = -y.1 := by
    simp only [LinearMap.coe_restrictScalars, LinearMap.fst_apply] at hyx
    rw [hyx, neg_neg]
  simp [(hτ x hx y hy hxy).1]

/-- A π-strictly convex cone is salient. -/
theorem salient (hτ : τ.IsPiStrictlyConvex) : (τ : ConvexCone ℝ (V × ℝ)).Salient :=
  fun x hx hx0 hnx ↦ hx0 (hτ x hx (-x) hnx (by simp)).1

/-- The projection of a toric π-strictly convex cone of the lattice `N × ℤ` is a toric cone of
`N`. -/
theorem isToricCone_map_fst {N : Type*} [AddZeroClass N] {i : N →+ V}
    (hτi : IsToricCone (liftLattice i) τ) (hτ : τ.IsPiStrictlyConvex) :
    IsToricCone i (τ.map (LinearMap.fst ℝ V ℝ)) :=
  ⟨hτi.rational.map (f := AddMonoidHom.fst N ℤ) fun _ ↦ rfl, hτ.salient_map_fst⟩

end IsPiStrictlyConvex

/-- A cone of `V × ℝ` is π-strictly convex exactly when its projection to `V` is salient and its
only point projecting to `0` is `0`. -/
theorem isPiStrictlyConvex_iff_salient_map_fst :
    τ.IsPiStrictlyConvex ↔ (τ.map (LinearMap.fst ℝ V ℝ) : ConvexCone ℝ V).Salient ∧
      ∀ x ∈ τ, x.1 = 0 → x = 0 := by
  refine ⟨fun h ↦ ⟨h.salient_map_fst, fun _ hx ↦ h.eq_zero_of_fst_eq_zero hx⟩, ?_⟩
  rintro ⟨hsal, hker⟩ x hx y hy hxy
  have hx1 : x.1 = 0 := by
    by_contra hx0
    refine hsal x.1 ⟨x, hx, rfl⟩ hx0 ⟨y, hy, ?_⟩
    simp [hxy]
  have hy1 : y.1 = 0 := by simpa [hx1] using hxy.symm
  exact ⟨hker x hx hx1, hker y hy hy1⟩

/-- A cone spanned by vectors whose projections are positive for a linear form on `V` is
π-strictly convex. -/
theorem isPiStrictlyConvex_hull_of_forall_pos {s : Set (V × ℝ)} (f : Module.Dual ℝ V)
    (hs : ∀ y ∈ s, 0 < f y.1) : (hull ℝ s).IsPiStrictlyConvex := by
  set g : Module.Dual ℝ (V × ℝ) := f ∘ₗ LinearMap.fst ℝ V ℝ
  have hgs : ∀ y ∈ s, 0 < g y := hs
  have hg0 : ∀ y ∈ s, 0 ≤ g y := fun y hy ↦ (hgs y hy).le
  intro x hx y hy hxy
  have hsum : g x + g y = 0 := by simp [g, hxy]
  have h := (add_eq_zero_iff_of_nonneg_left (apply_nonneg_of_mem_hull hg0 hx)
    (apply_nonneg_of_mem_hull hg0 hy)).1 hsum
  exact ⟨eq_zero_of_mem_hull_of_apply_eq_zero hgs hx h.1,
    eq_zero_of_mem_hull_of_apply_eq_zero hgs hy h.2⟩

/-! ### π-independent cones -/

/-- A cone of `V × ℝ` is *π-independent* when the vertical vector `v₀ = (0, 1)` is not in its real
span, that is, when the projection to `V` is injective on that span
(Abramovich–Matsuki–Rashid, Definition 3.1); otherwise it is *π-dependent*. -/
def IsPiIndependent (τ : PointedCone ℝ (V × ℝ)) : Prop :=
  ((0 : V), (1 : ℝ)) ∉ Submodule.span ℝ (τ : Set (V × ℝ))

theorem isPiIndependent_iff :
    τ.IsPiIndependent ↔ ((0 : V), (1 : ℝ)) ∉ Submodule.span ℝ (τ : Set (V × ℝ)) := (Iff.rfl)

/-- A cone is π-independent exactly when its real span meets the kernel of the projection, the
vertical line, only in `0`. -/
theorem isPiIndependent_iff_disjoint_ker :
    τ.IsPiIndependent ↔
      Disjoint (Submodule.span ℝ (τ : Set (V × ℝ))) (LinearMap.ker (LinearMap.fst ℝ V ℝ)) := by
  rw [isPiIndependent_iff, Submodule.disjoint_def]
  constructor
  · intro h x hx hker
    rw [LinearMap.mem_ker, LinearMap.fst_apply] at hker
    by_contra hx0
    have ht : x.2 ≠ 0 := fun ht ↦ hx0 (Prod.ext hker ht)
    refine h ?_
    convert Submodule.smul_mem _ x.2⁻¹ hx using 1
    ext <;> simp [hker, ht]
  · intro h hmem
    simpa using h _ hmem (by simp)

/-- A cone is π-independent exactly when the projection to `V` is injective on its real span. -/
theorem isPiIndependent_iff_injOn_fst :
    τ.IsPiIndependent ↔
      Set.InjOn (LinearMap.fst ℝ V ℝ) (Submodule.span ℝ (τ : Set (V × ℝ))) := by
  refine ⟨fun h ↦ LinearMap.injOn_of_disjoint_ker le_rfl (isPiIndependent_iff_disjoint_ker.1 h),
    fun h hmem ↦ ?_⟩
  simpa using h hmem (Submodule.zero_mem _) rfl

namespace IsPiIndependent

/-- The projection to `V` is injective on the real span of a π-independent cone. -/
theorem injOn_fst (hτ : τ.IsPiIndependent) :
    Set.InjOn (LinearMap.fst ℝ V ℝ) (Submodule.span ℝ (τ : Set (V × ℝ))) :=
  isPiIndependent_iff_injOn_fst.1 hτ

/-- A subcone of a π-independent cone is π-independent. -/
theorem mono (hτ : τ.IsPiIndependent) (hστ : σ ≤ τ) : σ.IsPiIndependent :=
  fun h ↦ hτ (Submodule.span_mono hστ h)

/-- For subcones `F` of a π-independent cone `τ`, the projection of `F` is a face of the
projection of `τ` exactly when `F` is a face of `τ`. -/
theorem isFaceOf_map_fst_iff (hτ : τ.IsPiIndependent) (hFτ : F ≤ τ) :
    (F.map (LinearMap.fst ℝ V ℝ)).IsFaceOf (τ.map (LinearMap.fst ℝ V ℝ)) ↔ F.IsFaceOf τ :=
  isFaceOf_map_iff_of_injOn hτ.injOn_fst hFτ

/-- The projection is an order embedding on the subcones of a π-independent cone. -/
theorem map_fst_le_map_fst_iff (hτ : τ.IsPiIndependent) (hστ : σ ≤ τ) (hFτ : F ≤ τ) :
    σ.map (LinearMap.fst ℝ V ℝ) ≤ F.map (LinearMap.fst ℝ V ℝ) ↔ σ ≤ F := by
  refine ⟨fun h x hx ↦ ?_, Submodule.map_mono⟩
  obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
  have hspan : ∀ {z : V × ℝ}, z ∈ τ → z ∈ (Submodule.span ℝ (τ : Set (V × ℝ)) : Set _) :=
    fun hz ↦ Submodule.subset_span hz
  rwa [← hτ.injOn_fst (hspan (hFτ hy)) (hspan (hστ hx)) hyx]

/-- The projection of a π-independent cone has the same dimension as the cone. -/
theorem finrank_span_map_fst (hτ : τ.IsPiIndependent) :
    Module.finrank ℝ (Submodule.span ℝ ((τ.map (LinearMap.fst ℝ V ℝ) : PointedCone ℝ V) : Set V)) =
      Module.finrank ℝ (Submodule.span ℝ (τ : Set (V × ℝ))) := by
  set S := Submodule.span ℝ (τ : Set (V × ℝ))
  have hinj : Function.Injective ((LinearMap.fst ℝ V ℝ).domRestrict S) := fun x y hxy ↦
    Subtype.ext (hτ.injOn_fst x.property y.property hxy)
  rw [PointedCone.coe_map, ← Submodule.map_span, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj hinj

end IsPiIndependent

/-- The zero cone is π-independent. -/
@[simp]
theorem isPiIndependent_bot : (⊥ : PointedCone ℝ (V × ℝ)).IsPiIndependent := by
  simp [isPiIndependent_iff]

/-! ### Circuits -/

/-- A *circuit* is a π-dependent cone of `V × ℝ` all of whose proper faces are π-independent
(Abramovich–Matsuki–Rashid, Definition 3.1; Włodarczyk 2009, Definition 3.1.2). -/
def IsCircuit (δ : PointedCone ℝ (V × ℝ)) : Prop :=
  ¬δ.IsPiIndependent ∧ ∀ F : PointedCone ℝ (V × ℝ), F.IsFaceOf δ → F ≠ δ → F.IsPiIndependent

theorem isCircuit_iff {δ : PointedCone ℝ (V × ℝ)} :
    δ.IsCircuit ↔
      ¬δ.IsPiIndependent ∧ ∀ F : PointedCone ℝ (V × ℝ), F.IsFaceOf δ → F ≠ δ →
        F.IsPiIndependent := (Iff.rfl)

/-- A circuit is π-dependent. -/
theorem IsCircuit.not_isPiIndependent {δ : PointedCone ℝ (V × ℝ)} (hδ : δ.IsCircuit) :
    ¬δ.IsPiIndependent :=
  hδ.1

/-- The proper faces of a circuit are π-independent. -/
theorem IsCircuit.isPiIndependent_of_isFaceOf {δ : PointedCone ℝ (V × ℝ)} (hδ : δ.IsCircuit)
    (hF : F.IsFaceOf δ) (hFδ : F ≠ δ) : F.IsPiIndependent :=
  hδ.2 F hF hFδ

section Family

/-! ### The circuit of a simplicial cone

Throughout, `v` is a linearly independent family spanning a simplicial cone and `c` the
coefficients of the vertical vector in it, `v₀ = ∑ⱼ cⱼ vⱼ`. -/

variable {ι : Type*} {v : ι → V × ℝ} {c : ι →₀ ℝ}

/-- A face spanned by the subfamily `v '' A` of a linearly independent family, in whose span
`v₀ = ∑ⱼ cⱼ vⱼ`, is π-independent exactly when `A` misses a member of the support of `c`. -/
theorem isPiIndependent_hull_image_iff (hv : LinearIndependent ℝ v)
    (hc : Finsupp.linearCombination ℝ v c = ((0 : V), (1 : ℝ))) (A : Set ι) :
    (hull ℝ (v '' A)).IsPiIndependent ↔ ¬(c.support : Set ι) ⊆ A := by
  rw [isPiIndependent_iff, PointedCone.hull, Submodule.span_span_of_tower,
    Finsupp.mem_span_image_iff_linearCombination, not_iff_not]
  constructor
  · rintro ⟨d, hdA, hd⟩
    rw [hv.finsuppLinearCombination_injective (hd.trans hc.symm)] at hdA
    exact (Finsupp.mem_supported ℝ c).1 hdA
  · exact fun h ↦ ⟨c, (Finsupp.mem_supported ℝ c).2 h, hc⟩

/-- The face spanned by the members of a linearly independent family indexed by the support of
the coefficients of `v₀` is a circuit. -/
theorem isCircuit_hull_image_support (hv : LinearIndependent ℝ v)
    (hc : Finsupp.linearCombination ℝ v c = ((0 : V), (1 : ℝ))) :
    (hull ℝ (v '' c.support)).IsCircuit := by
  refine ⟨by simp [isPiIndependent_hull_image_iff hv hc], fun G hG hne ↦ ?_⟩
  -- `G` is a face of the whole simplicial cone, hence spanned by the generators it contains.
  have hGσ : G.IsFaceOf (hull ℝ (Set.range v)) := hG.trans (isFaceOf_hull_image hv rfl _)
  have hGeq := Face.eq_hull_image ⟨G, hGσ⟩ rfl
  simp only [Face.toPointedCone] at hGeq
  rw [hGeq, isPiIndependent_hull_image_iff hv hc]
  intro hsub
  refine hne (le_antisymm hG.le ?_)
  rw [hGeq]
  exact Submodule.span_mono (Set.image_mono hsub)

/-- Among the faces of the simplicial cone spanned by a linearly independent family, the circuits
are exactly the face spanned by the members indexed by the support of the coefficients of
`v₀`. -/
theorem isCircuit_iff_eq_hull_image_support (hv : LinearIndependent ℝ v)
    (hc : Finsupp.linearCombination ℝ v c = ((0 : V), (1 : ℝ)))
    (hF : F.IsFaceOf (hull ℝ (Set.range v))) :
    F.IsCircuit ↔ F = hull ℝ (v '' c.support) := by
  refine ⟨fun hFc ↦ ?_, fun h ↦ h ▸ isCircuit_hull_image_support hv hc⟩
  have hFeq := Face.eq_hull_image ⟨F, hF⟩ rfl
  simp only [Face.toPointedCone] at hFeq
  have hsub : (c.support : Set ι) ⊆ {j | v j ∈ F} := by
    have := hFc.not_isPiIndependent
    rwa [hFeq, isPiIndependent_hull_image_iff hv hc, not_not] at this
  have hle : hull ℝ (v '' c.support) ≤ F := by
    rw [hFeq]
    exact Submodule.span_mono (Set.image_mono hsub)
  have hface : (hull ℝ (v '' c.support)).IsFaceOf F :=
    ((isFaceOf_hull_image hv rfl _).isFaceOf_iff_le hF).2 hle
  by_contra hne
  exact (isPiIndependent_hull_image_iff hv hc _).1
    (hFc.isPiIndependent_of_isFaceOf hface (Ne.symm hne)) subset_rfl

/-- A face of the simplicial cone spanned by a linearly independent family is π-independent
exactly when it does not contain the circuit spanned by the members indexed by the support of the
coefficients of `v₀`. -/
theorem isPiIndependent_iff_not_hull_image_support_le (hv : LinearIndependent ℝ v)
    (hc : Finsupp.linearCombination ℝ v c = ((0 : V), (1 : ℝ)))
    (hF : F.IsFaceOf (hull ℝ (Set.range v))) :
    F.IsPiIndependent ↔ ¬hull ℝ (v '' c.support) ≤ F := by
  refine ⟨fun hFi hle ↦ (isCircuit_hull_image_support hv hc).not_isPiIndependent (hFi.mono hle),
    fun hle ↦ ?_⟩
  have hFeq := Face.eq_hull_image ⟨F, hF⟩ rfl
  simp only [Face.toPointedCone] at hFeq
  rw [hFeq, isPiIndependent_hull_image_iff hv hc]
  intro hsub
  refine hle ?_
  rw [hFeq]
  exact Submodule.span_mono (Set.image_mono hsub)

end Family

namespace IsSimplicial

/-- A simplicial π-dependent cone is spanned by a linearly independent family in whose span the
vertical vector has coefficients `c`. -/
private theorem exists_linearIndependent_linearCombination_eq (hσ : σ.IsSimplicial)
    (hdep : ¬σ.IsPiIndependent) :
    ∃ s : Set (V × ℝ), ∃ c : s →₀ ℝ, LinearIndependent ℝ ((↑) : s → V × ℝ) ∧
      σ = hull ℝ (Set.range ((↑) : s → V × ℝ)) ∧
      Finsupp.linearCombination ℝ ((↑) : s → V × ℝ) c = ((0 : V), (1 : ℝ)) := by
  obtain ⟨s, -, hli, rfl⟩ := hσ
  rw [isPiIndependent_iff, not_not, PointedCone.hull, Submodule.span_span_of_tower,
    ← Subtype.range_coe (s := s), ← Finsupp.range_linearCombination] at hdep
  obtain ⟨c, hc⟩ := hdep
  exact ⟨s, c, hli.linearIndependent, by rw [Subtype.range_coe], hc⟩

/-- A simplicial π-dependent cone has exactly one circuit among its faces
(Włodarczyk 2009, Lemma 3.1.3). -/
theorem existsUnique_isFaceOf_isCircuit (hσ : σ.IsSimplicial) (hdep : ¬σ.IsPiIndependent) :
    ∃! δ : PointedCone ℝ (V × ℝ), δ.IsFaceOf σ ∧ δ.IsCircuit := by
  obtain ⟨s, c, hli, rfl, hc⟩ := exists_linearIndependent_linearCombination_eq hσ hdep
  exact ⟨_, ⟨isFaceOf_hull_image hli rfl _, isCircuit_hull_image_support hli hc⟩,
    fun δ hδ ↦ (isCircuit_iff_eq_hull_image_support hli hc hδ.1).1 hδ.2⟩

/-- In a simplicial cone with a circuit `δ` among its faces, a face is π-independent exactly when
it does not contain `δ`. In particular every π-dependent face contains `δ`. -/
theorem isPiIndependent_iff_not_le (hσ : σ.IsSimplicial) {δ : PointedCone ℝ (V × ℝ)}
    (hδσ : δ.IsFaceOf σ) (hδ : δ.IsCircuit) (hF : F.IsFaceOf σ) :
    F.IsPiIndependent ↔ ¬δ ≤ F := by
  have hdep : ¬σ.IsPiIndependent := fun hi ↦ hδ.not_isPiIndependent (hi.mono hδσ.le)
  obtain ⟨s, c, hli, rfl, hc⟩ := exists_linearIndependent_linearCombination_eq hσ hdep
  rw [(isCircuit_iff_eq_hull_image_support hli hc hδσ).1 hδ]
  exact isPiIndependent_iff_not_hull_image_support_le hli hc hF

end IsSimplicial

/-! ### Examples -/

/-- The vertical ray is not π-strictly convex: its generator `v₀` and itself have opposite
projections `0`. -/
theorem not_isPiStrictlyConvex_hull_vertical :
    ¬(hull ℝ {((0 : V), (1 : ℝ))}).IsPiStrictlyConvex :=
  fun h ↦ h.vertical_notMem (subset_hull rfl)

/-- The cone of `ℝ × ℝ` spanned by `(1, 0)` and `(1, 1)` is π-strictly convex. -/
theorem isPiStrictlyConvex_hull_one_zero_one_one :
    (hull ℝ {((1 : ℝ), (0 : ℝ)), (1, 1)}).IsPiStrictlyConvex :=
  isPiStrictlyConvex_hull_of_forall_pos (LinearMap.id) (by simp)

/-- The cone of `ℝ × ℝ` spanned by `(1, 0)` and `(1, 1)` is a circuit:
`(1, 1) - (1, 0) = v₀`. -/
theorem isCircuit_hull_one_zero_one_one :
    (hull ℝ {((1 : ℝ), (0 : ℝ)), (1, 1)}).IsCircuit := by
  set v : Fin 2 → ℝ × ℝ := ![(1, 0), (1, 1)]
  have hv : LinearIndependent ℝ v := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
      zero_add, Prod.mk_eq_zero] at h
    constructor <;> linarith [h.1, h.2]
  set c : Fin 2 →₀ ℝ := Finsupp.single 1 1 - Finsupp.single 0 1
  have hc : Finsupp.linearCombination ℝ v c = ((0 : ℝ), (1 : ℝ)) := by
    simp [c, v, map_sub]
  have hsupp : (c.support : Set (Fin 2)) = Set.univ := by
    ext j
    fin_cases j <;> simp [c]
  have h := isCircuit_hull_image_support hv hc
  rwa [hsupp, Set.image_univ, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty, Set.singleton_union] at h

/-- The cone of `ℝ × ℝ` spanned by `(1, 0)` and `(-1, 1)` is π-dependent:
`(1, 0) + (-1, 1) = v₀`. -/
theorem not_isPiIndependent_hull_one_zero_neg_one_one :
    ¬(hull ℝ {((1 : ℝ), (0 : ℝ)), (-1, 1)}).IsPiIndependent := by
  rw [isPiIndependent_iff, not_not, PointedCone.hull, Submodule.span_span_of_tower]
  have h := Submodule.add_mem _ (Submodule.subset_span (R := ℝ)
    (Set.mem_insert ((1 : ℝ), (0 : ℝ)) {((-1 : ℝ), (1 : ℝ))}))
    (Submodule.subset_span (R := ℝ) (Set.mem_insert_of_mem ((1 : ℝ), (0 : ℝ)) rfl))
  convert h using 1
  simp

/-- The cone of `ℝ × ℝ` spanned by `(1, 0)` and `(-1, 1)` is not π-strictly convex: its two
generators project to opposite points. -/
theorem not_isPiStrictlyConvex_hull_one_zero_neg_one_one :
    ¬(hull ℝ {((1 : ℝ), (0 : ℝ)), (-1, 1)}).IsPiStrictlyConvex := by
  intro h
  have := (h (1, 0) (subset_hull (Set.mem_insert _ _)) (-1, 1)
    (subset_hull (Set.mem_insert_of_mem _ rfl)) (by simp)).1
  simp at this

end PointedCone
