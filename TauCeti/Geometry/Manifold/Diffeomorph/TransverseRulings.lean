/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The diffeomorphism built from two transverse rulings by intersecting leaves

Let `X` be a manifold with two rulings, given by `C^n` maps `q : X → A` and `p : X → B` to their
leaf spaces: the leaves of the two rulings are the fibres of `q` and the fibres of `p`. Suppose
that every fibre of `q` meets every fibre of `p` in exactly one point, that they are transverse
there, and that the dimensions of `A` and `B` add up to that of `X`
(`TauCeti.IsTransverseRulingPair`). By the inverse function theorem `x ↦ (q x, p x)` is then a
diffeomorphism of `X` onto `A × B` (`TauCeti.IsTransverseRulingPair.prodDiffeomorph`).

The leaf spaces are often known only through a choice of one leaf in each ruling. Let `u : S → X`
parametrize a fibre of `p` and `v : T → X` a fibre of `q` (`TauCeti.IsLeafParametrization`), the
two *seeds*. A fibre of `q` meets the seed `u(S)` in exactly one point, transversally, so
`q ∘ u : S → A` is a diffeomorphism (`TauCeti.IsTransverseRulingPair.leafDiffeomorph`), and
likewise `p ∘ v : T → B`. Hence there is a diffeomorphism

`F : S × T → X`, `F (z, w) =` the point where the fibre of `q` through `u z` meets the fibre of `p`
through `v w`

(`TauCeti.IsTransverseRulingPair.intersectionDiffeomorph`). That incidence condition determines `F`
(`TauCeti.IsTransverseRulingPair.eq_intersectionDiffeomorph_iff`). It carries the slices `S × {w}`
onto the fibres of `p` and `{z} × T` onto the fibres of `q`, and if the seeds meet at
`u z₀ = v w₀`, it restricts to them: `F (z, w₀) = u z` and `F (z₀, w) = v w`. When the rulings and
the seeds vary smoothly with a parameter, so do `F` and its inverse
(`TauCeti.IsTransverseRulingPair.contMDiff_intersectionDiffeomorph_family`).

In Gromov's study of `S² × S²` the two rulings consist of the pseudoholomorphic spheres in the
classes `[S² × pt]` and `[pt × S²]` of a tame almost complex structure, and `F` is the
identification of the manifold with `S² × S²` that they induce.

## Main definitions

* `TauCeti.IsTransverseRulingPair I JA JB n q p`: the fibres of `q` and `p` meet pairwise in
  exactly one point, transversally and in complementary dimensions.
* `TauCeti.IsLeafParametrization I JB KS n p b u`: `u` is an injective `C^n` immersion onto the
  fibre of `p` over `b`, whose tangent spaces are the kernels of `dp`.
* `TauCeti.IsTransverseRulingPair.prodDiffeomorph`: the diffeomorphism `x ↦ (q x, p x)`.
* `TauCeti.IsTransverseRulingPair.leafDiffeomorph`: the diffeomorphism `q ∘ u` of a parametrized
  fibre of `p` onto the leaf space of `q`.
* `TauCeti.IsTransverseRulingPair.intersectionDiffeomorph`: the diffeomorphism `F` above.

## Main results

* `TauCeti.IsTransverseRulingPair.eq_intersectionDiffeomorph_iff`: `x = F (z, w)` exactly when
  `q x = q (u z)` and `p x = p (v w)`.
* `TauCeti.IsTransverseRulingPair.intersectionDiffeomorph_eq_left`,
  `TauCeti.IsTransverseRulingPair.intersectionDiffeomorph_eq_right`: `F` restricts to the seeds.
* `TauCeti.IsTransverseRulingPair.range_intersectionDiffeomorph_left`,
  `TauCeti.IsTransverseRulingPair.range_intersectionDiffeomorph_right`: `F` carries the slices of
  the product onto the leaves.
* `TauCeti.IsTransverseRulingPair.isLeafParametrization_left`,
  `TauCeti.IsTransverseRulingPair.isLeafParametrization_right`: every slice of `F` parametrizes a
  leaf; in particular `dF` carries the tangent spaces of the slices onto those of the leaves.
* `TauCeti.IsTransverseRulingPair.contMDiff_intersectionDiffeomorph_family`: smooth dependence of
  `F` on parameters.
* `TauCeti.isTransverseRulingPair_fst_snd`: the two projections of a product are a pair of
  transverse rulings, and for the seeds through a point `F` is the identity
  (`TauCeti.isTransverseRulingPair_fst_snd_intersectionDiffeomorph_apply`).

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
-/

public section

noncomputable section

open Function Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕂 : Type*} [RCLike 𝕂]
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕂 E H} [TopologicalSpace X] [ChartedSpace H X]
  {FA HA A : Type*} [NormedAddCommGroup FA] [NormedSpace 𝕂 FA] [TopologicalSpace HA]
  {JA : ModelWithCorners 𝕂 FA HA} [TopologicalSpace A] [ChartedSpace HA A]
  {FB HB B : Type*} [NormedAddCommGroup FB] [NormedSpace 𝕂 FB] [TopologicalSpace HB]
  {JB : ModelWithCorners 𝕂 FB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace 𝕂 ES] [TopologicalSpace HS]
  {KS : ModelWithCorners 𝕂 ES HS} [TopologicalSpace S] [ChartedSpace HS S]
  {ET HT T : Type*} [NormedAddCommGroup ET] [NormedSpace 𝕂 ET] [TopologicalSpace HT]
  {KT : ModelWithCorners 𝕂 ET HT} [TopologicalSpace T] [ChartedSpace HT T]
  {n : WithTop ℕ∞} {q : X → A} {p : X → B} {a : A} {b : B} {u : S → X} {v : T → X}

variable (I JA JB n) in
/-- **A pair of transverse rulings.** Two `C^n` maps `q : X → A` and `p : X → B` such that every
fibre of `q` meets every fibre of `p` in exactly one point, the tangent spaces `ker dq` and `ker dp`
of the fibres intersect trivially at every point, and `dim X = dim A + dim B`. The maps are the
projections of `X` to the leaf spaces of the two rulings. -/
structure IsTransverseRulingPair (q : X → A) (p : X → B) : Prop where
  /-- The projection to the first leaf space is `C^n`. -/
  contMDiff_left : ContMDiff I JA n q
  /-- The projection to the second leaf space is `C^n`. -/
  contMDiff_right : ContMDiff I JB n p
  /-- Every fibre of `q` meets every fibre of `p` in exactly one point. -/
  bijective_prodMk : Bijective fun x ↦ (q x, p x)
  /-- The fibres of `q` and of `p` are transverse. -/
  eq_zero_of_mfderiv_eq_zero : ∀ (x : X) (ξ : TangentSpace I x),
    mfderiv I JA q x ξ = 0 → mfderiv I JB p x ξ = 0 → ξ = 0
  /-- The fibres of `q` and of `p` have complementary dimensions. -/
  finrank_eq : finrank 𝕂 E = finrank 𝕂 FA + finrank 𝕂 FB

variable (I JB KS n) in
/-- **A parametrized leaf.** The map `u : S → X` is an injective `C^n` immersion with image the
fibre of `p : X → B` over `b`, and the image of its differential at every point is the tangent space
`ker dp` of the fibre. -/
structure IsLeafParametrization (p : X → B) (b : B) (u : S → X) : Prop where
  /-- The parametrization is `C^n`. -/
  contMDiff : ContMDiff KS I n u
  /-- The parametrization is injective. -/
  injective : Injective u
  /-- The image is the fibre over `b`. -/
  range_eq : range u = p ⁻¹' {b}
  /-- The parametrization is an immersion. -/
  injective_mfderiv : ∀ z, Injective (mfderiv KS I u z)
  /-- The tangent spaces of the leaf are the kernels of `dp`. -/
  range_mfderiv_eq : ∀ z, (mfderiv KS I u z).range = (mfderiv I JB p (u z)).ker

namespace IsLeafParametrization

/-- A parametrized leaf lies in its fibre. -/
theorem apply_eq (hu : IsLeafParametrization I JB KS n p b u) (z : S) : p (u z) = b :=
  hu.range_eq.subset (mem_range_self z)

/-- The tangent vectors of a parametrized leaf of `p` lie in the kernel of `dp`. -/
theorem mfderiv_mfderiv_apply_eq_zero (hu : IsLeafParametrization I JB KS n p b u) (z : S)
    (ξ : TangentSpace KS z) : mfderiv I JB p (u z) (mfderiv KS I u z ξ) = 0 :=
  LinearMap.mem_ker.1 ((hu.range_mfderiv_eq z).le ⟨ξ, rfl⟩)

/-- Every vector of the kernel of `dp` at a point of a parametrized leaf is tangent to the leaf. -/
theorem exists_mfderiv_eq (hu : IsLeafParametrization I JB KS n p b u) {z : S}
    {ζ : TangentSpace I (u z)} (hζ : mfderiv I JB p (u z) ζ = 0) :
    ∃ ξ, mfderiv KS I u z ξ = ζ :=
  (hu.range_mfderiv_eq z).ge (LinearMap.mem_ker.2 hζ)

end IsLeafParametrization

namespace IsTransverseRulingPair

/-- Exchanging the two rulings of a transverse pair. -/
theorem swap (h : IsTransverseRulingPair I JA JB n q p) :
    IsTransverseRulingPair I JB JA n p q where
  contMDiff_left := h.contMDiff_right
  contMDiff_right := h.contMDiff_left
  bijective_prodMk := (Equiv.prodComm A B).bijective.comp h.bijective_prodMk
  eq_zero_of_mfderiv_eq_zero x ξ hp hq := h.eq_zero_of_mfderiv_eq_zero x ξ hq hp
  finrank_eq := h.finrank_eq.trans (add_comm _ _)

/-- Two points on a common fibre of `q` and on a common fibre of `p` agree. -/
theorem eq_of_eq (h : IsTransverseRulingPair I JA JB n q p) {x y : X} (hq : q x = q y)
    (hp : p x = p y) : x = y :=
  h.bijective_prodMk.injective (Prod.ext hq hp)

/-- A parametrized fibre of `p` and a parametrized fibre of `q` meet. -/
theorem exists_apply_eq_apply (h : IsTransverseRulingPair I JA JB n q p)
    (hu : IsLeafParametrization I JB KS n p b u) (hv : IsLeafParametrization I JA KT n q a v) :
    ∃ z w, u z = v w := by
  obtain ⟨x, hx⟩ := h.bijective_prodMk.surjective (a, b)
  obtain ⟨z, rfl⟩ := hu.range_eq.superset (congrArg Prod.snd hx)
  obtain ⟨w, hw⟩ := hv.range_eq.superset (congrArg Prod.fst hx)
  exact ⟨z, w, hw.symm⟩

variable [FiniteDimensional 𝕂 E] [FiniteDimensional 𝕂 FA] [FiniteDimensional 𝕂 FB]
  [IsManifold I n X] [IsManifold JA n A] [IsManifold JB n B] [BoundarylessManifold I X]

/-! ### The product of the leaf spaces -/

omit [IsManifold I n X] [IsManifold JA n A] [IsManifold JB n B] [BoundarylessManifold I X] in
/-- For a pair of transverse rulings, the differential of `x ↦ (q x, p x)` is bijective: it is
injective by transversality, and the dimensions agree. -/
theorem bijective_mfderiv_prodMk (h : IsTransverseRulingPair I JA JB n q p) (hn : n ≠ 0) (x : X) :
    Bijective (mfderiv I (JA.prod JB) (fun x ↦ (q x, p x)) x) := by
  have hd := mfderiv_prodMk (h.contMDiff_left.mdifferentiable hn x)
    (h.contMDiff_right.mdifferentiable hn x)
  have hinj : Injective (mfderiv I (JA.prod JB) (fun x ↦ (q x, p x)) x) :=
    (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ by
      rw [hd] at hξ
      exact h.eq_zero_of_mfderiv_eq_zero x ξ (congrArg Prod.fst hξ) (congrArg Prod.snd hξ)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv I (JA.prod JB) (fun x ↦ (q x, p x)) x).toLinearMap)
    (h.finrank_eq.trans finrank_prod.symm)).1 hinj⟩

/-- For a pair of transverse rulings, `x ↦ (q x, p x)` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMk (h : IsTransverseRulingPair I JA JB n q p) (hn : 1 ≤ n) :
    IsLocalDiffeomorph I (JA.prod JB) n fun x ↦ (q x, p x) := fun x ↦ by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕂 E
  exact isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
    (h.contMDiff_left.prodMk h.contMDiff_right).contMDiffOn isOpen_univ (mem_univ x)
    BoundarylessManifold.isInteriorPoint hn
    (h.bijective_mfderiv_prodMk (zero_lt_one.trans_le hn).ne' x).1
    (h.finrank_eq.trans finrank_prod.symm)

/-- **The product of the leaf spaces.** For a pair of transverse rulings, `x ↦ (q x, p x)` is a
diffeomorphism of `X` onto the product of the two leaf spaces. -/
def prodDiffeomorph (h : IsTransverseRulingPair I JA JB n q p) (hn : 1 ≤ n := by simp) :
    X ≃ₘ^n⟮I, JA.prod JB⟯ (A × B) :=
  (h.isLocalDiffeomorph_prodMk hn).diffeomorphOfBijective h.bijective_prodMk

@[simp]
theorem prodDiffeomorph_apply (h : IsTransverseRulingPair I JA JB n q p) (hn : 1 ≤ n) (x : X) :
    h.prodDiffeomorph hn x = (q x, p x) :=
  congrFun ((h.isLocalDiffeomorph_prodMk hn).coe_diffeomorphOfBijective h.bijective_prodMk) x

/-- The point of `X` with coordinates `y` in the leaf spaces lies on the fibre of `q` over `y.1`. -/
theorem left_prodDiffeomorph_symm (h : IsTransverseRulingPair I JA JB n q p) (hn : 1 ≤ n)
    (y : A × B) : q ((h.prodDiffeomorph hn).symm y) = y.1 :=
  congrArg Prod.fst ((h.prodDiffeomorph_apply hn _).symm.trans
    ((h.prodDiffeomorph hn).apply_symm_apply y))

/-- The point of `X` with coordinates `y` in the leaf spaces lies on the fibre of `p` over `y.2`. -/
theorem right_prodDiffeomorph_symm (h : IsTransverseRulingPair I JA JB n q p) (hn : 1 ≤ n)
    (y : A × B) : p ((h.prodDiffeomorph hn).symm y) = y.2 :=
  congrArg Prod.snd ((h.prodDiffeomorph_apply hn _).symm.trans
    ((h.prodDiffeomorph hn).apply_symm_apply y))

/-! ### A leaf of one ruling parametrizes the other ruling -/

section Leaf

variable [IsManifold KS n S] [BoundarylessManifold KS S]

omit [FiniteDimensional 𝕂 E] [FiniteDimensional 𝕂 FA] [FiniteDimensional 𝕂 FB]
  [IsManifold I n X] [IsManifold JA n A] [IsManifold JB n B] [BoundarylessManifold I X]
  [IsManifold KS n S] [BoundarylessManifold KS S] in
/-- A parametrized fibre of `p` meets every fibre of `q` in exactly one point. -/
theorem bijective_comp (h : IsTransverseRulingPair I JA JB n q p)
    (hu : IsLeafParametrization I JB KS n p b u) : Bijective (q ∘ u) := by
  refine ⟨fun z z' hz ↦ hu.injective (h.eq_of_eq hz ?_), fun a ↦ ?_⟩
  · rw [hu.apply_eq, hu.apply_eq]
  · obtain ⟨x, hx⟩ := h.bijective_prodMk.surjective (a, b)
    obtain ⟨z, rfl⟩ := hu.range_eq.superset (congrArg Prod.snd hx)
    exact ⟨z, congrArg Prod.fst hx⟩

omit [IsManifold I n X] [IsManifold JB n B] [BoundarylessManifold I X] in
/-- The projection of a parametrized fibre of `p` to the leaf space of `q` is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_comp (h : IsTransverseRulingPair I JA JB n q p)
    (hu : IsLeafParametrization I JB KS n p b u) (hn : 1 ≤ n) :
    IsLocalDiffeomorph KS JA n (q ∘ u) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  intro z
  have hd (ξ : TangentSpace KS z) :
      mfderiv KS JA (q ∘ u) z ξ = mfderiv I JA q (u z) (mfderiv KS I u z ξ) :=
    mfderiv_comp_apply z (h.contMDiff_left.mdifferentiable hn0 (u z))
      (hu.contMDiff.mdifferentiable hn0 z) ξ
  have hinj : Injective (mfderiv KS JA (q ∘ u) z) :=
    (injective_iff_map_eq_zero _).2 fun ξ hξ ↦
      (injective_iff_map_eq_zero _).1 (hu.injective_mfderiv z) ξ
        (h.eq_zero_of_mfderiv_eq_zero _ _ ((hd ξ).symm.trans hξ)
          (hu.mfderiv_mfderiv_apply_eq_zero z ξ))
  -- A tangent vector `α` of `A` is `dq ζ` for some `ζ ∈ ker dp`, and `ζ` is tangent to the leaf.
  have hsurj : Surjective (mfderiv KS JA (q ∘ u) z) := fun α ↦ by
    obtain ⟨ζ, hζ⟩ := (h.bijective_mfderiv_prodMk hn0 (u z)).2 (α, 0)
    rw [mfderiv_prodMk (h.contMDiff_left.mdifferentiable hn0 (u z))
      (h.contMDiff_right.mdifferentiable hn0 (u z))] at hζ
    obtain ⟨ξ, rfl⟩ := hu.exists_mfderiv_eq (congrArg Prod.snd hζ)
    exact ⟨ξ, (hd ξ).trans (congrArg Prod.fst hζ)⟩
  let e := LinearEquiv.ofBijective (mfderiv KS JA (q ∘ u) z).toLinearMap ⟨hinj, hsurj⟩
  have : FiniteDimensional 𝕂 (TangentSpace JA ((q ∘ u) z)) :=
    inferInstanceAs (FiniteDimensional 𝕂 FA)
  have : FiniteDimensional 𝕂 ES :=
    FiniteDimensional.of_injective (mfderiv KS JA (q ∘ u) z).toLinearMap hinj
  have : CompleteSpace ES := FiniteDimensional.completeSpace 𝕂 ES
  exact isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
    (h.contMDiff_left.comp hu.contMDiff).contMDiffOn isOpen_univ (mem_univ z)
    BoundarylessManifold.isInteriorPoint hn hinj e.finrank_eq

/-- **A leaf of one ruling is the leaf space of the other.** For a pair of transverse rulings and
a parametrized fibre `u : S → X` of `p`, the map `q ∘ u` is a diffeomorphism of `S` onto the leaf
space of `q`. -/
def leafDiffeomorph (h : IsTransverseRulingPair I JA JB n q p)
    (hu : IsLeafParametrization I JB KS n p b u) (hn : 1 ≤ n := by simp) : S ≃ₘ^n⟮KS, JA⟯ A :=
  (h.isLocalDiffeomorph_comp hu hn).diffeomorphOfBijective (h.bijective_comp hu)

omit [IsManifold I n X] [IsManifold JB n B] [BoundarylessManifold I X] in
@[simp]
theorem leafDiffeomorph_apply (h : IsTransverseRulingPair I JA JB n q p)
    (hu : IsLeafParametrization I JB KS n p b u) (hn : 1 ≤ n) (z : S) :
    h.leafDiffeomorph hu hn z = q (u z) :=
  congrFun ((h.isLocalDiffeomorph_comp hu hn).coe_diffeomorphOfBijective (h.bijective_comp hu)) z

end Leaf

/-! ### The intersection diffeomorphism -/

variable [IsManifold KS n S] [BoundarylessManifold KS S]
  [IsManifold KT n T] [BoundarylessManifold KT T]

/-- **The diffeomorphism built from two transverse rulings by intersecting leaves.** For a
parametrized fibre `u : S → X` of `p` and a parametrized fibre `v : T → X` of `q`, the
diffeomorphism `S × T → X` sending `(z, w)` to the point where the fibre of `q` through `u z` meets
the fibre of `p` through `v w`. -/
def intersectionDiffeomorph (h : IsTransverseRulingPair I JA JB n q p)
    (hu : IsLeafParametrization I JB KS n p b u) (hv : IsLeafParametrization I JA KT n q a v)
    (hn : 1 ≤ n := by simp) : (S × T) ≃ₘ^n⟮KS.prod KT, I⟯ X :=
  ((h.leafDiffeomorph hu hn).prodCongrOfModels (h.swap.leafDiffeomorph hv hn)).trans
    (h.prodDiffeomorph hn).symm

section Intersection

variable (h : IsTransverseRulingPair I JA JB n q p) (hu : IsLeafParametrization I JB KS n p b u)
  (hv : IsLeafParametrization I JA KT n q a v) (hn : 1 ≤ n)

/-- The intersection point lies on the fibre of `q` through the point `u z` of the first seed. -/
theorem left_intersectionDiffeomorph (y : S × T) :
    q (h.intersectionDiffeomorph hu hv hn y) = q (u y.1) :=
  (h.left_prodDiffeomorph_symm hn _).trans <|
    (congrArg Prod.fst (congrFun (Diffeomorph.coe_prodCongrOfModels _ _) y)).trans
      (h.leafDiffeomorph_apply hu hn y.1)

/-- The intersection point lies on the fibre of `p` through the point `v w` of the second seed. -/
theorem right_intersectionDiffeomorph (y : S × T) :
    p (h.intersectionDiffeomorph hu hv hn y) = p (v y.2) :=
  (h.right_prodDiffeomorph_symm hn _).trans <|
    (congrArg Prod.snd (congrFun (Diffeomorph.coe_prodCongrOfModels _ _) y)).trans
      (h.swap.leafDiffeomorph_apply hv hn y.2)

/-- **The incidence characterization.** The point `F (z, w)` is the only common point of the fibre
of `q` through `u z` and the fibre of `p` through `v w`. -/
theorem eq_intersectionDiffeomorph_iff {x : X} {y : S × T} :
    x = h.intersectionDiffeomorph hu hv hn y ↔ q x = q (u y.1) ∧ p x = p (v y.2) := by
  refine ⟨?_, fun hx ↦ h.eq_of_eq ?_ ?_⟩
  · rintro rfl
    exact ⟨h.left_intersectionDiffeomorph hu hv hn y, h.right_intersectionDiffeomorph hu hv hn y⟩
  · exact hx.1.trans (h.left_intersectionDiffeomorph hu hv hn y).symm
  · exact hx.2.trans (h.right_intersectionDiffeomorph hu hv hn y).symm

/-- The leaves through `u z` and through `v w` intersect exactly in `F (z, w)`. -/
theorem preimage_inter_preimage_eq_singleton (z : S) (w : T) :
    q ⁻¹' {q (u z)} ∩ p ⁻¹' {p (v w)} = {h.intersectionDiffeomorph hu hv hn (z, w)} := by
  ext x
  simp [h.eq_intersectionDiffeomorph_iff hu hv hn]

/-- The inverse of the intersection diffeomorphism follows the leaves of the two rulings through
`x` to the seeds. -/
@[simp]
theorem intersectionDiffeomorph_symm_apply (x : X) :
    (h.intersectionDiffeomorph hu hv hn).symm x =
      ((h.leafDiffeomorph hu hn).symm (q x), (h.swap.leafDiffeomorph hv hn).symm (p x)) := by
  refine (h.intersectionDiffeomorph hu hv hn).injective ?_
  -- `Diffeomorph.injective` states the goal through the coercion of the underlying `Equiv`;
  -- restate it with the diffeomorphism's own coercion, the form `apply_symm_apply` rewrites.
  change h.intersectionDiffeomorph hu hv hn _ = h.intersectionDiffeomorph hu hv hn _
  rw [Diffeomorph.apply_symm_apply, h.eq_intersectionDiffeomorph_iff,
    ← h.leafDiffeomorph_apply hu hn, ← h.swap.leafDiffeomorph_apply hv hn]
  exact ⟨(Diffeomorph.apply_symm_apply _ _).symm, (Diffeomorph.apply_symm_apply _ _).symm⟩

/-- Exchanging the two rulings and the two seeds exchanges the factors of the product. -/
theorem swap_intersectionDiffeomorph (z : S) (w : T) :
    h.swap.intersectionDiffeomorph hv hu hn (w, z) = h.intersectionDiffeomorph hu hv hn (z, w) :=
  (h.eq_intersectionDiffeomorph_iff hu hv hn).2
    ⟨h.swap.right_intersectionDiffeomorph hv hu hn (w, z),
      h.swap.left_intersectionDiffeomorph hv hu hn (w, z)⟩

/-- **The intersection diffeomorphism fixes the first seed.** If the seeds meet at
`u z₀ = v w₀`, then `F (z, w₀) = u z`. -/
theorem intersectionDiffeomorph_eq_left {z₀ : S} {w₀ : T} (h₀ : u z₀ = v w₀) (z : S) :
    h.intersectionDiffeomorph hu hv hn (z, w₀) = u z :=
  ((h.eq_intersectionDiffeomorph_iff hu hv hn).2
    ⟨rfl, by rw [← h₀, hu.apply_eq, hu.apply_eq]⟩).symm

/-- **The intersection diffeomorphism fixes the second seed.** If the seeds meet at
`u z₀ = v w₀`, then `F (z₀, w) = v w`. -/
theorem intersectionDiffeomorph_eq_right {z₀ : S} {w₀ : T} (h₀ : u z₀ = v w₀) (w : T) :
    h.intersectionDiffeomorph hu hv hn (z₀, w) = v w := by
  rw [← h.swap_intersectionDiffeomorph hu hv hn]
  exact h.swap.intersectionDiffeomorph_eq_left hv hu hn h₀.symm w

/-- The slice `S × {w}` is carried onto the fibre of `p` through `v w`. -/
theorem range_intersectionDiffeomorph_left (w : T) :
    range (fun z ↦ h.intersectionDiffeomorph hu hv hn (z, w)) = p ⁻¹' {p (v w)} := by
  refine Subset.antisymm
    (range_subset_iff.2 fun z ↦ h.right_intersectionDiffeomorph hu hv hn (z, w)) fun x hx ↦ ?_
  obtain ⟨z, hz⟩ := (h.bijective_comp hu).surjective (q x)
  exact ⟨z, ((h.eq_intersectionDiffeomorph_iff hu hv hn (y := (z, w))).2 ⟨hz.symm, hx⟩).symm⟩

/-- The slice `{z} × T` is carried onto the fibre of `q` through `u z`. -/
theorem range_intersectionDiffeomorph_right (z : S) :
    range (fun w ↦ h.intersectionDiffeomorph hu hv hn (z, w)) = q ⁻¹' {q (u z)} := by
  simpa only [h.swap_intersectionDiffeomorph hu hv hn] using
    h.swap.range_intersectionDiffeomorph_left hv hu hn z

/-- **The leaves of the second ruling as slices.** Every slice `S × {w}` of the intersection
diffeomorphism parametrizes the fibre of `p` through `v w`. In particular its tangent spaces are the
kernels of `dp`. -/
theorem isLeafParametrization_left (w : T) :
    IsLeafParametrization I JB KS n p (p (v w))
      (fun z ↦ h.intersectionDiffeomorph hu hv hn (z, w)) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  let F := h.intersectionDiffeomorph hu hv hn
  have hF : MDifferentiable (KS.prod KT) I F := F.contMDiff.mdifferentiable hn0
  have hinv (z : S) := F.isInvertible_mfderiv hn0 (x := (z, w))
  have hcont : ContMDiff KS I n (fun z ↦ F (z, w)) :=
    F.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  -- The slice stays in one fibre of `p`, and `p ∘ F` is `p ∘ v` in the second variable.
  have hd (z : S) (ζ : TangentSpace (KS.prod KT) (z, w)) :
      mfderiv I JB p (F (z, w)) (mfderiv (KS.prod KT) I F (z, w) ζ) =
        mfderiv KT JB (p ∘ v) w ζ.2 := by
    have hpv : MDifferentiable KT JB (p ∘ v) :=
      (h.contMDiff_right.comp hv.contMDiff).mdifferentiable hn0
    have hpF : p ∘ F = (p ∘ v) ∘ Prod.snd :=
      funext fun y ↦ h.right_intersectionDiffeomorph hu hv hn y
    rw [← mfderiv_comp_apply (z, w) (h.contMDiff_right.mdifferentiable hn0 _) (hF _), hpF,
      mfderiv_comp_apply (z, w) (hpv w) mdifferentiableAt_snd, mfderiv_snd]
    rfl
  have hslice (z : S) (ξ : TangentSpace KS z) :
      mfderiv KS I (fun z ↦ F (z, w)) z ξ =
        mfderiv (KS.prod KT) I F (z, w) ((ξ, 0) : TangentSpace KS z × TangentSpace KT w) :=
    (MDifferentiableAt.mfderiv_apply_inl_eq_of_eventuallyEq (hF (z, w)) .rfl ξ).symm
  refine ⟨hcont, fun z z' hz ↦ congrArg Prod.fst (F.injective hz),
    h.range_intersectionDiffeomorph_left hu hv hn w, fun z ↦ ?_, fun z ↦ le_antisymm ?_ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
    rw [hslice] at hξ
    exact congrArg Prod.fst ((injective_iff_map_eq_zero _).1 (hinv z).injective _ hξ)
  · rintro _ ⟨ξ, rfl⟩
    refine LinearMap.mem_ker.2 (((congrArg _ (hslice z ξ)).trans (hd z _)).trans (map_zero _))
  · intro α hα
    obtain ⟨ζ, rfl⟩ := (hinv z).surjective α
    have h2 : ζ.2 = 0 :=
      (injective_iff_map_eq_zero _).1 ((h.swap.leafDiffeomorph hv hn).isInvertible_mfderiv hn0
        (x := w)).injective _ (by
          rw [show ⇑(h.swap.leafDiffeomorph hv hn) = p ∘ v from
            funext (h.swap.leafDiffeomorph_apply hv hn)]
          exact (hd z ζ).symm.trans (LinearMap.mem_ker.1 hα))
    exact ⟨ζ.1, (hslice z ζ.1).trans (congrArg _ (Prod.ext rfl h2.symm))⟩

/-- Every slice `{z} × T` of the intersection diffeomorphism parametrizes the fibre of `q` through
`u z`. -/
theorem isLeafParametrization_right (z : S) :
    IsLeafParametrization I JA KT n q (q (u z))
      (fun w ↦ h.intersectionDiffeomorph hu hv hn (z, w)) := by
  simpa only [h.swap_intersectionDiffeomorph hu hv hn] using
    h.swap.isLeafParametrization_left hv hu hn z

end Intersection

/-! ### Dependence on parameters -/

section Family

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕂 EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners 𝕂 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP n P] [BoundarylessManifold IP P] {q : P → X → A} {p : P → X → B} {a : P → A}
  {b : P → B} {u : P → S → X} {v : P → T → X}

/-- **Smooth dependence of the intersection diffeomorphism on parameters.** Let the rulings `q t`,
`p t` and the seeds `u t`, `v t` depend on `t` in a manifold `P`, jointly `C^n`. Then the
intersection point `F t (z, w)` is jointly `C^n` in `(t, (z, w))`. By
`Diffeomorph.contMDiff_symm_family` the inverses `(F t)⁻¹ x` are then jointly `C^n` in `(t, x)`. -/
theorem contMDiff_intersectionDiffeomorph_family
    (h : ∀ t, IsTransverseRulingPair I JA JB n (q t) (p t))
    (hu : ∀ t, IsLeafParametrization I JB KS n (p t) (b t) (u t))
    (hv : ∀ t, IsLeafParametrization I JA KT n (q t) (a t) (v t)) (hn : 1 ≤ n)
    (hqs : ContMDiff (IP.prod I) JA n fun y : P × X ↦ q y.1 y.2)
    (hps : ContMDiff (IP.prod I) JB n fun y : P × X ↦ p y.1 y.2)
    (hus : ContMDiff (IP.prod KS) I n fun y : P × S ↦ u y.1 y.2)
    (hvs : ContMDiff (IP.prod KT) I n fun y : P × T ↦ v y.1 y.2) :
    ContMDiff (IP.prod (KS.prod KT)) I n fun y : P × (S × T) ↦
      (h y.1).intersectionDiffeomorph (hu y.1) (hv y.1) hn y.2 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕂 E
  -- The diffeomorphisms `x ↦ (q t x, p t x)` form a `C^n` family, hence so do their inverses.
  have hsymm := Diffeomorph.contMDiff_symm_family (f := fun t ↦ (h t).prodDiffeomorph hn)
    ((hqs.prodMk hps).congr fun y ↦ (h y.1).prodDiffeomorph_apply hn y.2) hn
  have hz : ContMDiff (IP.prod (KS.prod KT)) JA n fun y : P × (S × T) ↦ q y.1 (u y.1 y.2.1) :=
    hqs.comp (contMDiff_fst.prodMk (hus.comp
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))))
  have hw : ContMDiff (IP.prod (KS.prod KT)) JB n fun y : P × (S × T) ↦ p y.1 (v y.1 y.2.2) :=
    hps.comp (contMDiff_fst.prodMk (hvs.comp
      (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))
  refine (hsymm.comp (contMDiff_fst.prodMk (hz.prodMk hw))).congr fun y ↦ ?_
  exact (((h y.1).eq_intersectionDiffeomorph_iff (hu y.1) (hv y.1) hn).2
    ⟨(h y.1).left_prodDiffeomorph_symm hn _, (h y.1).right_prodDiffeomorph_symm hn _⟩).symm

end Family

end IsTransverseRulingPair

/-! ### The rulings of a product -/

section Product

/-- The projections of a product to its factors are a pair of transverse rulings, with leaves
the slices `{z} × T` and `S × {w}`. -/
theorem isTransverseRulingPair_fst_snd [FiniteDimensional 𝕂 ES] [FiniteDimensional 𝕂 ET] :
    IsTransverseRulingPair (KS.prod KT) KS KT n (Prod.fst : S × T → S) Prod.snd where
  contMDiff_left := contMDiff_fst
  contMDiff_right := contMDiff_snd
  bijective_prodMk := bijective_id
  eq_zero_of_mfderiv_eq_zero x ξ h₁ h₂ := by
    rw [mfderiv_fst] at h₁
    rw [mfderiv_snd] at h₂
    exact Prod.ext h₁ h₂
  finrank_eq := finrank_prod

/-- The slice `z ↦ (z, w)` of a product parametrizes a fibre of the second projection. -/
theorem isLeafParametrization_snd_prodMk (w : T) :
    IsLeafParametrization (KS.prod KT) KT KS n (Prod.snd : S × T → T) w fun z ↦ (z, w) where
  contMDiff := contMDiff_id.prodMk contMDiff_const
  injective _ _ h := congrArg Prod.fst h
  range_eq := by
    ext ⟨z, w'⟩
    simp [eq_comm]
  injective_mfderiv z := by
    rw [mfderiv_prod_left]
    exact LinearMap.inl_injective
  range_mfderiv_eq z := by
    rw [mfderiv_prod_left, mfderiv_snd]
    exact LinearMap.range_inl _ _ _

/-- The slice `w ↦ (z, w)` of a product parametrizes a fibre of the first projection. -/
theorem isLeafParametrization_fst_prodMk (z : S) :
    IsLeafParametrization (KS.prod KT) KS KT n (Prod.fst : S × T → S) z fun w ↦ (z, w) where
  contMDiff := contMDiff_const.prodMk contMDiff_id
  injective _ _ h := congrArg Prod.snd h
  range_eq := by
    ext ⟨z', w⟩
    simp [eq_comm]
  injective_mfderiv w := by
    rw [mfderiv_prod_right]
    exact LinearMap.inr_injective
  range_mfderiv_eq w := by
    rw [mfderiv_prod_right, mfderiv_fst]
    exact LinearMap.range_inr _ _ _

/-- For the rulings of a product by its slices, with the slices through `(z₀, w₀)` as seeds, the
intersection diffeomorphism is the identity. -/
@[simp]
theorem isTransverseRulingPair_fst_snd_intersectionDiffeomorph_apply [FiniteDimensional 𝕂 ES]
    [FiniteDimensional 𝕂 ET] [IsManifold KS n S] [IsManifold KT n T] [BoundarylessManifold KS S]
    [BoundarylessManifold KT T] (hn : 1 ≤ n)
    (z₀ : S) (w₀ : T) (y : S × T) :
    (isTransverseRulingPair_fst_snd (n := n)).intersectionDiffeomorph
      (isLeafParametrization_snd_prodMk (KS := KS) (KT := KT) w₀)
      (isLeafParametrization_fst_prodMk z₀) hn y = y :=
  ((isTransverseRulingPair_fst_snd.eq_intersectionDiffeomorph_iff
    (isLeafParametrization_snd_prodMk w₀) (isLeafParametrization_fst_prodMk z₀) hn (x := y)
    (y := y)).2 ⟨rfl, rfl⟩).symm

end Product

end TauCeti
