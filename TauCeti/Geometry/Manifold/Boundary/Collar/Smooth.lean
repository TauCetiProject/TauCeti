/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Instances.HalfLine
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Smooth collars of a manifold with boundary

A smooth collar of a manifold with boundary `M` is a smooth embedding `c : ∂M × [0, 1) → M`
with open image whose restriction to `∂M × {0}` is the inclusion of the boundary. Here `∂M`
carries the canonical manifold structure `TauCeti.boundaryChartedSpace`, modeled on
`EuclideanSpace ℝ (Fin n)`, and the depth parameter `[0, 1)` is the open subspace
`TauCeti.EuclideanHalfSpace.normalIioOpens 1` of the one-dimensional half-space model, so
`∂M × [0, 1)` is a manifold over `(𝓡 n).prod (𝓡∂ 1)`.

Since source and target have the same dimension, a smooth embedding with open image is the same
as an injective local diffeomorphism, and this is how the structure records it: the fields are
`IsLocalDiffeomorph`, injectivity and the zero-slice equation. Openness of the image and the
open-embedding property are consequences (`TauCeti.SmoothCollar.isOpen_range`,
`TauCeti.SmoothCollar.isOpenEmbedding`).

A collar is data rather than a property: a boundary has many collars, for example the
reparametrizations `TauCeti.SmoothCollar.reparam` of a given one. A smooth collar
forgets to the topological predicate `TauCeti.IsCollar` once its depth parameter is read as the
real interval `[0, 1)` (`TauCeti.SmoothCollar.isCollar`).

## Main definitions

* `TauCeti.SmoothCollar`: a `C^k` smooth collar of a manifold modeled on `EuclideanHalfSpace`.
* `TauCeti.SmoothCollar.opensRange`: its image, an open neighbourhood of the boundary.
* `TauCeti.SmoothCollar.diffeomorphOpensRange`: the collar as a diffeomorphism onto its image.
* `TauCeti.SmoothCollar.depth`, `TauCeti.SmoothCollar.retraction`: the depth `c (y, t) ↦ t` and
  the retraction `c (y, t) ↦ y` on the image of a collar, the components of the inverse of
  `diffeomorphOpensRange`.
* `TauCeti.SmoothCollar.opensRangeCongr`: the diffeomorphism between the images of two collars
  induced by a diffeomorphism of the boundaries, preserving depth.
* `TauCeti.SmoothCollar.precomp`: the collar precomposed with an injective local diffeomorphism of
  `∂M × [0, 1)` fixing the zero slice.
* `TauCeti.SmoothCollar.reparam`: the collar precomposed with `id × ψ` for an injective local
  diffeomorphism `ψ` of `[0, 1)` fixing `0`, a special case of `precomp`.
* `TauCeti.SmoothCollar.ofIsEmpty`: the empty collar of a manifold with empty boundary.

## Main results

* `TauCeti.SmoothCollar.isOpenEmbedding`: a smooth collar is an open embedding.
* `TauCeti.SmoothCollar.contMDiff_of_comp`: a map out of a collared manifold is `C^m` if it is
  `C^m` on the interior and composed with the collar.
* `TauCeti.SmoothCollar.boundary_subset_range`: its image contains the boundary.
* `TauCeti.SmoothCollar.apply_mem_interior_iff`: a point is sent to the interior exactly when its
  depth is nonzero.
* `TauCeti.SmoothCollar.prodMk_notMem_boundary_prod_iff`: a pair of points of two collars lies off
  the corner exactly when one of their depths is nonzero.
* `TauCeti.SmoothCollar.apply_mem_of_isClopen`: a smooth collar keeps the depth segment over a
  boundary point inside every clopen set containing that point.
* `TauCeti.SmoothCollar.isCollar`: a smooth collar is a topological collar of the boundary
  inclusion.
* `TauCeti.SmoothCollar.contMDiff_depth`, `TauCeti.SmoothCollar.contMDiff_retraction`: the depth
  and the retraction are `C^k`.
* `TauCeti.SmoothCollar.isClosed_image_depth_le`: the part of a collar of depth at most `t < 1` is
  closed when the boundary is compact and `M` is Hausdorff.
* `TauCeti.SmoothCollar.symm_apply_collar`: the inverse of a diffeomorphism carrying one collar to
  another carries the second back to the first.

The local smooth collars, defined near single boundary points, are
`TauCeti.IsProductCollarChart.diffeomorphProd`.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 4, Theorem 6.1.
* J. Lee, *Introduction to Smooth Manifolds*, Springer GTM 218, 2nd ed. (2013), Theorem 9.25.
-/

public section

noncomputable section

open Function Set Topology

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable (n k M) in
/-- A `C^k` **smooth collar** of a manifold with boundary `M`, modeled on the Euclidean
half-space: an injective `C^k` local diffeomorphism `c : ∂M × [0, 1) → M` whose zero slice is the
inclusion of the boundary. Equivalently, `c` is a `C^k` embedding with open image; openness is
`SmoothCollar.isOpen_range`.

The boundary carries the canonical manifold structure `boundaryChartedSpace`, and the depth
parameter is the open subspace `normalIioOpens 1` of the one-dimensional half-space model. -/
structure SmoothCollar where
  /-- The underlying map of a smooth collar. Use the coercion to a function instead. -/
  toFun : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 → M
  isLocalDiffeomorph' : IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k toFun
  injective' : Injective toFun
  apply_zero' : ∀ x, toFun (x, normalIioOpensZero one_pos) = x

namespace SmoothCollar

instance : FunLike (SmoothCollar n k M) (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) M where
  coe := toFun
  coe_injective c d h := by
    cases c
    cases d
    congr

/-- The structure field `toFun` is the coercion to a function. -/
@[simp]
theorem toFun_eq_coe (c : SmoothCollar n k M) : c.toFun = ⇑c := rfl

/-- The coercion of a smooth collar built from its fields is the underlying map. -/
@[simp]
theorem coe_mk (f : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 → M)
    (h₁ : IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k f) (h₂ : Injective f)
    (h₃ : ∀ x, f (x, normalIioOpensZero one_pos) = x) :
    ⇑(⟨f, h₁, h₂, h₃⟩ : SmoothCollar n k M) = f := rfl

/-- Two smooth collars with the same underlying map are equal. -/
@[ext]
theorem ext {c d : SmoothCollar n k M} (h : ∀ p, c p = d p) : c = d := DFunLike.ext _ _ h

variable (c : SmoothCollar n k M)

/-- A smooth collar is a `C^k` local diffeomorphism. -/
protected theorem isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k c :=
  c.isLocalDiffeomorph'

/-- A smooth collar is injective. -/
protected theorem injective : Injective c := c.injective'

/-- The zero slice of a smooth collar is the inclusion of the boundary. -/
@[simp]
theorem apply_zero (x : ↥((𝓡∂ (n + 1)).boundary M)) : c (x, normalIioOpensZero one_pos) = x :=
  c.apply_zero' x

/-- A smooth collar is `C^k`. -/
protected theorem contMDiff : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k c :=
  c.isLocalDiffeomorph.contMDiff

/-- A map out of a `C^k` manifold with a smooth collar `c` is `C^m`, for `m ≤ k`, as soon as it is
`C^m` on the interior and its composite with `c` is `C^m`. -/
theorem contMDiff_of_comp [IsManifold (𝓡∂ (n + 1)) k M] {E' H' Y : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace Y] [ChartedSpace H' Y] {m : WithTop ℕ∞} (hm : m ≤ k) {g : M → Y}
    (hi : ContMDiff (𝓡 (n + 1)) I' m (g ∘ (Subtype.val : (𝓡∂ (n + 1)).interior M → M)))
    (hc : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) I' m (g ∘ c)) : ContMDiff (𝓡∂ (n + 1)) I' m g := by
  intro x
  by_cases hx : x ∈ (𝓡∂ (n + 1)).interior M
  · exact ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (⟨x, hx⟩ : (𝓡∂ (n + 1)).interior M)
      |>.contMDiffAt_comp_iff hm).1 (hi _)
  rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hx
  simpa only [c.apply_zero] using
    (c.isLocalDiffeomorph (⟨x, hx⟩, normalIioOpensZero one_pos)).contMDiffAt_comp_iff hm |>.1 (hc _)

/-- A smooth collar is continuous. -/
protected theorem continuous : Continuous c := c.isLocalDiffeomorph.isLocalHomeomorph.continuous

/-- A smooth collar is an open embedding. -/
theorem isOpenEmbedding : IsOpenEmbedding c :=
  c.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective c.injective

/-- The image of a smooth collar is open. -/
theorem isOpen_range : IsOpen (range c) := c.isLocalDiffeomorph.isOpen_range

/-- The image of a smooth collar contains the boundary. -/
theorem boundary_subset_range : (𝓡∂ (n + 1)).boundary M ⊆ range c := fun x hx ↦
  ⟨(⟨x, hx⟩, normalIioOpensZero one_pos), c.apply_zero _⟩

/-- The image of a smooth collar, an open neighbourhood of the boundary. This is Mathlib's
`IsLocalDiffeomorph.image` of the underlying local diffeomorphism. -/
def opensRange : TopologicalSpace.Opens M := c.isLocalDiffeomorph.image

/-- The image of a smooth collar is the range of its underlying map. -/
@[simp]
theorem coe_opensRange : (c.opensRange : Set M) = range c := c.isLocalDiffeomorph.image_coe

/-- A point lies in the image of a smooth collar exactly when the collar reaches it. -/
@[simp]
theorem mem_opensRange {x : M} : x ∈ c.opensRange ↔ ∃ p, c p = x := (Iff.rfl)

/-- Every value of a smooth collar lies in its image. -/
theorem apply_mem_opensRange (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c p ∈ c.opensRange :=
  ⟨p, rfl⟩

/-- The image of a smooth collar is a neighbourhood of the boundary. -/
theorem opensRange_mem_nhdsSet : (c.opensRange : Set M) ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M) :=
  c.isOpen_range.mem_nhdsSet.2 c.boundary_subset_range

/-- **A smooth collar is a diffeomorphism onto its image**, the open subset `c.opensRange` with
the charts Mathlib restricts to it. -/
def diffeomorphOpensRange :
    (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) ≃ₘ^k⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯
      c.opensRange :=
  c.isLocalDiffeomorph.diffeomorphOfInjective c.injective

/-- The diffeomorphism onto the image of a smooth collar evaluates as the collar. -/
@[simp]
theorem coe_diffeomorphOpensRange_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    (c.diffeomorphOpensRange p : M) = c p :=
  c.isLocalDiffeomorph.coe_diffeomorphOfInjective_apply c.injective p

/-- The inverse of the diffeomorphism onto the image of a smooth collar sends a boundary point
to its zero slice. -/
@[simp]
theorem diffeomorphOpensRange_symm_apply_boundary (x : ↥((𝓡∂ (n + 1)).boundary M)) :
    c.diffeomorphOpensRange.symm ⟨x, c.mem_opensRange.2 ⟨_, c.apply_zero x⟩⟩ =
      (x, normalIioOpensZero one_pos) :=
  c.diffeomorphOpensRange.symm_apply_eq.2 (Subtype.ext (by simp))

section Comparison

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  (d : SmoothCollar n k N)
  (e : (𝓡∂ (n + 1)).boundary M ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ (𝓡∂ (n + 1)).boundary N)

/-- The prescribed boundary diffeomorphism identifies the two original collar images,
preserving inward depth. -/
def opensRangeCongr : c.opensRange ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ d.opensRange :=
  c.diffeomorphOpensRange.symm.trans
    ((e.prodCongr (Diffeomorph.refl (𝓡∂ 1) (normalIioOpens 1) k)).trans d.diffeomorphOpensRange)

/-- In collar coordinates, the comparison changes the boundary point and keeps the depth. -/
@[simp] theorem coe_opensRangeCongr_apply_collar
    (p : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    (c.opensRangeCongr d e (c.diffeomorphOpensRange p) : N) = d (e p.1, p.2) := by
  simp only [opensRangeCongr, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.symm_apply_apply, Diffeomorph.coe_prodCongr, Diffeomorph.coe_refl, Prod.map_apply',
    id_eq, coe_diffeomorphOpensRange_apply]

/-- The comparison extends the prescribed identification on the boundary. -/
@[simp] theorem coe_opensRangeCongr_apply_boundary (x : (𝓡∂ (n + 1)).boundary M) :
    (c.opensRangeCongr d e ⟨x, c.mem_opensRange.2 ⟨_, c.apply_zero x⟩⟩ : N) =
      (e x : N) := by
  have hx : c.diffeomorphOpensRange (x, normalIioOpensZero one_pos) =
      ⟨x, c.mem_opensRange.2 ⟨_, c.apply_zero x⟩⟩ := Subtype.ext (by simp)
  rw [← hx, coe_opensRangeCongr_apply_collar, d.apply_zero]

/-- The inverse comparison is induced by the inverse boundary diffeomorphism. -/
@[simp] theorem opensRangeCongr_symm :
    (c.opensRangeCongr d e).symm = d.opensRangeCongr c e.symm := by
  ext y
  simp only [opensRangeCongr, Diffeomorph.symm_trans', Diffeomorph.symm_refl,
    Diffeomorph.prodCongr_symm, Diffeomorph.coe_trans, Function.comp_apply]
  rfl

/-- The comparison induced by the identity of the boundary is the identity. -/
@[simp] theorem opensRangeCongr_refl :
    c.opensRangeCongr c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary M) k) =
      Diffeomorph.refl (𝓡∂ (n + 1)) c.opensRange k := by
  ext y
  simp [opensRangeCongr]

end Comparison

/-- A point of `∂M × [0, 1)` is sent to the boundary exactly when its depth is zero. -/
@[simp]
theorem apply_mem_boundary_iff (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c p ∈ (𝓡∂ (n + 1)).boundary M ↔ p.2 = normalIioOpensZero one_pos := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact congrArg Prod.snd (c.injective (c.apply_zero ⟨c p, h⟩).symm)
  · obtain ⟨x, t⟩ := p
    obtain rfl : t = normalIioOpensZero one_pos := h
    simp

/-- A point of `∂M × [0, 1)` is sent to the interior exactly when its depth is nonzero. -/
@[simp]
theorem apply_mem_interior_iff (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c p ∈ (𝓡∂ (n + 1)).interior M ↔ (p.2 : EuclideanHalfSpace 1).val 0 ≠ 0 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, c.apply_mem_boundary_iff, not_iff_not]
  refine ⟨fun h ↦ by simp [h], fun h ↦ Subtype.ext ?_⟩
  rw [coe_normalIioOpensZero, ← EuclideanHalfSpace.normalRay_normalCoord (p.2 : _), h,
    EuclideanHalfSpace.normalRay_zero]

section Pair

variable {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
  (d : SmoothCollar m k N)

/-- A pair of points of two collars lies off the corner `∂M × ∂N` exactly when one of their
collar depths is nonzero. -/
theorem prodMk_notMem_boundary_prod_iff
    (x : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1)
    (y : ↥((𝓡∂ (m + 1)).boundary N) × normalIioOpens 1) :
    (c x, d y) ∉ ((𝓡∂ (n + 1)).boundary M) ×ˢ ((𝓡∂ (m + 1)).boundary N) ↔
      (x.2 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨ (y.2 : EuclideanHalfSpace 1).val 0 ≠ 0 := by
  rw [mem_prod, not_and_or, ← mem_compl_iff, ← mem_compl_iff, ModelWithCorners.compl_boundary,
    ModelWithCorners.compl_boundary, c.apply_mem_interior_iff, d.apply_mem_interior_iff]

end Pair

/-- A smooth collar sends the depth segment over a boundary point into every clopen set
containing that point: the segment is connected and starts at the point. -/
theorem apply_mem_of_isClopen {S : Set M} (hS : IsClopen S) {x : ↥((𝓡∂ (n + 1)).boundary M)}
    (hx : (x : M) ∈ S) (t : normalIioOpens 1) : c (x, t) ∈ S := by
  have hpre : IsClopen ((fun s ↦ c (x, s)) ⁻¹' S) :=
    hS.preimage (c.continuous.comp (Continuous.prodMk_right x))
  exact eq_univ_iff_forall.1 (hpre.eq_univ ⟨normalIioOpensZero one_pos, by simpa using hx⟩) t

/-- **A smooth collar is a topological collar** of the boundary inclusion, once its depth
parameter is read as the real interval `[0, 1)` through `homeomorphNormalIioOpens`. -/
theorem isCollar :
    IsCollar (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M)
      (c ∘ Prod.map id (homeomorphNormalIioOpens 1).symm) :=
  ⟨c.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap (homeomorphNormalIioOpens 1).symm.isOpenEmbedding),
    fun _ ↦ by simp⟩

include c in
/-- The boundary inclusion of a manifold with a smooth collar is topologically collared. -/
theorem isCollared : IsCollared (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) :=
  c.isCollar.isCollared

/-- The part of the collar of depth at most `t < 1` is closed, since the boundary is compact. -/
theorem isClosed_image_depth_le [T2Space M] [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)] {t : ℝ}
    (ht : t < 1) :
    IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ t}) := by
  have h := c.isCollar.isCompact_image_le ht
  -- The collar `c.isCollar` reads the depth in `Ico 0 1`; translate the depth condition.
  have heq : {p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 |
      (p.2 : EuclideanHalfSpace 1).val 0 ≤ t} =
        Prod.map id (homeomorphNormalIioOpens 1).symm '' {p | (p.2 : ℝ) ≤ t} := by
    ext p
    refine ⟨fun hp ↦ ⟨(p.1, homeomorphNormalIioOpens 1 p.2), by simpa using hp, by simp⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    simpa using And.intro hq (q.2.property.1.trans hq)
  rw [heq, ← image_comp]
  exact h.isClosed

/-- **Changing the coordinates of a collar.** Precomposing a smooth collar with an injective `C^k`
local diffeomorphism of `∂M × [0, 1)` which fixes the zero slice gives a smooth collar. -/
def precomp
    (ψ : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 →
      ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1)
    (hψ : IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) k ψ) (hψi : Injective ψ)
    (hψ0 : ∀ x, ψ (x, normalIioOpensZero one_pos) = (x, normalIioOpensZero one_pos)) :
    SmoothCollar n k M where
  toFun := c ∘ ψ
  isLocalDiffeomorph' p := (hψ p).comp _ _ (c.isLocalDiffeomorph _)
  injective' := c.injective.comp hψi
  apply_zero' x := by rw [comp_apply, hψ0, c.apply_zero]

section Precomp

variable
  {ψ : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 →
    ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1}
  (hψ : IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) k ψ) (hψi : Injective ψ)
  (hψ0 : ∀ x, ψ (x, normalIioOpensZero one_pos) = (x, normalIioOpensZero one_pos))

/-- The precomposed collar evaluates the collar after `ψ`. -/
@[simp]
theorem precomp_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c.precomp ψ hψ hψi hψ0 p = c (ψ p) := (rfl)

/-- The precomposed collar is the composition of the collar with `ψ`. -/
theorem coe_precomp : ⇑(c.precomp ψ hψ hψi hψ0) = c ∘ ψ :=
  funext fun p ↦ c.precomp_apply hψ hψi hψ0 p

/-- The image of the precomposed collar is the image under the collar of `range ψ`. -/
theorem range_precomp : range (c.precomp ψ hψ hψi hψ0) = c '' range ψ := by
  rw [coe_precomp, range_comp]

/-- Precomposing a collar can only shrink its image. -/
theorem opensRange_precomp_le : (c.precomp ψ hψ hψi hψ0).opensRange ≤ c.opensRange := by
  rw [← SetLike.coe_subset_coe, coe_opensRange, coe_opensRange, range_precomp]
  exact image_subset_range _ _

/-- Precomposing with a surjective `ψ` does not change the image of a collar. -/
theorem opensRange_precomp (hψs : Surjective ψ) :
    (c.precomp ψ hψ hψi hψ0).opensRange = c.opensRange :=
  SetLike.coe_injective <| by
    rw [coe_opensRange, coe_opensRange, range_precomp, hψs.range_eq, image_univ]

end Precomp

/-- **Reparametrizing the depth of a collar.** Precomposing a smooth collar with `id × ψ` for an
injective `C^k` local diffeomorphism `ψ` of `[0, 1)` fixing `0` gives a smooth collar. -/
def reparam (ψ : normalIioOpens 1 → normalIioOpens 1) (hψ : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) k ψ)
    (hψi : Injective ψ) (hψ0 : ψ (normalIioOpensZero one_pos) = normalIioOpensZero one_pos) :
    SmoothCollar n k M :=
  c.precomp (Prod.map id ψ) ((Diffeomorph.refl (𝓡 n) _ k).isLocalDiffeomorph.prodMap hψ)
    (injective_id.prodMap hψi) fun x ↦ by simp [hψ0]

variable {ψ : normalIioOpens 1 → normalIioOpens 1} (hψ : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) k ψ)
  (hψi : Injective ψ) (hψ0 : ψ (normalIioOpensZero one_pos) = normalIioOpensZero one_pos)

/-- The reparametrized collar is the collar precomposed with `id × ψ`. -/
@[simp]
theorem reparam_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c.reparam ψ hψ hψi hψ0 p = c (p.1, ψ p.2) := (rfl)

/-- Reparametrizing the depth of a collar can only shrink its image. -/
theorem opensRange_reparam_le : (c.reparam ψ hψ hψi hψ0).opensRange ≤ c.opensRange :=
  c.opensRange_precomp_le _ _ _

/-- The image of the reparametrized collar is the image under the collar of `∂M × range ψ`. -/
theorem range_reparam : range (c.reparam ψ hψ hψi hψ0) = c '' (univ ×ˢ range ψ) :=
  (c.range_precomp _ _ _).trans (by rw [range_prodMap, range_id])

/-- Reparametrizing the depth by a surjective `ψ` does not change the image of a collar. -/
theorem opensRange_reparam (hψs : Surjective ψ) :
    (c.reparam ψ hψ hψi hψ0).opensRange = c.opensRange :=
  c.opensRange_precomp _ _ _ (surjective_id.prodMap hψs)

/-! ### Depth and retraction on the image of a collar -/

section DepthRetraction

/-- The depth `t` of a point `c (y, t)` of the image of a smooth collar. -/
def depth (x : c.opensRange) : ℝ :=
  ((c.diffeomorphOpensRange.symm x).2 : EuclideanHalfSpace 1).val 0

/-- The collar retraction `c (y, t) ↦ y` of the image of a smooth collar onto the boundary. -/
def retraction (x : c.opensRange) : ↥((𝓡∂ (n + 1)).boundary M) :=
  (c.diffeomorphOpensRange.symm x).1

/-- The inverse of the diffeomorphism onto the image of a collar sends `c p` back to `p`. -/
@[simp]
theorem diffeomorphOpensRange_symm_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c.diffeomorphOpensRange.symm ⟨c p, c.apply_mem_opensRange p⟩ = p :=
  c.diffeomorphOpensRange.symm_apply_eq.2 (Subtype.ext (by simp))

/-- A point of the image of a collar is the collar applied to its retraction and its depth
coordinates. -/
@[simp]
theorem apply_diffeomorphOpensRange_symm (x : c.opensRange) :
    c (c.diffeomorphOpensRange.symm x) = x :=
  c.isLocalDiffeomorph.apply_diffeomorphOfInjective_symm c.injective x

/-- The depth of `c (y, t)` is `t`. -/
@[simp]
theorem depth_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c.depth ⟨c p, c.apply_mem_opensRange p⟩ = (p.2 : EuclideanHalfSpace 1).val 0 := by
  simp [depth]

/-- The collar retraction sends `c (y, t)` to `y`. -/
@[simp]
theorem retraction_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c.retraction ⟨c p, c.apply_mem_opensRange p⟩ = p.1 := by
  simp [retraction]

/-- The depth of a point known to be `c q` is the depth of `q`. -/
theorem depth_eq_of_apply_eq {q : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1} {x : M}
    {hx : x ∈ c.opensRange} (h : c q = x) :
    c.depth ⟨x, hx⟩ = (q.2 : EuclideanHalfSpace 1).val 0 := by
  subst h
  exact c.depth_apply q

/-- The retraction of a point known to be `c q` is the boundary point of `q`. -/
theorem retraction_eq_of_apply_eq {q : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1} {x : M}
    {hx : x ∈ c.opensRange} (h : c q = x) : c.retraction ⟨x, hx⟩ = q.1 := by
  subst h
  exact c.retraction_apply q

/-- The depth is nonnegative. -/
theorem depth_nonneg (x : c.opensRange) : 0 ≤ c.depth x :=
  ((c.diffeomorphOpensRange.symm x).2 : EuclideanHalfSpace 1).property

/-- The depth is less than `1`. -/
theorem depth_lt_one (x : c.opensRange) : c.depth x < 1 :=
  mem_normalIioOpens.1 (c.diffeomorphOpensRange.symm x).2.property

/-- The depth vanishes exactly on the boundary. -/
@[simp]
theorem depth_eq_zero_iff (x : c.opensRange) :
    c.depth x = 0 ↔ (x : M) ∈ (𝓡∂ (n + 1)).boundary M := by
  have h := c.apply_mem_interior_iff (c.diffeomorphOpensRange.symm x)
  rw [c.apply_diffeomorphOpensRange_symm] at h
  simpa [depth, ← ModelWithCorners.compl_boundary, not_iff_not] using h.symm

/-- The collar retraction fixes the boundary. -/
@[simp]
theorem retraction_boundary (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    c.retraction ⟨y, c.mem_opensRange.2 ⟨_, c.apply_zero y⟩⟩ = y := by
  simpa using c.retraction_apply (y, normalIioOpensZero one_pos)

/-- The depth on the image of a collar is `C^k`. -/
theorem contMDiff_depth : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k c.depth :=
  EuclideanHalfSpace.contMDiff_val_zero.comp (contMDiff_subtypeVal.comp
    (contMDiff_snd.comp c.diffeomorphOpensRange.symm.contMDiff))

/-- The collar retraction is `C^k`. -/
theorem contMDiff_retraction : ContMDiff (𝓡∂ (n + 1)) (𝓡 n) k c.retraction :=
  contMDiff_fst.comp c.diffeomorphOpensRange.symm.contMDiff

section Comparison

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  (d : SmoothCollar n k N)
  (e : (𝓡∂ (n + 1)).boundary M ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ (𝓡∂ (n + 1)).boundary N)

/-- The comparison of two collar images preserves the depth. -/
@[simp]
theorem depth_opensRangeCongr (x : c.opensRange) :
    d.depth (c.opensRangeCongr d e x) = c.depth x := by
  simp [depth, opensRangeCongr]

/-- The comparison of two collar images intertwines the retractions with the boundary
diffeomorphism. -/
@[simp]
theorem retraction_opensRangeCongr (x : c.opensRange) :
    d.retraction (c.opensRangeCongr d e x) = e (c.retraction x) := by
  simp [retraction, opensRangeCongr]

end Comparison

end DepthRetraction

section Empty

variable [IsEmpty ((𝓡∂ (n + 1)).boundary M)]

variable (n k M) in
/-- **The empty collar.** A manifold with empty boundary has a smooth collar, the empty map. -/
def ofIsEmpty : SmoothCollar n k M where
  toFun p := isEmptyElim p.1
  isLocalDiffeomorph' p := isEmptyElim p.1
  injective' p := isEmptyElim p.1
  apply_zero' x := isEmptyElim x

/-- A manifold with empty boundary has exactly one smooth collar. -/
instance : Unique (SmoothCollar n k M) where
  default := ofIsEmpty n k M
  uniq _ := ext fun p ↦ isEmptyElim p.1

end Empty

section Diffeomorph

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  {φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'}

/-- The inverse of a diffeomorphism carrying the collar `c` to the collar `c'` carries `c'`
to `c`. -/
theorem symm_apply_collar {c : SmoothCollar n k M} {c' : SmoothCollar n k M'}
    (hc : ∀ p, φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (p : ↥((𝓡∂ (n + 1)).boundary M') × normalIioOpens 1) :
    φ.symm (c' p) = c (φ.symm.restrictBoundary p.1, p.2) := by
  rw [← φ.symm_apply_apply (c _), hc, Diffeomorph.restrictBoundary_symm,
    Diffeomorph.apply_symm_apply]

end Diffeomorph

end SmoothCollar

end TauCeti
