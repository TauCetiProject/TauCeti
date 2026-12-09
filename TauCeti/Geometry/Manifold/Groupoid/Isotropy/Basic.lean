/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.ConstantRank.Level
public import TauCeti.Geometry.Manifold.Groupoid.AnchorRank
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Topology.CategoryTheory.Groupoid.Isotropy
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Isotropy Lie groups of a Lie groupoid

The isotropy group `TauCeti.Isotropy C x` of a groupoid `C` at an object `x` consists of the total
arrows with source and target `x`, with product `g * h = h ≫ g` (see
`TauCeti.CategoryTheory.Groupoid.Isotropy`) and the subspace topology of the total arrows (see
`TauCeti.Topology.CategoryTheory.Groupoid.Isotropy`).

For a Lie groupoid `C` with object model `I` and arrow model `J`, the isotropy group at `x` is the
level over `x` of the target map `t` restricted to the source fibre `s⁻¹(x)`. This restriction has
constant rank, the **anchor rank** `TauCeti.IsLieGroupoid.anchorRank I J x`
(`TauCeti.IsLieGroupoid.mfderivRank_target_sourceFiber_eq_anchorRank`, see
`TauCeti.Geometry.Manifold.Groupoid.AnchorRank`).

The constant-rank level theorem `TauCeti.exists_constantRankFiber_smoothEmbedding` therefore makes
the isotropy group an embedded submanifold of the source fibre
(`TauCeti.IsLieGroupoid.isotropyChartedSpace`,
`TauCeti.IsLieGroupoid.isSmoothEmbedding_isotropyToSourceFiber`), tangent to the kernel of the
differential of `t` on the source fibre
(`TauCeti.IsLieGroupoid.range_mfderiv_isotropyToSourceFiber`). Its tangent space at `g` inside the
tangent space of the arrows is `ker ds_g ⊓ ker dt_g`
(`TauCeti.IsLieGroupoid.range_mfderiv_isotropyArrow`). It is closed in the source fibre, Hausdorff
and second-countable, and maps into it are `C^n` exactly when they are `C^n` into the arrows
(`TauCeti.IsLieGroupoid.contMDiff_isotropy_iff`, and on a set
`TauCeti.IsLieGroupoid.contMDiffOn_isotropy_iff`). Composition and inversion of arrows are smooth,
so the isotropy group is a Lie group (`TauCeti.IsLieGroupoid.lieGroup_isotropy`). No
Hausdorffness of the total arrows is needed: the source fibres of a Lie groupoid are Hausdorff by
definition.

For the same reason conjugation `g ↦ f g f⁻¹` along an arrow `f : x ⟶ y`, the group isomorphism
`TauCeti.Isotropy.conj f`, is smooth (`TauCeti.IsLieGroupoid.contMDiff_isotropyConj`), so it is an
isomorphism of Lie groups from the isotropy group at `x` onto the isotropy group at `y`
(`TauCeti.IsLieGroupoid.isotropyConjDiffeomorph`). Changing `f` changes it by an inner automorphism
of the isotropy group at `y` (`TauCeti.Isotropy.conj_eq_trans_mulAutConj`).

## Main definitions

* `TauCeti.IsLieGroupoid.isotropyChartedSpace I J x`: the constant-rank level atlas on the isotropy
  group at `x`.
* `TauCeti.IsLieGroupoid.isotropyConjDiffeomorph I J f`: conjugation along an arrow `f : x ⟶ y`,
  as a diffeomorphism between the isotropy groups at `x` and `y`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Theorem 5.4.
-/

public section

open CategoryTheory Function Module Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace IsLieGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)]
  [IsLieGroupoid I J C]

/-- The constant-rank level atlas on the level over `x` of the target map on the source fibre over
`x`. -/
@[instance_reducible]
private noncomputable def levelChartedSpace (x : C) :
    ChartedSpace (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      {a : {a : Quiver.Total C // a.left = x} //
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a = x} :=
  letI := sourceFiberChartedSpace I J x
  haveI := isManifold_sourceFiber I J x
  constantRankFiberChartedSpace (contMDiff_target_sourceFiber I J x).contMDiffOn isOpen_univ
    (by simp) (fun _ _ ↦ Set.mem_univ _)
    (fun a _ ↦ mfderivRank_target_sourceFiber_eq_anchorRank I J x a)

private theorem isManifold_level (x : C) :
    letI := levelChartedSpace I J x
    IsManifold 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      ∞ {a : {a : Quiver.Total C // a.left = x} //
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a = x} :=
  letI := sourceFiberChartedSpace I J x
  haveI := isManifold_sourceFiber I J x
  isManifold_constantRankFiber (contMDiff_target_sourceFiber I J x).contMDiffOn isOpen_univ
    (by simp) (fun _ _ ↦ Set.mem_univ _)
    (fun a _ ↦ mfderivRank_target_sourceFiber_eq_anchorRank I J x a)

private theorem isSmoothEmbedding_coe_level (x : C) :
    letI := sourceFiberChartedSpace I J x
    letI := levelChartedSpace I J x
    Manifold.IsSmoothEmbedding
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) ∞
      (Subtype.val : {a : {a : Quiver.Total C // a.left = x} //
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a = x} → _) :=
  letI := sourceFiberChartedSpace I J x
  haveI := isManifold_sourceFiber I J x
  isSmoothEmbedding_coe_constantRankFiber (contMDiff_target_sourceFiber I J x).contMDiffOn
    isOpen_univ (by simp) (fun _ _ ↦ Set.mem_univ _)
    (fun a _ ↦ mfderivRank_target_sourceFiber_eq_anchorRank I J x a)

private theorem range_mfderiv_coe_level (x : C) :
    letI := sourceFiberChartedSpace I J x
    letI := levelChartedSpace I J x
    ∀ z : {a : {a : Quiver.Total C // a.left = x} //
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a = x},
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) Subtype.val z).range =
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
          (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) z.val).ker :=
  letI := sourceFiberChartedSpace I J x
  haveI := isManifold_sourceFiber I J x
  range_mfderiv_coe_constantRankFiber (contMDiff_target_sourceFiber I J x).contMDiffOn
    isOpen_univ (by simp) (fun _ _ ↦ Set.mem_univ _)
    (fun a _ ↦ mfderivRank_target_sourceFiber_eq_anchorRank I J x a)

/-- The smooth atlas on the isotropy group at `x`, pulled back from the constant-rank level
manifold `TauCeti.constantRankFiberChartedSpace` of the target map on the source fibre over `x`.
Its dimension is `dim(arrows) - dim(objects) - anchorRank I J x`. It is not a global instance. -/
@[instance_reducible]
noncomputable def isotropyChartedSpace (x : C) :
    ChartedSpace (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      (Isotropy C x) :=
  letI := levelChartedSpace I J x
  (Isotropy.homeomorphLevel x).pullbackChartedSpace

/-- The isotropy group at `x`, with its constant-rank level atlas, is a smooth manifold. -/
theorem isManifold_isotropy (x : C) :
    letI := isotropyChartedSpace I J x
    IsManifold 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      ∞ (Isotropy C x) :=
  letI := levelChartedSpace I J x
  haveI := isManifold_level I J x
  (Isotropy.homeomorphLevel x).pullback_isManifold _ _

/-- The isotropy group at `x` is a smoothly embedded submanifold of the source fibre over `x`. -/
theorem isSmoothEmbedding_isotropyToSourceFiber (x : C) :
    letI := isotropyChartedSpace I J x
    letI := sourceFiberChartedSpace I J x
    Manifold.IsSmoothEmbedding
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) ∞
      (Isotropy.toSourceFiber : Isotropy C x → {a : Quiver.Total C // a.left = x}) := by
  let := sourceFiberChartedSpace I J x
  let := levelChartedSpace I J x
  let := isotropyChartedSpace I J x
  have := isManifold_isotropy I J x
  have h := isSmoothEmbedding_comp_diffeomorph
    ((Isotropy.homeomorphLevel x).pullbackDiffeomorph _ _) (isSmoothEmbedding_coe_level I J x)
  rwa [Homeomorph.coe_pullbackDiffeomorph, Isotropy.val_comp_homeomorphLevel] at h

/-- Inside the tangent space of the source fibre over `x`, the tangent space of the isotropy group
at `g` is the kernel of the differential of the target map on the source fibre. -/
theorem range_mfderiv_isotropyToSourceFiber (x : C) (g : Isotropy C x) :
    letI := isotropyChartedSpace I J x
    letI := sourceFiberChartedSpace I J x
    LinearMap.range (mfderiv
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) Isotropy.toSourceFiber g).toLinearMap =
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) g.toSourceFiber).ker := by
  let := sourceFiberChartedSpace I J x
  let := levelChartedSpace I J x
  let := isotropyChartedSpace I J x
  -- `toSourceFiber` is the level inclusion after the pulled-back diffeomorphism onto the level.
  have h := (((Isotropy.homeomorphLevel x).pullbackDiffeomorph
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      ∞).isLocalDiffeomorph g).range_mfderiv_comp
    (I' := 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) (g := Subtype.val) (by simp)
  rw [Homeomorph.coe_pullbackDiffeomorph, Isotropy.val_comp_homeomorphLevel,
    range_mfderiv_coe_level, Isotropy.coe_homeomorphLevel_apply] at h
  exact h

/-- **Universal property of the isotropy group, on a set.** A map into the isotropy group at `x` is
`C^n` on a set, for `n ≤ ∞`, exactly when the underlying arrows are a `C^n` function of the point on
that set. -/
theorem contMDiffOn_isotropy_iff (x : C) {F G X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [TopologicalSpace X] [ChartedSpace G X]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : X → Isotropy C x} {s : Set X} :
    letI := isotropyChartedSpace I J x
    ContMDiffOn K
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ) n
        f s ↔
      ContMDiffOn K J n (fun p ↦ (f p).arrow) s := by
  let := isotropyChartedSpace I J x
  have := isManifold_isotropy I J x
  let := sourceFiberChartedSpace I J x
  have := isManifold_sourceFiber I J x
  rw [((isSmoothEmbedding_isotropyToSourceFiber I J x).of_le hn).contMDiffOn_iff_comp,
    ((isSmoothEmbedding_coe_sourceFiber I J x).of_le hn).contMDiffOn_iff_comp]
  simp only [Function.comp_def, Isotropy.coe_toSourceFiber]

/-- **Universal property of the isotropy group.** A map into the isotropy group at `x` is `C^n`,
for `n ≤ ∞`, exactly when the underlying arrows are a `C^n` function of the point. -/
theorem contMDiff_isotropy_iff (x : C) {F G X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [TopologicalSpace X] [ChartedSpace G X]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : X → Isotropy C x} :
    letI := isotropyChartedSpace I J x
    ContMDiff K
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ) n
        f ↔
      ContMDiff K J n fun p ↦ (f p).arrow := by
  let := isotropyChartedSpace I J x
  rw [← contMDiffOn_univ, contMDiffOn_isotropy_iff I J x hn, contMDiffOn_univ]

/-- The underlying arrow map of the isotropy group at `x` is smooth. -/
theorem contMDiff_isotropyArrow (x : C) :
    letI := isotropyChartedSpace I J x
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      J ∞ (Isotropy.arrow : Isotropy C x → Quiver.Total C) :=
  letI := isotropyChartedSpace I J x
  (contMDiff_isotropy_iff I J x le_rfl).1 contMDiff_id

/-- **The isotropy group of a Lie groupoid is a Lie group.** With its constant-rank level atlas,
the isotropy group at `x` has smooth multiplication `(g, h) ↦ h ≫ g` and smooth inversion. -/
theorem lieGroup_isotropy (x : C) :
    letI := isotropyChartedSpace I J x
    LieGroup 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      ∞ (Isotropy C x) := by
  let := isotropyChartedSpace I J x
  have := isManifold_isotropy I J x
  have harrow := contMDiff_isotropyArrow I J x
  exact
    { contMDiff_mul := (contMDiff_isotropy_iff I J x le_rfl).2 <|
        ContMDiff.totalComp I J C le_rfl (harrow.comp contMDiff_snd) (harrow.comp contMDiff_fst)
          fun p ↦ p.2.right_eq.trans p.1.left_eq.symm
      contMDiff_inv := (contMDiff_isotropy_iff I J x le_rfl).2 <|
        (contMDiff_inverse (I := I) (J := J) (C := C)).comp harrow }

/-- Conjugation `g ↦ f g f⁻¹` along an arrow `f : x ⟶ y` is smooth from the isotropy group at `x`
to the isotropy group at `y`. -/
theorem contMDiff_isotropyConj {x y : C} (f : x ⟶ y) :
    letI := isotropyChartedSpace I J x
    letI := isotropyChartedSpace I J y
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J y) → ℝ) ∞
      (Isotropy.conj f) := by
  let := isotropyChartedSpace I J x
  let := isotropyChartedSpace I J y
  have harrow := contMDiff_isotropyArrow I J x
  refine (contMDiff_isotropy_iff I J y le_rfl).2 ?_
  simp only [Isotropy.arrow_conj_apply]
  exact ContMDiff.totalComp I J C le_rfl
    (ContMDiff.totalComp I J C le_rfl contMDiff_const harrow fun g ↦ g.left_eq.symm)
    contMDiff_const fun g ↦ (Quiver.Total.comp_right _ _ _).trans g.right_eq

/-- **Conjugation along an arrow is an isomorphism of isotropy Lie groups.** For an arrow
`f : x ⟶ y`, conjugation `g ↦ f g f⁻¹` is a diffeomorphism from the isotropy group at `x` onto the
isotropy group at `y`. Its underlying map is the group isomorphism `TauCeti.Isotropy.conj f`
(`TauCeti.IsLieGroupoid.coe_isotropyConjDiffeomorph`). -/
noncomputable def isotropyConjDiffeomorph {x y : C} (f : x ⟶ y) :
    letI := isotropyChartedSpace I J x
    letI := isotropyChartedSpace I J y
    Diffeomorph
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J y) → ℝ)
      (Isotropy C x) (Isotropy C y) ∞ :=
  letI := isotropyChartedSpace I J x
  letI := isotropyChartedSpace I J y
  { toEquiv := (Isotropy.conj f).toEquiv
    contMDiff_toFun := contMDiff_isotropyConj I J f
    contMDiff_invFun := by
      have h := contMDiff_isotropyConj I J (inv f)
      rwa [← Isotropy.conj_symm, ← MulEquiv.coe_toEquiv_symm] at h }

/-- The underlying map of the isotropy conjugation diffeomorphism is the group isomorphism
`TauCeti.Isotropy.conj f`. -/
@[simp]
theorem coe_isotropyConjDiffeomorph {x y : C} (f : x ⟶ y) :
    letI := isotropyChartedSpace I J x
    letI := isotropyChartedSpace I J y
    ⇑(isotropyConjDiffeomorph I J f) = Isotropy.conj f :=
  (rfl)

/-- The inverse of conjugation along `f` is conjugation along `inv f`. -/
@[simp]
theorem isotropyConjDiffeomorph_symm {x y : C} (f : x ⟶ y) :
    letI := isotropyChartedSpace I J x
    letI := isotropyChartedSpace I J y
    (isotropyConjDiffeomorph I J f).symm = isotropyConjDiffeomorph I J (inv f) :=
  letI := isotropyChartedSpace I J x
  letI := isotropyChartedSpace I J y
  Diffeomorph.ext fun g ↦ EquivLike.injective (isotropyConjDiffeomorph I J f) <| by
    rw [Diffeomorph.apply_symm_apply, coe_isotropyConjDiffeomorph, coe_isotropyConjDiffeomorph,
      ← Isotropy.conj_symm, MulEquiv.apply_symm_apply]

/-- **The tangent space of the isotropy group.** Inside the tangent space of the arrows at an
isotropy arrow `g`, the tangent space of the isotropy group is `ker ds_g ⊓ ker dt_g`. -/
theorem range_mfderiv_isotropyArrow (x : C) (g : Isotropy C x) :
    letI := isotropyChartedSpace I J x
    LinearMap.range (mfderiv
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ) J
        (Isotropy.arrow : Isotropy C x → Quiver.Total C) g).toLinearMap =
      (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g.arrow).ker ⊓
        (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) g.arrow).ker := by
  let := sourceFiberChartedSpace I J x
  have := isManifold_sourceFiber I J x
  let := isotropyChartedSpace I J x
  have := isManifold_isotropy I J x
  have hval := (isSmoothEmbedding_coe_sourceFiber I J x).contMDiff.mdifferentiable (by simp)
    g.toSourceFiber
  have hsf := (isSmoothEmbedding_isotropyToSourceFiber I J x).contMDiff.mdifferentiable (by simp) g
  -- `d(arrow) = d(val) ∘ d(toSourceFiber)`, with `range d(val) = ker ds` and
  -- `range d(toSourceFiber) = ker (dt ∘ d(val))`.
  have harrow : mfderiv
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ) J
      (Isotropy.arrow : Isotropy C x → Quiver.Total C) g =
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val g.toSourceFiber).comp
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) Isotropy.toSourceFiber g) := by
    rw [← Isotropy.val_comp_toSourceFiber]
    exact mfderiv_comp g hval hsf
  have hT : mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
      (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) g.toSourceFiber =
      (mfderiv J I Quiver.Total.right (g.toSourceFiber : Quiver.Total C)).comp
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val g.toSourceFiber) :=
    mfderiv_comp g.toSourceFiber ((contMDiff_target I J C).mdifferentiable (by simp) _) hval
  rw [← Isotropy.coe_toSourceFiber, harrow, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, range_mfderiv_isotropyToSourceFiber, hT]
  -- `ker (dt ∘ d(val))` is `comap d(val) (ker dt)` (`LinearMap.ker_comp`), up to identifying the
  -- tangent spaces of the source fibre and of the arrows, which `rw` cannot see through.
  exact (Submodule.map_comap_eq _
    (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) g.toSourceFiber).ker).trans
      (congrArg (· ⊓ _) (range_mfderiv_coe_sourceFiber I J x g.toSourceFiber))

include I J in
/-- The isotropy group at `x` is Hausdorff, as a subspace of the Hausdorff source fibre over `x`. -/
theorem t2Space_isotropy (x : C) : T2Space (Isotropy C x) :=
  have := t2Space_sourceFiber (I := I) (J := J) (C := C) x
  Isotropy.isEmbedding_toSourceFiber.t2Space

include I J in
/-- The isotropy group at `x` is second-countable, as a subspace of the arrows. -/
theorem secondCountableTopology_isotropy (x : C) : SecondCountableTopology (Isotropy C x) :=
  have := secondCountableTopology_arrows (I := I) (J := J) (C := C)
  Isotropy.isEmbedding_arrow.secondCountableTopology

include I J in
/-- The isotropy group at `x` is a closed subspace of the source fibre over `x`: it is the level
over `x` of the target map into the Hausdorff object manifold. -/
theorem isClosedEmbedding_isotropyToSourceFiber (x : C) :
    IsClosedEmbedding
      (Isotropy.toSourceFiber : Isotropy C x → {a : Quiver.Total C // a.left = x}) :=
  have := t2Space_objects (I := I) (J := J) (C := C)
  ⟨Isotropy.isEmbedding_toSourceFiber, by
    rw [Isotropy.range_toSourceFiber]
    exact isClosed_eq ((contMDiff_target I J C).continuous.comp continuous_subtypeVal)
      continuous_const⟩

end IsLieGroupoid

end TauCeti
