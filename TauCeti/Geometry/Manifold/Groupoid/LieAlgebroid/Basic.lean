/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.AnchorRank
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The vector bundle and the anchor of the Lie algebroid of a Lie groupoid

Let `Γ ⇉ M` be a Lie groupoid (`TauCeti.IsLieGroupoid I J C`, with objects `C` and total arrows
`Γ = Quiver.Total C`), with source `s`, target `t` and unit map `u`. Its Lie algebroid is carried by
the vector bundle `A(Γ) = u^*(ker ds)` over `M`, whose fibre at `x` is the space
`A_x = ker ds_{1_x}` of source-vertical tangent vectors at the unit `1_x`
(`TauCeti.IsLieGroupoid.lieAlgebroidFiber I J x`). This file constructs this bundle and its anchor.

The source map is a submersion, so `ker ds` is a smooth subbundle of `TΓ` of rank `dim Γ - dim M`
(`TauCeti.IsLieGroupoid.isContMDiffDistribution_ker_mfderiv_source`), and `A(Γ)` is its pullback
along `u`. For `n ≤ ∞`, a map into the total space of `A(Γ)` is `C^n` exactly when it is `C^n` as a
map into `TΓ` (`TauCeti.IsLieGroupoid.contMDiffAt_lieAlgebroidFiber_iff`), so smoothness can be
checked in `TΓ` without unfolding the pullback. The anchor `ρ : A(Γ) → TM` is the restriction of
`dt`, a smooth bundle map over the identity of `M` (`TauCeti.IsLieGroupoid.lieAlgebroidAnchor`).

## Main definitions

* `TauCeti.IsLieGroupoid.lieAlgebroidFiber`: the fibre `ker ds_{1_x}` of `A(Γ)` at `x`.
* `TauCeti.IsLieGroupoid.lieAlgebroidFiberEquiv`: the fibre at `x` is the tangent space at `1_x` of
  the source fibre `s⁻¹(x)`.
* `TauCeti.IsLieGroupoid.lieAlgebroidAnchor`: the anchor `dt : A(Γ) → TM`, a smooth bundle map.
* `TauCeti.IsLieGroupoid.lieAlgebroidAnchorDiffeomorph`: the diffeomorphism `A(Γ) ≃ TM` given by an
  anchor that is bijective on fibres.

## Main results

* `TauCeti.IsLieGroupoid.instContMDiffVectorBundleLieAlgebroidFiber`: `A(Γ)` is a smooth vector
  bundle.
* `TauCeti.IsLieGroupoid.finrank_lieAlgebroidFiber`: its rank is `dim Γ - dim M`.
* `TauCeti.IsLieGroupoid.contMDiffAt_lieAlgebroidFiber_iff`: `C^n` regularity of maps into `A(Γ)`,
  for `n ≤ ∞`.
* `TauCeti.IsLieGroupoid.lieAlgebroidFiber_eq_bot`: a Lie groupoid whose source map is a local
  diffeomorphism has zero Lie algebroid.
* `TauCeti.IsLieGroupoid.finrank_range_lieAlgebroidAnchor`: the rank of the anchor at `x` is the
  anchor rank `TauCeti.IsLieGroupoid.anchorRank I J x`.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 3.5.
* M. Crainic and R. L. Fernandes, *Lectures on integrability of Lie brackets*, Geom. Topol.
  Monogr. 17 (2011), 1–107, Section 1.4.
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

namespace IsLieGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {C : Type*} [Category C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]

/-! ### The fibres -/

/-- The fibre at `x` of the Lie algebroid of a Lie groupoid: the source-vertical tangent vectors
`ker ds` at the unit `1_x`. -/
def lieAlgebroidFiber (x : C) : Submodule ℝ (TangentSpace J (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).ker

theorem lieAlgebroidFiber_def (x : C) :
    lieAlgebroidFiber I J x =
      (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).ker :=
  (rfl)

variable {I J} in
/-- A tangent vector at the unit `1_x` lies in the Lie algebroid when `ds` kills it. -/
theorem mem_lieAlgebroidFiber_iff {x : C} {v : TangentSpace J (⟨x, x, 𝟙 x⟩ : Quiver.Total C)} :
    v ∈ lieAlgebroidFiber I J x ↔
      mfderiv J I (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩ v = 0 :=
  LinearMap.mem_ker

variable {I J} in
/-- The source differential vanishes on the Lie algebroid. -/
@[simp]
theorem mfderiv_source_coe_lieAlgebroidFiber {x : C} (a : lieAlgebroidFiber I J x) :
    mfderiv J I (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩ a = 0 :=
  mem_lieAlgebroidFiber_iff.1 a.property

/-- **The Lie algebroid of an étale groupoid is zero.** If the source map is a local diffeomorphism
at the unit `1_x`, the fibre of the Lie algebroid at `x` is zero. -/
theorem lieAlgebroidFiber_eq_bot {n : ℕ∞ω} (hn : n ≠ 0) {x : C}
    (h : IsLocalDiffeomorphAt J I n (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩) :
    lieAlgebroidFiber I J x = ⊥ := by
  rw [lieAlgebroidFiber_def, ← h.mfderivToContinuousLinearEquiv_coe hn]
  exact LinearMap.ker_eq_bot.2 (h.mfderivToContinuousLinearEquiv hn).injective

variable [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsGroupoid C] [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]

/-- The Lie algebroid of a Lie groupoid `Γ ⇉ M` has rank `dim Γ - dim M`. -/
theorem finrank_lieAlgebroidFiber (x : C) :
    finrank ℝ (lieAlgebroidFiber I J x) = finrank ℝ E' - finrank ℝ E :=
  Nat.eq_sub_of_add_eq (finrank_ker_mfderiv_source_add I J ⟨x, x, 𝟙 x⟩)

/-- The tangent space at the unit `1_x` of the source fibre `s⁻¹(x)`, identified with the fibre at
`x` of the Lie algebroid by the differential of the inclusion. -/
def lieAlgebroidFiberEquiv (x : C) :
    letI := sourceFiberChartedSpace I J x
    TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (⟨⟨x, x, 𝟙 x⟩, rfl⟩ : {a : Quiver.Total C // a.left = x}) ≃L[ℝ]
      lieAlgebroidFiber I J x :=
  sourceFiberTangentEquiv I J x ⟨⟨x, x, 𝟙 x⟩, rfl⟩

/-- The identification of the tangent space of a source fibre at the unit with the Lie algebroid is
the differential of the inclusion. -/
@[simp]
theorem coe_lieAlgebroidFiberEquiv_apply (x : C)
    (v : letI := sourceFiberChartedSpace I J x
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (⟨⟨x, x, 𝟙 x⟩, rfl⟩ : {a : Quiver.Total C // a.left = x})) :
    letI := sourceFiberChartedSpace I J x
    (lieAlgebroidFiberEquiv I J x v : TangentSpace J (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) =
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val
        (⟨⟨x, x, 𝟙 x⟩, rfl⟩ : {a : Quiver.Total C // a.left = x}) v :=
  coe_sourceFiberTangentEquiv_apply I J x _ v

/-- The differential of the inclusion of a source fibre at the unit sends the tangent vector
corresponding to `a` in the Lie algebroid to `a`. -/
@[simp]
theorem mfderiv_coe_lieAlgebroidFiberEquiv_symm (x : C) (a : lieAlgebroidFiber I J x) :
    letI := sourceFiberChartedSpace I J x
    mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val
        (⟨⟨x, x, 𝟙 x⟩, rfl⟩ : {a : Quiver.Total C // a.left = x})
        ((lieAlgebroidFiberEquiv I J x).symm a) =
      (a : TangentSpace J (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  mfderiv_coe_sourceFiberTangentEquiv_symm I J x _ _

/-! ### The vector bundle -/

/-- The total space of the Lie algebroid carries the topology pulled back along the unit map from
the source-vertical tangent vectors, a subspace of the tangent bundle of the arrows. The model-fibre
parameter `F` plays no role. -/
@[no_expose]
instance instTopologicalSpaceTotalSpaceLieAlgebroidFiber {F : Type*} :
    TopologicalSpace (TotalSpace F fun x : C ↦ lieAlgebroidFiber I J x) :=
  haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  inferInstanceAs (TopologicalSpace (TotalSpace F ((unitMap I J C : C → Quiver.Total C) *ᵖ
    fun a ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker)))

/-- The Lie algebroid of a Lie groupoid is a fibre bundle: the pullback along the unit map of the
kernel bundle of `ds`. -/
@[no_expose]
instance instFiberBundleLieAlgebroidFiber :
    FiberBundle (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) fun x : C ↦ lieAlgebroidFiber I J x :=
  haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  letI := (isContMDiffDistribution_ker_mfderiv_source I J C).fiberBundle
  inferInstanceAs (FiberBundle (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    ((unitMap I J C : C → Quiver.Total C) *ᵖ
      fun a ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker))

/-- The Lie algebroid of a Lie groupoid is a topological vector bundle. -/
instance instVectorBundleLieAlgebroidFiber :
    VectorBundle ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) fun x : C ↦ lieAlgebroidFiber I J x :=
  haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  letI := (isContMDiffDistribution_ker_mfderiv_source I J C).fiberBundle
  haveI := (isContMDiffDistribution_ker_mfderiv_source I J C).vectorBundle
  inferInstanceAs (VectorBundle ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    ((unitMap I J C : C → Quiver.Total C) *ᵖ
      fun a ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker))

/-- **The Lie algebroid of a Lie groupoid is a smooth vector bundle** over the objects, the
pullback along the unit map of the kernel bundle of the source submersion. -/
instance instContMDiffVectorBundleLieAlgebroidFiber :
    ContMDiffVectorBundle ∞ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
      (fun x : C ↦ lieAlgebroidFiber I J x) I :=
  haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  haveI : IsManifold J (∞ + 1) (Quiver.Total C) := .of_le (n := ∞) (by simp)
  letI := (isContMDiffDistribution_ker_mfderiv_source I J C).fiberBundle
  haveI := (isContMDiffDistribution_ker_mfderiv_source I J C).vectorBundle
  haveI := (isContMDiffDistribution_ker_mfderiv_source I J C).contMDiffVectorBundle
  Bundle.Pullback.contMDiffVectorBundle (F := Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    (E := fun a : Quiver.Total C ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker)
    (unitMap I J C).contMDiff

section Maps

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {L : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : ℕ∞ω}

/-- **Smoothness into the Lie algebroid is smoothness into `TΓ`.** A map into the total space of
the Lie algebroid of a Lie groupoid is `C^n` at a point, for `n ≤ ∞`, exactly when it is `C^n`
there as a map into the tangent bundle of the arrows. -/
theorem contMDiffAt_lieAlgebroidFiber_iff (hn : n ≤ ∞)
    {f : N → TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
      fun x : C ↦ lieAlgebroidFiber I J x} {y : N} :
    ContMDiffAt L (I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) n f y ↔
      ContMDiffAt L J.tangent n (fun z ↦ (⟨⟨(f z).proj, (f z).proj, 𝟙 (f z).proj⟩, (f z).snd⟩ :
        TangentBundle J (Quiver.Total C))) y := by
  have : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) (Quiver.Total C) := .of_le (n := ∞) (by simp)
  have := TangentBundle.contMDiffVectorBundle (n := ∞) (I := J) (M := Quiver.Total C)
  have hD := isContMDiffDistribution_ker_mfderiv_source I J C
  let := hD.fiberBundle
  let := hD.vectorBundle
  have := hD.contMDiffVectorBundle
  -- The bundle `ker ds` is smoothly embedded in `TΓ`, so regularity can be tested in `TΓ`.
  have hemb := isSmoothEmbedding_totalSpace_subbundle hD.contMDiff_totalSpace_inclusion
  have hu : ContMDiffAt I J n (unitMap I J C) (f y).proj :=
    ((unitMap I J C).contMDiff.of_le hn).contMDiffAt
  refine (Bundle.Pullback.contMDiffAt_iff (F := Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    (E := fun a : Quiver.Total C ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker)
    (unitMap I J C) (q := f) hu).trans
      ⟨fun h ↦ (hemb.of_le hn).contMDiffAt_iff_comp.1 h.2,
        fun h ↦ ⟨?_, (hemb.of_le hn).contMDiffAt_iff_comp.2 h⟩⟩
  -- The base point is the source of the unit below it.
  exact ((contMDiff_source I J C).of_le hn).contMDiffAt.comp y
    ((contMDiff_proj (TangentSpace J : Quiver.Total C → Type _)).contMDiffAt.comp y h)

/-- A map into the total space of the Lie algebroid of a Lie groupoid is `C^n`, for `n ≤ ∞`,
exactly when it is `C^n` as a map into the tangent bundle of the arrows. -/
theorem contMDiff_lieAlgebroidFiber_iff (hn : n ≤ ∞)
    {f : N → TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
      fun x : C ↦ lieAlgebroidFiber I J x} :
    ContMDiff L (I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) n f ↔
      ContMDiff L J.tangent n (fun z ↦ (⟨⟨(f z).proj, (f z).proj, 𝟙 (f z).proj⟩, (f z).snd⟩ :
        TangentBundle J (Quiver.Total C))) :=
  forall_congr' fun _ ↦ contMDiffAt_lieAlgebroidFiber_iff I J hn

end Maps

variable (C) in
/-- The inclusion of the Lie algebroid of a Lie groupoid into the tangent bundle of the arrows is
smooth. -/
theorem contMDiff_totalSpace_lieAlgebroidFiber_inclusion :
    ContMDiff (I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) J.tangent ∞
      (fun a : TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
          (fun x : C ↦ lieAlgebroidFiber I J x) ↦
        (⟨⟨a.proj, a.proj, 𝟙 a.proj⟩, a.snd⟩ : TangentBundle J (Quiver.Total C))) :=
  (contMDiff_lieAlgebroidFiber_iff I J le_rfl).1 contMDiff_id

/-! ### The anchor -/

variable (C) in
/-- **The anchor of the Lie algebroid of a Lie groupoid**: the differential `dt` of the target map,
restricted to the source-vertical vectors at the units, as a smooth bundle map `A(Γ) → TM`. -/
def lieAlgebroidAnchor :
    Cₛ^∞⟮I; (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) →L[ℝ] E,
      fun x : C ↦ lieAlgebroidFiber I J x →L[ℝ] TangentSpace I x⟯ where
  toFun x := (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).domRestrict
    (lieAlgebroidFiber I J x)
  contMDiff_toFun :=
    haveI : IsManifold I 1 C := .of_le (n := ∞) (by simp)
    haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
    (contMDiff_hom_bundle_iff (E₂ := (TangentSpace I : C → Type _)) _).2 <|
      (contMDiff_target I J C).mfderiv_apply_sectionAlong
        (contMDiff_totalSpace_lieAlgebroidFiber_inclusion I J C) (by simp)

/-- The anchor at `x` is the restriction of `dt` to the source-vertical vectors at `1_x`. -/
theorem lieAlgebroidAnchor_eq_domRestrict (x : C) :
    lieAlgebroidAnchor I J C x =
      (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).domRestrict
        (lieAlgebroidFiber I J x) :=
  (rfl)

/-- The anchor of the Lie algebroid of a Lie groupoid is the differential of the target map. -/
@[simp]
theorem lieAlgebroidAnchor_apply (x : C) (a : lieAlgebroidFiber I J x) :
    lieAlgebroidAnchor I J C x a =
      mfderiv J I (Quiver.Total.right : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩ a :=
  (rfl)

/-- The rank at `x` of the anchor of the Lie algebroid of a Lie groupoid is the anchor rank
`TauCeti.IsLieGroupoid.anchorRank I J x`. -/
theorem finrank_range_lieAlgebroidAnchor (x : C) :
    finrank ℝ (lieAlgebroidAnchor I J C x).range = anchorRank I J x := by
  rw [lieAlgebroidAnchor_eq_domRestrict, ContinuousLinearMap.toLinearMap_domRestrict,
    LinearMap.range_domRestrict, anchorRank_def, lieAlgebroidFiber_def]

/-! ### Groupoids with bijective anchor -/

/-- When the anchor of the Lie algebroid of a Lie groupoid is bijective on the fibre at `x`, it is a
continuous linear equivalence from this fibre to the tangent space at `x`. -/
def lieAlgebroidAnchorEquiv {x : C} (h : Function.Bijective (lieAlgebroidAnchor I J C x)) :
    lieAlgebroidFiber I J x ≃L[ℝ] TangentSpace I x :=
  haveI : FiniteDimensional ℝ (TangentSpace J (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
    inferInstanceAs (FiniteDimensional ℝ E')
  (LinearEquiv.ofBijective (lieAlgebroidAnchor I J C x).toLinearMap h).toContinuousLinearEquiv

@[simp]
theorem coe_lieAlgebroidAnchorEquiv {x : C}
    (h : Function.Bijective (lieAlgebroidAnchor I J C x)) :
    (lieAlgebroidAnchorEquiv I J h : lieAlgebroidFiber I J x →L[ℝ] TangentSpace I x) =
      lieAlgebroidAnchor I J C x :=
  (rfl)

@[simp]
theorem lieAlgebroidAnchorEquiv_apply {x : C}
    (h : Function.Bijective (lieAlgebroidAnchor I J C x)) (a : lieAlgebroidFiber I J x) :
    lieAlgebroidAnchorEquiv I J h a = lieAlgebroidAnchor I J C x a :=
  (rfl)

/-- The anchor undoes the inverse of `lieAlgebroidAnchorEquiv`. The priority is high so that `simp`
uses this lemma before it unfolds the anchor with `lieAlgebroidAnchor_apply`. -/
@[simp high]
theorem lieAlgebroidAnchor_lieAlgebroidAnchorEquiv_symm {x : C}
    (h : Function.Bijective (lieAlgebroidAnchor I J C x)) (v : TangentSpace I x) :
    lieAlgebroidAnchor I J C x ((lieAlgebroidAnchorEquiv I J h).symm v) = v :=
  (lieAlgebroidAnchorEquiv I J h).apply_symm_apply v

variable (h : ∀ x : C, Function.Bijective (lieAlgebroidAnchor I J C x))

/-- **An anchor that is bijective on fibres identifies `A(Γ)` with `TM`.** If the anchor of the Lie
algebroid of a Lie groupoid is bijective on every fibre, it is a diffeomorphism from the total space
of the Lie algebroid to the tangent bundle of the objects, over the identity of the objects. -/
def lieAlgebroidAnchorDiffeomorph :
    TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) (fun x : C ↦ lieAlgebroidFiber I J x) ≃ₘ^∞⟮
      I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ), I.tangent⟯ TangentBundle I C :=
  haveI : IsManifold I 1 C := .of_le (n := ∞) (by simp)
  bundleDiffeomorphOfHom (E₂ := (TangentSpace I : C → Type _))
    (fun x ↦ lieAlgebroidAnchorEquiv I J (h x)) (lieAlgebroidAnchor I J C).contMDiff

@[simp]
theorem lieAlgebroidAnchorDiffeomorph_apply
    (a : TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) fun x : C ↦ lieAlgebroidFiber I J x) :
    lieAlgebroidAnchorDiffeomorph I J h a = ⟨a.proj, lieAlgebroidAnchor I J C a.proj a.snd⟩ :=
  bundleDiffeomorphOfHom_apply _ _ a

@[simp]
theorem lieAlgebroidAnchorDiffeomorph_symm_apply (v : TangentBundle I C) :
    (lieAlgebroidAnchorDiffeomorph I J h).symm v =
      ⟨v.proj, (lieAlgebroidAnchorEquiv I J (h v.proj)).symm v.snd⟩ :=
  bundleDiffeomorphOfHom_symm_apply _ _ v

end IsLieGroupoid

end TauCeti
