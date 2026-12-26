/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Groupoid.AnchorRank
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Distribution.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Subbundle

/-!
# The vector bundle and the anchor of the Lie algebroid of a Lie groupoid

Let `Γ ⇉ M` be a Lie groupoid (`TauCeti.IsLieGroupoid I J C`, with objects `C` and total arrows
`Γ = Quiver.Total C`), with source `s`, target `t` and unit map `u`. Its Lie algebroid is carried by
the vector bundle `A(Γ) = u^*(ker ds)` over `M`, whose fibre at `x` is the space
`A_x = ker ds_{1_x}` of source-vertical tangent vectors at the unit `1_x`
(`TauCeti.IsLieGroupoid.lieAlgebroidFiber I J x`). This file constructs this bundle and its anchor.

The source map is a submersion, so `ker ds` is a smooth subbundle of `TΓ` of rank `dim Γ - dim M`
(`Manifold.IsSubmersion.contMDiffVectorBundle_ker_mfderiv`), and `A(Γ)` is its pullback along `u`.
A map into the total space of `A(Γ)` is `C^n` exactly when it is `C^n` as a map into `TΓ`
(`TauCeti.IsLieGroupoid.contMDiffAt_lieAlgebroidFiber_iff`), so smoothness can be checked in `TΓ`
without unfolding the pullback. The anchor `ρ : A(Γ) → TM` is the restriction of `dt`, a smooth
bundle map over the identity of `M` (`TauCeti.IsLieGroupoid.lieAlgebroidAnchor`).

## Main definitions

* `TauCeti.IsLieGroupoid.lieAlgebroidFiber`: the fibre `ker ds_{1_x}` of `A(Γ)` at `x`.
* `TauCeti.IsLieGroupoid.lieAlgebroidFiberEquiv`: the fibre at `x` is the tangent space at `1_x` of
  the source fibre `s⁻¹(x)`.
* `TauCeti.IsLieGroupoid.lieAlgebroidAnchor`: the anchor `dt : A(Γ) → TM`, a smooth bundle map.

## Main results

* `TauCeti.IsLieGroupoid.instContMDiffVectorBundleLieAlgebroidFiber`: `A(Γ)` is a smooth vector
  bundle.
* `TauCeti.IsLieGroupoid.finrank_lieAlgebroidFiber`: its rank is `dim Γ - dim M`.
* `TauCeti.IsLieGroupoid.contMDiffAt_lieAlgebroidFiber_iff`: smoothness of maps into `A(Γ)`.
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

variable (C) in
/-- The unit map, bundled as a smooth map. -/
private def unitMap : C^∞⟮I, C; J, Quiver.Total C⟯ :=
  ⟨fun x ↦ ⟨x, x, 𝟙 x⟩, contMDiff_unit⟩

variable (C) in
/-- The kernels of `ds` have smooth local frames with `dim Γ - dim M` members. -/
private theorem hasLocalContMDiffSubbundleFrames_ker_source :
    haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
    HasLocalContMDiffSubbundleFrames J ∞ E' (Fin (finrank ℝ E' - finrank ℝ E))
      fun a : Quiver.Total C ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker :=
  haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  ((isSubmersion_source (I := I) (J := J) (C := C)).isContMDiffDistribution_ker_mfderiv
    (by simp)).hasLocalContMDiffSubbundleFrames

/-- The total space of the Lie algebroid carries the topology pulled back along the unit map from
the source-vertical tangent vectors, a subspace of the tangent bundle of the arrows. The model-fibre
parameter `F` plays no role. -/
@[no_expose]
instance instTopologicalSpaceTotalSpaceLieAlgebroidFiber {F : Type*} :
    TopologicalSpace (TotalSpace F fun x : C ↦ lieAlgebroidFiber I J x) :=
  haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  letI := subbundleTopology E' (F' := F)
    fun a : Quiver.Total C ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker
  inferInstanceAs (TopologicalSpace (TotalSpace F ((unitMap I J C : C → Quiver.Total C) *ᵖ
    fun a ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker)))

/-- The Lie algebroid of a Lie groupoid is a fibre bundle: the pullback along the unit map of the
kernel bundle of `ds`. -/
@[no_expose]
instance instFiberBundleLieAlgebroidFiber :
    FiberBundle (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) fun x : C ↦ lieAlgebroidFiber I J x :=
  haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  letI := subbundleTopology E' (F' := Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    fun a : Quiver.Total C ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker
  letI := (hasLocalContMDiffSubbundleFrames_ker_source I J C).fiberBundle
  inferInstanceAs (FiberBundle (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    ((unitMap I J C : C → Quiver.Total C) *ᵖ
      fun a ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker))

/-- The Lie algebroid of a Lie groupoid is a topological vector bundle. -/
instance instVectorBundleLieAlgebroidFiber :
    VectorBundle ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
      fun x : C ↦ lieAlgebroidFiber I J x :=
  haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  letI := subbundleTopology E' (F' := Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    fun a : Quiver.Total C ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker
  letI := (hasLocalContMDiffSubbundleFrames_ker_source I J C).fiberBundle
  haveI := (hasLocalContMDiffSubbundleFrames_ker_source I J C).vectorBundle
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
  haveI := TangentBundle.contMDiffVectorBundle (n := ∞) (I := J) (M := Quiver.Total C)
  letI := subbundleTopology E' (F' := Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    fun a : Quiver.Total C ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker
  letI := (hasLocalContMDiffSubbundleFrames_ker_source I J C).fiberBundle
  haveI := (hasLocalContMDiffSubbundleFrames_ker_source I J C).vectorBundle
  haveI := (hasLocalContMDiffSubbundleFrames_ker_source I J C).contMDiffVectorBundle
  Bundle.Pullback.contMDiffVectorBundle (F := Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    (E := fun a : Quiver.Total C ↦
      (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker)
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
  have hD := hasLocalContMDiffSubbundleFrames_ker_source I J C
  let := subbundleTopology E' (F' := Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    fun a : Quiver.Total C ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker
  let := hD.fiberBundle
  have hu : ContMDiffAt I J n (unitMap I J C) (f y).proj :=
    ((unitMap I J C).contMDiff.of_le hn).contMDiffAt
  refine (Bundle.Pullback.contMDiffAt_iff (F := Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
    (E := fun a : Quiver.Total C ↦ (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker)
    (unitMap I J C) (q := f) hu).trans ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · exact ((hD.contMDiff_totalSpace_inclusion.of_le hn).contMDiffAt).comp y h.2
  · -- The base point is the source of the unit below it.
    exact ((contMDiff_source I J C).of_le hn).contMDiffAt.comp y
      ((contMDiff_proj (TangentSpace J : Quiver.Total C → Type _)).contMDiffAt.comp y h)
  · exact hD.contMDiffAt_totalSpace_mk hn h
      fun z ↦ (f z).snd.property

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
  toFun x := (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).comp
    (lieAlgebroidFiber I J x).subtypeL
  contMDiff_toFun :=
    haveI : IsManifold I 1 C := .of_le (n := ∞) (by simp)
    haveI : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
    (contMDiff_hom_bundle_iff (E₂ := (TangentSpace I : C → Type _)) _).2 <|
      (contMDiff_target I J C).mfderiv_apply_sectionAlong
        (contMDiff_totalSpace_lieAlgebroidFiber_inclusion I J C) (by simp)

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
  have h : (lieAlgebroidAnchor I J C x).range = (lieAlgebroidFiber I J x).map
      (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).toLinearMap := by
    ext w
    simp
  rw [h, anchorRank_def, lieAlgebroidFiber_def]

end IsLieGroupoid

end TauCeti
