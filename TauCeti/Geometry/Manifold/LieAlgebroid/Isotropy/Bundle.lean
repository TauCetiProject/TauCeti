/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Geometry.Manifold.LieAlgebroid.AnchorDistribution
public import TauCeti.Geometry.Manifold.LieAlgebroid.Hom
public import TauCeti.Geometry.Manifold.LieAlgebroid.Isotropy
public import TauCeti.Geometry.Manifold.LieAlgebroid.LieAlgebraBundle.Basic
public import TauCeti.Geometry.Manifold.LieAlgebroid.Restrict
public import TauCeti.Geometry.Manifold.VectorBundle.ConstantRank
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The smooth isotropy Lie algebra bundle

Let `A` be a Lie algebroid with anchor `ρ` on a finite-rank bundle `V` over a finite-dimensional
Hausdorff manifold `M`. When the anchor has constant rank `r`, the isotropy Lie algebras
`𝔤_x = ker ρ_x` (`TauCeti.LieAlgebroid.isotropy`) are the fibres of a smooth subbundle of `V` of
rank `rank V - r`: the kernel subbundle of the constant-rank bundle map `ρ`
(`TauCeti.hasLocalContMDiffSubbundleFrames_ker`). Its fibrewise isotropy brackets form a smooth
section of `𝔤 →L 𝔤 →L 𝔤`, so the isotropy algebras form a smooth bundle of Lie algebras, a Lie
algebroid with zero anchor (`TauCeti.LieAlgebroid.isotropyLieAlgebroid`).

The smoothness of the bracket is checked on a local frame of the isotropy bundle. Near each point
the frame agrees with global smooth sections of the isotropy bundle, which are in particular
smooth sections of `V` with isotropic values everywhere; the isotropy bracket of their values is
the value of their bracket in `A` (`TauCeti.LieAlgebroid.coe_bracket_isotropy`), a smooth section
of `V`.

On an open set `U` on which the anchor has constant rank, the same applies to the restriction
`A.restrict U` (`TauCeti.LieAlgebroid.restrict`), whose isotropy algebras are those of `A`
(`TauCeti.LieAlgebroid.isotropy_restrict`). A locally constant rank on `U` is constant on each
connected component of `U`, an open set to which this applies.

## Main definitions

* `TauCeti.LieAlgebroid.isotropyFiberBundle`: the fibre bundle structure of the isotropy algebras
  of a Lie algebroid whose anchor has constant rank.
* `TauCeti.LieAlgebroid.isotropyBracketL`: the isotropy bracket at a point as a continuous
  bilinear map.
* `TauCeti.LieAlgebroid.isotropyBracket`: the isotropy brackets as a smooth section.
* `TauCeti.LieAlgebroid.isotropyLieAlgebroid`: the smooth isotropy Lie algebra bundle, a Lie
  algebroid with zero anchor.

## Main results

* `TauCeti.LieAlgebroid.hasLocalContMDiffSubbundleFrames_isotropy`: for an anchor of constant
  rank `r`, the isotropy spaces have smooth local frames of size `rank V - r`.
* `TauCeti.LieAlgebroid.contMDiffVectorBundle_isotropy`: they form a smooth vector bundle.
* `TauCeti.LieAlgebroid.contMDiff_isotropyBracketL`: the isotropy bracket is smooth.
* `TauCeti.LieAlgebroid.isotropyLieAlgebroidHom`: the inclusion of the isotropy Lie algebra bundle
  into `A` is a morphism of Lie algebroids.
* `TauCeti.LieAlgebroid.finrank_anchorDistribution_add_finrank_isotropy`: the ranks of the anchor
  and of the isotropy at a point add up to the rank of `V`.
* `TauCeti.LieAlgebroid.isotropy_restrict`,
  `TauCeti.LieAlgebroid.finrank_anchorDistribution_restrict`: restriction to an open set keeps the
  isotropy algebras and the rank of the anchor.

## References

* M. Crainic and R. L. Fernandes, *Lectures on integrability of Lie brackets*, Geom. Topol.
  Monogr. 17 (2011), 1–107, Section 2.2 (isotropy Lie algebras).
* K. C. H. Mackenzie, *General theory of Lie groupoids and Lie algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Chapter 3.
-/

public section

noncomputable section

open Bundle Manifold Module Set
open scoped ContDiff Topology

namespace TauCeti

namespace LieAlgebroid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : LieAlgebroid I F V) {r : ℕ}

/-- The total space of the isotropy spaces of a Lie algebroid carries the topology of a subspace
of the total space of the bundle (`TauCeti.subbundleTopology`). The model-fibre parameter `F'`
plays no role. -/
instance instTopologicalSpaceTotalSpaceIsotropy {F' : Type*} :
    TopologicalSpace (TotalSpace F' fun x ↦ A.isotropy x) :=
  subbundleTopology F A.isotropy

omit [FiniteDimensional ℝ E] in
/-- **Rank–nullity for the anchor**: the ranks of the anchor and of the isotropy at a point add up
to the rank of the bundle. -/
theorem finrank_anchorDistribution_add_finrank_isotropy (x : M) :
    finrank ℝ (A.anchorDistribution x) + finrank ℝ (A.isotropy x) = finrank ℝ F := by
  have := VectorBundle.finiteDimensional ℝ F V x
  rw [anchorDistribution_def, isotropy_def, LinearMap.finrank_range_add_finrank_ker]
  exact ((trivializationAt F V x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq

section Bundle

variable [ContMDiffVectorBundle ∞ F V I]

/-- **The isotropy spaces of an anchor of constant rank have smooth local frames.** If the anchor
of `A` has rank `r` at every point, the isotropy spaces `ker ρ_x` have smooth local frames with
`finrank ℝ F - r` members near every point. -/
theorem hasLocalContMDiffSubbundleFrames_isotropy
    (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    HasLocalContMDiffSubbundleFrames I ∞ F (Fin (finrank ℝ F - r)) A.isotropy := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  have := TangentBundle.contMDiffVectorBundle (n := ∞) (I := I) (M := M)
  rw [show A.isotropy = fun x ↦ (A.anchor x).ker from funext A.isotropy_def]
  exact hasLocalContMDiffSubbundleFrames_ker A.anchor.contMDiff fun x ↦ by
    rw [← anchorDistribution_def]
    exact hr x

/-- The fibre bundle structure of the isotropy spaces of a Lie algebroid whose anchor has constant
rank `r`, with model fibre `Fin (finrank ℝ F - r) → ℝ` and the subspace topology. Its
trivializations are those of smooth local frames of the isotropy spaces
(`TauCeti.HasLocalContMDiffSubbundleFrames.fiberBundle`). Use this definition as a local
instance. -/
@[instance_reducible]
def isotropyFiberBundle (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    FiberBundle (Fin (finrank ℝ F - r) → ℝ) fun x ↦ A.isotropy x :=
  (A.hasLocalContMDiffSubbundleFrames_isotropy hr).fiberBundle

/-- The isotropy spaces of an anchor of constant rank form a topological vector bundle. -/
theorem vectorBundle_isotropy (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    letI := A.isotropyFiberBundle hr
    VectorBundle ℝ (Fin (finrank ℝ F - r) → ℝ) fun x ↦ A.isotropy x :=
  (A.hasLocalContMDiffSubbundleFrames_isotropy hr).vectorBundle

/-- **The isotropy spaces of an anchor of constant rank form a smooth vector bundle**, a smooth
subbundle of `V`. -/
theorem contMDiffVectorBundle_isotropy (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    ContMDiffVectorBundle ∞ (Fin (finrank ℝ F - r) → ℝ) (fun x ↦ A.isotropy x) I :=
  (A.hasLocalContMDiffSubbundleFrames_isotropy hr).contMDiffVectorBundle

/-- The inclusion of the isotropy bundle of an anchor of constant rank into `V` is smooth. -/
theorem contMDiff_totalSpace_isotropy_inclusion
    (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    letI := A.isotropyFiberBundle hr
    ContMDiff (I.prod 𝓘(ℝ, Fin (finrank ℝ F - r) → ℝ)) (I.prod 𝓘(ℝ, F)) ∞
      (fun v : TotalSpace (Fin (finrank ℝ F - r) → ℝ) (fun x ↦ A.isotropy x) ↦
        (⟨v.proj, v.snd⟩ : TotalSpace F V)) :=
  (A.hasLocalContMDiffSubbundleFrames_isotropy hr).contMDiff_totalSpace_inclusion

/-- A map into `V` with isotropic values that is `C^k` at a point, for `k ≤ ∞`, is `C^k` there as a
map into the isotropy bundle of an anchor of constant rank. -/
theorem contMDiffAt_totalSpace_isotropy_mk (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r)
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HM N] {b : N → M}
    {w : ∀ y, V (b y)} {y₀ : N} {k : ℕ∞ω} (hk : k ≤ ∞)
    (hw : ContMDiffAt J (I.prod 𝓘(ℝ, F)) k (fun y ↦ (⟨b y, w y⟩ : TotalSpace F V)) y₀)
    (hmem : ∀ y, w y ∈ A.isotropy (b y)) :
    letI := A.isotropyFiberBundle hr
    ContMDiffAt J (I.prod 𝓘(ℝ, Fin (finrank ℝ F - r) → ℝ)) k
      (fun y ↦ (⟨b y, ⟨w y, hmem y⟩⟩ :
        TotalSpace (Fin (finrank ℝ F - r) → ℝ) fun x ↦ A.isotropy x)) y₀ :=
  (A.hasLocalContMDiffSubbundleFrames_isotropy hr).contMDiffAt_totalSpace_mk hk hw hmem

/-! ### The isotropy bracket as a smooth section -/

section Bracket

variable [T2Space M] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- The isotropy bracket at `x`, the bracket of the isotropy Lie algebra
`TauCeti.LieAlgebroid.instLieAlgebraIsotropy`, as a continuous bilinear map. -/
def isotropyBracketL (x : M) : A.isotropy x →L[ℝ] A.isotropy x →L[ℝ] A.isotropy x :=
  haveI := FiberBundle.t2Space F V x
  haveI := VectorBundle.finiteDimensional ℝ F V x
  (LieAlgebra.ad ℝ (A.isotropy x) : A.isotropy x →ₗ[ℝ] A.isotropy x →ₗ[ℝ] A.isotropy x)
    |>.toContinuousBilinearMap

@[simp]
theorem isotropyBracketL_apply (x : M) (v w : A.isotropy x) :
    A.isotropyBracketL x v w = ⁅v, w⁆ :=
  (rfl)

/-- **The isotropy bracket is smooth.** For an anchor of constant rank, the isotropy brackets
form a smooth section of the bundle of bilinear maps on the isotropy bundle. -/
theorem contMDiff_isotropyBracketL (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    ContMDiff I (I.prod 𝓘(ℝ, (Fin (finrank ℝ F - r) → ℝ) →L[ℝ] (Fin (finrank ℝ F - r) → ℝ) →L[ℝ]
        (Fin (finrank ℝ F - r) → ℝ))) ∞
      (fun x ↦ TotalSpace.mk' ((Fin (finrank ℝ F - r) → ℝ) →L[ℝ]
        (Fin (finrank ℝ F - r) → ℝ) →L[ℝ] (Fin (finrank ℝ F - r) → ℝ))
        (E := fun x ↦ A.isotropy x →L[ℝ] A.isotropy x →L[ℝ] A.isotropy x) x
        (A.isotropyBracketL x)) := by
  let := A.isotropyFiberBundle hr
  have := A.vectorBundle_isotropy hr
  have := A.contMDiffVectorBundle_isotropy hr
  intro x₀
  let e := trivializationAt (Fin (finrank ℝ F - r) → ℝ) (fun x ↦ A.isotropy x) x₀
  let b := Pi.basisFun ℝ (Fin (finrank ℝ F - r))
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  -- The bracket of two frame vectors is smooth near every point of the base set.
  have hpair (i j : Fin (finrank ℝ F - r)) : ContMDiffOn I
      (I.prod 𝓘(ℝ, Fin (finrank ℝ F - r) → ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (Fin (finrank ℝ F - r) → ℝ) (E := fun x ↦ A.isotropy x) y
        (A.isotropyBracketL y (e.localFrame b i y) (e.localFrame b j y))) e.baseSet := by
    intro y hy
    obtain ⟨s, hs, hev⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl hy
    let a (k : Fin (finrank ℝ F - r)) : Cₛ^∞⟮I; F, V⟯ :=
      ⟨fun z ↦ (s k z : V z), (A.contMDiff_totalSpace_isotropy_inclusion hr).comp (hs k)⟩
    have hw : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
        (fun z ↦ (⟨z, (A.isotropyBracketL z (e.localFrame b i z) (e.localFrame b j z) :
          V z)⟩ : TotalSpace F V)) y := by
      refine ((A.bracket (a i) (a j)).contMDiff y).congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      rw [isotropyBracketL_apply, ← hz i, ← hz j,
        A.coe_bracket_isotropy (a := a i) (b := a j) rfl rfl]
    exact (A.contMDiffAt_totalSpace_isotropy_mk hr le_rfl hw fun z ↦
      Subtype.property _).contMDiffWithinAt
  refine (ContMDiffOn.contMDiffAt ?_ (e.open_baseSet.mem_nhds hx₀))
  refine Manifold.contMDiffOn_hom_of_localFrame (e := e)
    (e' := e.continuousLinearMap (RingHom.id ℝ) e) b (f := id) contMDiffOn_id
    (fun y hy ↦ ⟨hy, hy, hy⟩) fun i ↦ ?_
  exact Manifold.contMDiffOn_hom_of_localFrame (e := e) (e' := e) b (f := id) contMDiffOn_id
    (fun y hy ↦ ⟨hy, hy⟩) fun j ↦ hpair i j

/-- The isotropy brackets of an anchor of constant rank, as a smooth section of the bundle of
bilinear maps on the isotropy bundle. -/
def isotropyBracket (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    Cₛ^∞⟮I; (Fin (finrank ℝ F - r) → ℝ) →L[ℝ] (Fin (finrank ℝ F - r) → ℝ) →L[ℝ]
        (Fin (finrank ℝ F - r) → ℝ),
      fun x ↦ A.isotropy x →L[ℝ] A.isotropy x →L[ℝ] A.isotropy x⟯ :=
  letI := A.isotropyFiberBundle hr
  haveI := A.vectorBundle_isotropy hr
  ⟨A.isotropyBracketL, A.contMDiff_isotropyBracketL hr⟩

@[simp]
theorem isotropyBracket_apply (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) (x : M)
    (v w : A.isotropy x) :
    (letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    A.isotropyBracket hr x v w) = ⁅v, w⁆ :=
  (rfl)

/-- **The smooth isotropy Lie algebra bundle.** For a Lie algebroid whose anchor has constant
rank, the isotropy Lie algebras with their brackets form a smooth bundle of Lie algebras, a Lie
algebroid with zero anchor (`TauCeti.LieAlgebroid.ofFiberwiseBracket`). -/
def isotropyLieAlgebroid (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    LieAlgebroid I (Fin (finrank ℝ F - r) → ℝ) fun x ↦ A.isotropy x :=
  letI := A.isotropyFiberBundle hr
  haveI := A.vectorBundle_isotropy hr
  ofFiberwiseBracket (A.isotropyBracket hr) (fun _ v ↦ lie_self v) fun _ u v w ↦ leibniz_lie u v w

@[simp]
theorem isotropyLieAlgebroid_anchor (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    (letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    (A.isotropyLieAlgebroid hr).anchor) = 0 :=
  letI := A.isotropyFiberBundle hr
  haveI := A.vectorBundle_isotropy hr
  ofFiberwiseBracket_anchor _ _ _

@[simp]
theorem isotropyLieAlgebroid_bracket_apply (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    ∀ (a b : Cₛ^∞⟮I; Fin (finrank ℝ F - r) → ℝ, fun x ↦ A.isotropy x⟯) (x : M),
      (A.isotropyLieAlgebroid hr).bracket a b x = ⁅a x, b x⁆ :=
  letI := A.isotropyFiberBundle hr
  haveI := A.vectorBundle_isotropy hr
  fun a b x ↦ ofFiberwiseBracket_bracket_apply _ _ _ a b x

/-- The inclusion of the isotropy bundle of an anchor of constant rank into `V`, a smooth bundle
map. -/
def isotropyInclusion (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    Cₛ^∞⟮I; (Fin (finrank ℝ F - r) → ℝ) →L[ℝ] F, fun x ↦ A.isotropy x →L[ℝ] V x⟯ :=
  letI := A.isotropyFiberBundle hr
  haveI := A.vectorBundle_isotropy hr
  ⟨fun x ↦ (A.isotropy x).subtypeL,
    (contMDiff_hom_bundle_iff _).2 (A.contMDiff_totalSpace_isotropy_inclusion hr)⟩

omit [T2Space M] in
@[simp]
theorem isotropyInclusion_apply (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) (x : M)
    (v : A.isotropy x) :
    (letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    A.isotropyInclusion hr x v) = v :=
  (rfl)

/-- **The isotropy Lie algebra bundle is included in `A` by a morphism of Lie algebroids.** For an
anchor of constant rank, the inclusion of the isotropy bundle into `V` intertwines the anchors,
both zero on the isotropy, and the brackets: the bracket of two smooth sections of the isotropy
bundle is their bracket as sections of `A`. -/
def isotropyLieAlgebroidHom (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    (A.isotropyLieAlgebroid hr).Hom A :=
  letI := A.isotropyFiberBundle hr
  haveI := A.vectorBundle_isotropy hr
  { toBundleMap := A.isotropyInclusion hr
    anchor_toBundleMap x v := by simp
    clmApply_bracket a b := ContMDiffSection.ext fun x ↦ by
      simp only [ContMDiffSection.clmApply_apply, isotropyInclusion_apply,
        isotropyLieAlgebroid_bracket_apply]
      exact A.coe_bracket_isotropy (by simp) (by simp) }

@[simp]
theorem isotropyLieAlgebroidHom_toBundleMap (hr : ∀ x, finrank ℝ (A.anchorDistribution x) = r) :
    (letI := A.isotropyFiberBundle hr
    haveI := A.vectorBundle_isotropy hr
    (A.isotropyLieAlgebroidHom hr).toBundleMap) =
      (letI := A.isotropyFiberBundle hr
      haveI := A.vectorBundle_isotropy hr
      A.isotropyInclusion hr) :=
  (rfl)

end Bracket

/-! ### Restriction to open sets -/

section Restrict

variable [T2Space M] (U : TopologicalSpace.Opens M)

/-- The isotropy algebras of the restriction of a Lie algebroid to an open set are those of the
Lie algebroid. -/
@[simp]
theorem mem_isotropy_restrict_iff {x : U} {v : V x} :
    v ∈ (A.restrict U).isotropy x ↔ v ∈ A.isotropy x :=
  (A.restrict U).mem_isotropy_iff.trans <| by
    rw [restrict_anchor_apply, ContinuousLinearEquiv.map_eq_zero_iff, mem_isotropy_iff]

/-- The isotropy algebras of the restriction of a Lie algebroid to an open set are those of the
Lie algebroid. -/
theorem isotropy_restrict (x : U) : (A.restrict U).isotropy x = A.isotropy x :=
  Submodule.ext fun _ ↦ A.mem_isotropy_restrict_iff U

/-- The rank of the anchor of the restriction of a Lie algebroid to an open set is that of the
Lie algebroid. -/
@[simp]
theorem finrank_anchorDistribution_restrict (x : U) :
    finrank ℝ ((A.restrict U).anchorDistribution x) = finrank ℝ (A.anchorDistribution x) := by
  have h₁ := (A.restrict U).finrank_anchorDistribution_add_finrank_isotropy x
  have h₂ := A.finrank_anchorDistribution_add_finrank_isotropy x
  rw [isotropy_restrict] at h₁
  -- The two isotropy terms differ only in the definitionally equal module structures of the
  -- fibres of `V` and of its restriction.
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

end Restrict

end Bundle

end LieAlgebroid

end TauCeti
