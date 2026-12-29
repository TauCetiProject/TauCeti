/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Coordinates
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Maps.LocalSections

/-!
# The Atiyah bundle of a principal bundle

Let `π : P → B` be a smooth principal bundle whose structure group `G` is a real Lie group with Lie
algebra `𝔤`. The right action of `G` on `P` induces a right action on the tangent bundle `TP`. The
**Atiyah bundle** `TP ⧸ G` (`TauCeti.AtiyahBundle`) is the quotient, as a smooth vector bundle over
`B`. For every point `x` of `P` the tangent space `T_x P` is isomorphic to its fibre over `π x`
(`TauCeti.AtiyahBundle.mk`), so its rank is `dim B + dim G`.

The bundle is glued from the invariant coordinates of
`TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Coordinates`: its model fibre is
`EB × 𝔤`, for the model space `EB` of the base, and its chart at `b` lives over the common domain of
the preferred charts at `b` of `P` and of `B`. That it is the quotient of `TP` by the action is then
a theorem. The map `TP → TP ⧸ G` is smooth, surjective and open, its fibres are the orbits of `G`,
and through every tangent vector `v` it has a local section which is smooth at the class of `v`. So
`TP ⧸ G` has the quotient topology, and a map out of it is smooth exactly when its composite with
`TP → TP ⧸ G` is.

## Main definitions

* `TauCeti.AtiyahBundle`: the Atiyah bundle, a smooth vector bundle over the base.
* `TauCeti.AtiyahBundle.mk`: the isomorphism from the tangent space at a point of `P` to the fibre
  of the Atiyah bundle.
* `TauCeti.AtiyahBundle.quotientMk`: the quotient map from the tangent bundle.
* `TauCeti.AtiyahBundle.quotientHomeomorph`: the homeomorphism from the orbit space of the tangent
  bundle to the total space of the Atiyah bundle.

## Main results

* `TauCeti.AtiyahBundle.quotientMk_eq_iff`: two tangent vectors have the same class exactly when
  they differ by the right action.
* `TauCeti.AtiyahBundle.contMDiff_quotientMk` and
  `TauCeti.AtiyahBundle.isOpenQuotientMap_quotientMk`: the quotient map is smooth, and it is an open
  quotient map.
* `TauCeti.AtiyahBundle.exists_contMDiffAt_quotientMk_eq`: local sections through every tangent
  vector `v`, smooth at the class of `v`.
* `TauCeti.AtiyahBundle.contMDiff_comp_quotientMk_iff`: smooth descent.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.18(1)–(2), pp. 98–99 (the tangent and vertical bundles of a principal bundle, from
  which the Atiyah sequence is obtained by passing to the quotient by `G`).
* The construction follows the formal model of associated bundles in
  `TauCeti.Topology.FiberBundle.Associated.Basic`: a bundle glued from the charts of `P`, the class
  map `TauCeti.AssociatedBundle.mk` into it, and the comparison
  `TauCeti.AssociatedBundle.quotientHomeomorph` with the orbit space.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj fiberCoord)
open TauCeti.Lie (AdjointModule)

namespace TauCeti

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [LieGroup IG ∞ G]

/-! ### Transitions between invariant coordinates -/

section Transition

open PrincipalBundle

section Pointwise

variable [IsManifold IB 1 B]

omit [PrincipalBundle G P] in
variable (IB IG G P) in
/-- The transition from the invariant coordinates at `b` to those at `b'`, over the point `y` of
the base: take the tangent vector with the given coordinates at `b` along the preferred section at
`b`, and read its coordinates at `b'`. -/
def invariantCoordChange (b b' y : B) :
    EB × AdjointModule IG G →L[ℝ] EB × AdjointModule IG G :=
  (invariantCoord IB IG b' (preferredSection G P b y)).comp (invariantLift IB IG G P b y)

omit [PrincipalBundle G P] in
/-- The value of a transition: the coordinates at `b'` of the tangent vector along the preferred
section at `b` with the given coordinates at `b`. -/
theorem invariantCoordChange_apply (b b' y : B) (c : EB × AdjointModule IG G) :
    invariantCoordChange IB IG G P b b' y c =
      invariantCoord IB IG b' (preferredSection G P b y) (invariantLift IB IG G P b y c) :=
  (rfl)

variable [ContMDiffFiberBundle 1 G P IB IG]

/-- The transitions convert between invariant coordinates of any tangent vector over the point. -/
theorem invariantCoordChange_invariantCoord {b b' : B} {x : ManifoldTotalSpace G P}
    (hb : proj G P x ∈ (trivializationAt G P b).baseSet ∩ (chartAt HB b).source)
    (hb' : proj G P x ∈ (trivializationAt G P b').baseSet)
    (v : TangentSpace (IB.prod IG) x) :
    invariantCoordChange IB IG G P b b' (proj G P x) (invariantCoord IB IG b x v) =
      invariantCoord IB IG b' x v := by
  set s := preferredSection G P b (proj G P x)
  have hsx : proj G P s = proj G P x := proj_preferredSection hb.1
  -- `x` is a translate `s · g`, and `v` is the translate of a tangent vector at `s`.
  suffices key : ∀ z, op (fiberCoord G P b x) • s = z → ∀ w : TangentSpace (IB.prod IG) z,
      invariantCoordChange IB IG G P b b' (proj G P x) (invariantCoord IB IG b z w) =
        invariantCoord IB IG b' z w from
    key x (op_fiberCoord_smul_preferredSection hb.1) v
  rintro _ rfl w
  obtain ⟨u, rfl⟩ := ((Diffeomorph.constSmul (IB.prod IG) 1 (op (fiberCoord G P b x))
    ).mfderivToContinuousLinearEquiv (by simp) s).surjective w
  rw [Diffeomorph.mfderivToContinuousLinearEquiv_apply, Diffeomorph.coe_constSmul]
  rw [invariantCoord_mfderiv_op_smul (by rw [hsx]; exact hb.1),
    invariantCoord_mfderiv_op_smul (by rw [hsx]; exact hb'), invariantCoordChange_apply,
    invariantLift_invariantCoord hb.1 hb.2]

end Pointwise

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]

/-- The transitions between invariant coordinates are smooth in the base point. -/
theorem contMDiffOn_invariantCoordChange [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
    (b b' : B) :
    ContMDiffOn IB 𝓘(ℝ, (EB × AdjointModule IG G) →L[ℝ] (EB × AdjointModule IG G)) ∞
      (invariantCoordChange IB IG G P b b')
      (((trivializationAt G P b).baseSet ∩ (chartAt HB b).source) ∩
        ((trivializationAt G P b').baseSet ∩ (chartAt HB b').source)) := by
  rintro y ⟨⟨hy, hy'⟩, hz, hz'⟩
  have hs : proj G P (preferredSection G P b y) = y := proj_preferredSection hy
  refine (contMDiffAt_clm_apply.2 fun c ↦ ?_).contMDiffWithinAt
  simp only [invariantCoordChange_apply]
  exact (contMDiffAt_invariantCoord (IB := IB) (IG := IG) (b := b')
    (v := ⟨preferredSection G P b y, invariantLift IB IG G P b y c⟩)
      (by rwa [hs]) (by rwa [hs])).comp y ((contMDiffAt_invariantLift hy hy' c).comp y
        (contMDiffAt_id.prodMk contMDiffAt_const))

end Transition

/-! ### The Atiyah bundle -/

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]

open PrincipalBundle

variable (IB IG G P) in
/-- The vector bundle core glued from the transitions between invariant coordinates. -/
def atiyahBundleCore : VectorBundleCore ℝ B (EB × AdjointModule IG G) B where
  baseSet b := (trivializationAt G P b).baseSet ∩ (chartAt HB b).source
  isOpen_baseSet b := (trivializationAt G P b).open_baseSet.inter (chartAt HB b).open_source
  indexAt := id
  mem_baseSet_at b := ⟨mem_baseSet_trivializationAt G P b, mem_chart_source HB b⟩
  coordChange := invariantCoordChange IB IG G P
  coordChange_self b y hy c :=
    (invariantCoordChange_apply b b y c).trans (invariantCoord_invariantLift hy.1 hy.2 c)
  continuousOn_coordChange b b' := (contMDiffOn_invariantCoordChange b b').continuousOn
  coordChange_comp b b' b'' y hy c := by
    have hs : proj G P (preferredSection G P b y) = y := proj_preferredSection hy.1.1.1
    have h := invariantCoordChange_invariantCoord (IB := IB) (IG := IG) (b := b') (b' := b'')
      (x := preferredSection G P b y) (by rw [hs]; exact hy.1.2) (by rw [hs]; exact hy.2.1)
        (invariantLift IB IG G P b y c)
    rwa [hs, ← invariantCoordChange_apply, ← invariantCoordChange_apply] at h

/-- The transitions of `TauCeti.atiyahBundleCore` are those between invariant coordinates. -/
@[simp]
theorem atiyahBundleCore_coordChange (b b' : B) :
    (atiyahBundleCore IB IG G P).coordChange b b' = invariantCoordChange IB IG G P b b' :=
  (rfl)

/-- The chart of `TauCeti.atiyahBundleCore` at `b` lives over the common domain of the preferred
charts at `b` of `P` and of the base. -/
@[simp]
theorem atiyahBundleCore_localTriv_baseSet (b : B) :
    ((atiyahBundleCore IB IG G P).localTriv b).baseSet =
      (trivializationAt G P b).baseSet ∩ (chartAt HB b).source :=
  (rfl)

/-- The preferred chart of `TauCeti.atiyahBundleCore` at `b` is the chart of index `b`. -/
@[simp]
theorem atiyahBundleCore_indexAt (b : B) : (atiyahBundleCore IB IG G P).indexAt b = b :=
  (rfl)

/-- The transitions of the Atiyah bundle are smooth. -/
instance isContMDiff_atiyahBundleCore : (atiyahBundleCore IB IG G P).IsContMDiff IB ∞ where
  contMDiffOn_coordChange := contMDiffOn_invariantCoordChange

variable (IB IG G P) in
/-- The **Atiyah bundle** `TP ⧸ G` of a principal bundle `P`: the quotient of the tangent bundle of
the total space of `P` by the right action of the structure group, as a smooth vector bundle over
the base. Its points are the classes `TauCeti.AtiyahBundle.mk IB IG x v` of tangent vectors `v` at
points `x`. The total space is the orbit space of the tangent bundle by
`TauCeti.AtiyahBundle.quotientHomeomorph`. -/
abbrev AtiyahBundle : B → Type _ :=
  (atiyahBundleCore IB IG G P).Fiber

namespace AtiyahBundle

/-- The preferred trivialization of the Atiyah bundle at `b` lives over the common domain of the
preferred charts at `b` of `P` and of the base. -/
@[simp]
theorem baseSet_trivializationAt (b : B) :
    (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b).baseSet =
      (trivializationAt G P b).baseSet ∩ (chartAt HB b).source :=
  atiyahBundleCore_localTriv_baseSet (IB := IB) (IG := IG) b

variable (IB IG) in
/-- The class in the Atiyah bundle of a tangent vector at `x`. For every point `x` this is an
isomorphism from the tangent space at `x` onto the fibre over the base point of `x`. -/
def mk (x : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) x ≃L[ℝ] AtiyahBundle IB IG G P (proj G P x) :=
  -- The fibre is a type synonym of the model fibre, and the tangent space one of `EB × EG`.
  let L : (EB × EG) ≃ₗ[ℝ] (EB × AdjointModule IG G) :=
    LinearEquiv.ofInjectiveOfFinrankEq (invariantCoord IB IG (proj G P x) x).toLinearMap
      (invariantCoord_injective (mem_baseSet_trivializationAt G P (proj G P x))
        (mem_chart_source HB (proj G P x)))
      ((LinearEquiv.refl ℝ EB).prodCongr
        (AdjointModule.of (I := IG) (G := G)).toLinearEquiv).finrank_eq
  L.toContinuousLinearEquiv

/-- The class of a tangent vector in the model coordinates of the preferred chart at its base
point. -/
theorem mk_def (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    mk IB IG x v = invariantCoord IB IG (proj G P x) x v :=
  (rfl)

/-- **The charts of the Atiyah bundle** read the class of a tangent vector in its invariant
coordinates. -/
theorem trivializationAt_mk {b : B} {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∈ (trivializationAt G P b).baseSet) (v : TangentSpace (IB.prod IG) x) :
    trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b
        ⟨proj G P x, mk IB IG x v⟩ = (proj G P x, invariantCoord IB IG b x v) := by
  rw [VectorBundleCore.trivializationAt, VectorBundleCore.localTrivAt,
    VectorBundleCore.localTriv_apply, atiyahBundleCore_indexAt, atiyahBundleCore_indexAt,
    atiyahBundleCore_coordChange, mk_def, invariantCoordChange_invariantCoord
      ⟨mem_baseSet_trivializationAt G P (proj G P x), mem_chart_source HB (proj G P x)⟩ hx]

variable (IB IG G P) in
/-- The quotient map from the tangent bundle of the total space of `P` to the Atiyah bundle. -/
def quotientMk (v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    TotalSpace (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) :=
  ⟨proj G P v.proj, mk IB IG v.proj v.snd⟩

/-- The quotient map sends a tangent vector to its class in the fibre over its base point. -/
@[simp]
theorem quotientMk_mk (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    quotientMk IB IG G P ⟨x, v⟩ = ⟨proj G P x, mk IB IG x v⟩ :=
  (rfl)

/-- The class of a tangent vector at `x` lies over the base point of `x`. -/
@[simp]
theorem proj_quotientMk (v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (quotientMk IB IG G P v).proj = proj G P v.proj :=
  (rfl)

/-- The charts of the Atiyah bundle read the class of a tangent vector in its invariant
coordinates. -/
theorem trivializationAt_quotientMk {b : B}
    {v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)}
    (hv : proj G P v.proj ∈ (trivializationAt G P b).baseSet) :
    trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b
        (quotientMk IB IG G P v) = (proj G P v.proj, invariantCoord IB IG b v.proj v.snd) := by
  obtain ⟨x, v⟩ := v
  rw [quotientMk_mk]
  exact trivializationAt_mk hv v

/-- **The class of a tangent vector is invariant under the right action.** It is a `simp↓` lemma so
that it fires before the action on an explicit tangent vector is unfolded. -/
@[simp↓]
theorem quotientMk_smul (g : Gᵐᵒᵖ) (v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    quotientMk IB IG G P (g • v) = quotientMk IB IG G P v := by
  obtain ⟨x, v⟩ := v
  obtain ⟨g, rfl⟩ := op_surjective g
  set e := trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) (proj G P x)
  have hx := mem_baseSet_trivializationAt G P (proj G P x)
  have hgx : proj G P (op g • x) = proj G P x := ManifoldTotalSpace.proj_smul (op g) x
  have hxe : proj G P x ∈ e.baseSet :=
    mem_baseSet_trivializationAt _ _ _
  refine e.injOn (e.mem_source.2 ?_) (e.mem_source.2 (by rwa [proj_quotientMk])) ?_
  · rwa [proj_quotientMk, TangentBundle.proj_smul, hgx]
  · rw [e.coe_coe, TangentBundle.smul_mk, trivializationAt_quotientMk (by rwa [hgx]),
      trivializationAt_quotientMk hx]
    exact Prod.ext hgx (invariantCoord_mfderiv_op_smul hx g v)

/-- A tangent vector is determined by its base point and its class. -/
theorem eq_of_quotientMk_eq {v w : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)}
    (hproj : v.proj = w.proj) (h : quotientMk IB IG G P v = quotientMk IB IG G P w) : v = w := by
  obtain ⟨x, v⟩ := v
  obtain ⟨y, w⟩ := w
  obtain rfl : x = y := hproj
  rw [quotientMk_mk, quotientMk_mk, TotalSpace.mk_inj] at h
  rw [(mk IB IG x).injective h]

/-- **Two tangent vectors have the same class exactly when they differ by the right action.** -/
theorem quotientMk_eq_iff {v w : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)} :
    quotientMk IB IG G P v = quotientMk IB IG G P w ↔ ∃ g : Gᵐᵒᵖ, g • v = w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G
      (x := v.proj) (y := w.proj) (by simpa only [proj_quotientMk] using congrArg TotalSpace.proj h)
    obtain ⟨u, rfl⟩ : ∃ u, op g • u = w := ⟨(op g)⁻¹ • w, smul_inv_smul _ _⟩
    refine ⟨op g, congrArg _ ?_⟩
    rw [quotientMk_smul] at h
    exact eq_of_quotientMk_eq (smul_left_cancel (op g) (by simpa using hg)) h
  · rintro ⟨g, rfl⟩
    exact (quotientMk_smul g v).symm

variable (IB IG G P) in
/-- The quotient map from the tangent bundle of the total space of `P` to the Atiyah bundle is
smooth. -/
theorem contMDiff_quotientMk :
    ContMDiff (IB.prod IG).tangent (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
      (quotientMk IB IG G P) := by
  intro v
  have hv := mem_baseSet_trivializationAt G P (proj G P v.proj)
  have hproj : ContMDiff (IB.prod IG).tangent IB ∞
      (fun w : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ proj G P w.proj) :=
    (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).comp (contMDiff_proj _)
  refine contMDiffAt_totalSpace_iff.2 ⟨by simpa only [proj_quotientMk] using hproj v, ?_⟩
  simp only [proj_quotientMk]
  refine (contMDiffAt_invariantCoord hv (mem_chart_source HB _)).congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuous.continuousAt.preimage_mem_nhds
    ((trivializationAt G P (proj G P v.proj)).open_baseSet.mem_nhds hv)] with w hw
  exact congrArg Prod.snd (trivializationAt_quotientMk hw)

/-- The class of the tangent vector with invariant coordinates `c` along the preferred section is
the point of the Atiyah bundle with coordinates `c`. -/
theorem quotientMk_invariantLift {b y : B} (hy : y ∈ (trivializationAt G P b).baseSet)
    (hy' : y ∈ (chartAt HB b).source) (c : EB × AdjointModule IG G) :
    quotientMk IB IG G P ⟨preferredSection G P b y, invariantLift IB IG G P b y c⟩ =
      (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P)
        b).toOpenPartialHomeomorph.symm (y, c) := by
  set e := trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b
  have hs : proj G P (preferredSection G P b y) = y := proj_preferredSection hy
  have hye : y ∈ e.baseSet := by simpa [e] using And.intro hy hy'
  have hmem : (y, c) ∈ e.target := e.mem_target.2 hye
  refine e.injOn (e.mem_source.2 (by rwa [proj_quotientMk, hs]))
    (e.toOpenPartialHomeomorph.map_target hmem) ?_
  rw [e.coe_coe, e.apply_symm_apply hmem, trivializationAt_quotientMk (by rwa [hs]), hs,
    invariantCoord_invariantLift hy hy']

/-- **Local sections of the quotient map** pass through every tangent vector `v`. The section is
smooth at the class of `v`. -/
theorem exists_contMDiffAt_quotientMk_eq
    (v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    ∃ σ : TotalSpace (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) →
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P),
      ContMDiffAt (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) (IB.prod IG).tangent ∞ σ
          (quotientMk IB IG G P v) ∧
        σ (quotientMk IB IG G P v) = v ∧
        ∀ᶠ y in 𝓝 (quotientMk IB IG G P v), quotientMk IB IG G P (σ y) = y := by
  set b := proj G P v.proj
  set e := trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b
  have hbP := mem_baseSet_trivializationAt G P b
  have hbe : b ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hve : quotientMk IB IG G P v ∈ e.source :=
    e.mem_source.2 (by rwa [proj_quotientMk])
  -- The lift along the preferred section at `b`, whose value at the class of `v` is a translate
  -- `h⁻¹ • v` of `v`.
  set τ : TotalSpace (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) →
      TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) := fun y ↦
    ⟨preferredSection G P b (e y).1, invariantLift IB IG G P b (e y).1 (e y).2⟩
  have hτ : ContMDiffAt (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) (IB.prod IG).tangent ∞ τ
      (quotientMk IB IG G P v) := by
    have h₁ : (e (quotientMk IB IG G P v)).1 = b := by
      rw [e.coe_fst hve, proj_quotientMk]
    have h₂ : (e (quotientMk IB IG G P v)).1 ∈ (trivializationAt G P b).baseSet := by rwa [h₁]
    have h₃ : (e (quotientMk IB IG G P v)).1 ∈ (chartAt HB b).source := by
      rw [h₁]
      exact mem_chart_source HB b
    exact (contMDiffAt_invariantLift h₂ h₃ (e (quotientMk IB IG G P v)).2).comp
      (quotientMk IB IG G P v)
        ((e.contMDiffOn (IB := IB) (n := ∞)).contMDiffAt (e.open_source.mem_nhds hve))
  have hq : ∀ y ∈ e.source, quotientMk IB IG G P (τ y) = y := by
    intro y hy
    have hy₁ : (e y).1 ∈ (trivializationAt G P b).baseSet ∩ (chartAt HB b).source := by
      rw [e.coe_fst hy, ← baseSet_trivializationAt (IB := IB) (IG := IG)]
      exact e.mem_source.1 hy
    rw [quotientMk_invariantLift hy₁.1 hy₁.2]
    exact e.symm_apply_apply hy
  obtain ⟨g, hg⟩ := quotientMk_eq_iff.1 (hq _ hve)
  refine ⟨fun y ↦ g • τ y, ?_, hg, ?_⟩
  · exact (contMDiff_const_smul (I := (IB.prod IG).tangent) (n := ∞) g).contMDiffAt.comp _ hτ
  · filter_upwards [e.open_source.mem_nhds hve] with y hy
    rw [quotientMk_smul, hq y hy]

variable (IB IG G P) in
/-- Every point of the Atiyah bundle is the class of a tangent vector. -/
theorem quotientMk_surjective : Surjective (quotientMk IB IG G P) := by
  rintro ⟨b, y⟩
  set e := trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b
  exact ⟨_, (quotientMk_invariantLift (mem_baseSet_trivializationAt G P b)
    (mem_chart_source HB b) (e ⟨b, y⟩).2).trans
      (e.symm_apply_mk_proj (x := ⟨b, y⟩) (e.mem_source.2 (mem_baseSet_trivializationAt _ _ b)))⟩

/-- To prove a statement for all vectors in the fibres of the Atiyah bundle, it suffices to prove it
for the classes of tangent vectors. -/
@[elab_as_elim]
theorem induction_on {motive : ∀ b, AtiyahBundle IB IG G P b → Prop} {b : B}
    (w : AtiyahBundle IB IG G P b)
    (h : ∀ (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
      motive (proj G P x) (mk IB IG x v)) : motive b w := by
  obtain ⟨⟨x, v⟩, hv⟩ := quotientMk_surjective IB IG G P ⟨b, w⟩
  obtain rfl : proj G P x = b := by
    simpa only [proj_quotientMk] using congrArg TotalSpace.proj hv
  rw [quotientMk_mk, TotalSpace.mk_inj] at hv
  exact hv ▸ h x v

variable (IB IG G P) in
/-- **The Atiyah bundle is the quotient of the tangent bundle by the right action.** The map from
the tangent bundle of the total space of `P` to the Atiyah bundle is an open quotient map. Its
fibres are the orbits of the right action (`TauCeti.AtiyahBundle.quotientMk_eq_iff`). -/
theorem isOpenQuotientMap_quotientMk : IsOpenQuotientMap (quotientMk IB IG G P) where
  surjective := quotientMk_surjective IB IG G P
  continuous := (contMDiff_quotientMk IB IG G P).continuous
  isOpenMap := IsOpenMap.of_local_sections fun v ↦
    let ⟨σ, hσ, hv, h⟩ := exists_contMDiffAt_quotientMk_eq v
    ⟨σ, hσ.continuousAt, hv, h⟩

variable (IB IG G P) in
/-- The quotient of the tangent bundle of the total space of `P` by the right action is
homeomorphic to the total space of the Atiyah bundle. -/
def quotientHomeomorph :
    MulAction.orbitRel.Quotient Gᵐᵒᵖ (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) ≃ₜ
      TotalSpace (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) :=
  (isOpenQuotientMap_quotientMk IB IG G P).isQuotientMap.orbitRelQuotientHomeomorph
    fun _ _ ↦ eq_comm.trans (quotientMk_eq_iff.trans MulAction.mem_orbit_iff.symm)

/-- The homeomorphism sends the orbit of a tangent vector to its class. -/
@[simp]
theorem quotientHomeomorph_mk (v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    quotientHomeomorph IB IG G P (Quotient.mk _ v) = quotientMk IB IG G P v :=
  Topology.IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ v

/-- The inverse homeomorphism sends the class of a tangent vector to its orbit. -/
@[simp]
theorem quotientHomeomorph_symm_quotientMk
    (v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (quotientHomeomorph IB IG G P).symm (quotientMk IB IG G P v) = Quotient.mk _ v := by
  rw [← quotientHomeomorph_mk, Homeomorph.symm_apply_apply]

/-- The inverse homeomorphism sends the class of a tangent vector at `x` to its orbit. This is the
`simp` form for an explicit tangent vector, whose class `quotientMk_mk` rewrites. -/
@[simp]
theorem quotientHomeomorph_symm_mk (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    (quotientHomeomorph IB IG G P).symm ⟨proj G P x, mk IB IG x v⟩ = Quotient.mk _ ⟨x, v⟩ := by
  rw [← quotientMk_mk, quotientHomeomorph_symm_quotientMk]

/-- **Smooth descent.** A map out of the Atiyah bundle is smooth exactly when its composite with
the quotient map from the tangent bundle is. -/
@[simp]
theorem contMDiff_comp_quotientMk_iff {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {n : ℕ∞}
    {f : TotalSpace (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) → N} :
    ContMDiff (IB.prod IG).tangent IN n (f ∘ quotientMk IB IG G P) ↔
      ContMDiff (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) IN n f := by
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  refine ⟨fun hf y ↦ ?_, fun hf ↦ hf.comp ((contMDiff_quotientMk IB IG G P).of_le hn)⟩
  obtain ⟨v, rfl⟩ := quotientMk_surjective IB IG G P y
  obtain ⟨σ, hσ, -, h⟩ := exists_contMDiffAt_quotientMk_eq v
  refine (((hf (σ (quotientMk IB IG G P v))).comp _ (hσ.of_le hn))).congr_of_eventuallyEq ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply, Function.comp_apply, hz]

end AtiyahBundle

end TauCeti
