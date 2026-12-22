/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberProduct.Submersion
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Hom
import TauCeti.Geometry.Manifold.Distribution.Preimage

/-!
# Pulling back Ehresmann connections along a change of base

Let `D` be an Ehresmann connection on `π : P → B` and let `u : B' → B` be a smooth map. As `π`
has surjective differential, it is transverse to `u`, and the fibre product
`B' ×_B P = {(b', x) // u b' = π x}` is a manifold
(`TauCeti.IsEhresmannConnection.pullbackChartedSpace`) whose tangent vectors are the pairs
`(v, w)` with `du v = dπ w`. Its first projection `π' : B' ×_B P → B'` carries the **pullback
connection** `u^* D` (`TauCeti.IsEhresmannConnection.pullback`): the tangent vectors whose second
component is horizontal for `D`.

The pullback is an Ehresmann connection on `π'` of the same regularity as `D`, provided `u` and
`π` have one more derivative (`TauCeti.IsEhresmannConnection.isEhresmannConnection_pullback`).
Its horizontal lift of `v ∈ T_(b') B'` at `(b', x)` is the tangent vector with components
`(v, h_x (du v))`, where `h` is the horizontal lift of `D`
(`TauCeti.IsEhresmannConnection.coe_horizontalLift_pullback_eq_iff`,
`TauCeti.IsEhresmannConnection.mfderiv_snd_horizontalLift_pullback`).
The second projection and `u` form a morphism of connections from `u^* D` to `D`
(`TauCeti.IsEhresmannConnection.isEhresmannConnectionHom_pullback`), and `u^* D` is the only
Ehresmann connection on `π'` with this property
(`TauCeti.IsEhresmannConnection.eq_pullback_of_isEhresmannConnectionHom`).

Smoothness of `u^* D` is the statement that the preimage of a distribution under a map transverse
to it is a distribution (`TauCeti.IsContMDiffDistribution.comap_mfderiv_of_sup_eq_top`): the image
of the differential of the second projection contains the vertical space `ker dπ`, which is
complementary to `D`.

The map `u` need not be a submersion, an immersion or surjective; for instance, it can be the
inclusion of a point, in which case `π'` is the projection of a fibre `π⁻¹(b)` onto a point.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.3 (connections on fibred manifolds) and §9.6 (related connections).
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace TauCeti

namespace IsEhresmannConnection

variable {E H P F G B F' G' B' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace P] [ChartedSpace H P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless] [TopologicalSpace B] [ChartedSpace G B]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'} [J'.Boundaryless] [TopologicalSpace B'] [ChartedSpace G' B']
  {n m : ℕ∞ω} [IsManifold I n P] [IsManifold J n B] [IsManifold J' n B'] [IsManifold I 1 P]
  {π : P → B} {u : B' → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J m π D) (hn : 1 ≤ n) (hu : ContMDiff J' J n u)
  (hπ : ContMDiff I J n π)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [J.Boundaryless]
  [FiniteDimensional ℝ F'] [J'.Boundaryless] in
include hD in
/-- The projection of an Ehresmann connection is transverse to every map into its base. -/
private theorem transverse_mfderiv : ∀ p : B' × P, u p.1 = π p.2 →
    (mfderiv J' J u p.1).range ⊔
      (((tangentSpaceCast J (π p.2) (u p.1)).toContinuousLinearMap).comp
        (mfderiv I J π p.2)).range = ⊤ := fun p _ ↦
  transverse_of_surjective_mfderiv_right u p (hD.surjective_mfderiv p.2)

/-- The manifold structure of the fibre product `B' ×_B P = {(b', x) // u b' = π x}` of a `C^n`
map `u` and the projection `π` of an Ehresmann connection, of dimension
`dim B' + dim P - dim B`. It is the transverse fibre-product atlas
`TauCeti.transverseFiberProductChartedSpace`, as `π` has surjective differential. It is not a
global instance. -/
@[instance_reducible]
noncomputable def pullbackChartedSpace :
    ChartedSpace (Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ)
      {p : B' × P // u p.1 = π p.2} :=
  transverseFiberProductChartedSpace hn hu hπ (transverse_mfderiv hD)

/-- The atlas of the fibre product `B' ×_B P` is the transverse fibre-product atlas, so the
general results on transverse fibre products apply to it. -/
theorem pullbackChartedSpace_eq :
    hD.pullbackChartedSpace hn hu hπ = transverseFiberProductChartedSpace hn hu hπ fun p _ ↦
      transverse_of_surjective_mfderiv_right u p (hD.surjective_mfderiv p.2) :=
  (rfl)

/-- The fibre product `B' ×_B P` is a `C^k` manifold for every `k ≤ n`. -/
theorem isManifold_pullbackChartedSpace {k : ℕ∞ω} (hk : k ≤ n) :
    letI := hD.pullbackChartedSpace hn hu hπ
    IsManifold 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) k
      {p : B' × P // u p.1 = π p.2} :=
  let := hD.pullbackChartedSpace hn hu hπ
  have := isManifold_transverseFiberProduct hn hu hπ (transverse_mfderiv hD)
  .of_le hk

/-- The **pullback connection** `u^* D` on the first projection `B' ×_B P → B'`: a tangent vector
of the fibre product is horizontal when its second component, its image under the differential
of the second projection, is horizontal for `D`. -/
noncomputable def pullback :
    letI := hD.pullbackChartedSpace hn hu hπ
    Π p : {p : B' × P // u p.1 = π p.2}, Submodule ℝ
      (TangentSpace 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) p) :=
  letI := hD.pullbackChartedSpace hn hu hπ
  fun p ↦ (D p.val.2).comap (mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) I
    (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) p).toLinearMap

/-- A tangent vector of the fibre product is horizontal for the pullback connection exactly when
its second component is horizontal for `D`. -/
@[simp]
theorem mem_pullback_iff :
    letI := hD.pullbackChartedSpace hn hu hπ
    ∀ {p : {p : B' × P // u p.1 = π p.2}}
      {ξ : TangentSpace 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) p},
      ξ ∈ hD.pullback hn hu hπ p ↔
        mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) I
          (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) p ξ ∈ D p.val.2 :=
  Iff.rfl

/-- The second projection of the fibre product and `u` form a **morphism of Ehresmann
connections** from the pullback connection to `D`. -/
theorem isEhresmannConnectionHom_pullback :
    letI := hD.pullbackChartedSpace hn hu hπ
    IsEhresmannConnectionHom 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J' I J
      (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) (hD.pullback hn hu hπ) π D
      (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) u := by
  let := hD.pullbackChartedSpace hn hu hπ
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have hi := isSmoothEmbedding_coe_transverseFiberProduct hn hu hπ (transverse_mfderiv hD)
  exact { mdifferentiable := (contMDiff_snd.comp hi.contMDiff).mdifferentiable hn0
          mdifferentiable_base := hu.mdifferentiable hn0
          comp_eq := funext fun q ↦ q.prop.symm
          mfderiv_mem := fun _ _ hξ ↦ hξ }

/-- The pullback connection is complementary to the vertical spaces of the first projection
`B' ×_B P → B'`. -/
theorem isCompl_pullback_ker_mfderiv_fst :
    letI := hD.pullbackChartedSpace hn hu hπ
    ∀ p : {p : B' × P // u p.1 = π p.2}, IsCompl (hD.pullback hn hu hπ p)
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J'
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) p).ker := by
  let := hD.pullbackChartedSpace hn hu hπ
  have htrans := transverse_mfderiv (J' := J') (u := u) hD
  intro p
  refine ⟨Submodule.disjoint_def.2 fun ξ hξ hξ₀ ↦ ?_, Submodule.codisjoint_iff_exists_add_eq.2
    fun ξ ↦ ?_⟩
  · -- A horizontal vector with vertical second component has both components zero.
    have hv := mfderiv_comp_mfderiv_fst_eq_mfderiv_comp_mfderiv_snd_transverseFiberProduct hn hu
      hπ htrans p ξ
    have h₀ : mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J'
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) p ξ = 0 := hξ₀
    rw [h₀, map_zero] at hv
    have hw : mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) I
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) p ξ ∈ (mfderiv I J π p.val.2).ker :=
      LinearMap.mem_ker.2 (by simpa using hv.symm)
    exact eq_zero_of_mfderiv_transverseFiberProduct hn hu hπ htrans p ξ
      h₀ (Submodule.disjoint_def.1 (hD.isCompl_ker p.val.2).disjoint _
        hξ hw)
  · -- Lift the first component horizontally and subtract.
    obtain ⟨η, hη₁, hη₂⟩ := exists_mfderiv_eq_of_transverseFiberProduct hn hu hπ htrans p
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J'
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) p ξ)
      (hD.horizontalLift p.val.2 (mfderiv J' J u p.val.1
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J'
          (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) p ξ)))
      (hD.mfderiv_horizontalLift _ _).symm
    refine ⟨η, ξ - η, ?_, ?_, add_sub_cancel η ξ⟩
    · rw [mem_pullback_iff, hη₂]
      exact Subtype.prop _
    · exact LinearMap.mem_ker.2 ((map_sub _ ξ η).trans (sub_eq_zero.2 hη₁.symm))

/-- **The pullback connection.** If `D` is a `C^m` Ehresmann connection on `π : P → B`, and `u`
and `π` are `C^n` with `m + 1 ≤ n`, then the pullback connection `u^* D` is a `C^m` Ehresmann
connection on the first projection of the fibre product `B' ×_B P → B'`. -/
theorem isEhresmannConnection_pullback (hmn : m + 1 ≤ n) :
    letI := hD.pullbackChartedSpace hn hu hπ
    haveI := hD.isManifold_pullbackChartedSpace hn hu hπ hn
    IsEhresmannConnection 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J' m
      (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) (hD.pullback hn hu hπ) := by
  let := hD.pullbackChartedSpace hn hu hπ
  have htrans := transverse_mfderiv (J' := J') (u := u) hD
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have := hD.isManifold_pullbackChartedSpace hn hu hπ le_rfl
  have := hD.isManifold_pullbackChartedSpace hn hu hπ hn
  have hi := isSmoothEmbedding_coe_transverseFiberProduct hn hu hπ htrans
  refine ⟨(contMDiff_fst.comp hi.contMDiff).mdifferentiable hn0,
    hD.isCompl_pullback_ker_mfderiv_fst hn hu hπ, fun p ↦ ?_, ?_⟩
  · -- The differential of the first projection is onto, as `dπ` is.
    refine LinearMap.range_eq_top.1 ?_
    rw [range_mfderiv_fst_transverseFiberProduct hn hu hπ htrans p]
    exact Submodule.eq_top_iff'.2 fun v ↦ Submodule.mem_comap.2 (LinearMap.mem_range.2
      (hD.surjective_mfderiv p.val.2 (mfderiv J' J u p.val.1 v)))
  · -- `u^* D` is the preimage of `D` under the second projection, which is transverse to `D`.
    rcases isEmpty_or_nonempty {p : B' × P // u p.1 = π p.2} with h | ⟨⟨p⟩⟩
    · exact isContMDiffDistribution_iff.2 fun p ↦ isEmptyElim p
    have : FiniteDimensional ℝ (TangentSpace I p.val.2) := inferInstanceAs (FiniteDimensional ℝ E)
    have hFE : finrank ℝ F ≤ finrank ℝ E :=
      LinearMap.finrank_le_finrank_of_surjective
        (f := (mfderiv I J π p.val.2 : TangentSpace I p.val.2 →ₗ[ℝ] TangentSpace J (π p.val.2)))
        (hD.surjective_mfderiv p.val.2)
    have : IsManifold I (m + 1) P := .of_le hmn
    have := hD.isManifold_pullbackChartedSpace hn hu hπ hmn
    have h := hD.isContMDiffDistribution.comap_mfderiv_of_sup_eq_top
      (r := finrank ℝ E - finrank ℝ F) (by omega)
      (f := fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2)
      ((contMDiff_snd.comp hi.contMDiff).of_le hmn) fun q ↦ ?_
    · rwa [finrank_fin_fun, show finrank ℝ F' + finrank ℝ E - finrank ℝ F -
        (finrank ℝ E - finrank ℝ F) = finrank ℝ F' by omega] at h
    -- The image of the differential of the second projection contains the vertical space.
    refine eq_top_iff.2 (((hD.isCompl_ker q.val.2).sup_eq_top.symm.trans_le
      (sup_le_sup_left (fun w hw ↦ ?_) _)).trans_eq (sup_comm _ _))
    rw [range_mfderiv_snd_transverseFiberProduct hn hu hπ htrans q]
    refine Submodule.mem_comap.2 ⟨0, ?_⟩
    rw [map_zero]
    exact (LinearMap.mem_ker.1 hw).symm

/-- **Uniqueness of the pullback connection.** The pullback connection is the only Ehresmann
connection on the first projection `B' ×_B P → B'` for which the second projection and `u` form a
morphism of connections to `D`. -/
theorem eq_pullback_of_isEhresmannConnectionHom {m' : ℕ∞ω} :
    letI := hD.pullbackChartedSpace hn hu hπ
    haveI := hD.isManifold_pullbackChartedSpace hn hu hπ hn
    ∀ {D' : Π p : {p : B' × P // u p.1 = π p.2}, Submodule ℝ
        (TangentSpace 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) p)},
      IsEhresmannConnection 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J' m'
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) D' →
      IsEhresmannConnectionHom 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J' I J
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) D' π D
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) u →
      D' = hD.pullback hn hu hπ := by
  let := hD.pullbackChartedSpace hn hu hπ
  have := hD.isManifold_pullbackChartedSpace hn hu hπ hn
  intro D' hD' h
  funext p
  exact (le_iff_eq_of_codisjoint_of_disjoint (hD'.isCompl_ker p).codisjoint
    (hD.isCompl_pullback_ker_mfderiv_fst hn hu hπ p).disjoint.symm).1
    fun _ hξ ↦ h.mfderiv_mem p hξ

/-- **The pullback splitting.** The horizontal lift for the pullback connection of a tangent
vector `v` of `B'` at a point `(b', x)` of the fibre product has second component the horizontal
lift `h_x (du v)` for `D`. Its first component is `v`, as for every Ehresmann connection
(`TauCeti.IsEhresmannConnection.mfderiv_horizontalLift`). -/
theorem mfderiv_snd_horizontalLift_pullback (hmn : m + 1 ≤ n) :
    letI := hD.pullbackChartedSpace hn hu hπ
    haveI := hD.isManifold_pullbackChartedSpace hn hu hπ hn
    ∀ (p : {p : B' × P // u p.1 = π p.2}) (v : TangentSpace J' p.val.1),
      mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) I
          (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) p
          ((hD.isEhresmannConnection_pullback hn hu hπ hmn).horizontalLift p v) =
        hD.horizontalLift p.val.2 (mfderiv J' J u p.val.1 v) :=
  letI := hD.pullbackChartedSpace hn hu hπ
  haveI := hD.isManifold_pullbackChartedSpace hn hu hπ hn
  (hD.isEhresmannConnectionHom_pullback hn hu hπ).mfderiv_horizontalLift
    (hD.isEhresmannConnection_pullback hn hu hπ hmn) hD

/-- The horizontal lift for the pullback connection of a tangent vector `v` of `B'` at a point
`(b', x)` of the fibre product is the tangent vector with components `(v, h_x (du v))`, where `h`
is the horizontal lift of `D`. -/
theorem coe_horizontalLift_pullback_eq_iff (hmn : m + 1 ≤ n) :
    letI := hD.pullbackChartedSpace hn hu hπ
    haveI := hD.isManifold_pullbackChartedSpace hn hu hπ hn
    ∀ {p : {p : B' × P // u p.1 = π p.2}} {v : TangentSpace J' p.val.1}
      {ξ : TangentSpace 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) p},
      ((hD.isEhresmannConnection_pullback hn hu hπ hmn).horizontalLift p v :
          TangentSpace 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) p) = ξ ↔
        mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J'
            (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) p ξ = v ∧
          mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) I
            (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) p ξ =
          hD.horizontalLift p.val.2 (mfderiv J' J u p.val.1 v) := by
  let := hD.pullbackChartedSpace hn hu hπ
  have := hD.isManifold_pullbackChartedSpace hn hu hπ hn
  have hD' := hD.isEhresmannConnection_pullback hn hu hπ hmn
  intro p v ξ
  refine ⟨fun h ↦ h ▸ ⟨hD'.mfderiv_horizontalLift p v,
    hD.mfderiv_snd_horizontalLift_pullback hn hu hπ hmn p v⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  -- A tangent vector of the fibre product is determined by its two components.
  refine (sub_eq_zero.1 (eq_zero_of_mfderiv_transverseFiberProduct hn hu hπ
    (transverse_mfderiv hD) p _ ?_ ?_)).symm
  · rw [map_sub, h₁, hD'.mfderiv_horizontalLift, sub_self]
  · rw [map_sub, h₂, hD.mfderiv_snd_horizontalLift_pullback hn hu hπ hmn, sub_self]

end IsEhresmannConnection

end TauCeti
