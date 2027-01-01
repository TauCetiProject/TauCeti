/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberProduct.Submersion
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Hom
import TauCeti.Geometry.Manifold.Distribution.Preimage
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Pulling back Ehresmann connections along a change of base

Let `B'`, `B` and `P` be finite-dimensional boundaryless real manifolds, let `D` be an Ehresmann
connection on `π : P → B`, and let `u : B' → B` be a map, where `π` and `u` are both `C^n` with
`1 ≤ n`. As `π` has surjective differential, it is transverse to `u`, and the fibre product
`B' ×_B P = {(b', x) // u b' = π x}` is a `C^n` manifold
(`TauCeti.IsEhresmannConnection.pullbackChartedSpace`) whose tangent vectors are the pairs
`(v, w)` with `du v = dπ w`; this needs no regularity of `D` itself. Its first projection
`π' : B' ×_B P → B'` carries the **pullback connection** `u^* D`
(`TauCeti.IsEhresmannConnection.pullback`): the tangent vectors whose second component is
horizontal for `D`.

The pullback is an Ehresmann connection on `π'` of the same regularity as `D`, provided `u` and
`π` have one more derivative (`TauCeti.IsEhresmannConnection.isEhresmannConnection_pullback`).
Its horizontal lift of `v ∈ T_(b') B'` at `(b', x)` is the tangent vector with components
`(v, h_x (du v))`, where `h` is the horizontal lift of `D`
(`TauCeti.IsEhresmannConnection.coe_horizontalLift_pullback_eq_iff`,
`TauCeti.IsEhresmannConnection.mfderiv_snd_horizontalLift_pullback`).
The second projection and `u` form a morphism of connections from `u^* D` to `D`
(`TauCeti.IsEhresmannConnection.isEhresmannConnectionHom_pullback`), and `u^* D` is the only
Ehresmann connection on `π'` with this property
(`TauCeti.IsEhresmannConnection.eq_pullback_of_isEhresmannConnectionHom`). A differentiable map
into the fibre product covering a differentiable map `φ` of bases is a morphism of connections into
`u^* D` exactly when its second component is a morphism into `D` covering `u ∘ φ`
(`TauCeti.IsEhresmannConnection.isEhresmannConnectionHom_pullback_iff`).

Smoothness of `u^* D` is the statement that the preimage of a distribution under a map transverse
to it is a distribution (`TauCeti.IsContMDiffDistribution.comap_mfderiv_of_sup_eq_top`): the image
of the differential of the second projection contains the vertical space `ker dπ`, which is
complementary to `D`.

The map `u` need not be a submersion, an immersion or surjective; for instance, it can be the
inclusion of a point, in which case `π'` is the projection of a fibre `π⁻¹(b)` onto a point.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.3 (connections on fibre bundles) and §9.5 (pullback of fibre bundles and their
  connections).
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
map `u` and the projection `π` of an Ehresmann connection, where `π` is also `C^n`, `1 ≤ n`, and
`B'`, `B`, `P` are finite-dimensional boundaryless real manifolds. It has dimension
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

/-- The horizontal space of the pullback connection at `(b', x)` is the preimage of `D x` under
the differential of the second projection. -/
theorem pullback_apply :
    letI := hD.pullbackChartedSpace hn hu hπ
    ∀ p : {p : B' × P // u p.1 = π p.2}, hD.pullback hn hu hπ p =
      (D p.val.2).comap (mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) I
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) p).toLinearMap :=
  fun _ ↦ (rfl)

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
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have hi := isSmoothEmbedding_coe_transverseFiberProduct hn hu hπ htrans
  intro p
  refine ⟨Submodule.disjoint_def.2 fun ξ hξ hξ₀ ↦ ?_, Submodule.map_eq_range_iff.1
    (LinearMap.map_le_range.antisymm ?_)⟩
  · -- A horizontal vector with zero first component has vertical second component. That component
    -- is also horizontal for `D`, so it vanishes too.
    have hw := (hD.isEhresmannConnectionHom_pullback hn hu hπ).mfderiv_mem_ker
      ((contMDiff_fst.comp hi.contMDiff).mdifferentiable hn0 p) (hD.mdifferentiable _) hξ₀
    exact eq_zero_of_mfderiv_transverseFiberProduct hn hu hπ htrans p ξ
      hξ₀ (Submodule.disjoint_def.1 (hD.isCompl_ker p.val.2).disjoint _ hξ hw)
  · -- The horizontal lift of the first component of `ξ` has the same first component as `ξ`.
    rintro _ ⟨ξ, rfl⟩
    obtain ⟨η, hη₁, hη₂⟩ := exists_mfderiv_eq_of_transverseFiberProduct hn hu hπ htrans p
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J'
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) p ξ)
      (hD.horizontalLift p.val.2 (tangentSpaceCast J (u p.val.1) (π p.val.2) (mfderiv J' J u
        p.val.1 (mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J'
          (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) p ξ))))
      (by rw [hD.mfderiv_horizontalLift, tangentSpaceCast_trans p.prop p.prop.symm,
        tangentSpaceCast_self])
    refine ⟨η, ?_, hη₁⟩
    rw [SetLike.mem_coe, mem_pullback_iff, hη₂]
    exact Subtype.prop _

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
  -- As `dπ` is onto, `π` is a submersion, and so is its base change, the first projection.
  have hπs := (hπ.isSubmersionOfComplement_of_surjective_mfderiv hn
    hD.surjective_mfderiv).isSubmersion
  refine ⟨(contMDiff_fst.comp hi.contMDiff).mdifferentiable hn0,
    hD.isCompl_pullback_ker_mfderiv_fst hn hu hπ,
    (isSubmersion_fst_transverseFiberProduct hn hu hπ htrans hπs).surjective_mfderiv hn0, ?_⟩
  · -- `u^* D` is the preimage of `D` under the second projection, which is transverse to `D`.
    rcases isEmpty_or_nonempty {p : B' × P // u p.1 = π p.2} with h | ⟨⟨p⟩⟩
    · exact isContMDiffDistribution_iff.2 fun p ↦ isEmptyElim p
    have : Nonempty P := ⟨p.val.2⟩
    have hFE : finrank ℝ F ≤ finrank ℝ E := hπs.finrank_le hn0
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
      (sup_le_sup_left ?_ _)).trans_eq (sup_comm _ _))
    rw [range_mfderiv_snd_transverseFiberProduct hn hu hπ htrans q]
    exact (LinearMap.ker_le_ker_comp _ _).trans (LinearMap.ker_le_comap _)

section UniversalProperty

variable {EQ HQ Q FC GC C : Type*}
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  [TopologicalSpace Q] [ChartedSpace HQ Q]
  [NormedAddCommGroup FC] [NormedSpace ℝ FC] [TopologicalSpace GC] {JC : ModelWithCorners ℝ FC GC}
  [TopologicalSpace C] [ChartedSpace GC C]
  {ρ : Q → C} {DQ : Π y : Q, Submodule ℝ (TangentSpace IQ y)}

/-- **Universal property of the pullback connection.** Let `Φ : Q → B' ×_B P` be a differentiable
map covering a differentiable map `φ : C → B'` of bases. Then `(Φ, φ)` is a morphism of
connections from `DQ` to the pullback connection `u^* D` exactly when the second component of `Φ`
and `u ∘ φ` form a morphism of connections from `DQ` to `D`. -/
theorem isEhresmannConnectionHom_pullback_iff :
    letI := hD.pullbackChartedSpace hn hu hπ
    ∀ {Φ : Q → {p : B' × P // u p.1 = π p.2}} {φ : C → B'},
      MDifferentiable IQ 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) Φ →
      MDifferentiable JC J' φ → (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) ∘ Φ = φ ∘ ρ →
      (IsEhresmannConnectionHom IQ JC 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J'
          ρ DQ (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) (hD.pullback hn hu hπ) Φ φ ↔
        IsEhresmannConnectionHom IQ JC I J ρ DQ π D
          ((fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) ∘ Φ) (u ∘ φ)) := by
  let := hD.pullbackChartedSpace hn hu hπ
  intro Φ φ hΦ hφ hcomm
  refine ⟨(hD.isEhresmannConnectionHom_pullback hn hu hπ).comp, fun h ↦
    { mdifferentiable := hΦ
      mdifferentiable_base := hφ
      comp_eq := hcomm
      mfderiv_mem := fun y v hv ↦ ?_ }⟩
  -- The second component of `dΦ v` is `d(snd ∘ Φ) v`, which is horizontal for `D`.
  have h' := h.mfderiv_mem y hv
  rwa [mfderiv_comp_apply y ((hD.isEhresmannConnectionHom_pullback hn hu hπ).mdifferentiable _)
    (hΦ y)] at h'

end UniversalProperty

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
(`TauCeti.IsEhresmannConnection.mfderiv_horizontalLift`). The pullback connection is an Ehresmann
connection by `TauCeti.IsEhresmannConnection.isEhresmannConnection_pullback`; the statement is
phrased for any proof `hD'` of this, so that the simplifier can apply it to every horizontal
lift. -/
@[simp]
theorem mfderiv_snd_horizontalLift_pullback {m' : ℕ∞ω} :
    letI := hD.pullbackChartedSpace hn hu hπ
    haveI := hD.isManifold_pullbackChartedSpace hn hu hπ hn
    ∀ (hD' : IsEhresmannConnection 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J' m'
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) (hD.pullback hn hu hπ))
      (p : {p : B' × P // u p.1 = π p.2}) (v : TangentSpace J' p.val.1),
      mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) I
          (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) p (hD'.horizontalLift p v) =
        hD.horizontalLift p.val.2 (mfderiv J' J u p.val.1 v) :=
  letI := hD.pullbackChartedSpace hn hu hπ
  haveI := hD.isManifold_pullbackChartedSpace hn hu hπ hn
  fun hD' ↦ (hD.isEhresmannConnectionHom_pullback hn hu hπ).mfderiv_horizontalLift hD' hD

/-- The horizontal lift for the pullback connection of a tangent vector `v` of `B'` at a point
`(b', x)` of the fibre product is the tangent vector with components `(v, h_x (du v))`, where `h`
is the horizontal lift of `D`. As in
`TauCeti.IsEhresmannConnection.mfderiv_snd_horizontalLift_pullback`, `hD'` is any proof that the
pullback connection is an Ehresmann connection. -/
theorem coe_horizontalLift_pullback_eq_iff {m' : ℕ∞ω} :
    letI := hD.pullbackChartedSpace hn hu hπ
    haveI := hD.isManifold_pullbackChartedSpace hn hu hπ hn
    ∀ (hD' : IsEhresmannConnection 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J' m'
        (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) (hD.pullback hn hu hπ))
      {p : {p : B' × P // u p.1 = π p.2}} {v : TangentSpace J' p.val.1}
      {ξ : TangentSpace 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) p},
      (hD'.horizontalLift p v :
          TangentSpace 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) p) = ξ ↔
        mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) J'
            (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.1) p ξ = v ∧
          mfderiv 𝓘(ℝ, Fin (finrank ℝ F' + finrank ℝ E - finrank ℝ F) → ℝ) I
            (fun q : {p : B' × P // u p.1 = π p.2} ↦ q.val.2) p ξ =
          hD.horizontalLift p.val.2 (mfderiv J' J u p.val.1 v) := by
  let := hD.pullbackChartedSpace hn hu hπ
  have := hD.isManifold_pullbackChartedSpace hn hu hπ hn
  intro hD' p v ξ
  refine ⟨fun h ↦ h ▸ ⟨hD'.mfderiv_horizontalLift p v,
    hD.mfderiv_snd_horizontalLift_pullback hn hu hπ hD' p v⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  -- A tangent vector of the fibre product is determined by its two components.
  refine (sub_eq_zero.1 (eq_zero_of_mfderiv_transverseFiberProduct hn hu hπ
    (transverse_mfderiv hD) p _ ?_ ?_)).symm
  · rw [map_sub, h₁, hD'.mfderiv_horizontalLift, sub_self]
  · rw [map_sub, h₂, hD.mfderiv_snd_horizontalLift_pullback hn hu hπ hD', sub_self]

end IsEhresmannConnection

end TauCeti
