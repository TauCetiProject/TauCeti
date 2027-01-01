/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Capacity.HoferZehnder
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Map
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Cotangent
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Topology.SeparatedMap
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# Capacities under proper local symplectomorphisms and finite coverings

Let `ψ : M → M₂` be a smooth local diffeomorphism which pulls a nondegenerate two-form `σ₂` back
to `σ`, which is surjective, and under which preimages of compact sets lie in compact sets
(`Filter.Tendsto ψ (cocompact M) (cocompact M₂)`; this holds when `M` is compact, and for every
proper map). Then every Hamiltonian `G` that is `HZ°`-admissible for `U` in `W` pulls back to a
Hamiltonian `G ∘ ψ` that is admissible for `ψ⁻¹(U)` in `ψ⁻¹(W)`, with the same maximum
(`TauCeti.SmoothTwoForm.IsContractibleHZAdmissible.comp`), so that

`c°_HZ(U; W, σ₂) ≤ c°_HZ(ψ⁻¹(U); ψ⁻¹(W), σ)`

(`TauCeti.SmoothTwoForm.IsNondegenerate.le_contractibleHZCapacity_preimage`). The support, sign,
vanishing and maximum conditions pass to `G ∘ ψ` because `ψ` is continuous, surjective and
cocompact, and because a local diffeomorphism sends boundary points of `M` exactly to boundary
points of `M₂`. For the periodic orbits: `ψ` carries the Hamiltonian
vector field of `G ∘ ψ` to that of `G`, so a fast periodic orbit `γ` of `G ∘ ψ`, contractible in
`ψ⁻¹(W)`, projects to a fast periodic orbit `ψ ∘ γ` of `G`, contractible in `W`. The latter is
constant, so `γ` runs in one fibre of `ψ`; the fibres of a local homeomorphism are discrete, so `γ`
is constant as well.

For cotangent bundles this gives the descent of finiteness of capacities along finite coverings
(Barraud–Damian–Humilière–Oancea, Remark 6.2). Let `ρ : M → N` be a smooth local diffeomorphism
which is a local isometry for continuous Riemannian metrics on `M` and `N`, for instance a covering
map with the lifted metric. Its cotangent map `ρ̂ : T*M → T*N`, `(x, p) ↦ (ρ x, p ∘ (dρ_x)⁻¹)`
(`TauCeti.CotangentBundle.cotangentMap`), is a local symplectomorphism for the canonical
symplectic forms and preserves the norms of covectors
(`TauCeti.CotangentBundle.norm_cotangentMap_snd`), so the unit codisc bundle `D*M` is the preimage
of `D*N` (`TauCeti.CotangentBundle.preimage_cotangentMap_codiscBundle`). A compact set of
covectors of `N` lies over a compact set and has bounded norm, so if `ρ` is cocompact then so is
`ρ̂`. So if `ρ` is surjective and cocompact (for instance, a finite covering of a compact manifold),
then

`c°_HZ(D*N) ≤ c°_HZ(D*M)`

(`TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_le`): finiteness of the capacity of
the unit codisc bundle of a finite cover gives finiteness downstairs.

## Main results

* `TauCeti.IsHZNormalized.comp`: normalised Hamiltonians pull back along surjective cocompact local
  diffeomorphisms.
* `TauCeti.SmoothTwoForm.IsContractibleHZAdmissible.comp`: so do admissible Hamiltonians, along
  such maps pulling one nondegenerate form back to the other.
* `TauCeti.SmoothTwoForm.IsNondegenerate.le_contractibleHZCapacity_preimage`: capacities do not
  decrease under pullback along such maps.
* `TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_le`: the capacity of the unit codisc
  bundle does not increase under descent along a surjective cocompact local isometry, such as a
  finite Riemannian covering.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Remark 6.2.
* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Section 4.1.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {ψ : M → M₂} {U W : Set M₂} {G : M₂ → ℝ}

/-- **Normalised Hamiltonians pull back along surjective cocompact local diffeomorphisms.** If
`ψ : M → M₂` is a smooth local diffeomorphism which is surjective and under which preimages of
compact sets lie in compact sets, and `G` is normalised for `U`, then `G ∘ ψ` is normalised for
`ψ⁻¹(U)`. -/
theorem IsHZNormalized.comp (hψ : IsLocalDiffeomorph I I₂ ∞ ψ)
    (hcpt : Tendsto ψ (cocompact M) (cocompact M₂)) (hsurj : Surjective ψ)
    (hG : IsHZNormalized I₂ U G) : IsHZNormalized I (ψ ⁻¹' U) (G ∘ ψ) where
  contMDiff := hG.contMDiff.comp hψ.contMDiff
  isCompact_tsupport := by
    -- `tsupport (G ∘ ψ)` is closed and lies in `ψ⁻¹(tsupport G)`, which lies in a compact set.
    obtain ⟨K, hK, hsub⟩ := mem_cocompact'.1 (hcpt hG.isCompact_tsupport.compl_mem_cocompact)
    refine hK.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_comp_subset_preimage G hψ.contMDiff.continuous).trans ?_)
    simpa using hsub
  tsupport_subset_interior := (tsupport_comp_subset_preimage G hψ.contMDiff.continuous).trans <|
    (preimage_mono hG.tsupport_subset_interior).trans
      (preimage_interior_subset_interior_preimage hψ.contMDiff.continuous)
  tsupport_subset_interior_manifold :=
    (tsupport_comp_subset_preimage G hψ.contMDiff.continuous).trans fun x hx ↦
      ((hψ x).isInteriorPoint_iff (by simp)).2 (hG.tsupport_subset_interior_manifold hx)
  nonneg x := hG.nonneg (ψ x)
  exists_isOpen_eqOn_zero := by
    obtain ⟨O, hO, hOne, hOU, hzero⟩ := hG.exists_isOpen_eqOn_zero
    exact ⟨ψ ⁻¹' O, hO.preimage hψ.contMDiff.continuous, hOne.preimage hsurj, preimage_mono hOU,
      fun x hx ↦ hzero hx⟩

namespace SmoothTwoForm

variable [IsManifold I ∞ M] [IsManifold I₂ ∞ M₂] [FiniteDimensional ℝ E]
  {σ : SmoothTwoForm I M} {σ₂ : SmoothTwoForm I₂ M₂}

/-- **Admissible Hamiltonians pull back along surjective cocompact local symplectomorphisms.** Let
`ψ : M → M₂` be a smooth local diffeomorphism pulling a nondegenerate form `σ₂` back to `σ`, which
is surjective and under which preimages of compact sets lie in compact sets. If `G` is
`HZ°`-admissible for `U` in `W`, then `G ∘ ψ` is `HZ°`-admissible for `ψ⁻¹(U)` in `ψ⁻¹(W)`. -/
theorem IsContractibleHZAdmissible.comp (hσ₂ : σ₂.IsNondegenerate)
    (hψ : IsLocalDiffeomorph I I₂ ∞ ψ) (hψσ : SmoothForm.mpullback ψ hψ.contMDiff σ₂ = σ)
    (hcpt : Tendsto ψ (cocompact M) (cocompact M₂)) (hsurj : Surjective ψ)
    (hG : σ₂.IsContractibleHZAdmissible W U G) :
    σ.IsContractibleHZAdmissible (ψ ⁻¹' W) (ψ ⁻¹' U) (G ∘ ψ) := by
  refine
    { toIsHZNormalized := hG.toIsHZNormalized.comp hψ hcpt hsurj
      exists_isOpen_isMaxOn := ?_
      eq_of_isMIntegralCurve := ?_ }
  · obtain ⟨O, hO, hOne, hmax⟩ := hG.exists_isOpen_isMaxOn
    exact ⟨ψ ⁻¹' O, hO.preimage hψ.contMDiff.continuous, hOne.preimage hsurj,
      fun x hx ↦ isMaxOn_iff.2 fun y _ ↦ isMaxOn_iff.1 (hmax _ hx) (ψ y) (mem_univ _)⟩
  · rintro T γ hT hT1 hγ hper ⟨g, hg, hgγ⟩ t
    -- `M₂` is nonempty, and its model space is finite-dimensional, being isomorphic to `E`.
    obtain ⟨-, -, ⟨y, -⟩, -⟩ := hG.exists_isOpen_eqOn_zero
    obtain ⟨x, -⟩ := hsurj y
    obtain ⟨d, -⟩ := hψ.isInvertible_mfderiv (by simp) x
    have : FiniteDimensional ℝ E₂ := d.toLinearEquiv.finiteDimensional
    have hσ : σ.IsNondegenerate := hψσ ▸ hσ₂.isNondegenerate_mpullback_of_isLocalDiffeomorph hψ
    -- The projected curve `ψ ∘ γ` is a fast periodic orbit of `G`, contractible in `W`.
    have hγ₂ : IsMIntegralCurve (ψ ∘ γ) (σ₂.hamiltonianVectorField G) :=
      hσ.isMIntegralCurve_comp_hamiltonianVectorField hσ₂ hψ.contMDiff hψσ
        (fun _ ↦ (hψ.isInvertible_mfderiv (by simp) _).surjective)
        (fun _ ↦ (hG.contMDiff _).mdifferentiableAt (by simp)) hγ
    let r : C(ψ ⁻¹' W, W) :=
      ⟨fun z ↦ ⟨ψ z, z.property⟩, (hψ.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    have hconst := hG.eq_of_isMIntegralCurve T (ψ ∘ γ) hT hT1 hγ₂ (hper.comp ψ)
      ⟨r.comp g, hg.comp_right _, fun s ↦ by simp [r, hgγ]⟩
    -- So `γ` runs in the fibre of `ψ` through `γ 0`, which is discrete.
    have := (hψ.isLocalHomeomorph.isLocallyInjective.isDiscrete_preimage_singleton
      (ψ (γ 0))).to_subtype
    let γ' : ℝ → ψ ⁻¹' {ψ (γ 0)} := fun s ↦ ⟨γ s, hconst s⟩
    exact congrArg Subtype.val
      ((hγ.continuous.subtype_mk _ : Continuous γ').isConst_of_preconnectedSpace t 0)

/-- **Capacities do not decrease under pullback along surjective cocompact local
symplectomorphisms.** Let `ψ : M → M₂` be a smooth local diffeomorphism pulling a nondegenerate
form `σ₂` back to `σ`, which is surjective and under which preimages of compact sets lie in
compact sets, as for a finite covering. Then `c°_HZ(U; W, σ₂) ≤ c°_HZ(ψ⁻¹(U); ψ⁻¹(W), σ)` for all
`U, W ⊆ M₂`. -/
theorem IsNondegenerate.le_contractibleHZCapacity_preimage (hσ₂ : σ₂.IsNondegenerate)
    (hψ : IsLocalDiffeomorph I I₂ ∞ ψ) (hψσ : SmoothForm.mpullback ψ hψ.contMDiff σ₂ = σ)
    (hcpt : Tendsto ψ (cocompact M) (cocompact M₂)) (hsurj : Surjective ψ) (W U : Set M₂) :
    σ₂.contractibleHZCapacity W U ≤ σ.contractibleHZCapacity (ψ ⁻¹' W) (ψ ⁻¹' U) :=
  contractibleHZCapacity_le_iff.2 fun G hG ↦ by
    simpa only [comp_apply, hsurj.iSup_comp] using
      (hG.comp hσ₂ hψ hψσ hcpt hsurj).ofReal_iSup_le_contractibleHZCapacity

end SmoothTwoForm

namespace CotangentBundle

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {ρ : M → N}

/-- **Cotangent maps of local isometries preserve the norms of covectors.** If the differential of
`ρ` at `x` is invertible and preserves the norms of tangent vectors, then the cotangent map of `ρ`
sends a covector at `x` to a covector of the same norm. -/
theorem norm_cotangentMap_snd {z : CotangentBundle I M}
    (hd : (mfderiv I J ρ z.proj).IsInvertible)
    (hρ : ∀ v : TangentSpace I z.proj, ‖mfderiv I J ρ z.proj v‖ = ‖v‖) :
    ‖(cotangentMap I J ρ z).snd‖ = ‖z.snd‖ := by
  -- The differential is a linear isometric equivalence `e`, and the image covector, which lies
  -- over `ρ z.proj`, is `z.snd ∘ e⁻¹`.
  let e : TangentSpace I z.proj ≃ₗᵢ[ℝ] TangentSpace J (ρ z.proj) :=
    LinearIsometryEquiv.ofSurjective ⟨(mfderiv I J ρ z.proj : _ →ₗ[ℝ] _), hρ⟩ hd.surjective
  have hsnd := cotangentMap_snd_apply_mfderiv (I := I) (J := J) hd
  have hproj := proj_cotangentMap (I := I) (J := J) ρ z
  generalize cotangentMap I J ρ z = w at hsnd hproj ⊢
  obtain ⟨y, p⟩ := w
  dsimp only at hsnd hproj ⊢
  subst hproj
  have hp : p = z.snd.comp (e.symm : TangentSpace J (ρ z.proj) →L[ℝ] TangentSpace I z.proj) := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    exact (hsnd v).trans (congrArg z.snd (e.symm_apply_apply v).symm)
  rw [hp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- **The unit codisc bundle is the preimage of the unit codisc bundle under the cotangent map of
a local isometry.** If every differential of `ρ` is invertible and preserves the norms of tangent
vectors, then a covector of `M` has norm at most one exactly when its image under the cotangent
map of `ρ` has. -/
theorem preimage_cotangentMap_codiscBundle (hd : ∀ x, (mfderiv I J ρ x).IsInvertible)
    (hρ : ∀ x (v : TangentSpace I x), ‖mfderiv I J ρ x v‖ = ‖v‖) :
    cotangentMap I J ρ ⁻¹' codiscBundle J N = codiscBundle I M := by
  ext z
  simp [norm_cotangentMap_snd (hd z.proj) (hρ z.proj)]

section Cocompact

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y)]

/-- Cotangent maps of cocompact local isometries are cocompact: a compact set of covectors of `N`
lies over a compact set and has bounded norm, and so has its preimage. -/
private theorem tendsto_cotangentMap_cocompact (hd : ∀ x, (mfderiv I J ρ x).IsInvertible)
    (hρ : ∀ x (v : TangentSpace I x), ‖mfderiv I J ρ x v‖ = ‖v‖)
    (hcpt : Tendsto ρ (cocompact M) (cocompact N)) :
    Tendsto (cotangentMap I J ρ) (cocompact (CotangentBundle I M))
      (cocompact (CotangentBundle J N)) := by
  -- Over an empty base there is nothing to prove; otherwise `F ≃ E` is finite-dimensional.
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · have : IsEmpty (CotangentBundle I M) := ⟨fun z ↦ hM.false z.proj⟩
    rw [filter_eq_bot_of_isEmpty (cocompact (CotangentBundle I M))]
    exact tendsto_bot
  obtain ⟨d, -⟩ := hd x
  have : FiniteDimensional ℝ F := d.toLinearEquiv.finiteDimensional
  refine (hasBasis_cocompact.tendsto_iff hasBasis_cocompact).2 fun K hK ↦ ?_
  -- The base points of the preimage of `K` lie in a compact set `L`, and their norms are bounded.
  obtain ⟨L, hL, hLsub⟩ := mem_cocompact'.1
    (hcpt (hK.image (FiberBundle.continuous_proj (F →L[ℝ] ℝ) _)).compl_mem_cocompact)
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm_snd.continuousOn
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hLC : IsCompact {z : CotangentBundle I M | z.proj ∈ L ∧ ‖z.snd‖ ≤ C} := by
    refine hL.norm_le_bundle_of_continuous (F := E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) continuous_norm_snd (fun x ↦ ?_) C
    exact (isContinuousFiberNorm_norm E
      (fun x : M ↦ TangentSpace I x)).exists_eventually_norm_continuousLinearMapAt_hom_le
        (E₂ := Trivial M ℝ) (isContinuousFiberNorm_trivial M ℝ) x
  refine ⟨_, hLC, fun z hz hzK ↦ hz ⟨hLsub fun h ↦ h ⟨_, hzK, proj_cotangentMap ρ z⟩, ?_⟩⟩
  rw [← norm_cotangentMap_snd (hd z.proj) (hρ z.proj)]
  exact hC ⟨_, hzK, rfl⟩

end Cocompact

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y)]

/-- **Descent of the capacity of the unit codisc bundle along finite coverings.** Let
`ρ : M → N` be a smooth local diffeomorphism which preserves the norms of tangent vectors for
continuous Riemannian metrics on `M` and `N`, which is surjective, and under which preimages of
compact sets lie in compact sets; for instance, a covering map of a compact manifold onto `N`,
with the lifted metric on `M`. Then `c°_HZ(D*N) ≤ c°_HZ(D*M)`: an admissible Hamiltonian for
`D*N` pulls back, along the cotangent map of `ρ`, to an admissible Hamiltonian for `D*M` with the
same maximum. In particular `c°_HZ(D*M) < ∞` implies `c°_HZ(D*N) < ∞`. -/
theorem contractibleHZCapacity_codiscBundle_le (hρ : IsLocalDiffeomorph I J ∞ ρ)
    (hnorm : ∀ x (v : TangentSpace I x), ‖mfderiv I J ρ x v‖ = ‖v‖)
    (hcpt : Tendsto ρ (cocompact M) (cocompact N)) (hsurj : Surjective ρ) :
    (symplecticForm J N).contractibleHZCapacity (codiscBundle J N) (codiscBundle J N) ≤
      (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) := by
  have hd := hρ.isInvertible_mfderiv (by simp)
  have h := isSymplectic_symplecticForm.isNondegenerate.le_contractibleHZCapacity_preimage
    hρ.isLocalDiffeomorph_cotangentMap
    (mpullback_cotangentMap_symplecticForm hd hρ.contMDiff_cotangentMap)
    (tendsto_cotangentMap_cocompact hd hnorm hcpt) ((cotangentMap_surjective_iff hd).2 hsurj)
    (codiscBundle J N) (codiscBundle J N)
  rwa [preimage_cotangentMap_codiscBundle hd hnorm] at h

end CotangentBundle

end TauCeti
