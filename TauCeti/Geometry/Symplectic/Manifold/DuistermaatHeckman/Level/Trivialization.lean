/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Level.Trivialization
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.BasicCohomology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Convex.Segment.Connected

/-!
# Path independence of the transport between reduced spaces

Let a Lie group `G` act smoothly on a manifold `M`, let `μ : M → 𝔤*` be read in the coordinates of
a basis `b` of `𝔤`, and let `U` be an open set of values. A level trivialization
`Θ : P × U → M` over `U` (`TauCeti.IsLevelTrivialization`) identifies `P` equivariantly with every
level over `U`. When `G` is compact and `μ` is a `G`-invariant proper moment map for a two-form `σ`
whose values over `U` are all regular, the action on these levels is locally free, the reduced
spaces `μ⁻¹(c) / G` are orbifolds whose de Rham cohomology is the basic cohomology of the levels,
`TauCeti.basicCohomology`, and two values of `U` joined by a segment in `U` have a Gauss–Manin
transport between the cohomologies of their reduced spaces,
`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport`. This file compares these transports with
the identifications given by a level trivialization.

* **Segments.** Along a segment of regular values in `U`, the identifications given by a level
  trivialization induce the Gauss–Manin transport
  (`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport_trans_equivOfDiffeomorph`).
* **Path independence.** Any two points of a connected open set are joined by a chain of segments in
  it, so two level trivializations over a connected `U` which agree on one level induce the same map
  on basic cohomology at every level
  (`TauCeti.IsLevelTrivialization.basicCohomology_equivOfDiffeomorph_eq`). This uses neither a
  moment map nor regularity: the two trivializations are joined by equivariant homotopies along
  segments.
* **Variation.** If `σ` is closed and `G`-invariant with a moment map `μ`, the coadjoint action is
  trivial, as for a torus, and `A` is a connection form on `P`, then the reduced classes satisfy
  `[Θ(·, u₁)^* σ] = [Θ(·, u₀)^* σ] + [⟨c₁ - c₀, dA⟩]` in the basic cohomology of `P`, for all `u₀`
  and `u₁` in a connected `U`, where `c₀` and `c₁` are the covectors with coordinates `u₀` and `u₁`,
  whether or not the segment from `u₀` to `u₁` lies in `U`
  (`TauCeti.SmoothTwoForm.IsMomentMap.basicClass_slice_eq_add`). Neither properness nor regularity
  of `μ` is used.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2.
-/

public section

noncomputable section

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A function on a connected open set `U` of coordinates which takes the same value at the two ends
of every smooth affine path in `U` is constant. -/
private theorem apply_eq_of_affine_path {ι : Type*} [Fintype ι] {U : Opens (ι → ℝ)}
    [PreconnectedSpace U] {X : Type*} {f : U → X}
    (hf : ∀ (u v : U) (γ : Icc (0 : ℝ) 1 → U), ContMDiff (𝓡∂ 1) 𝓘(ℝ, ι → ℝ) ∞ γ → γ 0 = u →
      γ 1 = v → (∀ t, (γ t : ι → ℝ) = (u : ι → ℝ) + (t : ℝ) • ((v : ι → ℝ) - u)) → f u = f v)
    (u v : U) : f u = f v := by
  refine (isPreconnected_iff_preconnectedSpace.2 ‹_›).apply_eq_of_segment_subset U.isOpen
    (fun u v huv ↦ ?_) u v
  have hmem (t : Icc (0 : ℝ) 1) : (u : ι → ℝ) + (t : ℝ) • ((v : ι → ℝ) - u) ∈ U :=
    huv (segment_eq_image' ℝ (u : ι → ℝ) v ▸ ⟨t, t.property, rfl⟩)
  refine hf u v (fun t ↦ ⟨_, hmem t⟩) ((ContMDiff.subtypeVal_comp_iff _ _).1 ?_)
    (Subtype.ext (by simp)) (Subtype.ext (by simp)) fun _ ↦ rfl
  exact (contDiff_const.add (contDiff_id.smul contDiff_const) : ContDiff ℝ ∞
    fun t : ℝ ↦ (u : ι → ℝ) + t • ((v : ι → ℝ) - u)).contMDiff.comp contMDiff_subtypeVal_Icc

/-! ### Comparison with the transport along segments -/

namespace SmoothTwoForm.IsMomentMap

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P]
  {ι : Type*} [Fintype ι]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {U : Opens (ι → ℝ)} {c₁ c₂ : Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
  (hμG : ∀ (g : G) x, μ (g • x) = μ x) (b : Module.Basis ι ℝ (GroupLieAlgebra I G))
  (hμp : IsProperMap fun x i ↦ μ x (b i))

omit [I'.Boundaryless] in
/-- **A level trivialization computes the Gauss–Manin transports along segments.** Let
`Θ : P × U → M` be a level trivialization, let the segment `[c₁, c₂]` consist of regular values with
coordinates in `U`, and let `e₁ : P ≃ P₁` and `e₂ : P ≃ P₂` be the identifications of `P` with the
levels at `c₁` and `c₂` given by `Θ`. Then the Gauss–Manin transport `T : H_bas(P₂) ≃ H_bas(P₁)`
satisfies `e₁^* ∘ T = e₂^*`. The levels `P₁` and `P₂` may be modelled on a different space from
`P`. -/
theorem gaussManinTransport_trans_equivOfDiffeomorph
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁] [MulAction G P₁]
    [ContMDiffSMul I I₁ ∞ G P₁]
    {P₂ : Type*} [TopologicalSpace P₂] [ChartedSpace H₁ P₂] [IsManifold I₁ ∞ P₂] [MulAction G P₂]
    [ContMDiffSMul I I₁ ∞ G P₂] {Θ : P × U → M}
    (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (hreg : ∀ x, μ x ∈ segment ℝ c₁ c₂ → Surjective (h.differential x))
    (hseg : ∀ c ∈ segment ℝ c₁ c₂, (fun i ↦ c (b i)) ∈ U)
    {i₁ : P₁ → M} {i₂ : P₂ → M} (hi₁ : Manifold.IsSmoothEmbedding I₁ J ∞ i₁)
    (hi₂ : Manifold.IsSmoothEmbedding I₁ J ∞ i₂) (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p)
    (hi₂G : ∀ (g : G) p, i₂ (g • p) = g • i₂ p) (hi₁μ : range i₁ = μ ⁻¹' {c₁})
    (hi₂μ : range i₂ = μ ⁻¹' {c₂}) {u₁ u₂ : U} (hu₁ : ∀ i, c₁ (b i) = (u₁ : ι → ℝ) i)
    (hu₂ : ∀ i, c₂ (b i) = (u₂ : ι → ℝ) i)
    (e₁ : P ≃ₘ⟮I', I₁⟯ P₁) (he₁ : ∀ (g : G) p, e₁ (g • p) = g • e₁ p)
    (hie₁ : ∀ p, i₁ (e₁ p) = Θ (p, u₁))
    (e₂ : P ≃ₘ⟮I', I₁⟯ P₂) (he₂ : ∀ (g : G) p, e₂ (g • p) = g • e₂ p)
    (hie₂ : ∀ p, i₂ (e₂ p) = Θ (p, u₂)) (k : ℕ) :
    (h.gaussManinTransport hμG b hμp hreg hi₁ hi₂ hi₁G hi₂G hi₁μ hi₂μ k).trans
        (basicCohomology.equivOfDiffeomorph (I := I) e₁ he₁ k) =
      basicCohomology.equivOfDiffeomorph (I := I) e₂ he₂ k := by
  have hmem (t : Icc (0 : ℝ) 1) :
      (fun i ↦ (c₁ + (t : ℝ) • (c₂ - c₁)) (b i)) ∈ U :=
    hseg _ (segment_eq_image' ℝ c₁ c₂ ▸ ⟨t, t.property, rfl⟩)
  let γ (t : Icc (0 : ℝ) 1) : U := ⟨_, hmem t⟩
  have hγ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ι → ℝ) ∞ γ := (ContMDiff.subtypeVal_comp_iff _ _).1 <|
    contMDiff_pi_module_iff.2 fun i ↦
      (contDiff_const.add (contDiff_id.mul contDiff_const) : ContDiff ℝ ∞ fun t : ℝ ↦
        c₁ (b i) + t * (c₂ - c₁) (b i)).contMDiff.comp contMDiff_subtypeVal_Icc
  have he₁' := e₁.symm_apply_smul he₁
  have hγ₀ : γ 0 = u₁ := Subtype.ext (funext fun i ↦ by simp [γ, hu₁])
  have hγ₁ : γ 1 = u₂ := Subtype.ext (funext fun i ↦ by simp [γ, hu₂])
  rw [h.gaussManinTransport_eq hμG b hμp hreg hi₁ hi₂ hi₁G hi₂G hi₁μ hi₂μ (e₁.symm.trans e₂)
    (fun g ↦ Function.Semiconj.trans (he₁' g) (he₂ g))
    (Φ := fun z ↦ Θ (e₁.symm z.1, γ z.2))
    (hΘ.isSmoothEmbedding.contMDiff.comp
      ((e₁.symm.contMDiff.comp contMDiff_fst).prodMk (hγ.comp contMDiff_snd)))
    (fun q t ↦ hΘ.apply_eq (fun i ↦ rfl) _) (fun g q t ↦ by rw [he₁', hΘ.map_smul])
    (fun q ↦ by rw [hγ₀, ← hie₁, e₁.apply_symm_apply])
    (fun q ↦ by rw [hγ₁, ← hie₂, Diffeomorph.coe_trans, comp_apply]) k,
    basicCohomology.equivOfDiffeomorph_trans e₁.symm he₁' e₂ he₂,
    basicCohomology.equivOfDiffeomorph_symm e₁ he₁, LinearEquiv.trans_assoc,
    LinearEquiv.symm_trans_self, LinearEquiv.trans_refl]

/-- **The Gauss–Manin transport between two slices of a level trivialization is the identity.** If
the segment `[c₁, c₂]` joining the values with coordinates `u₁` and `u₂` consists of regular values
with coordinates in `U`, the Gauss–Manin transport between the slices of `Θ` at `u₁` and `u₂` is the
identity of the basic cohomology of `P`. -/
theorem gaussManinTransport_slice_eq_refl {Θ : P × U → M}
    (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (hreg : ∀ x, μ x ∈ segment ℝ c₁ c₂ → Surjective (h.differential x))
    (hseg : ∀ c ∈ segment ℝ c₁ c₂, (fun i ↦ c (b i)) ∈ U) {u₁ u₂ : U}
    (hu₁ : ∀ i, c₁ (b i) = (u₁ : ι → ℝ) i) (hu₂ : ∀ i, c₂ (b i) = (u₂ : ι → ℝ) i) (k : ℕ) :
    h.gaussManinTransport hμG b hμp hreg (hΘ.isSmoothEmbedding_slice u₁)
        (hΘ.isSmoothEmbedding_slice u₂) (fun g p ↦ hΘ.map_smul g p u₁)
        (fun g p ↦ hΘ.map_smul g p u₂) (hΘ.range_slice hu₁) (hΘ.range_slice hu₂) k =
      LinearEquiv.refl ℝ _ := by
  have hT := h.gaussManinTransport_trans_equivOfDiffeomorph hμG b hμp hΘ hreg hseg
    (hΘ.isSmoothEmbedding_slice u₁) (hΘ.isSmoothEmbedding_slice u₂)
    (fun g p ↦ hΘ.map_smul g p u₁) (fun g p ↦ hΘ.map_smul g p u₂) (hΘ.range_slice hu₁)
    (hΘ.range_slice hu₂) hu₁ hu₂ (Diffeomorph.refl I' P ∞) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (Diffeomorph.refl I' P ∞) (fun _ _ ↦ rfl) (fun _ ↦ rfl) k
  rwa [basicCohomology.equivOfDiffeomorph_refl, LinearEquiv.trans_refl] at hT

end Transport

end SmoothTwoForm.IsMomentMap

/-! ### Comparison across a connected set of values -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P]
  {ι : Type*} [Fintype ι]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {b : Module.Basis ι ℝ (GroupLieAlgebra I G)}
  {U : Opens (ι → ℝ)} [PreconnectedSpace U] {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Path independence.** Let `U` be a connected open set of values, and let `Θ` and `Θ'` be two
level trivializations over `U` which agree on the level at `u₀`. At every `u₁ ∈ U`, the
identifications `e, e' : P ≃ P₁` with the level at `u₁` given by `Θ` and `Θ'` induce the same
isomorphism on basic cohomology in every degree. -/
theorem IsLevelTrivialization.basicCohomology_equivOfDiffeomorph_eq
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁] [MulAction G P₁]
    [ContMDiffSMul I I₁ ∞ G P₁] {Θ Θ' : P × U → M}
    (hΘ : IsLevelTrivialization J I' μ b U Θ) (hΘ' : IsLevelTrivialization J I' μ b U Θ') {u₀ : U}
    (hΘ₀ : ∀ p, Θ' (p, u₀) = Θ (p, u₀)) {i₁ : P₁ → M} {u₁ : U}
    (e : P ≃ₘ⟮I', I₁⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    (hie : ∀ p, i₁ (e p) = Θ (p, u₁))
    (e' : P ≃ₘ⟮I', I₁⟯ P₁) (he' : ∀ (g : G) p, e' (g • p) = g • e' p)
    (hie' : ∀ p, i₁ (e' p) = Θ' (p, u₁)) (k : ℕ) :
    basicCohomology.equivOfDiffeomorph (I := I) e he k =
      basicCohomology.equivOfDiffeomorph (I := I) e' he' k := by
  -- `d (·, u)` compares the two identifications of `P` with the level at `u`.
  obtain ⟨d, hd, hdG, hdΘ⟩ := hΘ.exists_contMDiff_comparison hΘ'
  have hds (u : U) : ContMDiff I' I' ∞ fun p ↦ d (p, u) :=
    hd.comp (contMDiff_id.prodMk contMDiff_const)
  -- The maps induced by `d (·, u)` agree along segments, by the homotopy `d (·, γ t)`.
  have hD := apply_eq_of_affine_path (f := fun u ↦ basicCohomology.map (I := I) contMDiff_id
      (fun p ↦ d (p, u)) (hds u) (fun g p ↦ hdG g p u) k) (fun u v γ hγ hγ₀ hγ₁ _ ↦ by
    subst hγ₀ hγ₁
    exact basicCohomology.map_eq_of_homotopy contMDiff_id (hds _) (hds _) _ _
      (Φ := fun z ↦ d (z.1, γ z.2)) (hd.comp (contMDiff_fst.prodMk (hγ.comp contMDiff_snd)))
      (fun g p t ↦ hdG g p _) (fun _ ↦ rfl) (fun _ ↦ rfl) k) u₁ u₀
  have hd₀ : (fun p ↦ d (p, u₀)) = id := funext fun p ↦ congrArg Prod.fst
    (hΘ'.isSmoothEmbedding.isEmbedding.injective ((hdΘ p u₀).trans (hΘ₀ p).symm))
  -- `i₁` is injective, as `i₁ ∘ e` is the slice of `Θ` at `u₁`; so `e = e' ∘ d (·, u₁)`.
  have hi₁ : Injective i₁ := fun x y hxy ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, hie, hie] at hxy
    exact e.symm.injective (congrArg Prod.fst (hΘ.isSmoothEmbedding.isEmbedding.injective hxy))
  have hee : ⇑e = e' ∘ fun p ↦ d (p, u₁) := funext fun p ↦
    hi₁ ((hie p).trans ((hdΘ p u₁).symm.trans (hie' _).symm))
  refine LinearEquiv.ext fun c ↦ ?_
  rw [basicCohomology.equivOfDiffeomorph_apply, basicCohomology.equivOfDiffeomorph_apply]
  refine LinearMap.congr_fun ?_ c
  rw [basicCohomology.map_congr _ contMDiff_id _ ((e'.contMDiff).comp (hds u₁)) hee _
      (fun g p ↦ (congrArg e' (hdG g p u₁)).trans (he' g _)) k,
    basicCohomology.map_comp contMDiff_id contMDiff_id _ (hds u₁) (fun g p ↦ hdG g p u₁) _
      e'.contMDiff he' k, hD,
    basicCohomology.map_congr _ contMDiff_id _ contMDiff_id hd₀ _ (fun _ _ ↦ rfl) k,
    basicCohomology.map_id, LinearMap.id_comp]

/-- **The variation of the reduced classes of a trivialization.** Let `Θ : P × U → M` be a level
trivialization over a connected open set of values of a moment map `μ`, let `σ` be closed and
`G`-invariant, let the coadjoint action of `G` be trivial, as for a torus, and let `A` be a
`𝔤`-valued one-form on `P` with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_P) = -ξ`. Then
`[Θ(·, u₁)^* σ] = [Θ(·, u₀)^* σ] + [⟨c₁ - c₀, dA⟩]` in the basic cohomology of `P`, for all `u₀` and
`u₁` in `U`, where `c₀` and `c₁` are the covectors with coordinates `u₀` and `u₁` in the basis `b`.
Neither properness nor regularity of `μ` is needed. -/
theorem SmoothTwoForm.IsMomentMap.basicClass_slice_eq_add [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold J ∞ M] [T2Space M]
    [ContMDiffSMul I J ∞ G M] [CompleteSpace F] {σ : SmoothTwoForm J M}
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    {Θ : P × U → M} (hΘ : IsLevelTrivialization J I' μ b U Θ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hAd : ∀ (g : G) ν, Lie.coadjointRepresentation ℝ I G g ν = ν) {A : SmoothForm I' P E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ p (ξ : GroupLieAlgebra I G), A.val p ![fundamentalVectorField I' ξ p] = -ξ)
    {u₀ u₁ : U} (hu₀ : ∀ i, c₀ (b i) = (u₀ : ι → ℝ) i) (hu₁ : ∀ i, c₁ (b i) = (u₁ : ι → ℝ) i) :
    h.basicClass hσ hσinv (hΘ.isSmoothEmbedding.contMDiff.comp
        (contMDiff_id.prodMk contMDiff_const)) (fun g p ↦ hΘ.map_smul g p u₁) (hΘ.apply_eq hu₁) =
      h.basicClass hσ hσinv (hΘ.isSmoothEmbedding.contMDiff.comp
          (contMDiff_id.prodMk contMDiff_const)) (fun g p ↦ hΘ.map_smul g p u₀)
          (hΘ.apply_eq hu₀) +
        haveI := (hΘ.isSmoothEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft u₀)).t2Space
        basicCohomology.curvaturePairing (c₁ - c₀) (fun g ↦ hAd g (c₁ - c₀)) A hAinv hA := by
  have := (hΘ.isSmoothEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft u₀)).t2Space
  have hν (u : U) (i : ι) : b.constr ℝ (u : ι → ℝ) (b i) = (u : ι → ℝ) i := b.constr_basis ℝ _ i
  obtain rfl : c₀ = b.constr ℝ (u₀ : ι → ℝ) := (b.constr_eq ℝ fun i ↦ (hu₀ i).symm).symm
  obtain rfl : c₁ = b.constr ℝ (u₁ : ι → ℝ) := (b.constr_eq ℝ fun i ↦ (hu₁ i).symm).symm
  have hs (u : U) : ContMDiff I' J ∞ fun p ↦ Θ (p, u) :=
    hΘ.isSmoothEmbedding.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  -- `[Θ(·, u)^* σ] - [⟨u, dA⟩]` does not change along segments, by the homotopy `Θ(·, γ t)`.
  have hD := apply_eq_of_affine_path (f := fun u ↦ h.basicClass hσ hσinv (hs u)
      (fun g p ↦ hΘ.map_smul g p u) (hΘ.apply_eq (hν u)) -
      basicCohomology.curvaturePairing (b.constr ℝ (u : ι → ℝ)) (fun g ↦ hAd g _) A hAinv hA)
    (fun u v γ hγ hγ₀ hγ₁ hγt ↦ by
      subst hγ₀ hγ₁
      have hvar := h.basicClass_eq_basicClass_add_transgression hσ hσinv (hs (γ 0))
        (fun g p ↦ hΘ.map_smul g p _) (hΘ.apply_eq (hν (γ 0))) (hs (γ 1))
        (fun g p ↦ hΘ.map_smul g p _) (hΘ.apply_eq (hν (γ 1))) (Φ := fun z ↦ Θ (z.1, γ z.2))
        (hΘ.isSmoothEmbedding.contMDiff.comp (contMDiff_fst.prodMk (hγ.comp contMDiff_snd)))
        (fun p t ↦ hΘ.apply_eq (fun i ↦ by rw [hγt t]; simp [hν]) p) (fun g p t ↦ hΘ.map_smul g p _)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun g ↦ Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq (hAinv g) (hAd g _))
        (fun p ξ ↦ Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg (hA p ξ) _)
      rw [← basicCohomology.curvaturePairing_eq_transgression (hAinv := hAinv) (hA := hA)
          (fun g ↦ hAd g _),
        basicCohomology.curvaturePairing_sub (fun g ↦ hAd g _) (fun g ↦ hAd g _)] at hvar
      rw [hvar]
      abel) u₁ u₀
  rw [basicCohomology.curvaturePairing_sub (fun g ↦ hAd g _) (fun g ↦ hAd g _),
    ← sub_eq_iff_eq_add', sub_eq_sub_iff_sub_eq_sub]
  exact hD

end TauCeti
