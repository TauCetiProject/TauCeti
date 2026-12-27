/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.BasicCohomology
import TauCeti.Analysis.Convex.Segment.Basis
import TauCeti.Analysis.Convex.Segment.Connected
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Slice

/-!
# Path independence of the transport between reduced spaces

Let a compact Lie group `G` act smoothly on a σ-compact manifold `M` with a `G`-invariant proper
moment map `μ : M → 𝔤*` for a two-form `σ`. Read `𝔤*` in the coordinates of a basis `b` of `𝔤`, and
let `U` be an open set of values all of which are regular, such as a chamber. The action on the
levels over `U` is locally free, and the reduced spaces `μ⁻¹(c) / G` are orbifolds whose de Rham
cohomology is the basic cohomology of the levels, `TauCeti.basicCohomology`.

Two values of `U` joined by a segment in `U` have a Gauss–Manin transport between the
cohomologies of their reduced spaces, `TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport`. This
file compares it with the identifications given by trivializing all levels over `U` at once.

* **Level trivializations.** A *level trivialization* over `U` is an equivariant smooth embedding
  `Θ : P × U → M` onto `μ⁻¹(U)` which carries `P × {u}` onto the level at `u`
  (`TauCeti.IsLevelTrivialization`), for instance an equivariant diffeomorphism from `P × U` onto
  `μ⁻¹(U)` over `U` (`TauCeti.IsLevelTrivialization.of_diffeomorph`). It identifies `P`
  equivariantly with every level over `U`
  (`TauCeti.IsLevelTrivialization.exists_equivariant_diffeomorph`), hence identifies the reduced
  spaces.
* **Segments.** Along a segment in `U`, the identifications given by a level trivialization induce
  the Gauss–Manin transport
  (`TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport_trans_equivOfDiffeomorph`).
* **Path independence.** Any two points of a connected open set are joined by a chain of segments in
  it, so two level trivializations over a connected `U` which agree on one level induce the same map
  on basic cohomology at every level
  (`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_eq_of_isLevelTrivialization`).
* **Variation.** If the coadjoint action is trivial, as for a torus, and `A` is a connection form on
  `P`, then the reduced classes satisfy `[ω_{c₁}] = [ω_{c₀}] + ⟨c₁ - c₀, [dA]⟩` in the basic
  cohomology of `P`, for all `c₀` and `c₁` in a connected `U`, whether or not the segment from `c₀`
  to `c₁` lies in it (`TauCeti.SmoothTwoForm.IsMomentMap.basicClass_slice_eq_add`).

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

section Trivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [MulAction G P]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [MulAction G P₁]
  {ι : Type*} [Fintype ι]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {b : Module.Basis ι ℝ (GroupLieAlgebra I G)}
  {U : Opens (ι → ℝ)} {c : Module.Dual ℝ (GroupLieAlgebra I G)}

variable (J I' μ b U) in
/-- **Trivializations of the levels of `μ` over an open set of values.** Let `U` be an open set of
values of `μ : M → 𝔤*`, read in the coordinates of a basis `b` of `𝔤`. A map `Θ : P × U → M` is a
level trivialization when it is a `G`-equivariant smooth embedding onto `μ⁻¹(U)` which carries
`P × {u}` into the level of `μ` at `u`. -/
structure IsLevelTrivialization (Θ : P × U → M) : Prop where
  /-- The trivialization is a smooth embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (I'.prod 𝓘(ℝ, ι → ℝ)) J ∞ Θ
  /-- The trivialization is onto the preimage of `U`. -/
  range_eq : range Θ = {x | (fun i ↦ μ x (b i)) ∈ U}
  /-- The trivialization carries the slice at `u` into the level of `μ` with coordinates `u`. -/
  apply_basis : ∀ p u i, μ (Θ (p, u)) (b i) = (u : ι → ℝ) i
  /-- The trivialization is equivariant. -/
  map_smul : ∀ (g : G) p u, Θ (g • p, u) = g • Θ (p, u)

namespace IsLevelTrivialization

variable {Θ : P × U → M} {u : U}

/-- The slice at `u` lies in the level of the covector `c` with coordinates `u`. -/
theorem apply_eq (hΘ : IsLevelTrivialization J I' μ b U Θ) (hu : ∀ i, c (b i) = (u : ι → ℝ) i)
    (p : P) : μ (Θ (p, u)) = c :=
  b.ext fun i ↦ (hΘ.apply_basis p u i).trans (hu i).symm

/-- The slice at `u` is onto the level of the covector `c` with coordinates `u`. -/
theorem range_slice (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (hu : ∀ i, c (b i) = (u : ι → ℝ) i) : range (fun p ↦ Θ (p, u)) = μ ⁻¹' {c} := by
  refine Subset.antisymm (range_subset_iff.2 fun p ↦ hΘ.apply_eq hu p) fun x hx ↦ ?_
  obtain rfl : μ x = c := hx
  obtain ⟨⟨p, v⟩, rfl⟩ : x ∈ range Θ :=
    hΘ.range_eq ▸ (congrArg (· ∈ U) (funext hu)).mpr u.property
  exact ⟨p, congrArg (fun v ↦ Θ (p, v))
    (Subtype.ext (funext fun i ↦ (hu i).symm.trans (hΘ.apply_basis p v i)))⟩

variable [IsManifold I' ∞ P] [J.Boundaryless] [I'.Boundaryless] [FiniteDimensional ℝ F]
  [IsManifold J ∞ M]

/-- **A diffeomorphism onto `μ⁻¹(U)` is a level trivialization.** An equivariant diffeomorphism from
`P × U` onto the open set `W = μ⁻¹(U)` which carries `P × {u}` into the level at `u` gives a level
trivialization, by including `W` into `M`. -/
theorem of_diffeomorph {W : Opens M} (hW : ∀ x, x ∈ W ↔ (fun i ↦ μ x (b i)) ∈ U)
    (Ψ : (P × U) ≃ₘ⟮I'.prod 𝓘(ℝ, ι → ℝ), J⟯ W) (hμ : ∀ p u i, μ (Ψ (p, u)) (b i) = (u : ι → ℝ) i)
    (hG : ∀ (g : G) p u, (Ψ (g • p, u) : M) = g • (Ψ (p, u) : M)) :
    IsLevelTrivialization J I' μ b U fun z ↦ (Ψ z : M) where
  isSmoothEmbedding := isSmoothEmbedding_subtypeVal_comp_iff.2
    (Ψ.isSmoothEmbedding_comp (by simp) Manifold.IsSmoothEmbedding.id)
  range_eq := by
    refine (Ψ.surjective.range_comp Subtype.val).trans (Subtype.range_coe.trans ?_)
    exact ext hW
  apply_basis := hμ
  map_smul := hG

/-- Every slice of a level trivialization is a smooth embedding. -/
theorem isSmoothEmbedding_slice (hΘ : IsLevelTrivialization J I' μ b U Θ) (u : U) :
    Manifold.IsSmoothEmbedding I' J ∞ fun p ↦ Θ (p, u) :=
  hΘ.isSmoothEmbedding.comp (isSmoothEmbedding_prodMkLeft u) (by simp)

/-- **A level trivialization identifies `P` with every level over `U`.** If the level `μ⁻¹(c)` is
the image of an equivariant smooth embedding `i₁ : P₁ → M` and `c` has coordinates `u ∈ U`, there is
a `G`-equivariant diffeomorphism `e : P ≃ P₁` with `i₁ (e p) = Θ (p, u)`. -/
theorem exists_equivariant_diffeomorph (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (hu : ∀ i, c (b i) = (u : ι → ℝ) i) {i₁ : P₁ → M}
    (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁)
    (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₁μ : range i₁ = μ ⁻¹' {c}) :
    ∃ e : P ≃ₘ⟮I', I'⟯ P₁, (∀ (g : G) p, e (g • p) = g • e p) ∧ ∀ p, i₁ (e p) = Θ (p, u) := by
  obtain ⟨e, he⟩ := (hΘ.isSmoothEmbedding_slice u).exists_diffeomorph_of_range_eq hi₁
    ((hΘ.range_slice hu).trans hi₁μ.symm)
  exact ⟨e, fun g p ↦ hi₁.isEmbedding.injective (by rw [he, hΘ.map_smul, hi₁G, he]), he⟩

end IsLevelTrivialization

end Trivialization

namespace SmoothTwoForm.IsMomentMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  {ι : Type*} [Fintype ι]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {U : Opens (ι → ℝ)} {c₀ c₁ c₂ : Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### Comparison with the transport along segments -/

section Transport

variable [CompleteSpace E'] [SigmaCompactSpace M] [ContMDiffSMul I I' ∞ G P]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [IsManifold I' ∞ P₁] [MulAction G P₁]
  [ContMDiffSMul I I' ∞ G P₁]
  {P₂ : Type*} [TopologicalSpace P₂] [ChartedSpace H' P₂] [IsManifold I' ∞ P₂] [MulAction G P₂]
  [ContMDiffSMul I I' ∞ G P₂]
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
  (hμG : ∀ (g : G) x, μ (g • x) = μ x) (b : Module.Basis ι ℝ (GroupLieAlgebra I G))
  (hμp : IsProperMap fun x i ↦ μ x (b i))

omit [I'.Boundaryless] in
/-- **A level trivialization computes the Gauss–Manin transports along segments.** Let
`Θ : P × U → M` be a level trivialization, let the segment `[c₁, c₂]` lie in `U` and consist of
regular values, and let `e₁ : P ≃ P₁` and `e₂ : P ≃ P₂` be the identifications of `P` with the
levels at `c₁` and `c₂` given by `Θ`. Then the Gauss–Manin transport `T : H_bas(P₂) ≃ H_bas(P₁)`
satisfies `e₁^* ∘ T = e₂^*`. -/
theorem gaussManinTransport_trans_equivOfDiffeomorph {Θ : P × U → M}
    (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (hreg : ∀ x, μ x ∈ segment ℝ c₁ c₂ → Surjective (h.differential x))
    (hseg : ∀ c ∈ segment ℝ c₁ c₂, (fun i ↦ c (b i)) ∈ U)
    {i₁ : P₁ → M} {i₂ : P₂ → M} (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁)
    (hi₂ : Manifold.IsSmoothEmbedding I' J ∞ i₂) (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p)
    (hi₂G : ∀ (g : G) p, i₂ (g • p) = g • i₂ p) (hi₁μ : range i₁ = μ ⁻¹' {c₁})
    (hi₂μ : range i₂ = μ ⁻¹' {c₂}) {u₁ u₂ : U} (hu₁ : ∀ i, c₁ (b i) = (u₁ : ι → ℝ) i)
    (hu₂ : ∀ i, c₂ (b i) = (u₂ : ι → ℝ) i)
    (e₁ : P ≃ₘ⟮I', I'⟯ P₁) (he₁ : ∀ (g : G) p, e₁ (g • p) = g • e₁ p)
    (hie₁ : ∀ p, i₁ (e₁ p) = Θ (p, u₁))
    (e₂ : P ≃ₘ⟮I', I'⟯ P₂) (he₂ : ∀ (g : G) p, e₂ (g • p) = g • e₂ p)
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
    (fun g q ↦ (congrArg e₂ (he₁' g q)).trans (he₂ g _))
    (Φ := fun z ↦ Θ (e₁.symm z.1, γ z.2))
    (hΘ.isSmoothEmbedding.contMDiff.comp
      ((e₁.symm.contMDiff.comp contMDiff_fst).prodMk (hγ.comp contMDiff_snd)))
    (fun q t ↦ hΘ.apply_eq (fun i ↦ rfl) _) (fun g q t ↦ by rw [he₁', hΘ.map_smul])
    (fun q ↦ by rw [hγ₀, ← hie₁, e₁.apply_symm_apply])
    (fun q ↦ by rw [hγ₁, ← hie₂, Diffeomorph.coe_trans, comp_apply]) k,
    basicCohomology.equivOfDiffeomorph_trans e₁.symm he₁' e₂ he₂,
    basicCohomology.equivOfDiffeomorph_symm e₁ he₁, LinearEquiv.trans_assoc,
    LinearEquiv.symm_trans_self, LinearEquiv.trans_refl]

/-- **The Gauss–Manin transport between two slices of a level trivialization is the identity.** -/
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

variable (hreg : ∀ x, (fun i ↦ μ x (b i)) ∈ U → Surjective (h.differential x))

include h hμG hμp hreg in
/-- **Path independence.** Let `U` be a connected open set of regular values of `μ`, and let `Θ` and
`Θ'` be two level trivializations over `U` which agree on the level at `u₀`. At every `u₁ ∈ U`, the
identifications `e, e' : P ≃ P₁` with the level at `u₁` given by `Θ` and `Θ'` induce the same
isomorphism on basic cohomology in every degree. -/
theorem equivOfDiffeomorph_eq_of_isLevelTrivialization [PreconnectedSpace U] {Θ Θ' : P × U → M}
    (hΘ : IsLevelTrivialization J I' μ b U Θ) (hΘ' : IsLevelTrivialization J I' μ b U Θ') {u₀ : U}
    (hΘ₀ : ∀ p, Θ' (p, u₀) = Θ (p, u₀)) {i₁ : P₁ → M} (hi₁ : Injective i₁) {u₁ : U}
    (e : P ≃ₘ⟮I', I'⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    (hie : ∀ p, i₁ (e p) = Θ (p, u₁))
    (e' : P ≃ₘ⟮I', I'⟯ P₁) (he' : ∀ (g : G) p, e' (g • p) = g • e' p)
    (hie' : ∀ p, i₁ (e' p) = Θ' (p, u₁)) (k : ℕ) :
    basicCohomology.equivOfDiffeomorph (I := I) e he k =
      basicCohomology.equivOfDiffeomorph (I := I) e' he' k := by
  have hν (u : U) (i : ι) : b.constr ℝ (u : ι → ℝ) (b i) = (u : ι → ℝ) i := b.constr_basis ℝ _ i
  -- `d u` compares the two identifications of `P` with the level at `u`.
  choose d hdG hd using fun u ↦ hΘ'.exists_equivariant_diffeomorph (hν u)
    (hΘ.isSmoothEmbedding_slice u) (fun g p ↦ hΘ.map_smul g p u) (hΘ.range_slice (hν u))
  let D (u : U) := basicCohomology.equivOfDiffeomorph (I := I) (d u) (hdG u) k
  have hD (u v : U) (huv' : segment ℝ (u : ι → ℝ) v ⊆ U) : D u = D v := by
    have huv (c) (hc : c ∈ segment ℝ (b.constr ℝ (u : ι → ℝ)) (b.constr ℝ (v : ι → ℝ))) :
        (fun i ↦ c (b i)) ∈ U :=
      huv' (b.apply_mem_segment_of_mem_segment_constr hc)
    have hreg' (x : M) (hx : μ x ∈ segment ℝ (b.constr ℝ (u : ι → ℝ)) (b.constr ℝ (v : ι → ℝ))) :=
      hreg x (huv _ hx)
    have hT' := h.gaussManinTransport_trans_equivOfDiffeomorph hμG b hμp hΘ' hreg' huv
      (hΘ.isSmoothEmbedding_slice u) (hΘ.isSmoothEmbedding_slice v)
      (fun g p ↦ hΘ.map_smul g p u) (fun g p ↦ hΘ.map_smul g p v) (hΘ.range_slice (hν u))
      (hΘ.range_slice (hν v)) (hν u) (hν v) (d u) (hdG u) (hd u) (d v) (hdG v) (hd v) k
    rw [h.gaussManinTransport_slice_eq_refl hμG b hμp hΘ hreg' huv (hν u) (hν v),
      LinearEquiv.refl_trans] at hT'
    exact hT'
  have hd₀ : d u₀ = Diffeomorph.refl I' P ∞ := Diffeomorph.ext fun p ↦
    (hΘ.isSmoothEmbedding_slice u₀).isEmbedding.injective ((hd u₀ p).trans (hΘ₀ p))
  have hD₁ : D u₁ = LinearEquiv.refl ℝ _ := by
    rw [(isPreconnected_iff_preconnectedSpace.2 ‹_›).apply_eq_of_segment_subset U.isOpen hD u₁ u₀,
      ← basicCohomology.equivOfDiffeomorph_refl]
    simp only [D, hd₀]
  obtain rfl : e' = (d u₁).trans e := Diffeomorph.ext fun p ↦ hi₁ <|
    (hie' p).trans ((hd u₁ p).symm.trans (hie (d u₁ p)).symm)
  rw [basicCohomology.equivOfDiffeomorph_trans (d u₁) (hdG u₁) e he]
  exact (LinearEquiv.trans_refl _).symm.trans (congrArg _ hD₁.symm)

include h hμG hμp hreg in
/-- **The variation of the reduced classes of a trivialization.** Let `Θ : P × U → M` be a level
trivialization over a connected open set of regular values, let `σ` be closed and `G`-invariant, let
the coadjoint action of `G` be trivial, as for a torus, and let `A` be a `𝔤`-valued one-form on `P`
with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_P) = -ξ`. Then
`[Θ(·, c₁)^* σ] = [Θ(·, c₀)^* σ] + [⟨c₁ - c₀, dA⟩]` in the basic cohomology of `P`, for all `c₀` and
`c₁` in `U`. -/
theorem basicClass_slice_eq_add [FiniteDimensional ℝ E'] [PreconnectedSpace U]
    {Θ : P × U → M} (hΘ : IsLevelTrivialization J I' μ b U Θ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hAd : ∀ (g : G) ν, Lie.coadjointRepresentation ℝ I G g ν = ν) {A : SmoothForm I' P E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ p (ξ : GroupLieAlgebra I G), A.val p ![fundamentalVectorField I' ξ p] = -ξ)
    {u₀ u₁ : U} (hu₀ : ∀ i, c₀ (b i) = (u₀ : ι → ℝ) i) (hu₁ : ∀ i, c₁ (b i) = (u₁ : ι → ℝ) i) :
    h.basicClass hσ hσinv (hΘ.isSmoothEmbedding_slice u₁).contMDiff
        (fun g p ↦ hΘ.map_smul g p u₁) (hΘ.apply_eq hu₁) =
      h.basicClass hσ hσinv (hΘ.isSmoothEmbedding_slice u₀).contMDiff
          (fun g p ↦ hΘ.map_smul g p u₀) (hΘ.apply_eq hu₀) +
        haveI := (hΘ.isSmoothEmbedding_slice u₀).isEmbedding.t2Space
        basicCohomology.curvaturePairing (c₁ - c₀) (fun g ↦ hAd g (c₁ - c₀)) A hAinv hA := by
  have := (hΘ.isSmoothEmbedding_slice u₀).isEmbedding.t2Space
  have hν (u : U) (i : ι) : b.constr ℝ (u : ι → ℝ) (b i) = (u : ι → ℝ) i := b.constr_basis ℝ _ i
  obtain rfl : c₀ = b.constr ℝ (u₀ : ι → ℝ) := b.ext fun i ↦ (hu₀ i).trans (hν u₀ i).symm
  obtain rfl : c₁ = b.constr ℝ (u₁ : ι → ℝ) := b.ext fun i ↦ (hu₁ i).trans (hν u₁ i).symm
  -- So `[Θ(·, u)^* σ] - [⟨u, dA⟩]` does not change along segments in `U`.
  have hD := (isPreconnected_iff_preconnectedSpace.2 ‹_›).apply_eq_of_segment_subset U.isOpen
    (f := fun u ↦ h.basicClass hσ hσinv (hΘ.isSmoothEmbedding_slice u).contMDiff
        (fun g p ↦ hΘ.map_smul g p u) (hΘ.apply_eq (hν u)) -
      basicCohomology.curvaturePairing (b.constr ℝ (u : ι → ℝ)) (fun g ↦ hAd g _) A hAinv hA)
    (fun u v huv' ↦ by
      have huv (c) (hc : c ∈ segment ℝ (b.constr ℝ (u : ι → ℝ)) (b.constr ℝ (v : ι → ℝ))) :
          (fun i ↦ c (b i)) ∈ U :=
        huv' (b.apply_mem_segment_of_mem_segment_constr hc)
      have hreg' (x : M)
          (hx : μ x ∈ segment ℝ (b.constr ℝ (u : ι → ℝ)) (b.constr ℝ (v : ι → ℝ))) :=
        hreg x (huv _ hx)
      have hvar := h.gaussManinTransport_basicClass_of_connection hμG b hμp hreg'
        (hΘ.isSmoothEmbedding_slice u) (hΘ.isSmoothEmbedding_slice v)
        (fun g p ↦ hΘ.map_smul g p u) (fun g p ↦ hΘ.map_smul g p v) (hΘ.range_slice (hν u))
        (hΘ.range_slice (hν v)) hσ hσinv (fun g ↦ hAd g _) hAinv hA
      rw [h.gaussManinTransport_slice_eq_refl hμG b hμp hΘ hreg' huv (hν u) (hν v),
        LinearEquiv.refl_apply, basicCohomology.curvaturePairing_sub (fun g ↦ hAd g _)
          (fun g ↦ hAd g _)] at hvar
      rw [hvar]
      abel) u₁ u₀
  rw [basicCohomology.curvaturePairing_sub (fun g ↦ hAd g _) (fun g ↦ hAd g _),
    ← sub_eq_iff_eq_add', sub_eq_sub_iff_sub_eq_sub]
  exact hD

end Transport

end SmoothTwoForm.IsMomentMap

end TauCeti
