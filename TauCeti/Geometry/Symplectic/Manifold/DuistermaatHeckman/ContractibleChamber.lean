/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.BasicCohomology
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Slice
import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Contractible

/-!
# Path-independent transport of reduced spaces over a contractible chamber

Let a compact Lie group `G` act smoothly on a σ-compact manifold `M` with a `G`-invariant proper
moment map `μ : M → 𝔤*` for a two-form `σ`. Read `𝔤*` in the coordinates of a basis `b` of `𝔤`, and
let `U` be an open set of values all of which are regular, such as a chamber. The action on the
levels over `U` is locally free, and the reduced spaces `μ⁻¹(c) / G` are orbifolds whose de Rham
cohomology is the basic cohomology of the levels, `TauCeti.basicCohomology`.

Two values of `U` joined by a segment in `U` have a Gauss–Manin transport between the
cohomologies of their reduced spaces, `TauCeti.SmoothTwoForm.IsMomentMap.gaussManinTransport`. For a
contractible `U` this file identifies all levels over `U` at once, and shows that the
induced transport between any two of them does not depend on a path.

* **Level trivializations.** A *level trivialization* over `U` is an equivariant smooth embedding
  `Θ : P × U → M` onto `μ⁻¹(U)` which carries `P × {u}` onto the level at `u`
  (`TauCeti.IsLevelTrivialization`). Over a contractible chamber one exists, and it can be
  prescribed on one level (`TauCeti.SmoothTwoForm.IsMomentMap.exists_isLevelTrivialization`). It
  identifies `P` equivariantly with every level over `U`, hence identifies the reduced spaces.
* **Path independence.** Along a segment in `U`, the identifications given by a level trivialization
  induce the Gauss–Manin transport. Any two points of a connected open set are joined by a chain of
  segments in it, so two level trivializations over a connected `U` which agree on one level induce
  the same map on basic cohomology at every level
  (`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_eq_of_isLevelTrivialization`).
* **The transport over a chamber.** So any two levels over a contractible chamber have a canonical
  isomorphism of basic cohomology, `TauCeti.SmoothTwoForm.IsMomentMap.chamberTransport`. It is the
  Gauss–Manin transport when the segment between the values lies in the chamber, and it satisfies
  the cocycle law `T₀₁ ∘ T₁₂ = T₀₂`.
* **Variation.** If the coadjoint action is trivial, as for a torus, and `A` is a connection form on
  the level at `c₀`, then the chamber transport carries the reduced class at `c₁` to
  `[ω_{c₀}] + ⟨c₁ - c₀, [dA]⟩` for every `c₁` in the chamber, whether or not the segment from
  `c₀` to `c₁` lies in it
  (`TauCeti.SmoothTwoForm.IsMomentMap.chamberTransport_basicClass_of_connection`).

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

/-- Reparametrizing `P` by an equivariant diffeomorphism gives a level trivialization. -/
theorem comp_diffeomorph [IsManifold I' ∞ P₁] (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (e : P₁ ≃ₘ⟮I', I'⟯ P) (he : ∀ (g : G) p, e (g • p) = g • e p) :
    IsLevelTrivialization J I' μ b U fun z : P₁ × U ↦ Θ (e z.1, z.2) where
  isSmoothEmbedding := isSmoothEmbedding_comp_diffeomorph
    (e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ι → ℝ) U ∞)) hΘ.isSmoothEmbedding
  range_eq := ((e.toEquiv.prodCongr (Equiv.refl U)).surjective.range_comp Θ).trans hΘ.range_eq
  apply_basis p u i := hΘ.apply_basis (e p) u i
  map_smul g p u := by rw [he, hΘ.map_smul]

variable [IsManifold I' ∞ P] [J.Boundaryless] [I'.Boundaryless] [FiniteDimensional ℝ F]
  [IsManifold J ∞ M]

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

omit [TopologicalSpace G] in
/-- The inverse of an equivariant diffeomorphism is equivariant. -/
private theorem diffeomorph_symm_smul {e : P ≃ₘ⟮I', I'⟯ P₁} (he : ∀ (g : G) p, e (g • p) = g • e p)
    (g : G) (q : P₁) : e.symm (g • q) = g • e.symm q := by
  conv_lhs => rw [← e.apply_symm_apply q, ← he, e.symm_apply_apply]

omit [Fintype ι] in
/-- **Constancy along segments.** Let `U` be a connected open set of covectors, read in the
coordinates of a basis `b`. A function on `U` which takes the same value at the endpoints of every
segment contained in `U` is constant. -/
private theorem eq_of_forall_segment [Finite ι] [PreconnectedSpace U] {X : Type*}
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (D : U → X)
    (hD : ∀ u v : U, (∀ c ∈ segment ℝ (b.constr ℝ (u : ι → ℝ)) (b.constr ℝ (v : ι → ℝ)),
      (fun i ↦ c (b i)) ∈ U) → D v = D u) (u v : U) : D u = D v := by
  have := Fintype.ofFinite ι
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq D).2 fun u ↦ ?_) u v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen u u.property
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (u : ι → ℝ) hε)] with v hv
  refine hD u v fun c hc ↦ hball ?_
  refine (convex_ball (u : ι → ℝ) ε).segment_subset (Metric.mem_ball_self hε) hv ?_
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hc
  exact ⟨s, t, hs, ht, hst, funext fun i ↦ (congrArg₂ (s * · + t * ·)
    (b.constr_basis ℝ (u : ι → ℝ) i) (b.constr_basis ℝ (v : ι → ℝ) i)).symm⟩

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

/-- **The levels of a moment map over a contractible chamber are simultaneously trivial.** Let a
compact Lie group `G` act smoothly on `M` with a `G`-invariant moment map `μ`, and let `U` be a
contractible open set of values, in the coordinates of a basis `b` of `𝔤`, over which `μ` is proper
and `dμ_x` is surjective. If the level at `u ∈ U` is the image of a `G`-equivariant smooth embedding
`i₀ : P → M`, there is a level trivialization `Θ : P × U → M` with `Θ (p, u) = i₀ p`. -/
theorem exists_isLevelTrivialization [ContractibleSpace U]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) (b : Module.Basis ι ℝ (GroupLieAlgebra I G))
    (hμp : IsProperMap ((U : Set (ι → ℝ)).restrictPreimage fun x i ↦ μ x (b i)))
    (hreg : ∀ x, (fun i ↦ μ x (b i)) ∈ U → Surjective (h.differential x))
    {u : U} (hu : ∀ i, c₀ (b i) = (u : ι → ℝ) i) {i₀ : P → M}
    (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀)
    (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀}) :
    ∃ Θ : P × U → M, IsLevelTrivialization J I' μ b U Θ ∧ ∀ p, Θ (p, u) = i₀ p := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hrange : range i₀ = (fun x i ↦ μ x (b i)) ⁻¹' {(u : ι → ℝ)} := by
    rw [hi₀μ]
    ext x
    exact ⟨fun hx ↦ funext fun i ↦ (congrArg (· (b i)) hx).trans (hu i),
      fun hx ↦ b.ext fun i ↦ (congrFun hx i).trans (hu i).symm⟩
  obtain ⟨Θ, hΘμ, hΘ₀, hΘG⟩ :=
    (h.contMDiff_components b).exists_equivariant_diffeomorph_prod_preimage I G hμp
      (fun g x ↦ funext fun i ↦ by rw [hμG])
      (fun x hx ↦ (h.isRegularPoint_components_iff b).2 (hreg x hx)) hi₀ hi₀G hrange
  refine ⟨fun z ↦ Θ z, ⟨isSmoothEmbedding_subtypeVal_comp_iff.2
    (Θ.isSmoothEmbedding_comp (by simp) Manifold.IsSmoothEmbedding.id), ?_,
    fun p u i ↦ congrFun (hΘμ (p, u)) i, hΘG⟩, hΘ₀⟩
  refine (range_comp Subtype.val Θ).trans ?_
  rw [show range Θ = univ from Θ.surjective.range_eq, image_univ, Subtype.range_coe]
  rfl

/-! ### Comparison with the transport along segments -/

section Transport

variable [CompleteSpace E'] [SigmaCompactSpace M] [ContMDiffSMul I I' ∞ G P]
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [IsManifold I' ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I' ∞ G P₀]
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
  have he₁' := diffeomorph_symm_smul he₁
  have hγ₀ : γ 0 = u₁ := Subtype.ext (funext fun i ↦ by simp [γ, hu₁])
  have hγ₁ : γ 1 = u₂ := Subtype.ext (funext fun i ↦ by simp [γ, hu₂])
  rw [h.gaussManinTransport_eq hμG b hμp hreg hi₁ hi₂ hi₁G hi₂G hi₁μ hi₂μ (e₁.symm.trans e₂)
    (fun g q ↦ (congrArg e₂ (he₁' g q)).trans (he₂ g _))
    (Φ := fun z ↦ Θ (e₁.symm z.1, γ z.2))
    (hΘ.isSmoothEmbedding.contMDiff.comp
      ((e₁.symm.contMDiff.comp contMDiff_fst).prodMk (hγ.comp contMDiff_snd)))
    (fun q t ↦ hΘ.apply_eq (fun i ↦ rfl) _) (fun g q t ↦ by rw [he₁', hΘ.map_smul])
    (fun q ↦ by rw [hγ₀, ← hie₁, e₁.apply_symm_apply])
    (fun q ↦ by rw [hγ₁, ← hie₂]; rfl) k]
  have hsymm : basicCohomology.equivOfDiffeomorph (I := I) e₁.symm he₁' k =
      (basicCohomology.equivOfDiffeomorph (I := I) e₁ he₁ k).symm :=
    LinearEquiv.ext fun x ↦ by simp
  rw [basicCohomology.equivOfDiffeomorph_trans e₁.symm he₁' e₂ he₂, hsymm, LinearEquiv.trans_assoc,
    LinearEquiv.symm_trans_self, LinearEquiv.trans_refl]

/-- **The Gauss–Manin transport between two slices of a level trivialization is the identity.** -/
theorem gaussManinTransport_slice {Θ : P × U → M} (hΘ : IsLevelTrivialization J I' μ b U Θ)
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
  have hD (u v : U) (huv : ∀ c ∈ segment ℝ (b.constr ℝ (u : ι → ℝ)) (b.constr ℝ (v : ι → ℝ)),
      (fun i ↦ c (b i)) ∈ U) : D v = D u := by
    have hreg' (x : M) (hx : μ x ∈ segment ℝ (b.constr ℝ (u : ι → ℝ)) (b.constr ℝ (v : ι → ℝ))) :=
      hreg x (huv _ hx)
    have hT' := h.gaussManinTransport_trans_equivOfDiffeomorph hμG b hμp hΘ' hreg' huv
      (hΘ.isSmoothEmbedding_slice u) (hΘ.isSmoothEmbedding_slice v)
      (fun g p ↦ hΘ.map_smul g p u) (fun g p ↦ hΘ.map_smul g p v) (hΘ.range_slice (hν u))
      (hΘ.range_slice (hν v)) (hν u) (hν v) (d u) (hdG u) (hd u) (d v) (hdG v) (hd v) k
    rw [h.gaussManinTransport_slice hμG b hμp hΘ hreg' huv (hν u) (hν v),
      LinearEquiv.refl_trans] at hT'
    exact hT'.symm
  have hd₀ : d u₀ = Diffeomorph.refl I' P ∞ := Diffeomorph.ext fun p ↦
    (hΘ.isSmoothEmbedding_slice u₀).isEmbedding.injective ((hd u₀ p).trans (hΘ₀ p))
  have hD₁ : D u₁ = LinearEquiv.refl ℝ _ := by
    rw [eq_of_forall_segment b D hD u₁ u₀, ← basicCohomology.equivOfDiffeomorph_refl]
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
        basicCohomology.mk I G _
          (haveI := (hΘ.isSmoothEmbedding_slice u₀).isEmbedding.t2Space
           mapCoeff_mextDerivₗ_mem_basicForms_of_connection (fun g ↦ hAd g (c₁ - c₀)) hAinv hA)
          (by
            rw [SmoothForm.mextDerivₗ_mapCoeff]
            exact (congrArg _ (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) A)).trans
              (map_zero _)) := by
  have := (hΘ.isSmoothEmbedding_slice u₀).isEmbedding.t2Space
  have hν (u : U) (i : ι) : b.constr ℝ (u : ι → ℝ) (b i) = (u : ι → ℝ) i := b.constr_basis ℝ _ i
  obtain rfl : c₀ = b.constr ℝ (u₀ : ι → ℝ) := b.ext fun i ↦ (hu₀ i).trans (hν u₀ i).symm
  obtain rfl : c₁ = b.constr ℝ (u₁ : ι → ℝ) := b.ext fun i ↦ (hu₁ i).trans (hν u₁ i).symm
  -- The classes `[⟨ν, dA⟩]` are additive in `ν`.
  let κ (ν : Module.Dual ℝ (GroupLieAlgebra I G)) : basicCohomology I G I' P 2 :=
    basicCohomology.mk I G _
      (mapCoeff_mextDerivₗ_mem_basicForms_of_connection (fun g ↦ hAd g ν) hAinv hA) (by
        rw [SmoothForm.mextDerivₗ_mapCoeff]
        exact (congrArg _ (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) A)).trans
          (map_zero _))
  have hκ (ν ν' : Module.Dual ℝ (GroupLieAlgebra I G)) : κ (ν' - ν) + κ ν = κ ν' := by
    simp only [κ]
    rw [← basicCohomology.mk_add]
    congr 1
    rw [← LinearMap.add_apply, ← SmoothForm.mapCoeff_add_left]
    exact congrArg (fun L ↦ SmoothForm.mapCoeff (F := E) L (mextDerivₗ I' 1 A))
      (ContinuousLinearMap.ext fun ξ ↦ sub_add_cancel (ν' ξ) (ν ξ))
  let R (u : U) := h.basicClass hσ hσinv (hΘ.isSmoothEmbedding_slice u).contMDiff
    (fun g p ↦ hΘ.map_smul g p u) (hΘ.apply_eq (hν u))
  -- So `[Θ(·, u)^* σ] - [⟨u, dA⟩]` does not change along segments in `U`.
  have hD := eq_of_forall_segment b (fun u ↦ R u - κ (b.constr ℝ (u : ι → ℝ)))
    (fun u v huv ↦ by
      have hreg' (x : M)
          (hx : μ x ∈ segment ℝ (b.constr ℝ (u : ι → ℝ)) (b.constr ℝ (v : ι → ℝ))) :=
        hreg x (huv _ hx)
      have hvar := h.gaussManinTransport_basicClass_of_connection hμG b hμp hreg'
        (hΘ.isSmoothEmbedding_slice u) (hΘ.isSmoothEmbedding_slice v)
        (fun g p ↦ hΘ.map_smul g p u) (fun g p ↦ hΘ.map_smul g p v) (hΘ.range_slice (hν u))
        (hΘ.range_slice (hν v)) hσ hσinv (fun g ↦ hAd g _) hAinv hA
      rw [h.gaussManinTransport_slice hμG b hμp hΘ hreg' huv (hν u) (hν v)] at hvar
      replace hvar : R v = R u + κ (b.constr ℝ (v : ι → ℝ) - b.constr ℝ (u : ι → ℝ)) := hvar
      rw [hvar, ← hκ (b.constr ℝ (u : ι → ℝ)) (b.constr ℝ (v : ι → ℝ))]
      abel) u₁ u₀
  change R u₁ = R u₀ + κ (b.constr ℝ (u₁ : ι → ℝ) - b.constr ℝ (u₀ : ι → ℝ))
  rw [sub_eq_iff_eq_add.1 hD, ← hκ (b.constr ℝ (u₀ : ι → ℝ)) (b.constr ℝ (u₁ : ι → ℝ))]
  abel

/-! ### The transport over a contractible chamber -/

section Chamber

variable [ContractibleSpace U] (hc₀ : (fun i ↦ c₀ (b i)) ∈ U) (hc₁ : (fun i ↦ c₁ (b i)) ∈ U)
  (hc₂ : (fun i ↦ c₂ (b i)) ∈ U) {i₀ : P₀ → M} {i₁ : P₁ → M} {i₂ : P₂ → M}
  (hi₀ : Manifold.IsSmoothEmbedding I' J ∞ i₀) (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁)
  (hi₂ : Manifold.IsSmoothEmbedding I' J ∞ i₂) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
  (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₂G : ∀ (g : G) p, i₂ (g • p) = g • i₂ p)
  (hi₀μ : range i₀ = μ ⁻¹' {c₀}) (hi₁μ : range i₁ = μ ⁻¹' {c₁}) (hi₂μ : range i₂ = μ ⁻¹' {c₂})

omit [CompleteSpace E'] [SigmaCompactSpace M] [ContMDiffSMul I I' ∞ G P₀]
  [ContMDiffSMul I I' ∞ G P₁] [IsManifold I' ∞ P₁] in
include h hμG hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ in
/-- Any two levels over a contractible chamber are identified by a level trivialization which is
the given embedding on the first of them. -/
theorem exists_isLevelTrivialization_and_diffeomorph :
    ∃ (e : P₀ ≃ₘ⟮I', I'⟯ P₁) (Θ : P₀ × U → M), (∀ (g : G) p, e (g • p) = g • e p) ∧
      IsLevelTrivialization J I' μ b U Θ ∧ (∀ p, Θ (p, ⟨_, hc₀⟩) = i₀ p) ∧
      ∀ p, i₁ (e p) = Θ (p, ⟨_, hc₁⟩) := by
  obtain ⟨Θ, hΘ, hΘ₀⟩ := h.exists_isLevelTrivialization hμG b (hμp.restrictPreimage U) hreg
    (u := ⟨_, hc₀⟩) (fun _ ↦ rfl) hi₀ hi₀G hi₀μ
  obtain ⟨e, he, hie⟩ := hΘ.exists_equivariant_diffeomorph (u := ⟨_, hc₁⟩) (fun _ ↦ rfl) hi₁ hi₁G
    hi₁μ
  exact ⟨e, Θ, he, hΘ, hΘ₀, hie⟩

/-- **The transport of basic cohomology over a contractible chamber.** Let a compact Lie group `G`
act smoothly on `M` with a `G`-invariant moment map `μ`, proper when read in a basis `b` of `𝔤`, let
`U` be a contractible open set of regular values, and let the levels at `c₀, c₁ ∈ U` be the images
of `G`-equivariant smooth embeddings `i₀ : P₀ → M` and `i₁ : P₁ → M`. This is the isomorphism
`H^k_bas(P₁) ≃ H^k_bas(P₀)` induced by a simultaneous trivialization of the levels over `U`. It
does not depend on the trivialization
(`TauCeti.SmoothTwoForm.IsMomentMap.chamberTransport_eq`). -/
def chamberTransport (k : ℕ) : basicCohomology I G I' P₁ k ≃ₗ[ℝ] basicCohomology I G I' P₀ k :=
  let H := h.exists_isLevelTrivialization_and_diffeomorph hμG b hμp hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G
    hi₀μ hi₁μ
  basicCohomology.equivOfDiffeomorph H.choose H.choose_spec.choose_spec.1 k

/-- **Every level trivialization computes the chamber transport.** If `Θ : P₀ × U → M` is a level
trivialization which is `i₀` on the level at `c₀`, and `e : P₀ ≃ P₁` is the equivariant
diffeomorphism with `i₁ (e p) = Θ (p, c₁)`, then the chamber transport is pullback along `e`. -/
theorem chamberTransport_eq {Θ : P₀ × U → M} (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (hΘ₀ : ∀ p, Θ (p, ⟨_, hc₀⟩) = i₀ p) (e : P₀ ≃ₘ⟮I', I'⟯ P₁)
    (he : ∀ (g : G) p, e (g • p) = g • e p) (hie : ∀ p, i₁ (e p) = Θ (p, ⟨_, hc₁⟩)) (k : ℕ) :
    h.chamberTransport hμG b hμp hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k =
      basicCohomology.equivOfDiffeomorph (I := I) e he k := by
  let H := h.exists_isLevelTrivialization_and_diffeomorph hμG b hμp hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G
    hi₀μ hi₁μ
  obtain ⟨he', hΘ', hΘ'₀, hie'⟩ := H.choose_spec.choose_spec
  exact h.equivOfDiffeomorph_eq_of_isLevelTrivialization hμG b hμp hreg hΘ' hΘ
    (fun p ↦ (hΘ₀ p).trans (hΘ'₀ p).symm) hi₁.isEmbedding.injective _ he' hie' e he hie k

/-- **The chamber transport extends the Gauss–Manin transport.** If the segment from `c₀` to `c₁`
lies in the chamber, the chamber transport is the Gauss–Manin transport along it. -/
theorem chamberTransport_eq_gaussManinTransport
    (hseg : ∀ c ∈ segment ℝ c₀ c₁, (fun i ↦ c (b i)) ∈ U) (k : ℕ) :
    h.chamberTransport hμG b hμp hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k =
      h.gaussManinTransport hμG b hμp (fun x hx ↦ hreg x (hseg _ hx)) hi₀ hi₁ hi₀G hi₁G hi₀μ
        hi₁μ k := by
  obtain ⟨e, Θ, he, hΘ, hΘ₀, hie⟩ := h.exists_isLevelTrivialization_and_diffeomorph hμG b hμp hreg
    hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
  rw [h.chamberTransport_eq hμG b hμp hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hΘ hΘ₀ e he hie,
    ← h.gaussManinTransport_trans_equivOfDiffeomorph hμG b hμp hΘ (fun x hx ↦ hreg x (hseg _ hx))
      hseg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ (u₁ := ⟨_, hc₀⟩) (u₂ := ⟨_, hc₁⟩) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (Diffeomorph.refl I' P₀ ∞) (fun _ _ ↦ rfl) (fun p ↦ (hΘ₀ p).symm) e he hie,
    basicCohomology.equivOfDiffeomorph_refl, LinearEquiv.trans_refl]

/-- **The cocycle law for the chamber transport.** For three values `c₀`, `c₁`, `c₂` of a
contractible chamber, transporting from the level at `c₂` to the level at `c₁` and then to the level
at `c₀` is transporting directly. -/
theorem chamberTransport_trans (k : ℕ) :
    (h.chamberTransport hμG b hμp hreg hc₁ hc₂ hi₁ hi₂ hi₁G hi₂G hi₁μ hi₂μ k).trans
        (h.chamberTransport hμG b hμp hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k) =
      h.chamberTransport hμG b hμp hreg hc₀ hc₂ hi₀ hi₂ hi₀G hi₂G hi₀μ hi₂μ k := by
  obtain ⟨e₁, Θ, he₁, hΘ, hΘ₀, hie₁⟩ := h.exists_isLevelTrivialization_and_diffeomorph hμG b hμp
    hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
  -- Read from the level at `c₁`, the trivialization `Θ` is `Θ₁`.
  have he₁' := diffeomorph_symm_smul he₁
  have hΘ₁ := hΘ.comp_diffeomorph e₁.symm he₁'
  obtain ⟨e₂, he₂, hie₂⟩ := hΘ₁.exists_equivariant_diffeomorph (u := ⟨_, hc₂⟩) (fun _ ↦ rfl) hi₂
    hi₂G hi₂μ
  rw [h.chamberTransport_eq hμG b hμp hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hΘ hΘ₀ e₁ he₁ hie₁,
    h.chamberTransport_eq hμG b hμp hreg hc₁ hc₂ hi₁ hi₂ hi₁G hi₂G hi₁μ hi₂μ hΘ₁
      (fun q ↦ (hie₁ _).symm.trans (congrArg i₁ (e₁.apply_symm_apply q))) e₂ he₂ hie₂,
    ← basicCohomology.equivOfDiffeomorph_trans e₁ he₁ e₂ he₂]
  exact (h.chamberTransport_eq hμG b hμp hreg hc₀ hc₂ hi₀ hi₂ hi₀G hi₂G hi₀μ hi₂μ hΘ hΘ₀ _ _
    (fun p ↦ (hie₂ (e₁ p)).trans (congrArg (fun q ↦ Θ (q, _)) (e₁.symm_apply_apply p))) k).symm

/-- **The Duistermaat–Heckman variation over a contractible chamber.** In the setting of
`TauCeti.SmoothTwoForm.IsMomentMap.chamberTransport`, let `σ` be closed and `G`-invariant, let the
coadjoint action of `G` be trivial, as for a torus, and let `A` be a `𝔤`-valued one-form on `P₀`
with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_{P₀}) = -ξ`. Then the chamber transport carries the reduced
class at `c₁` to the reduced class at `c₀` plus the class of the closed basic form
`⟨c₁ - c₀, dA⟩`. The segment from `c₀` to `c₁` need not lie in the chamber. -/
theorem chamberTransport_basicClass_of_connection [FiniteDimensional ℝ E'] (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hAd : ∀ (g : G) ν, Lie.coadjointRepresentation ℝ I G g ν = ν) {A : SmoothForm I' P₀ E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun p : P₀ ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ p (ξ : GroupLieAlgebra I G), A.val p ![fundamentalVectorField I' ξ p] = -ξ) :
    h.chamberTransport hμG b hμp hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
        (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
          mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))) =
      h.basicClass hσ hσinv hi₀.contMDiff hi₀G
          (fun p ↦ mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) +
        basicCohomology.mk I G _
          (haveI := hi₀.isEmbedding.t2Space
           mapCoeff_mextDerivₗ_mem_basicForms_of_connection (fun g ↦ hAd g (c₁ - c₀)) hAinv hA)
          (by
            rw [SmoothForm.mextDerivₗ_mapCoeff]
            exact (congrArg _ (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I' 1) A)).trans
              (map_zero _)) := by
  obtain ⟨e, Θ, he, hΘ, hΘ₀, hie⟩ := h.exists_isLevelTrivialization_and_diffeomorph hμG b hμp hreg
    hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ
  obtain rfl : (fun p ↦ Θ (p, ⟨_, hc₀⟩)) = i₀ := funext hΘ₀
  rw [h.chamberTransport_eq hμG b hμp hreg hc₀ hc₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ hΘ hΘ₀ e he hie,
    basicCohomology.equivOfDiffeomorph_apply, h.map_basicClass]
  have hvar := h.basicClass_slice_eq_add hμG b hμp hreg hΘ hσ hσinv hAd hAinv hA
    (u₀ := ⟨_, hc₀⟩) (u₁ := ⟨_, hc₁⟩) (c₀ := c₀) (c₁ := c₁) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [← hie] at hvar
  exact hvar

end Chamber

end Transport

end SmoothTwoForm.IsMomentMap

end TauCeti
