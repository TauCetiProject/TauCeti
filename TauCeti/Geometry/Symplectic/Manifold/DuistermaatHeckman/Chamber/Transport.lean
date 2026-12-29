/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Level.Trivialization
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

/-!
# The transport of the cohomology of reduced orbifolds over a chamber

Let a Lie group `G` act smoothly on a manifold `M`, let `μ : M → 𝔤*` be read in the coordinates of
a basis `b` of `𝔤`, and let `U` be a connected open set of values. When the action on the levels
over `U` is proper and locally free, the reduced spaces `μ⁻¹(c) / G` are orbifolds, and their de
Rham cohomology is the basic cohomology of the levels, `TauCeti.basicCohomology`. This file compares
the cohomologies of the reduced spaces at any two values of `U`, by means of a level trivialization
`Θ : P × U → M` (`TauCeti.IsLevelTrivialization`).

Such a `Θ` exists when `G` is compact, `U` is contractible and consists of regular values, and `μ`
is an invariant moment map which is proper over `U`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_isLevelTrivialization_of_contractibleSpace`). The
transport, its independence of `Θ` and the variation of the reduced classes, described below, then
apply to every pair of values of a contractible chamber `U`.

* **The transport.** Let the levels at `c₀` and `c₁` be the images of `G`-equivariant smooth
  embeddings `i₀ : P₀ → M` and `i₁ : P₁ → M`. The trivialization identifies `P` with `P₀` and with
  `P₁`, and so gives an isomorphism `T : H_bas(P₁) ≃ H_bas(P₀)`,
  `TauCeti.IsLevelTrivialization.transport`. These isomorphisms satisfy the groupoid laws
  `T₀₀ = id`, `T₀₁⁻¹ = T₁₀` and `T₀₁ ∘ T₁₂ = T₀₂`.
* **Independence.** The transport does not depend on `Θ`: any two level trivializations over `U`,
  whatever their fibres, give the same one (`TauCeti.IsLevelTrivialization.transport_eq_transport`).
  Here the connectedness of `U` is used.
* **Segments.** Let `G` be compact and let `μ` be a `G`-invariant moment map which is proper on all
  of `M`, not only over `U`, when read in the basis `b`. If the segment from `c₀` to `c₁` lies in
  `U` and consists of regular values, `T` is the Gauss–Manin transport along it
  (`TauCeti.IsLevelTrivialization.transport_eq_gaussManinTransport`).
* **Variation of the reduced classes.** Let `σ` be closed and invariant with moment map `μ`, let the
  coadjoint action be trivial, as for a torus, and let `A` be a connection form on `P₀`. Then
  `T [ω_{c₁}] = [ω_{c₀}] + ⟨c₁ - c₀, [dA]⟩`
  (`TauCeti.IsLevelTrivialization.transport_basicClass`), whether or not the segment from `c₀` to
  `c₁` lies in `U`. So the reduced classes, transported to one level, are an affine function of the
  value. If `c₀` is a regular value, it is enough that `c₁ - c₀` is invariant
  (`TauCeti.IsLevelTrivialization.transport_basicClass_of_differential_surjective`).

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

namespace IsLevelTrivialization

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H₀ P₀] [IsManifold I₀ ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I₀ ∞ G P₀]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁] [MulAction G P₁]
  [ContMDiffSMul I I₁ ∞ G P₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {P₂ : Type*} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂] [MulAction G P₂]
  [ContMDiffSMul I I₂ ∞ G P₂]
  {ι : Type*} [Fintype ι]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {b : Module.Basis ι ℝ (GroupLieAlgebra I G)}
  {U : Opens (ι → ℝ)} {c₀ c₁ c₂ : Module.Dual ℝ (GroupLieAlgebra I G)} {u₀ u₁ u₂ : U}
  {Θ : P × U → M} (hΘ : IsLevelTrivialization J I' μ b U Θ)
  (hu₀ : ∀ i, c₀ (b i) = (u₀ : ι → ℝ) i) (hu₁ : ∀ i, c₁ (b i) = (u₁ : ι → ℝ) i)
  (hu₂ : ∀ i, c₂ (b i) = (u₂ : ι → ℝ) i) {i₀ : P₀ → M} {i₁ : P₁ → M} {i₂ : P₂ → M}
  (hi₀ : Manifold.IsSmoothEmbedding I₀ J ∞ i₀) (hi₁ : Manifold.IsSmoothEmbedding I₁ J ∞ i₁)
  (hi₂ : Manifold.IsSmoothEmbedding I₂ J ∞ i₂) (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p)
  (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₂G : ∀ (g : G) p, i₂ (g • p) = g • i₂ p)
  (hi₀μ : range i₀ = μ ⁻¹' {c₀}) (hi₁μ : range i₁ = μ ⁻¹' {c₁}) (hi₂μ : range i₂ = μ ⁻¹' {c₂})

/-! ### The cohomology of a level and of the fibre of a trivialization -/

/-- **The comparison of a level with the fibre of a level trivialization.** Let `Θ : P × U → M` be a
level trivialization, and let the level at a value with coordinates `u₁ ∈ U` be the image of a
`G`-equivariant smooth embedding `i₁ : P₁ → M`. This is the isomorphism `H_bas(P₁) ≃ H_bas(P)`
induced by the equivariant diffeomorphism `e : P ≃ P₁` with `i₁ (e p) = Θ (p, u₁)`. -/
def basicCohomologyEquiv (k : ℕ) : basicCohomology I G I₁ P₁ k ≃ₗ[ℝ] basicCohomology I G I' P k :=
  let H := hΘ.exists_equivariant_diffeomorph hu₁ hi₁ hi₁G hi₁μ
  basicCohomology.equivOfDiffeomorph H.choose H.choose_spec.1 k

/-- The comparison of a level with the fibre of a level trivialization is pullback along any
equivariant diffeomorphism `e : P ≃ P₁` with `i₁ (e p) = Θ (p, u₁)`; there is only one. -/
theorem basicCohomologyEquiv_eq (e : P ≃ₘ⟮I', I₁⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    (hie : ∀ p, i₁ (e p) = Θ (p, u₁)) (k : ℕ) :
    hΘ.basicCohomologyEquiv hu₁ hi₁ hi₁G hi₁μ k =
      basicCohomology.equivOfDiffeomorph (I := I) e he k := by
  have H := (hΘ.exists_equivariant_diffeomorph hu₁ hi₁ hi₁G hi₁μ).choose_spec.2
  obtain rfl : e = (hΘ.exists_equivariant_diffeomorph hu₁ hi₁ hi₁G hi₁μ).choose :=
    Diffeomorph.ext fun p ↦ hi₁.isEmbedding.injective ((hie p).trans (H p).symm)
  rfl

/-- For the slice of the trivialization at `u₁`, the comparison with the fibre is the identity. -/
@[simp]
theorem basicCohomologyEquiv_slice (k : ℕ) :
    hΘ.basicCohomologyEquiv hu₁ (hΘ.isSmoothEmbedding_slice u₁) (fun g p ↦ hΘ.map_smul g p u₁)
      (hΘ.range_slice hu₁) k = LinearEquiv.refl ℝ _ :=
  (hΘ.basicCohomologyEquiv_eq hu₁ _ _ _ (Diffeomorph.refl I' P ∞) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    k).trans (basicCohomology.equivOfDiffeomorph_refl k)

/-! ### The transport between two levels -/

/-- **The transport between the reduced spaces at two values.** Let `Θ : P × U → M` be a level
trivialization, and let the levels at `c₀` and `c₁`, with coordinates `u₀` and `u₁` in `U`, be the
images of `G`-equivariant smooth embeddings `i₀ : P₀ → M` and `i₁ : P₁ → M`. This is the
isomorphism `H_bas(P₁) ≃ H_bas(P₀)` obtained by identifying both levels with the fibre `P`. When `U`
is connected it does not depend on `Θ`
(`TauCeti.IsLevelTrivialization.transport_eq_transport`). -/
def transport (k : ℕ) : basicCohomology I G I₁ P₁ k ≃ₗ[ℝ] basicCohomology I G I₀ P₀ k :=
  (hΘ.basicCohomologyEquiv hu₁ hi₁ hi₁G hi₁μ k).trans
    (hΘ.basicCohomologyEquiv hu₀ hi₀ hi₀G hi₀μ k).symm

/-- The transport is the comparison of the level at `c₁` with the fibre, followed by the inverse of
the comparison of the level at `c₀` with the fibre. -/
theorem transport_def (k : ℕ) :
    hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k =
      (hΘ.basicCohomologyEquiv hu₁ hi₁ hi₁G hi₁μ k).trans
        (hΘ.basicCohomologyEquiv hu₀ hi₀ hi₀G hi₀μ k).symm :=
  (rfl)

/-- The transport is computed by any equivariant diffeomorphisms `e₀ : P ≃ P₀` and `e₁ : P ≃ P₁`
with `i₀ (e₀ p) = Θ (p, u₀)` and `i₁ (e₁ p) = Θ (p, u₁)`: it is pullback along `e₁`, followed by the
inverse of pullback along `e₀`. -/
theorem transport_eq_equivOfDiffeomorph (e₀ : P ≃ₘ⟮I', I₀⟯ P₀)
    (he₀ : ∀ (g : G) p, e₀ (g • p) = g • e₀ p) (hie₀ : ∀ p, i₀ (e₀ p) = Θ (p, u₀))
    (e₁ : P ≃ₘ⟮I', I₁⟯ P₁) (he₁ : ∀ (g : G) p, e₁ (g • p) = g • e₁ p)
    (hie₁ : ∀ p, i₁ (e₁ p) = Θ (p, u₁)) (k : ℕ) :
    hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k =
      (basicCohomology.equivOfDiffeomorph (I := I) e₁ he₁ k).trans
        (basicCohomology.equivOfDiffeomorph (I := I) e₀ he₀ k).symm := by
  rw [transport_def, hΘ.basicCohomologyEquiv_eq hu₁ hi₁ hi₁G hi₁μ e₁ he₁ hie₁,
    hΘ.basicCohomologyEquiv_eq hu₀ hi₀ hi₀G hi₀μ e₀ he₀ hie₀]

/-- The transport from a level to itself is the identity. -/
@[simp]
theorem transport_self (k : ℕ) :
    hΘ.transport hu₀ hu₀ hi₀ hi₀ hi₀G hi₀G hi₀μ hi₀μ k = LinearEquiv.refl ℝ _ :=
  LinearEquiv.self_trans_symm _

/-- The transport from the level at `c₀` to the level at `c₁` is inverse to the transport in the
other direction. -/
@[simp]
theorem transport_symm (k : ℕ) :
    (hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k).symm =
      hΘ.transport hu₁ hu₀ hi₁ hi₀ hi₁G hi₀G hi₁μ hi₀μ k :=
  (rfl)

/-- **The cocycle law, on classes.** Transporting a class from the level at `c₂` to the level at
`c₁` and then to the level at `c₀` is transporting it directly. -/
@[simp]
theorem transport_transport (k : ℕ) (x : basicCohomology I G I₂ P₂ k) :
    hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k
        (hΘ.transport hu₁ hu₂ hi₁ hi₂ hi₁G hi₂G hi₁μ hi₂μ k x) =
      hΘ.transport hu₀ hu₂ hi₀ hi₂ hi₀G hi₂G hi₀μ hi₂μ k x := by
  simp only [transport_def, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- **The cocycle law.** Transporting from the level at `c₂` to the level at `c₁` and then to the
level at `c₀` is transporting directly. -/
@[simp]
theorem transport_trans (k : ℕ) :
    (hΘ.transport hu₁ hu₂ hi₁ hi₂ hi₁G hi₂G hi₁μ hi₂μ k).trans
        (hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k) =
      hΘ.transport hu₀ hu₂ hi₀ hi₂ hi₀G hi₂G hi₀μ hi₂μ k :=
  LinearEquiv.ext fun x ↦ hΘ.transport_transport hu₀ hu₁ hu₂ hi₀ hi₁ hi₂ hi₀G hi₁G hi₂G hi₀μ hi₁μ
    hi₂μ k x

/-- **The transport over a connected set of values does not depend on the trivialization.** Let `U`
be a connected open set of values, and let `Θ : P × U → M` and `Θ' : P' × U → M` be level
trivializations, whose fibres may be different. They induce the same transport between the basic
cohomologies of any two levels over `U`. -/
theorem transport_eq_transport [PreconnectedSpace U] [FiniteDimensional ℝ E₂] [I₂.Boundaryless]
    {Θ' : P₂ × U → M} (hΘ' : IsLevelTrivialization J I₂ μ b U Θ') (k : ℕ) :
    hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k =
      hΘ'.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k := by
  -- `d` identifies the two fibres through the level at `u₀`.
  obtain ⟨d, hd, hdΘ⟩ := hΘ.exists_equivariant_diffeomorph hu₀ (hΘ'.isSmoothEmbedding_slice u₀)
    (fun g p ↦ hΘ'.map_smul g p u₀) (hΘ'.range_slice hu₀)
  obtain ⟨e₀, he₀, hie₀⟩ := hΘ'.exists_equivariant_diffeomorph hu₀ hi₀ hi₀G hi₀μ
  obtain ⟨e₁, he₁, hie₁⟩ := hΘ.exists_equivariant_diffeomorph hu₁ hi₁ hi₁G hi₁μ
  obtain ⟨e₁', he₁', hie₁'⟩ := hΘ'.exists_equivariant_diffeomorph hu₁ hi₁ hi₁G hi₁μ
  -- On the level at `u₁`, the trivializations `Θ` and `Θ' ∘ (d × id)` induce the same map.
  have h₁ := hΘ.basicCohomology_equivOfDiffeomorph_eq (hΘ'.comp_diffeomorph d hd) hdΘ e₁ he₁ hie₁
    (d.trans e₁') (fun g p ↦ by simp [hd, he₁']) (fun p ↦ by simp [hie₁']) k
  rw [hΘ.transport_eq_equivOfDiffeomorph hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ (d.trans e₀)
      (fun g p ↦ by simp [hd, he₀]) (fun p ↦ by simp [hie₀, hdΘ]) e₁ he₁ hie₁,
    hΘ'.transport_eq_equivOfDiffeomorph hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ e₀ he₀ hie₀ e₁' he₁'
      hie₁', h₁, basicCohomology.equivOfDiffeomorph_trans d hd e₁' he₁',
    basicCohomology.equivOfDiffeomorph_trans d hd e₀ he₀]
  exact LinearEquiv.ext fun x ↦ by
    simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-! ### Comparison with the Gauss–Manin transport along a segment -/

/-- **The transport extends the Gauss–Manin transport.** Let `μ` be a `G`-invariant moment map of a
compact group which is proper when read in the basis `b`, and let the segment `[c₀, c₁]` consist of
regular values with coordinates in `U`. Then the transport given by a level trivialization over `U`
is the Gauss–Manin transport along the segment. -/
theorem transport_eq_gaussManinTransport [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G]
    [T2Space M] [SigmaCompactSpace M] [ContMDiffSMul I J ∞ G M]
    {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H₁ P₀] [IsManifold I₁ ∞ P₀] [MulAction G P₀]
    [ContMDiffSMul I I₁ ∞ G P₀] {i₀ : P₀ → M} (hi₀ : Manifold.IsSmoothEmbedding I₁ J ∞ i₀)
    (hi₀G : ∀ (g : G) p, i₀ (g • p) = g • i₀ p) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
    {σ : SmoothTwoForm J M} (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    (hseg : ∀ c ∈ segment ℝ c₀ c₁, (fun i ↦ c (b i)) ∈ U) (k : ℕ) :
    hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k =
      h.gaussManinTransport hμG b hμp hreg hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ k := by
  obtain ⟨e₀, he₀, hie₀⟩ := hΘ.exists_equivariant_diffeomorph hu₀ hi₀ hi₀G hi₀μ
  obtain ⟨e₁, he₁, hie₁⟩ := hΘ.exists_equivariant_diffeomorph hu₁ hi₁ hi₁G hi₁μ
  rw [hΘ.transport_eq_equivOfDiffeomorph hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ e₀ he₀ hie₀ e₁ he₁
      hie₁,
    ← h.gaussManinTransport_trans_equivOfDiffeomorph hμG b hμp hΘ hreg hseg hi₀ hi₁ hi₀G hi₁G
      hi₀μ hi₁μ hu₀ hu₁ e₀ he₀ hie₀ e₁ he₁ hie₁,
    LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.trans_refl]

/-! ### The variation of the reduced classes -/

/-- **The Duistermaat–Heckman variation over a connected set of values.** Let `Θ` be a level
trivialization over a connected open set `U` of values of a moment map `μ`, let `σ` be closed and
`G`-invariant, let the coadjoint action of `G` be trivial, as for a torus, and let `A` be a
`𝔤`-valued one-form on the level `P₀` at `c₀` with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_{P₀}) = -ξ`.
Then the transport carries the reduced class at `c₁` to the reduced class at `c₀` plus the class of
the closed basic form `⟨c₁ - c₀, dA⟩`. The segment from `c₀` to `c₁` need not lie in `U`. -/
theorem transport_basicClass [PreconnectedSpace U] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₀] [I₀.Boundaryless] [T2Space M]
    [ContMDiffSMul I J ∞ G M] {σ : SmoothTwoForm J M}
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hAd : ∀ (g : G) ν, Lie.coadjointRepresentation ℝ I G g ν = ν) {A : SmoothForm I₀ P₀ E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun p : P₀ ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ p (ξ : GroupLieAlgebra I G), A.val p ![fundamentalVectorField I₀ ξ p] = -ξ) :
    hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
        (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
          mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))) =
      h.basicClass hσ hσinv hi₀.contMDiff hi₀G
          (fun p ↦ mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) +
        haveI := hi₀.isEmbedding.t2Space
        basicCohomology.curvaturePairing (c₁ - c₀) (fun g ↦ hAd g (c₁ - c₀)) A hAinv hA := by
  have := hi₀.isEmbedding.t2Space
  obtain ⟨e₀, he₀, hie₀⟩ := hΘ.exists_equivariant_diffeomorph hu₀ hi₀ hi₀G hi₀μ
  obtain ⟨e₁, he₁, hie₁⟩ := hΘ.exists_equivariant_diffeomorph hu₁ hi₁ hi₁G hi₁μ
  have : T2Space P := (e₀.toHomeomorph.isEmbedding).t2Space
  rw [hΘ.transport_eq_equivOfDiffeomorph hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ e₀ he₀ hie₀ e₁ he₁
      hie₁, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, map_add,
    basicCohomology.equivOfDiffeomorph_apply, basicCohomology.equivOfDiffeomorph_apply,
    basicCohomology.equivOfDiffeomorph_apply, h.map_basicClass, h.map_basicClass,
    basicCohomology.map_curvaturePairing]
  -- On the fibre `P`, this is the variation of the slices of `Θ`, for the connection form `e₀^* A`.
  have hvar := h.basicClass_slice_eq_add hΘ hσ hσinv hAd
    (A := SmoothForm.mpullback e₀ e₀.contMDiff A) (fun g ↦
      haveI := ContMDiffSMul.contMDiffConstSMul I (I' := I') (G := G) (M := P) (n := ∞)
      haveI := ContMDiffSMul.contMDiffConstSMul I (I' := I₀) (G := G) (M := P₀) (n := ∞)
      SmoothForm.mpullback_smul_mpullback_eq_mapCoeff_of_map_smul e₀.contMDiff (he₀ g) (hAinv g))
    (fun p ξ ↦ (SmoothForm.mpullback_apply_fundamentalVectorField_of_map_smul e₀.contMDiff he₀ A p
      ξ).trans (hA (e₀ p) ξ)) hu₀ hu₁
  convert hvar using 3
  · exact hie₁ _
  · exact funext hie₀

/-- **The Duistermaat–Heckman variation over a connected set of values, from a regular value.** In
the setting of `TauCeti.IsLevelTrivialization.transport_basicClass`, let `c₀` be a regular value of
the moment map, and assume only that the covector `c₁ - c₀` is invariant under the coadjoint action,
instead of all covectors. Then the transport carries the reduced class at `c₁` to the reduced class
at `c₀` plus the class of the closed basic form `⟨c₁ - c₀, dA⟩`. If the level at `c₀` is nonempty,
the hypotheses force the coadjoint action to be trivial. -/
theorem transport_basicClass_of_differential_surjective [PreconnectedSpace U]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₀] [I₀.Boundaryless]
    [T2Space M] [ContMDiffSMul I J ∞ G M] {σ : SmoothTwoForm J M}
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hreg : ∀ x, μ x = c₀ → Surjective (h.differential x)) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hcG : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀)
    {A : SmoothForm I₀ P₀ E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun p : P₀ ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ p (ξ : GroupLieAlgebra I G), A.val p ![fundamentalVectorField I₀ ξ p] = -ξ) :
    hΘ.transport hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ 2
        (h.basicClass hσ hσinv hi₁.contMDiff hi₁G fun p ↦
          mem_singleton_iff.1 (hi₁μ.subset (mem_range_self p))) =
      h.basicClass hσ hσinv hi₀.contMDiff hi₀G
          (fun p ↦ mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))) +
        haveI := hi₀.isEmbedding.t2Space
        basicCohomology.curvaturePairing (c₁ - c₀) hcG A hAinv hA := by
  obtain hP | ⟨⟨p⟩⟩ := isEmpty_or_nonempty P₀
  · -- The basic cohomology of an empty level vanishes.
    have : Subsingleton (basicCohomology I G I₀ P₀ 2) := ⟨fun x y ↦ by
      obtain ⟨α, hα, hdα, rfl⟩ := basicCohomology.exists_mk_eq x
      obtain ⟨β, hβ, hdβ, rfl⟩ := basicCohomology.exists_mk_eq y
      obtain rfl : α = β := Subtype.ext (funext fun p ↦ hP.elim p)
      rfl⟩
    exact Subsingleton.elim _ _
  · have hp : μ (i₀ p) = c₀ := mem_singleton_iff.1 (hi₀μ.subset (mem_range_self p))
    -- Near `i₀ p`, the moment map takes values in `U`, over which it is invariant.
    have hU : ∀ᶠ x in nhds (i₀ p), (fun i ↦ μ x (b i)) ∈ U :=
      (h.contMDiff_components b).continuous.continuousAt.eventually_mem
        (U.isOpen.mem_nhds (by simp only [hp, hu₀]; exact u₀.property))
    exact hΘ.transport_basicClass hu₀ hu₁ hi₀ hi₁ hi₀G hi₁G hi₀μ hi₁μ h hσ hσinv
      (fun g ↦ h.coadjointRepresentation_eq_self_of_differential_surjective (hσinv g)
        (hU.mono fun x hx ↦ hΘ.apply_smul_of_mem hx g) (hreg _ hp)) hAinv hA

end IsLevelTrivialization

end TauCeti
