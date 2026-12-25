/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Product.Topology
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Weak approximation for an affine group

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `S` be a finite set of places of `K`, given as a finite set `S_∞` of infinite places and a
finite set `S_f` of height one primes of `R`. Write `K_S = ∏_{w ∈ S_∞} K_w × ∏_{v ∈ S_f} K_v` for
the product of the completions at the places of `S`. The group `G` has *weak approximation* with
respect to `S` when its rational points `G(K)` are dense in `G(K_S)`. Since points of `G` with
values in a product of rings are families of points, `G(K_S)` is the product
`∏_{w ∈ S_∞} G(K_w) × ∏_{v ∈ S_f} G(K_v)` of the local groups, as a topological group, and weak
approximation says that rational points approximate prescribed local points at finitely many places
simultaneously. When `K` is a number field and `R = 𝓞 K`, these `S` are all the finite sets of
places of `K`, and `G` has weak approximation when this holds for every such `S`; for other `R`
the places of `K` not coming from `R` are missing.

Weak approximation for `S` implies it for every smaller set of places. It is invariant under
isomorphisms of affine groups and passes to `G` from a group mapping to it with dense image on the
points over `K_S`. A product `G₁ × G₂`, with coordinate ring `H₁ ⊗[K] H₂`, has weak approximation
with respect to `S` exactly when both factors do. For the empty set of places `K_S` is the zero
ring, so every affine group has weak approximation with respect to it.

Weak approximation concerns finitely many places at once, unlike strong approximation
(`TauCeti.AdelicPoints.HasStrongApproximation`), which asks, for `S` containing all infinite
places, for `G(K) G(K_S)` to be dense in the adelic points `G(𝔸_K)`. Weak approximation can fail
already for finite groups: for `μ₂` the rational points `±1` cannot have different signs at two
places.

## Main definitions

* `TauCeti.AdelicPoints.SemilocalRing R K S_∞ S_f`: the product `K_S` of the completions of `K` at
  the places of `S`.
* `TauCeti.AdelicPoints.SemilocalPoints R K H S_∞ S_f`: the points `G(K_S)`.
* `TauCeti.AdelicPoints.semilocalDiagonal R K H S_∞ S_f`: the rational diagonal `G(K) → G(K_S)`.
* `TauCeti.AdelicPoints.HasWeakApproximation R K H S_∞ S_f`: weak approximation with respect to
  `S`.

## Main results

* `TauCeti.AdelicPoints.semilocalPointsContinuousMulEquiv`:
  `G(K_S) ≃ₜ* ∏_{w ∈ S_∞} G(K_w) × ∏_{v ∈ S_f} G(K_v)`.
* `TauCeti.AdelicPoints.hasWeakApproximation_iff_denseRange_pi`: weak approximation is the density
  of `G(K)` in the product of the local groups at the places of `S`.
* `TauCeti.AdelicPoints.HasWeakApproximation.mono`: weak approximation for `S` implies weak
  approximation for every `S' ⊆ S`.
* `TauCeti.AdelicPoints.hasWeakApproximation_empty`: weak approximation for the empty set of places.
* `TauCeti.AdelicPoints.HasWeakApproximation.of_denseRange_mapDomain`: weak approximation passes to
  `G` along a homomorphism `G' → G` with dense image on the points over `K_S`.
* `TauCeti.AdelicPoints.hasWeakApproximation_congr`: invariance under isomorphisms.
* `TauCeti.AdelicPoints.hasWeakApproximation_tensorProduct_iff`: a product of affine groups has
  weak approximation exactly when both factors do.

## References

* Y. Harpaz and O. Wittenberg, *Zéro-cycles sur les espaces homogènes et problème de Galois
  inverse*, J. Amer. Math. Soc. 33 (2020), arXiv:1802.09605v2, §1 (notation and conventions),
  p. 6.
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  §7.1.
-/

public section

open IsDedekindDomain NumberField WithConv TauCeti.PointTopology
open scoped TensorProduct

namespace TauCeti.AdelicPoints

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The product `K_S = ∏_{w ∈ S_∞} K_w × ∏_{v ∈ S_f} K_v` of the completions of `K` at a finite set
`S_∞` of infinite places and a finite set `S_f` of height one primes of `R`, with the product
topology. -/
abbrev SemilocalRing (Sinf : Finset (InfinitePlace K)) (Sf : Finset (HeightOneSpectrum R)) :=
  (∀ w : Sinf, w.val.Completion) × (∀ v : Sf, v.val.adicCompletion K)

variable (H : Type*) [Semiring H] [Bialgebra K H]
  (Sinf : Finset (InfinitePlace K)) (Sf : Finset (HeightOneSpectrum R))

/-- The points `G(K_S) = WithConv (H →ₐ[K] K_S)` of `G = Spec H` over the product `K_S` of the
completions at the places of `S`, with the convolution product and the point topology. For a Hopf
algebra `H` they form a topological group, isomorphic to `∏_{w ∈ S_∞} G(K_w) × ∏_{v ∈ S_f} G(K_v)`
by `TauCeti.AdelicPoints.semilocalPointsContinuousMulEquiv`. -/
abbrev SemilocalPoints := WithConv (H →ₐ[K] SemilocalRing R K Sinf Sf)

/-- The rational diagonal `G(K) → G(K_S)`: a rational point composed with the diagonal embedding
`K → K_S`. -/
noncomputable def semilocalDiagonal : WithConv (H →ₐ[K] K) →* SemilocalPoints R K H Sinf Sf :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- An affine group `G = Spec H` has **weak approximation** with respect to the finite set of places
`S = S_∞ ∪ S_f` when its rational points `G(K)` are dense in `G(K_S)`. -/
def HasWeakApproximation : Prop :=
  DenseRange (semilocalDiagonal R K H Sinf Sf)

variable {R K H Sinf Sf}

theorem semilocalDiagonal_def :
    semilocalDiagonal R K H Sinf Sf = AlgHom.mapValue (Algebra.ofId K _) :=
  (rfl)

@[simp]
theorem semilocalDiagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    (semilocalDiagonal R K H Sinf Sf g).ofConv h =
      algebraMap K (SemilocalRing R K Sinf Sf) (g.ofConv h) := by
  simp [semilocalDiagonal_def]

/-- The diagonal `G(K) → G(K_S)` is natural in `G`: it commutes with the maps on points induced by
a homomorphism of affine groups with coordinate map `φ`. -/
theorem mapDomain_semilocalDiagonal {H' : Type*} [Semiring H'] [Bialgebra K H'] (φ : H →ₐc[K] H')
    (g : WithConv (H' →ₐ[K] K)) :
    BialgHom.mapDomain φ (semilocalDiagonal R K H' Sinf Sf g) =
      semilocalDiagonal R K H Sinf Sf (BialgHom.mapDomain φ g) :=
  BialgHom.mapDomain_mapValue_apply φ _ g

/-- Density transfers along a homeomorphism `e`: `e ∘ f` has dense range exactly when `f` has. -/
private theorem denseRange_comp_iff {X Y Z F : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [EquivLike F Y Z] [HomeomorphClass F Y Z] (e : F) {f : X → Y} :
    DenseRange (e ∘ f) ↔ DenseRange f := by
  rw [DenseRange, DenseRange, Set.range_comp, ← Homeomorph.coe_ofClass,
    (Homeomorph.ofClass e).isDenseEmbedding.dense_image]

/-- A product map into a product of nonempty spaces has dense range exactly when both factors
have. -/
private theorem denseRange_prodMap_iff {X Y X' Y' : Type*} [TopologicalSpace X']
    [TopologicalSpace Y'] [Nonempty X'] [Nonempty Y'] {f : X → X'} {g : Y → Y'} :
    DenseRange (Prod.map f g) ↔ DenseRange f ∧ DenseRange g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.1.prodMap h.2⟩
  rw [DenseRange, Set.range_prodMap, dense_iff_closure_eq, closure_prod_eq, Set.prod_eq_univ] at h
  exact ⟨dense_iff_closure_eq.2 h.1, dense_iff_closure_eq.2 h.2⟩

/-- Weak approximation is the density of `G(K)` in `G(K_S)`. -/
theorem hasWeakApproximation_def :
    HasWeakApproximation R K H Sinf Sf ↔ DenseRange (semilocalDiagonal R K H Sinf Sf) :=
  Iff.rfl

/-! ### The points over `K_S` as a product of local groups -/

variable (R K H Sinf Sf) in
/-- The isomorphism of topological groups `G(K_S) ≃ ∏_{w ∈ S_∞} G(K_w) × ∏_{v ∈ S_f} G(K_v)`,
sending a point to its local components at the places of `S`. -/
noncomputable def semilocalPointsContinuousMulEquiv :
    SemilocalPoints R K H Sinf Sf ≃ₜ*
      (∀ w : Sinf, WithConv (H →ₐ[K] w.val.Completion)) × (∀ v : Sf, LocalPoints R K H v.val) :=
  (PointTopology.prodContinuousMulEquiv K H _ _).trans
    ((PointTopology.piContinuousMulEquiv K H _).prodCongr
      (PointTopology.piContinuousMulEquiv K H _))

/-- The component at an infinite place `w ∈ S_∞` of a point of `G(K_S)`. -/
@[simp]
theorem semilocalPointsContinuousMulEquiv_apply_fst (x : SemilocalPoints R K H Sinf Sf) (w : Sinf)
    (h : H) : ((semilocalPointsContinuousMulEquiv R K H Sinf Sf x).1 w).ofConv h =
      (x.ofConv h).1 w := by
  simp [semilocalPointsContinuousMulEquiv]

/-- The component at a finite place `v ∈ S_f` of a point of `G(K_S)`. -/
@[simp]
theorem semilocalPointsContinuousMulEquiv_apply_snd (x : SemilocalPoints R K H Sinf Sf) (v : Sf)
    (h : H) : ((semilocalPointsContinuousMulEquiv R K H Sinf Sf x).2 v).ofConv h =
      (x.ofConv h).2 v := by
  simp [semilocalPointsContinuousMulEquiv]

/-- The point of `G(K_S)` assembled from local points at the places of `S`. -/
@[simp]
theorem semilocalPointsContinuousMulEquiv_symm_apply_apply
    (p : (∀ w : Sinf, WithConv (H →ₐ[K] w.val.Completion)) × (∀ v : Sf, LocalPoints R K H v.val))
    (h : H) : ((semilocalPointsContinuousMulEquiv R K H Sinf Sf).symm p).ofConv h =
      (fun w ↦ (p.1 w).ofConv h, fun v ↦ (p.2 v).ofConv h) := by
  obtain ⟨x, rfl⟩ := (semilocalPointsContinuousMulEquiv R K H Sinf Sf).surjective p
  ext <;> simp

/-- The local components of the diagonal image of a rational point are its images in the local
groups. -/
theorem semilocalPointsContinuousMulEquiv_semilocalDiagonal (g : WithConv (H →ₐ[K] K)) :
    semilocalPointsContinuousMulEquiv R K H Sinf Sf (semilocalDiagonal R K H Sinf Sf g) =
      (fun w : Sinf ↦ AlgHom.mapValue (Algebra.ofId K w.val.Completion) g,
        fun v : Sf ↦ AlgHom.mapValue (Algebra.ofId K (v.val.adicCompletion K)) g) := by
  ext <;> simp

/-- **Weak approximation as simultaneous local approximation**: `G` has weak approximation with
respect to `S` exactly when `G(K)` is dense in `∏_{w ∈ S_∞} G(K_w) × ∏_{v ∈ S_f} G(K_v)`. -/
theorem hasWeakApproximation_iff_denseRange_pi :
    HasWeakApproximation R K H Sinf Sf ↔
      DenseRange fun g : WithConv (H →ₐ[K] K) ↦
        ((fun w : Sinf ↦ AlgHom.mapValue (Algebra.ofId K w.val.Completion) g),
          fun v : Sf ↦ AlgHom.mapValue (Algebra.ofId K (v.val.adicCompletion K)) g) := by
  rw [hasWeakApproximation_def,
    ← denseRange_comp_iff (semilocalPointsContinuousMulEquiv R K H Sinf Sf)]
  exact iff_of_eq (congrArg DenseRange (funext semilocalPointsContinuousMulEquiv_semilocalDiagonal))

/-! ### Changing the set of places -/

/-- Weak approximation with respect to `S` implies weak approximation with respect to every smaller
set of places `S' ⊆ S`. -/
theorem HasWeakApproximation.mono {Sinf' : Finset (InfinitePlace K)}
    {Sf' : Finset (HeightOneSpectrum R)} (h : HasWeakApproximation R K H Sinf Sf)
    (hinf : Sinf' ⊆ Sinf) (hf : Sf' ⊆ Sf) : HasWeakApproximation R K H Sinf' Sf' := by
  rw [hasWeakApproximation_iff_denseRange_pi] at h ⊢
  -- Forgetting the components at the places outside `S'` is continuous and surjective.
  let π (w : InfinitePlace K) := WithConv (H →ₐ[K] w.Completion)
  have hrinf : Function.Surjective (Finset.restrict₂ (π := π) hinf) :=
    .of_comp (g := Finset.restrict (π := π) Sinf) (Subtype.surjective_restrict (· ∈ Sinf'))
  have hrf : Function.Surjective (Finset.restrict₂ (π := LocalPoints R K H) hf) :=
    .of_comp (g := Finset.restrict (π := LocalPoints R K H) Sf)
      (Subtype.surjective_restrict (· ∈ Sf'))
  exact (hrinf.prodMap hrf).denseRange.comp h
    ((Finset.continuous_restrict₂ hinf).prodMap (Finset.continuous_restrict₂ hf))

variable (R K H) in
/-- **Weak approximation for the empty set of places.** Here `K_S` is the zero ring, so `G(K_S)` is
a point. -/
theorem hasWeakApproximation_empty : HasWeakApproximation R K H ∅ ∅ := by
  have : Subsingleton (SemilocalPoints R K H ∅ ∅) :=
    ⟨fun x y ↦ ofConv_injective (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)⟩
  rw [hasWeakApproximation_def]
  exact fun x ↦ subset_closure ⟨1, Subsingleton.elim _ _⟩

/-! ### Functoriality -/

namespace HasWeakApproximation

variable {H' : Type*} [Semiring H'] [Bialgebra K H']

/-- Let `φ` be the coordinate map of a homomorphism `G' → G` whose image on the points over `K_S` is
dense. If `G'` has weak approximation with respect to `S`, then so does `G`. -/
theorem of_denseRange_mapDomain (φ : H →ₐc[K] H')
    (hφ : DenseRange (BialgHom.mapDomain φ :
      SemilocalPoints R K H' Sinf Sf →* SemilocalPoints R K H Sinf Sf))
    (h : HasWeakApproximation R K H' Sinf Sf) : HasWeakApproximation R K H Sinf Sf := by
  rw [hasWeakApproximation_def] at h ⊢
  refine (hφ.comp h (BialgHom.continuous_mapDomain φ)).mono ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨BialgHom.mapDomain φ g, (mapDomain_semilocalDiagonal φ g).symm⟩

end HasWeakApproximation

/-- Weak approximation is invariant under isomorphisms of affine groups. -/
theorem hasWeakApproximation_congr {H' : Type*} [Semiring H'] [Bialgebra K H']
    (e : H ≃ₐc[K] H') :
    HasWeakApproximation R K H Sinf Sf ↔ HasWeakApproximation R K H' Sinf Sf :=
  ⟨.of_denseRange_mapDomain e.symm.toBialgHom
      (e.symm.coe_mapDomainContinuousMulEquiv (R := SemilocalRing R K Sinf Sf) ▸
        e.symm.mapDomainContinuousMulEquiv.surjective.denseRange),
    .of_denseRange_mapDomain e.toBialgHom
      (e.coe_mapDomainContinuousMulEquiv (R := SemilocalRing R K Sinf Sf) ▸
        e.mapDomainContinuousMulEquiv.surjective.denseRange)⟩

/-- **Weak approximation for a product.** The product `G₁ × G₂` of two affine groups, with
coordinate ring `H₁ ⊗[K] H₂`, has weak approximation with respect to `S` exactly when `G₁` and `G₂`
both do. -/
theorem hasWeakApproximation_tensorProduct_iff {H₁ H₂ : Type*} [Semiring H₁] [Bialgebra K H₁]
    [Semiring H₂] [Bialgebra K H₂] :
    HasWeakApproximation R K (H₁ ⊗[K] H₂) Sinf Sf ↔
      HasWeakApproximation R K H₁ Sinf Sf ∧ HasWeakApproximation R K H₂ Sinf Sf := by
  let e := AffineGroup.Product.pointsContinuousMulEquiv K H₁ H₂ (SemilocalRing R K Sinf Sf)
  -- Under `G₁ × G₂ (K_S) ≃ G₁(K_S) × G₂(K_S)`, the diagonal is the product of the diagonals,
  -- precomposed with the bijection `(G₁ × G₂)(K) ≃ G₁(K) × G₂(K)`.
  have he : ⇑e ∘ semilocalDiagonal R K (H₁ ⊗[K] H₂) Sinf Sf =
      Prod.map (semilocalDiagonal R K H₁ Sinf Sf) (semilocalDiagonal R K H₂ Sinf Sf) ∘
        AffineGroup.Product.pointsMulEquiv := by
    funext g
    simp only [Function.comp_apply, e, AffineGroup.Product.pointsContinuousMulEquiv_apply,
      mapDomain_semilocalDiagonal, AffineGroup.Product.pointsMulEquiv_apply,
      Prod.map_apply]
  -- Transfer along `e`, rewrite by `he`, drop the bijection of rational points, and split the
  -- product.
  rw [hasWeakApproximation_def, ← denseRange_comp_iff e, he, DenseRange,
    AffineGroup.Product.pointsMulEquiv.surjective.range_comp, ← DenseRange, denseRange_prodMap_iff,
    hasWeakApproximation_def, hasWeakApproximation_def]

end TauCeti.AdelicPoints
