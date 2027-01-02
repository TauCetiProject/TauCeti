/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Product.Topology
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import TauCeti.Data.Finset.Pi
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.DenseRange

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

* `TauCeti.AdelicPoints.CompletionsProd R K S_∞ S_f`: the product `K_S` of the completions of `K` at
  the places of `S`.
* `TauCeti.AdelicPoints.CompletionsProdPoints R K H S_∞ S_f`: the points `G(K_S)`.
* `TauCeti.AdelicPoints.completionsProdDiagonal R K H S_∞ S_f`: the rational diagonal
  `G(K) → G(K_S)`.
* `TauCeti.AdelicPoints.HasWeakApproximation R K H S_∞ S_f`: weak approximation with respect to
  `S`.

## Main results

* `TauCeti.AdelicPoints.denseRange_algebraMap_completionsProd`: `K` is dense in `K_S`.
* `TauCeti.AdelicPoints.completionsProdPointsContinuousMulEquiv`:
  `G(K_S) ≃ₜ* ∏_{w ∈ S_∞} G(K_w) × ∏_{v ∈ S_f} G(K_v)`.
* `TauCeti.AdelicPoints.hasWeakApproximation_iff_denseRange_pi`: weak approximation is the density
  of `G(K)` in the product of the local groups at the places of `S`.
* `TauCeti.AdelicPoints.hasWeakApproximation_iff_denseRange_of_apply_eq`: weak approximation read
  through coordinates on `G(K)` and `G(K_S)`.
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
abbrev CompletionsProd (Sinf : Finset (InfinitePlace K)) (Sf : Finset (HeightOneSpectrum R)) :=
  (∀ w : Sinf, w.val.Completion) × (∀ v : Sf, v.val.adicCompletion K)

/-- The field `K` is dense in the product `K_S` of its completions at the places of a finite
set `S`. -/
theorem denseRange_algebraMap_completionsProd (Sinf : Finset (InfinitePlace K))
    (Sf : Finset (HeightOneSpectrum R)) :
    DenseRange (algebraMap K (CompletionsProd R K Sinf Sf)) := by
  -- This is the diagonal of `weakApproximation_denseRange`, with the infinite factors first.
  have hd : ⇑(algebraMap K (CompletionsProd R K Sinf Sf)) = Homeomorph.prodComm _ _ ∘
      fun x : K ↦ ((fun v : Sf ↦ algebraMap K (v.val.adicCompletion K) x),
        fun w : Sinf ↦ algebraMap K w.val.Completion x) := by
    funext x
    simp only [Prod.algebraMap_apply, Pi.algebraMap_def, Function.comp_apply,
      Homeomorph.coe_prodComm, Prod.swap_prod_mk]
  rw [hd, HomeomorphClass.comp_denseRange_iff]
  exact GlobalNumberFields.weakApproximation_denseRange Sf Sinf

variable (H : Type*) [Semiring H] [Bialgebra K H]
  (Sinf : Finset (InfinitePlace K)) (Sf : Finset (HeightOneSpectrum R))

/-- The points `G(K_S) = WithConv (H →ₐ[K] K_S)` of `G = Spec H` over the product `K_S` of the
completions at the places of `S`, with the convolution product and the point topology. For a Hopf
algebra `H` they form a topological group, isomorphic to `∏_{w ∈ S_∞} G(K_w) × ∏_{v ∈ S_f} G(K_v)`
by `TauCeti.AdelicPoints.completionsProdPointsContinuousMulEquiv`. -/
abbrev CompletionsProdPoints := WithConv (H →ₐ[K] CompletionsProd R K Sinf Sf)

/-- The rational diagonal `G(K) → G(K_S)`: a rational point composed with the diagonal embedding
`K → K_S`. -/
noncomputable def completionsProdDiagonal :
    WithConv (H →ₐ[K] K) →* CompletionsProdPoints R K H Sinf Sf :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- An affine group `G = Spec H` has **weak approximation** with respect to the finite set of places
`S = S_∞ ∪ S_f` when its rational points `G(K)` are dense in `G(K_S)`. -/
def HasWeakApproximation : Prop :=
  DenseRange (completionsProdDiagonal R K H Sinf Sf)

variable {R K H Sinf Sf}

theorem completionsProdDiagonal_def :
    completionsProdDiagonal R K H Sinf Sf = AlgHom.mapValue (Algebra.ofId K _) :=
  (rfl)

@[simp]
theorem completionsProdDiagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    (completionsProdDiagonal R K H Sinf Sf g).ofConv h =
      algebraMap K (CompletionsProd R K Sinf Sf) (g.ofConv h) := by
  simp [completionsProdDiagonal_def]

/-- The diagonal `G(K) → G(K_S)` is natural in `G`: it commutes with the maps on points induced by
a homomorphism of affine groups with coordinate map `φ`. -/
theorem mapDomain_completionsProdDiagonal {H' : Type*} [Semiring H'] [Bialgebra K H']
    (φ : H →ₐc[K] H') (g : WithConv (H' →ₐ[K] K)) :
    BialgHom.mapDomain φ (completionsProdDiagonal R K H' Sinf Sf g) =
      completionsProdDiagonal R K H Sinf Sf (BialgHom.mapDomain φ g) :=
  BialgHom.mapDomain_mapValue_apply φ _ g

/-- Weak approximation is the density of `G(K)` in `G(K_S)`. -/
theorem hasWeakApproximation_def :
    HasWeakApproximation R K H Sinf Sf ↔ DenseRange (completionsProdDiagonal R K H Sinf Sf) :=
  Iff.rfl

/-- Weak approximation in coordinates. Let `e` be a homeomorphism from `G(K_S)` to `Y` and `r` a
surjection onto `G(K)`, such as a parametrization of the rational points by coordinates in `K`.
Then `G` has weak approximation with respect to `S` exactly when the diagonal `G(K) → G(K_S)`, read
through `r` and `e`, has dense range in `Y`. -/
theorem hasWeakApproximation_iff_denseRange_of_apply_eq {X Y F : Type*} [TopologicalSpace Y]
    [EquivLike F (CompletionsProdPoints R K H Sinf Sf) Y]
    [HomeomorphClass F (CompletionsProdPoints R K H Sinf Sf) Y] (e : F)
    {r : X → WithConv (H →ₐ[K] K)} (hr : Function.Surjective r) {f : X → Y}
    (h : ∀ x, e (completionsProdDiagonal R K H Sinf Sf (r x)) = f x) :
    HasWeakApproximation R K H Sinf Sf ↔ DenseRange f := by
  rw [hasWeakApproximation_def, ← HomeomorphClass.comp_denseRange_iff e, ← hr.denseRange_comp_iff]
  exact iff_of_eq (congrArg DenseRange (funext h))

/-! ### The points over `K_S` as a product of local groups -/

variable (R K H Sinf Sf) in
/-- The isomorphism of topological groups `G(K_S) ≃ ∏_{w ∈ S_∞} G(K_w) × ∏_{v ∈ S_f} G(K_v)`,
sending a point to its local components at the places of `S`. -/
noncomputable def completionsProdPointsContinuousMulEquiv :
    CompletionsProdPoints R K H Sinf Sf ≃ₜ*
      (∀ w : Sinf, WithConv (H →ₐ[K] w.val.Completion)) × (∀ v : Sf, LocalPoints R K H v.val) :=
  (PointTopology.prodContinuousMulEquiv K H _ _).trans
    ((PointTopology.piContinuousMulEquiv K H _).prodCongr
      (PointTopology.piContinuousMulEquiv K H _))

/-- The component at an infinite place `w ∈ S_∞` of a point of `G(K_S)`. -/
@[simp]
theorem completionsProdPointsContinuousMulEquiv_apply_fst (x : CompletionsProdPoints R K H Sinf Sf)
    (w : Sinf) (h : H) : ((completionsProdPointsContinuousMulEquiv R K H Sinf Sf x).1 w).ofConv h =
      (x.ofConv h).1 w := by
  simp [completionsProdPointsContinuousMulEquiv]

/-- The component at a finite place `v ∈ S_f` of a point of `G(K_S)`. -/
@[simp]
theorem completionsProdPointsContinuousMulEquiv_apply_snd (x : CompletionsProdPoints R K H Sinf Sf)
    (v : Sf) (h : H) : ((completionsProdPointsContinuousMulEquiv R K H Sinf Sf x).2 v).ofConv h =
      (x.ofConv h).2 v := by
  simp [completionsProdPointsContinuousMulEquiv]

/-- The point of `G(K_S)` assembled from local points at the places of `S`. -/
@[simp]
theorem completionsProdPointsContinuousMulEquiv_symm_apply_apply
    (p : (∀ w : Sinf, WithConv (H →ₐ[K] w.val.Completion)) × (∀ v : Sf, LocalPoints R K H v.val))
    (h : H) : ((completionsProdPointsContinuousMulEquiv R K H Sinf Sf).symm p).ofConv h =
      (fun w ↦ (p.1 w).ofConv h, fun v ↦ (p.2 v).ofConv h) := by
  obtain ⟨x, rfl⟩ := (completionsProdPointsContinuousMulEquiv R K H Sinf Sf).surjective p
  ext <;> simp

/-- The local components of the diagonal image of a rational point are its images in the local
groups. -/
@[simp]
theorem completionsProdPointsContinuousMulEquiv_completionsProdDiagonal
    (g : WithConv (H →ₐ[K] K)) :
    completionsProdPointsContinuousMulEquiv R K H Sinf Sf
        (completionsProdDiagonal R K H Sinf Sf g) =
      (fun w : Sinf ↦ AlgHom.mapValue (Algebra.ofId K w.val.Completion) g,
        fun v : Sf ↦ AlgHom.mapValue (Algebra.ofId K (v.val.adicCompletion K)) g) := by
  ext <;> simp

/-- **Weak approximation as simultaneous local approximation**: `G` has weak approximation with
respect to `S` exactly when `G(K)` is dense in `∏_{w ∈ S_∞} G(K_w) × ∏_{v ∈ S_f} G(K_v)`. -/
theorem hasWeakApproximation_iff_denseRange_pi :
    HasWeakApproximation R K H Sinf Sf ↔
      DenseRange fun g : WithConv (H →ₐ[K] K) ↦
        ((fun w : Sinf ↦ AlgHom.mapValue (Algebra.ofId K w.val.Completion) g),
          fun v : Sf ↦ AlgHom.mapValue (Algebra.ofId K (v.val.adicCompletion K)) g) :=
  hasWeakApproximation_iff_denseRange_of_apply_eq
    (completionsProdPointsContinuousMulEquiv R K H Sinf Sf) Function.surjective_id
    completionsProdPointsContinuousMulEquiv_completionsProdDiagonal

/-! ### Changing the set of places -/

/-- Weak approximation with respect to `S` implies weak approximation with respect to every smaller
set of places `S' ⊆ S`. -/
theorem HasWeakApproximation.mono {Sinf' : Finset (InfinitePlace K)}
    {Sf' : Finset (HeightOneSpectrum R)} (h : HasWeakApproximation R K H Sinf Sf)
    (hinf : Sinf' ⊆ Sinf) (hf : Sf' ⊆ Sf) : HasWeakApproximation R K H Sinf' Sf' := by
  rw [hasWeakApproximation_iff_denseRange_pi] at h ⊢
  -- Forgetting the components at the places outside `S'` is continuous and surjective.
  have hrinf := Finset.restrict₂_surjective (π := fun w ↦ WithConv (H →ₐ[K] w.Completion)) hinf
  have hrf := Finset.restrict₂_surjective (π := LocalPoints R K H) hf
  exact (hrinf.prodMap hrf).denseRange.comp h
    ((Finset.continuous_restrict₂ hinf).prodMap (Finset.continuous_restrict₂ hf))

variable (R K H) in
/-- **Weak approximation for the empty set of places.** Here `K_S` is the zero ring, so `G(K_S)` is
a point. -/
theorem hasWeakApproximation_empty : HasWeakApproximation R K H ∅ ∅ := by
  have : Subsingleton (CompletionsProdPoints R K H ∅ ∅) :=
    ⟨fun x y ↦ ofConv_injective (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)⟩
  rw [hasWeakApproximation_def]
  exact Function.Surjective.denseRange fun _ ↦ ⟨1, Subsingleton.elim _ _⟩

/-! ### Functoriality -/

namespace HasWeakApproximation

variable {H' : Type*} [Semiring H'] [Bialgebra K H']

/-- Let `φ` be the coordinate map of a homomorphism `G' → G` whose image on the points over `K_S` is
dense. If `G'` has weak approximation with respect to `S`, then so does `G`. -/
theorem of_denseRange_mapDomain (φ : H →ₐc[K] H')
    (hφ : DenseRange (BialgHom.mapDomain φ :
      CompletionsProdPoints R K H' Sinf Sf →* CompletionsProdPoints R K H Sinf Sf))
    (h : HasWeakApproximation R K H' Sinf Sf) : HasWeakApproximation R K H Sinf Sf := by
  rw [hasWeakApproximation_def] at h ⊢
  refine (hφ.comp h (BialgHom.continuous_mapDomain φ)).mono ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨BialgHom.mapDomain φ g, (mapDomain_completionsProdDiagonal φ g).symm⟩

end HasWeakApproximation

/-- Weak approximation is invariant under isomorphisms of affine groups. -/
theorem hasWeakApproximation_congr {H' : Type*} [Semiring H'] [Bialgebra K H']
    (e : H ≃ₐc[K] H') :
    HasWeakApproximation R K H Sinf Sf ↔ HasWeakApproximation R K H' Sinf Sf :=
  ⟨.of_denseRange_mapDomain e.symm.toBialgHom
      (e.symm.coe_mapDomainContinuousMulEquiv (R := CompletionsProd R K Sinf Sf) ▸
        e.symm.mapDomainContinuousMulEquiv.surjective.denseRange),
    .of_denseRange_mapDomain e.toBialgHom
      (e.coe_mapDomainContinuousMulEquiv (R := CompletionsProd R K Sinf Sf) ▸
        e.mapDomainContinuousMulEquiv.surjective.denseRange)⟩

/-- **Weak approximation for a product.** The product `G₁ × G₂` of two affine groups, with
coordinate ring `H₁ ⊗[K] H₂`, has weak approximation with respect to `S` exactly when `G₁` and `G₂`
both do. -/
theorem hasWeakApproximation_tensorProduct_iff {H₁ H₂ : Type*} [Semiring H₁] [Bialgebra K H₁]
    [Semiring H₂] [Bialgebra K H₂] :
    HasWeakApproximation R K (H₁ ⊗[K] H₂) Sinf Sf ↔
      HasWeakApproximation R K H₁ Sinf Sf ∧ HasWeakApproximation R K H₂ Sinf Sf := by
  -- Under `(G₁ × G₂)(A) ≃ G₁(A) × G₂(A)`, for `A = K` and `A = K_S`, the diagonal is the product of
  -- the diagonals.
  rw [hasWeakApproximation_iff_denseRange_of_apply_eq
    (AffineGroup.Product.pointsContinuousMulEquiv K H₁ H₂ (CompletionsProd R K Sinf Sf))
    AffineGroup.Product.pointsMulEquiv.symm.surjective
    (f := Prod.map (completionsProdDiagonal R K H₁ Sinf Sf)
      (completionsProdDiagonal R K H₂ Sinf Sf))
    fun p ↦ ?_, denseRange_prodMap_iff, hasWeakApproximation_def, hasWeakApproximation_def]
  obtain ⟨g, rfl⟩ := AffineGroup.Product.pointsMulEquiv.surjective p
  rw [MulEquiv.symm_apply_apply]
  simp only [AffineGroup.Product.pointsContinuousMulEquiv_apply, mapDomain_completionsProdDiagonal,
    AffineGroup.Product.pointsMulEquiv_apply, Prod.map_apply]

end TauCeti.AdelicPoints
