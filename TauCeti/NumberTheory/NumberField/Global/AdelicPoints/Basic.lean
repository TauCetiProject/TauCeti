/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Extension
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.Topology.Algebra.PointTopology.Prod

/-!
# Adelic points of an affine group scheme

Let `R` be a Dedekind domain with fraction field `K`, and let `H` be a bialgebra over `K`; when `H`
is a commutative Hopf algebra it is the coordinate ring of the affine group scheme `G = Spec H`.
This file defines the groups of points of `G` over Mathlib's `AdeleRing R K = K_∞ × 𝔸_{K,f}`,
written `𝔸_K`, over its two factors and over the completions at the finite places of `R`,

* `TauCeti.AdelicPoints R K H`, the points `G(𝔸_K) = WithConv (H →ₐ[K] 𝔸_K)`;
* `TauCeti.AdelicPoints.FiniteAdelicPoints R K H`, the points `G(𝔸_{K,f})` over the finite
  adeles;
* `TauCeti.AdelicPoints.InfinitePoints K H`, the points `G(K_∞)` over the infinite adeles;
* `TauCeti.AdelicPoints.LocalPoints R K H v`, the points `G(K_v)` over the completion at a finite
  place `v`,
* `TauCeti.AdelicPoints.InfiniteLocalPoints K H w`, the points over the completion at an
  infinite place `w`,

each with the convolution product and Tau Ceti's point topology, the coarsest topology making
every evaluation `x ↦ x h` continuous. For a Hopf algebra `H` these are topological groups
(`TauCeti.PointTopology.isTopologicalGroup`). The point topology on `G(𝔸_K)` is in general not
the subspace topology of `𝔸_K` under a chosen coordinate: for the multiplicative group it is the
topology of the ideles, not that of `𝔸_K`.

When `K` is a number field and `R = 𝓞 K`, `AdeleRing R K` is the adele ring of `K` and these are
the adelic points of `G` in the usual sense. For other `R` it is not the adele ring of `K`: for a
function field `K` the factor `K_∞` is trivial, and for `R = ℤ[1/2]` the places over `2` are
missing.

The rational diagonals and the projections are changes of coefficients `AlgHom.mapValue` along
algebra maps of the coefficient rings:

* the rational diagonals `G(K) → G(𝔸_K)`, `G(K) → G(𝔸_{K,f})` and `G(K) → G(K_∞)` along the
  diagonal embeddings of `K`;
* the projections `G(𝔸_K) → G(𝔸_{K,f})` and `G(𝔸_K) → G(K_∞)` to the finite and infinite
  components;
* the projections `p_v : G(𝔸_K) → G(K_v)` to the points over the completion at a finite place
  `v`, and `p_w : G(𝔸_K) → G(K_w)` at an infinite place `w`.

Precomposition via `BialgHom.mapDomain` commutes with the rational diagonals by
`TauCeti.AdelicPoints.mapDomain_diagonal` and `TauCeti.AdelicPoints.mapDomain_finiteDiagonal`.

The projections are continuous, and each of them carries the rational diagonal to the
corresponding rational diagonal; in particular `p_v` sends a rational point to its image in
`G(K_v)`. Finally, the splitting `𝔸_K = K_∞ × 𝔸_{K,f}` gives an isomorphism of topological groups
`G(𝔸_K) ≃ G(K_∞) × G(𝔸_{K,f})`, and through it the embedding `finiteEmbed : G(𝔸_{K,f}) → G(𝔸_K)`,
`x ↦ (1, x)`, of a finite adelic point as the adelic point with trivial infinite component.
This is an embedding of groups of points: it is not induced by a ring map `𝔸_{K,f} → 𝔸_K`, and
its infinite coordinate is the identity point, not zero.

## Main declarations

* `TauCeti.AdelicPoints`, `TauCeti.AdelicPoints.FiniteAdelicPoints`,
  `TauCeti.AdelicPoints.InfinitePoints`, `TauCeti.AdelicPoints.LocalPoints`,
  `TauCeti.AdelicPoints.InfiniteLocalPoints`.
* `TauCeti.AdelicPoints.diagonal`, `TauCeti.AdelicPoints.finiteDiagonal`,
  `TauCeti.AdelicPoints.infiniteDiagonal`: the rational diagonals.
* `TauCeti.AdelicPoints.rationalToReal`: the map `G(K) → G(ℝ)`, for a field `K` embedded in `ℝ`;
  it is injective (`TauCeti.AdelicPoints.rationalToReal_injective`).
* `TauCeti.AdelicPoints.diagonal_injective`: for a number field the rational diagonal into the
  adelic points is injective.
* `TauCeti.AdelicPoints.finiteDiagonal_injective`: when `R` is not a field the rational diagonal
  into the finite adelic points is injective.
* `TauCeti.AdelicPoints.ClassSet U`: the class set `G(K)\G(𝔸_{K,f})/U`, for a Hopf algebra `H`.
* `TauCeti.AdelicPoints.finiteProjection`, `TauCeti.AdelicPoints.infiniteProjection`: the finite
  and infinite components.
* `TauCeti.AdelicPoints.localProjection`, `TauCeti.AdelicPoints.infinitePlaceProjection`: the
  components at a finite and at an infinite place, factoring through
  `TauCeti.AdelicPoints.finiteLocalProjection` and `TauCeti.AdelicPoints.infiniteLocalProjection`.
* `TauCeti.AdelicPoints.exists_finiteLocalProjection_eq_and_forall_ne`: the component of a finite
  adelic point at one finite place can be replaced by any point of `G(K_v)`.
* `TauCeti.AdelicPoints.finiteLocalEmbed`: the embedding `G(K_v) → G(𝔸_{K,f})` at a finite place,
  with `TauCeti.AdelicPoints.finiteLocalEmbed_eq_iff`.
* `TauCeti.AdelicPoints.localProjection_diagonal`,
  `TauCeti.AdelicPoints.infinitePlaceProjection_diagonal`: the local components of a rational point
  are its images in the local points.
* `TauCeti.AdelicPoints.prodContinuousMulEquiv`: `G(𝔸_K) ≃ₜ* G(K_∞) × G(𝔸_{K,f})`, with
  `TauCeti.AdelicPoints.prodContinuousMulEquiv_finiteEmbed`.
* `TauCeti.AdelicPoints.infinitePlacesFiniteContinuousMulEquiv` splits the infinite factor
  into local components. The diagonal uses the same rational point in every component.
* `TauCeti.AdelicPoints.finiteEmbed`, with `TauCeti.AdelicPoints.finiteProjection_finiteEmbed`
  and `TauCeti.AdelicPoints.infiniteProjection_finiteEmbed`.
* `TauCeti.AdelicPoints.infiniteEmbed`, the embedding `G(K_∞) → G(𝔸_K)`, with
  `TauCeti.AdelicPoints.infiniteEmbed_mul_finiteEmbed_projection`: an adelic point is the product
  of its infinite and finite components.
* `TauCeti.AdelicPoints.ext_iff_projection`: an adelic point is determined by its infinite and
  finite components.
* `TauCeti.AdelicPoints.exists_finiteEmbed_eq_iff`, `TauCeti.AdelicPoints.mrange_finiteEmbed`,
  `TauCeti.AdelicPoints.isEmbedding_finiteEmbed`: `finiteEmbed` is a topological embedding onto
  the adelic points with trivial infinite component. Likewise
  `TauCeti.AdelicPoints.exists_infiniteEmbed_eq_iff`, `TauCeti.AdelicPoints.mrange_infiniteEmbed`,
  `TauCeti.AdelicPoints.isEmbedding_infiniteEmbed`: `infiniteEmbed` is a topological embedding onto
  the adelic points with trivial finite component.
* `TauCeti.AdelicPoints.infinitePlacesEmbed`, with
  `TauCeti.AdelicPoints.exists_infinitePlacesEmbed_eq_iff`,
  `TauCeti.AdelicPoints.mrange_infinitePlacesEmbed` and
  `TauCeti.AdelicPoints.isEmbedding_infinitePlacesEmbed`: the topological embedding of `∏_w G(K_w)`
  onto the adelic points with trivial finite component.
* `TauCeti.AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv`: the finite adelic points
  of `G` do not change when `R` is replaced by an integral extension with the same fraction field,
  for example `ℤ` by `𝓞 ℚ`. The isomorphism preserves the rational diagonal by
  `TauCeti.AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal`.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2, and §3.
* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §2, p. 11.
-/

public section

open IsDedekindDomain NumberField WithConv

namespace TauCeti

variable (R K H : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [Bialgebra K H]

/-- The points `G(𝔸_K) = WithConv (H →ₐ[K] 𝔸_K)` of `G = Spec H` over Mathlib's
`𝔸_K = AdeleRing R K`. They are the adelic points of `G` when `K` is a number field and `R = 𝓞 K`;
for other `R`, `AdeleRing R K` is not the adele ring of `K`. They carry the convolution product and
the point topology; for a Hopf algebra `H` they form a topological group. -/
abbrev AdelicPoints := WithConv (H →ₐ[K] AdeleRing R K)

namespace AdelicPoints

/-- The points `G(𝔸_{K,f}) = WithConv (H →ₐ[K] 𝔸_{K,f})` of `G = Spec H` over the finite adele
ring `𝔸_{K,f} = FiniteAdeleRing R K`, the restricted product over the height-one primes of `R`,
with the convolution product and the point topology. They are the finite adelic points of `G` when
`K` is a number field and `R = 𝓞 K`. -/
abbrev FiniteAdelicPoints := WithConv (H →ₐ[K] FiniteAdeleRing R K)

/-- The infinite points `G(K_∞) = WithConv (H →ₐ[K] K_∞)` of `G = Spec H`, over the infinite
adele ring `K_∞ = ∏_{w | ∞} K_w`, with the convolution product and the point topology. -/
abbrev InfinitePoints := WithConv (H →ₐ[K] InfiniteAdeleRing K)

/-- The local points `G(K_v) = WithConv (H →ₐ[K] K_v)` of `G = Spec H` at the finite place `v`,
over the completion `K_v` of `K` at `v`, with the convolution product and the point topology. -/
abbrev LocalPoints (v : HeightOneSpectrum R) := WithConv (H →ₐ[K] v.adicCompletion K)

/-- Points over the completion at the infinite place `w`. -/
abbrev InfiniteLocalPoints (w : InfinitePlace K) := WithConv (H →ₐ[K] w.Completion)

open TauCeti.PointTopology

/-! ### Rational diagonals -/

/-- The rational diagonal `G(K) → G(𝔸_K)`: a rational point composed with the diagonal embedding
`K → 𝔸_K`. -/
noncomputable def diagonal : WithConv (H →ₐ[K] K) →* AdelicPoints R K H :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- The rational diagonal `G(K) → G(𝔸_{K,f})` into the finite adelic points. -/
noncomputable def finiteDiagonal : WithConv (H →ₐ[K] K) →* FiniteAdelicPoints R K H :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- The rational diagonal `G(K) → G(K_∞)` into the infinite points. -/
noncomputable def infiniteDiagonal : WithConv (H →ₐ[K] K) →* InfinitePoints K H :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- The inclusion `G(K) → G(ℝ)` of the rational points of `G = Spec H` over a field `K` embedded
in `ℝ`. -/
noncomputable def rationalToReal [Algebra K ℝ] : WithConv (H →ₐ[K] K) →* WithConv (H →ₐ[K] ℝ) :=
  AlgHom.mapValue (Algebra.ofId K ℝ)

/-- The rational diagonal is change of coefficients along the diagonal embedding `K → 𝔸_K`. -/
theorem diagonal_def : diagonal R K H = AlgHom.mapValue (Algebra.ofId K (AdeleRing R K)) := (rfl)

/-- The finite rational diagonal is change of coefficients along `K → 𝔸_{K,f}`. -/
theorem finiteDiagonal_def :
    finiteDiagonal R K H = AlgHom.mapValue (Algebra.ofId K (FiniteAdeleRing R K)) := (rfl)

/-- The infinite rational diagonal is change of coefficients along `K → K_∞`. -/
theorem infiniteDiagonal_def :
    infiniteDiagonal K H = AlgHom.mapValue (Algebra.ofId K (InfiniteAdeleRing K)) := (rfl)

/-- The inclusion of the rational points in the real points is change of coefficients along
`K → ℝ`. -/
theorem rationalToReal_def [Algebra K ℝ] :
    rationalToReal K H = AlgHom.mapValue (Algebra.ofId K ℝ) := (rfl)

variable {R K H}

/-- The rational diagonal is post-composition with the structure map `K → 𝔸_K`. -/
theorem diagonal_eq_mapValue :
    diagonal R K H = AlgHom.mapValue (Algebra.ofId K (AdeleRing R K)) :=
  (rfl)

@[simp]
theorem diagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    diagonal R K H g h = algebraMap K (AdeleRing R K) (g h) := by
  simp [diagonal]

@[simp]
theorem finiteDiagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    finiteDiagonal R K H g h = algebraMap K (FiniteAdeleRing R K) (g h) := by
  simp [finiteDiagonal]

@[simp]
theorem infiniteDiagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    infiniteDiagonal K H g h = algebraMap K (InfiniteAdeleRing K) (g h) := by
  simp [infiniteDiagonal]

@[simp]
theorem rationalToReal_apply_apply [Algebra K ℝ] (g : WithConv (H →ₐ[K] K)) (h : H) :
    rationalToReal K H g h = algebraMap K ℝ (g h) := by
  simp [rationalToReal]

/-- For a number field `K`, the rational diagonal `G(K) → G(𝔸_K)` is injective, since `K` embeds
in `𝔸_K`. -/
theorem diagonal_injective [NumberField K] : Function.Injective (diagonal R K H) :=
  AlgHom.mapValue_injective (AdeleRing.algebraMap_injective R K)

/-- When `R` is not a field, the rational diagonal `G(K) → G(𝔸_{K,f})` is injective, since `K`
then embeds in `𝔸_{K,f}`. -/
theorem finiteDiagonal_injective (hR : ¬IsField R) : Function.Injective (finiteDiagonal R K H) :=
  AlgHom.mapValue_injective (FiniteAdeleRing.algebraMap_injective K hR)

/-- For a field `K` embedded in `ℝ`, the map `G(K) → G(ℝ)` is injective. -/
theorem rationalToReal_injective [Algebra K ℝ] : Function.Injective (rationalToReal K H) :=
  AlgHom.mapValue_injective (algebraMap K ℝ).injective

variable (R) {H': Type*} [Semiring H'] [Bialgebra K H'] in
/-- Precomposition by the bialgebra homomorphism `φ` commutes with the rational diagonal
`G(K) → G(𝔸_K)`. -/
theorem mapDomain_diagonal (φ : H →ₐc[K] H') (g : WithConv (H' →ₐ[K] K)) :
    BialgHom.mapDomain φ (diagonal R K H' g) = diagonal R K H (BialgHom.mapDomain φ g) :=
  BialgHom.mapDomain_mapValue_apply φ (Algebra.ofId K (AdeleRing R K)) g

variable (R) {H': Type*} [Semiring H'] [Bialgebra K H'] in
/-- Precomposition by the bialgebra homomorphism `φ` commutes with the rational diagonal
`G(K) → G(𝔸_{K,f})`. -/
theorem mapDomain_finiteDiagonal (φ : H →ₐc[K] H') (g : WithConv (H' →ₐ[K] K)) :
    BialgHom.mapDomain φ (finiteDiagonal R K H' g) =
      finiteDiagonal R K H (BialgHom.mapDomain φ g) :=
  BialgHom.mapDomain_mapValue_apply φ (Algebra.ofId K (FiniteAdeleRing R K)) g

variable (R) in
/-- A homomorphism of affine groups carries rational points to rational points, inside the finite
adelic points. -/
theorem range_finiteDiagonal_le_comap_mapDomain {H H' : Type*} [Semiring H] [HopfAlgebra K H]
    [Semiring H'] [HopfAlgebra K H'] (φ : H →ₐc[K] H') :
    (finiteDiagonal R K H').range ≤ (finiteDiagonal R K H).range.comap (BialgHom.mapDomain φ) := by
  rintro _ ⟨g, rfl⟩
  exact ⟨BialgHom.mapDomain φ g, (mapDomain_finiteDiagonal R φ g).symm⟩

/-! ### The class set -/

/-- **The class set** `G(K)\G(𝔸_{K,f})/U` of a subgroup `U` of the finite adelic points of
`G = Spec H`: the double quotient by the rational points `G(K)` on the left, through the finite
diagonal, and by `U` on the right, with the quotient topology. -/
abbrev ClassSet {H : Type*} [Semiring H] [HopfAlgebra K H]
    (U : Subgroup (FiniteAdelicPoints R K H)) : Type _ :=
  DoubleCoset.Quotient ((finiteDiagonal R K H).range : Set (FiniteAdelicPoints R K H)) U

/-! ### Finite and infinite components -/

variable (R K H)

/-- The finite component `G(𝔸_K) → G(𝔸_{K,f})`, along the projection `𝔸_K → 𝔸_{K,f}`. -/
noncomputable def finiteProjection : AdelicPoints R K H →* FiniteAdelicPoints R K H :=
  AlgHom.mapValue (AlgHom.snd K _ _)

/-- The infinite component `G(𝔸_K) → G(K_∞)`, along the projection `𝔸_K → K_∞`. -/
noncomputable def infiniteProjection : AdelicPoints R K H →* InfinitePoints K H :=
  AlgHom.mapValue (AlgHom.fst K _ _)

/-- The finite component projection is change of coefficients along `𝔸_K → 𝔸_{K,f}`. -/
theorem finiteProjection_def :
    finiteProjection R K H =
      AlgHom.mapValue (AlgHom.snd K (InfiniteAdeleRing K) (FiniteAdeleRing R K)) := (rfl)

/-- The infinite component projection is change of coefficients along `𝔸_K → K_∞`. -/
theorem infiniteProjection_def :
    infiniteProjection R K H =
      AlgHom.mapValue (AlgHom.fst K (InfiniteAdeleRing K) (FiniteAdeleRing R K)) := (rfl)

variable {R K H}

@[simp]
theorem finiteProjection_apply_apply (x : AdelicPoints R K H) (h : H) :
    finiteProjection R K H x h = (x h).2 := by
  -- `AdeleRing R K` is a type synonym of the product, so `simp` does not see `AlgHom.snd_apply`
  simp only [finiteProjection, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  exact AlgHom.snd_apply (R := K) (A := InfiniteAdeleRing K) (B := FiniteAdeleRing R K) _

@[simp]
theorem infiniteProjection_apply_apply (x : AdelicPoints R K H) (h : H) :
    infiniteProjection R K H x h = (x h).1 := by
  -- `AdeleRing R K` is a type synonym of the product, so `simp` does not see `AlgHom.fst_apply`
  simp only [infiniteProjection, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  exact AlgHom.fst_apply (R := K) (A := InfiniteAdeleRing K) (B := FiniteAdeleRing R K) _

@[fun_prop]
theorem continuous_finiteProjection : Continuous (finiteProjection R K H) :=
  AlgHom.continuous_mapValue continuous_snd

@[fun_prop]
theorem continuous_infiniteProjection : Continuous (infiniteProjection R K H) :=
  AlgHom.continuous_mapValue continuous_fst

/-- The finite component of the diagonal image of a rational point is its finite diagonal image. -/
@[simp]
theorem finiteProjection_diagonal (g : WithConv (H →ₐ[K] K)) :
    finiteProjection R K H (diagonal R K H g) = finiteDiagonal R K H g :=
  AlgHom.mapValue_mapValue_ofId _ g

/-- The infinite component of the diagonal image of a rational point is its infinite diagonal
image. -/
@[simp]
theorem infiniteProjection_diagonal (g : WithConv (H →ₐ[K] K)) :
    infiniteProjection R K H (diagonal R K H g) = infiniteDiagonal K H g :=
  AlgHom.mapValue_mapValue_ofId _ g

/-! ### Components at a single place -/

variable (R K H)

/-- The component `G(𝔸_{K,f}) → G(K_v)` of a finite adelic point at the finite place `v`, along the
projection `𝔸_{K,f} → K_v` onto the completion at `v`. -/
noncomputable def finiteLocalProjection (v : HeightOneSpectrum R) :
    FiniteAdelicPoints R K H →* LocalPoints R K H v :=
  AlgHom.mapValue (FiniteAdeleRing.proj K v).toAlgHom

/-- The component `p_v : G(𝔸_K) → G(K_v)` of an adelic point at the finite place `v`: the finite
component followed by `TauCeti.AdelicPoints.finiteLocalProjection`. -/
noncomputable def localProjection (v : HeightOneSpectrum R) :
    AdelicPoints R K H →* LocalPoints R K H v :=
  (finiteLocalProjection R K H v).comp (finiteProjection R K H)

/-- The component `G(K_∞) → G(K_w)` of an infinite point at the infinite place `w`, along the
projection `K_∞ → K_w` onto the completion at `w`. -/
noncomputable def infiniteLocalProjection (w : InfinitePlace K) :
    InfinitePoints K H →* InfiniteLocalPoints K H w :=
  AlgHom.mapValue (Pi.evalAlgHom K _ w)

/-- The component `p_w : G(𝔸_K) → G(K_w)` of an adelic point at the infinite place `w`: the
infinite component followed by `TauCeti.AdelicPoints.infiniteLocalProjection`. -/
noncomputable def infinitePlaceProjection (w : InfinitePlace K) :
    AdelicPoints R K H →* InfiniteLocalPoints K H w :=
  (infiniteLocalProjection K H w).comp (infiniteProjection R K H)

/-- The finite local projection is change of coefficients along `𝔸_{K,f} → K_v`. -/
theorem finiteLocalProjection_def (v : HeightOneSpectrum R) :
    finiteLocalProjection R K H v = AlgHom.mapValue (FiniteAdeleRing.proj K v).toAlgHom := (rfl)

/-- The infinite local projection is change of coefficients along `K_∞ → K_w`. -/
theorem infiniteLocalProjection_def (w : InfinitePlace K) :
    infiniteLocalProjection K H w =
      AlgHom.mapValue (Pi.evalAlgHom K (fun u : InfinitePlace K ↦ u.Completion) w) := (rfl)

variable {R K H}

@[simp]
theorem finiteLocalProjection_apply_apply (v : HeightOneSpectrum R) (x : FiniteAdelicPoints R K H)
    (h : H) : finiteLocalProjection R K H v x h = x h v := by
  simp [finiteLocalProjection, FiniteAdeleRing.proj_apply]

theorem localProjection_apply (v : HeightOneSpectrum R) (x : AdelicPoints R K H) :
    localProjection R K H v x = finiteLocalProjection R K H v (finiteProjection R K H x) :=
  (rfl)

@[simp]
theorem localProjection_apply_apply (v : HeightOneSpectrum R) (x : AdelicPoints R K H) (h : H) :
    localProjection R K H v x h = (x h).2 v := by
  simp [localProjection_apply]

@[simp]
theorem infiniteLocalProjection_apply_apply (w : InfinitePlace K) (x : InfinitePoints K H)
    (h : H) : infiniteLocalProjection K H w x h = x h w := by
  -- `InfiniteAdeleRing K` is a type synonym of the product of the completions, so `simp` does not
  -- see `Pi.evalAlgHom_apply`
  simp only [infiniteLocalProjection, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  exact Pi.evalAlgHom_apply ..

theorem infinitePlaceProjection_apply (w : InfinitePlace K) (x : AdelicPoints R K H) :
    infinitePlaceProjection R K H w x =
      infiniteLocalProjection K H w (infiniteProjection R K H x) :=
  (rfl)

@[simp]
theorem infinitePlaceProjection_apply_apply (w : InfinitePlace K) (x : AdelicPoints R K H)
    (h : H) : infinitePlaceProjection R K H w x h = (x h).1 w := by
  simp [infinitePlaceProjection_apply]

@[fun_prop]
theorem continuous_finiteLocalProjection (v : HeightOneSpectrum R) :
    Continuous (finiteLocalProjection R K H v) :=
  AlgHom.continuous_mapValue (FiniteAdeleRing.proj K v).cont

/-- The component `p_v` at a finite place is continuous. -/
@[fun_prop]
theorem continuous_localProjection (v : HeightOneSpectrum R) :
    Continuous (localProjection R K H v) :=
  (continuous_finiteLocalProjection v).comp continuous_finiteProjection

@[fun_prop]
theorem continuous_infiniteLocalProjection (w : InfinitePlace K) :
    Continuous (infiniteLocalProjection K H w) :=
  AlgHom.continuous_mapValue (continuous_apply w)

/-- The component `p_w` at an infinite place is continuous. -/
@[fun_prop]
theorem continuous_infinitePlaceProjection (w : InfinitePlace K) :
    Continuous (infinitePlaceProjection R K H w) :=
  (continuous_infiniteLocalProjection w).comp continuous_infiniteProjection

/-- The component at a finite place `v` of the finite diagonal image of a rational point is its
image in `G(K_v)`. -/
@[simp]
theorem finiteLocalProjection_finiteDiagonal (v : HeightOneSpectrum R)
    (g : WithConv (H →ₐ[K] K)) :
    finiteLocalProjection R K H v (finiteDiagonal R K H g) =
      (AlgHom.mapValue (Algebra.ofId K (v.adicCompletion K)) g : LocalPoints R K H v) :=
  AlgHom.mapValue_mapValue_ofId _ g

/-- The component `p_v` at a finite place `v` of the diagonal image of a rational point is its
image in `G(K_v)`. -/
@[simp]
theorem localProjection_diagonal (v : HeightOneSpectrum R) (g : WithConv (H →ₐ[K] K)) :
    localProjection R K H v (diagonal R K H g) =
      (AlgHom.mapValue (Algebra.ofId K (v.adicCompletion K)) g : LocalPoints R K H v) := by
  rw [localProjection_apply, finiteProjection_diagonal, finiteLocalProjection_finiteDiagonal]

/-- **The component of a finite adelic point at one place can be replaced.** For a finite adelic
point `y` and a point `g` of `G(K_v)` there is a finite adelic point whose component at `v` is `g`
and whose components at all other finite places are those of `y`. -/
theorem exists_finiteLocalProjection_eq_and_forall_ne (y : FiniteAdelicPoints R K H)
    (v : HeightOneSpectrum R) (g : LocalPoints R K H v) :
    ∃ x : FiniteAdelicPoints R K H, finiteLocalProjection R K H v x = g ∧
      ∀ w ≠ v, finiteLocalProjection R K H w x = finiteLocalProjection R K H w y := by
  -- With `e` the idempotent of `𝔸_{K,f}` at `v`, the point sends `h` to `e (g h) + (1 - e) (y h)`.
  let a : H →ₗ[K] FiniteAdeleRing R K :=
    (FiniteAdeleRing.single K v).toLinearMap ∘ₗ g.ofConv.toLinearMap +
      LinearMap.mulRight K (1 - FiniteAdeleRing.single K v 1) ∘ₗ y.ofConv.toLinearMap
  have hv (h : H) : a h v = g h := by simp [a]
  have hw (w) (hw : w ≠ v) (h : H) : a h w = y h w := by simp [a, hw]
  let f : H →ₐ[K] FiniteAdeleRing R K := .ofLinearMap a
    (FiniteAdeleRing.ext K fun w ↦ by obtain rfl | h := eq_or_ne w v <;> simp [*])
    fun x y ↦ FiniteAdeleRing.ext K fun w ↦ by obtain rfl | h := eq_or_ne w v <;> simp [*]
  exact ⟨toConv f, WithConv.ext <| AlgHom.ext fun h ↦ by simpa [f] using hv h,
    fun w h ↦ WithConv.ext <| AlgHom.ext fun x ↦ by simpa [f] using hw w h x⟩

/-- A finite adelic point is determined by its components at the finite places. -/
theorem ext_finiteLocalProjection {x y : FiniteAdelicPoints R K H}
    (h : ∀ v, finiteLocalProjection R K H v x = finiteLocalProjection R K H v y) : x = y :=
  WithConv.ext <| AlgHom.ext fun a ↦ FiniteAdeleRing.ext K fun v ↦ by
    simpa only [finiteLocalProjection_apply_apply] using
      DFunLike.congr_fun (congrArg WithConv.ofConv (h v)) a

variable (R K H) in
/-- **The embedding `G(K_v) → G(𝔸_{K,f})`**: the finite adelic point with component `g` at the
finite place `v` and trivial components at all other finite places. -/
noncomputable def finiteLocalEmbed (v : HeightOneSpectrum R) :
    LocalPoints R K H v →* FiniteAdelicPoints R K H :=
  have h := exists_finiteLocalProjection_eq_and_forall_ne (1 : FiniteAdelicPoints R K H) v
  have key (g : LocalPoints R K H v) {x} (hx : finiteLocalProjection R K H v x = g)
      (hx' : ∀ w ≠ v, finiteLocalProjection R K H w x = 1) : (h g).choose = x :=
    ext_finiteLocalProjection fun w ↦ by
      obtain rfl | hw := eq_or_ne w v
      · rw [(h g).choose_spec.1, hx]
      · rw [(h g).choose_spec.2 w hw, hx' w hw, map_one]
  { toFun g := (h g).choose
    map_one' := key 1 (map_one _) fun _ _ ↦ map_one _
    map_mul' g g' := key _ (by rw [map_mul, (h g).choose_spec.1, (h g').choose_spec.1])
      fun w hw ↦ by rw [map_mul, (h g).choose_spec.2 w hw, (h g').choose_spec.2 w hw]; simp }

/-- The component at `v` of the finite adelic point of `g ∈ G(K_v)` is `g`. -/
@[simp]
theorem finiteLocalProjection_finiteLocalEmbed (v : HeightOneSpectrum R)
    (g : LocalPoints R K H v) :
    finiteLocalProjection R K H v (finiteLocalEmbed R K H v g) = g :=
  (exists_finiteLocalProjection_eq_and_forall_ne (1 : FiniteAdelicPoints R K H) v g).choose_spec.1

/-- The component at `w ≠ v` of the finite adelic point of `g ∈ G(K_v)` is trivial. -/
theorem finiteLocalProjection_finiteLocalEmbed_of_ne {v w : HeightOneSpectrum R} (hw : w ≠ v)
    (g : LocalPoints R K H v) :
    finiteLocalProjection R K H w (finiteLocalEmbed R K H v g) = 1 :=
  ((exists_finiteLocalProjection_eq_and_forall_ne (1 : FiniteAdelicPoints R K H) v
    g).choose_spec.2 w hw).trans (map_one _)

/-- A finite adelic point is the image of `g ∈ G(K_v)` exactly when its component at `v` is `g` and
its other components are trivial. -/
theorem finiteLocalEmbed_eq_iff {v : HeightOneSpectrum R} {g : LocalPoints R K H v}
    {x : FiniteAdelicPoints R K H} : finiteLocalEmbed R K H v g = x ↔
      finiteLocalProjection R K H v x = g ∧ ∀ w ≠ v, finiteLocalProjection R K H w x = 1 := by
  refine ⟨?_, fun ⟨h, h'⟩ ↦ ext_finiteLocalProjection fun w ↦ ?_⟩
  · rintro rfl
    exact ⟨by simp, fun w hw ↦ finiteLocalProjection_finiteLocalEmbed_of_ne hw g⟩
  · obtain rfl | hw := eq_or_ne w v
    · rw [finiteLocalProjection_finiteLocalEmbed, h]
    · rw [finiteLocalProjection_finiteLocalEmbed_of_ne hw, h' w hw]

theorem finiteLocalEmbed_injective (v : HeightOneSpectrum R) :
    Function.Injective (finiteLocalEmbed R K H v) :=
  Function.LeftInverse.injective (finiteLocalProjection_finiteLocalEmbed v)

/-- The component at an infinite place `w` of the infinite diagonal image of a rational point
is its image in `G(K_w)`. -/
@[simp]
theorem infiniteLocalProjection_infiniteDiagonal (w : InfinitePlace K)
    (g : WithConv (H →ₐ[K] K)) :
    infiniteLocalProjection K H w (infiniteDiagonal K H g) =
      AlgHom.mapValue (Algebra.ofId K w.Completion) g :=
  AlgHom.mapValue_mapValue_ofId _ g

/-- The component `p_w` at an infinite place `w` of the diagonal image of a rational point is its
image in `G(K_w)`. -/
@[simp]
theorem infinitePlaceProjection_diagonal (w : InfinitePlace K) (g : WithConv (H →ₐ[K] K)) :
    infinitePlaceProjection R K H w (diagonal R K H g) =
      AlgHom.mapValue (Algebra.ofId K w.Completion) g := by
  rw [infinitePlaceProjection_apply, infiniteProjection_diagonal,
    infiniteLocalProjection_infiniteDiagonal]

/-! ### The infinite and finite splitting -/

variable (R K H)

/-- The splitting `𝔸_K = K_∞ × 𝔸_{K,f}` as an isomorphism of topological groups of points
`G(𝔸_K) ≃ G(K_∞) × G(𝔸_{K,f})`, sending an adelic point to its infinite and finite
components. -/
noncomputable def prodContinuousMulEquiv :
    AdelicPoints R K H ≃ₜ* InfinitePoints K H × FiniteAdelicPoints R K H :=
  PointTopology.prodContinuousMulEquiv K H (InfiniteAdeleRing K) (FiniteAdeleRing R K)

variable {R K H}

@[simp]
theorem prodContinuousMulEquiv_apply (x : AdelicPoints R K H) :
    prodContinuousMulEquiv R K H x = (infiniteProjection R K H x, finiteProjection R K H x) := by
  rw [prodContinuousMulEquiv, PointTopology.prodContinuousMulEquiv_apply, infiniteProjection,
    finiteProjection]

/-- The adelic point with infinite component `y` and finite component `x` takes the value
`(y h, x h)` at `h`. -/
@[simp]
theorem prodContinuousMulEquiv_symm_apply_apply
    (p : InfinitePoints K H × FiniteAdelicPoints R K H) (h : H) :
    (prodContinuousMulEquiv R K H).symm p h = (p.1 h, p.2 h) := by
  rw [prodContinuousMulEquiv, PointTopology.prodContinuousMulEquiv_symm_apply_apply]

variable (R K H)

/-- Split off the coordinates at infinity, keeping the finite component adelic. -/
noncomputable def infinitePlacesFiniteContinuousMulEquiv :
    AdelicPoints R K H ≃ₜ* (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H :=
  piProdContinuousMulEquiv K H (fun w : InfinitePlace K ↦ w.Completion) (FiniteAdeleRing R K)

variable {R K H}

@[simp]
theorem infinitePlacesFiniteContinuousMulEquiv_apply_fst (x : AdelicPoints R K H)
    (w : InfinitePlace K) :
    (infinitePlacesFiniteContinuousMulEquiv R K H x).1 w = infinitePlaceProjection R K H w x := by
  apply WithConv.ext
  apply AlgHom.ext
  intro h
  rw [infinitePlacesFiniteContinuousMulEquiv, piProdContinuousMulEquiv_apply_fst,
    infinitePlaceProjection_apply_apply]

@[simp]
theorem infinitePlacesFiniteContinuousMulEquiv_apply_snd (x : AdelicPoints R K H) :
    (infinitePlacesFiniteContinuousMulEquiv R K H x).2 = finiteProjection R K H x := by
  apply WithConv.ext
  apply AlgHom.ext
  intro h
  rw [infinitePlacesFiniteContinuousMulEquiv, piProdContinuousMulEquiv_apply_snd,
    finiteProjection_apply_apply]

@[simp]
theorem infinitePlaceProjection_infinitePlacesFiniteContinuousMulEquiv_symm
    (g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H) (w : InfinitePlace K) :
    infinitePlaceProjection R K H w ((infinitePlacesFiniteContinuousMulEquiv R K H).symm g) =
      g.1 w := by
  rw [← infinitePlacesFiniteContinuousMulEquiv_apply_fst, ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem finiteProjection_infinitePlacesFiniteContinuousMulEquiv_symm
    (g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H) :
    finiteProjection R K H ((infinitePlacesFiniteContinuousMulEquiv R K H).symm g) = g.2 := by
  rw [← infinitePlacesFiniteContinuousMulEquiv_apply_snd, ContinuousMulEquiv.apply_symm_apply]

/-- A rational point gives its local images at infinity and its finite diagonal. -/
@[simp]
theorem infinitePlacesFiniteContinuousMulEquiv_diagonal (x : WithConv (H →ₐ[K] K)) :
    infinitePlacesFiniteContinuousMulEquiv R K H (diagonal R K H x) =
      ((fun w : InfinitePlace K ↦ AlgHom.mapValue (Algebra.ofId K w.Completion) x),
        finiteDiagonal R K H x) := by
  apply Prod.ext
  · funext w
    simp
  · simp

/-- The projection of the adelic points onto the finite adelic points is an open quotient map. -/
theorem isOpenQuotientMap_finiteProjection : IsOpenQuotientMap (finiteProjection R K H) := by
  have h : ⇑(finiteProjection R K H) = Prod.snd ∘ (prodContinuousMulEquiv R K H).toHomeomorph :=
    funext fun x ↦ (congrArg Prod.snd (prodContinuousMulEquiv_apply x)).symm
  rw [h]
  exact isOpenQuotientMap_snd.comp (Homeomorph.isOpenQuotientMap _)

/-- The projection of the adelic points onto the infinite points is an open quotient map. -/
theorem isOpenQuotientMap_infiniteProjection : IsOpenQuotientMap (infiniteProjection R K H) := by
  have h : ⇑(infiniteProjection R K H) = Prod.fst ∘ (prodContinuousMulEquiv R K H).toHomeomorph :=
    funext fun x ↦ (congrArg Prod.fst (prodContinuousMulEquiv_apply x)).symm
  rw [h]
  exact isOpenQuotientMap_fst.comp (Homeomorph.isOpenQuotientMap _)

variable (R K H)

/-- The embedding `G(𝔸_{K,f}) → G(𝔸_K)`, `x ↦ (1, x)`, of a finite adelic point as the adelic point
with finite component `x` and trivial infinite component, through the splitting
`TauCeti.AdelicPoints.prodContinuousMulEquiv`. -/
noncomputable def finiteEmbed : FiniteAdelicPoints R K H →* AdelicPoints R K H :=
  (prodContinuousMulEquiv R K H).symm.toMonoidHom.comp (MonoidHom.inr _ _)

variable {R K H}

theorem finiteEmbed_apply (x : FiniteAdelicPoints R K H) :
    finiteEmbed R K H x = (prodContinuousMulEquiv R K H).symm (1, x) :=
  (rfl)

@[simp]
theorem finiteEmbed_apply_apply (x : FiniteAdelicPoints R K H) (h : H) :
    finiteEmbed R K H x h = (algebraMap K (InfiniteAdeleRing K) (Coalgebra.counit h), x h) := by
  rw [finiteEmbed_apply, prodContinuousMulEquiv_symm_apply_apply, AlgHom.convOne_apply]

/-- The splitting sends `finiteEmbed x` to `(1, x)`. -/
theorem prodContinuousMulEquiv_finiteEmbed (x : FiniteAdelicPoints R K H) :
    prodContinuousMulEquiv R K H (finiteEmbed R K H x) = (1, x) :=
  (prodContinuousMulEquiv R K H).apply_symm_apply (1, x)

/-- The finite component of `finiteEmbed x` is `x`. -/
@[simp]
theorem finiteProjection_finiteEmbed (x : FiniteAdelicPoints R K H) :
    finiteProjection R K H (finiteEmbed R K H x) = x :=
  congr_arg Prod.snd ((prodContinuousMulEquiv_apply _).symm.trans
    (prodContinuousMulEquiv_finiteEmbed x))

/-- The infinite component of `finiteEmbed x` is the identity point. -/
@[simp]
theorem infiniteProjection_finiteEmbed (x : FiniteAdelicPoints R K H) :
    infiniteProjection R K H (finiteEmbed R K H x) = 1 :=
  congr_arg Prod.fst ((prodContinuousMulEquiv_apply _).symm.trans
    (prodContinuousMulEquiv_finiteEmbed x))

/-- The embedding of finite adelic points into adelic points is continuous. -/
@[fun_prop]
theorem continuous_finiteEmbed : Continuous (finiteEmbed R K H) :=
  (prodContinuousMulEquiv R K H).symm.continuous.comp (continuous_const.prodMk continuous_id)

/-- An adelic point is determined by its infinite and finite components. -/
theorem ext_iff_projection {x y : AdelicPoints R K H} :
    x = y ↔ infiniteProjection R K H x = infiniteProjection R K H y ∧
      finiteProjection R K H x = finiteProjection R K H y := by
  rw [← (prodContinuousMulEquiv R K H).injective.eq_iff, prodContinuousMulEquiv_apply,
    prodContinuousMulEquiv_apply, Prod.ext_iff]

/-- An adelic point is determined by its infinite and finite components. -/
theorem ext_projection {x y : AdelicPoints R K H}
    (h₁ : infiniteProjection R K H x = infiniteProjection R K H y)
    (h₂ : finiteProjection R K H x = finiteProjection R K H y) : x = y :=
  ext_iff_projection.mpr ⟨h₁, h₂⟩

/-- The component of `finiteEmbed x` at a finite place `v` is the component of `x` at `v`. -/
@[simp]
theorem localProjection_finiteEmbed (v : HeightOneSpectrum R) (x : FiniteAdelicPoints R K H) :
    localProjection R K H v (finiteEmbed R K H x) = finiteLocalProjection R K H v x := by
  rw [localProjection_apply, finiteProjection_finiteEmbed]

/-- The component of `finiteEmbed x` at an infinite place `w` is the identity point. -/
@[simp]
theorem infinitePlaceProjection_finiteEmbed (w : InfinitePlace K) (x : FiniteAdelicPoints R K H) :
    infinitePlaceProjection R K H w (finiteEmbed R K H x) = 1 := by
  rw [infinitePlaceProjection_apply, infiniteProjection_finiteEmbed, map_one]

/-- `finiteEmbed` is injective: `finiteProjection` is a left inverse. -/
theorem finiteEmbed_injective : Function.Injective (finiteEmbed R K H) :=
  Function.LeftInverse.injective finiteProjection_finiteEmbed

/-- The image of `finiteEmbed` consists of the adelic points with trivial infinite component. -/
theorem mrange_finiteEmbed :
    MonoidHom.mrange (finiteEmbed R K H) = MonoidHom.mker (infiniteProjection R K H) := by
  ext y
  rw [MonoidHom.mem_mker]
  constructor
  · rintro ⟨x, rfl⟩
    exact infiniteProjection_finiteEmbed x
  · intro h
    exact ⟨finiteProjection R K H y, ext_projection (by rw [h, infiniteProjection_finiteEmbed])
      (finiteProjection_finiteEmbed _)⟩

/-- An adelic point is in the image of `finiteEmbed` exactly when its infinite component is the
identity point. As a simp lemma, it rewrites the existence of a finite adelic preimage to the
condition that the infinite component is the identity point. -/
@[simp]
theorem exists_finiteEmbed_eq_iff {y : AdelicPoints R K H} :
    (∃ x, finiteEmbed R K H x = y) ↔ infiniteProjection R K H y = 1 := by
  rw [← MonoidHom.mem_mrange, mrange_finiteEmbed, MonoidHom.mem_mker]

/-- `finiteEmbed` is a topological embedding: it has the continuous left inverse
`finiteProjection`. -/
theorem isEmbedding_finiteEmbed : Topology.IsEmbedding (finiteEmbed R K H) :=
  Function.LeftInverse.isEmbedding finiteProjection_finiteEmbed continuous_finiteProjection
    continuous_finiteEmbed

variable (R K H)

/-- The embedding `∏_w G(K_w) → G(𝔸_K)`, `x ↦ (x, 1)`, of a family of points at the infinite places
as the adelic point with these infinite components and trivial finite component, through the
splitting `TauCeti.AdelicPoints.infinitePlacesFiniteContinuousMulEquiv`. -/
noncomputable def infinitePlacesEmbed : (∀ w, InfiniteLocalPoints K H w) →* AdelicPoints R K H :=
  (infinitePlacesFiniteContinuousMulEquiv R K H).symm.toMonoidHom.comp (MonoidHom.inl _ _)

variable {R K H}

theorem infinitePlacesEmbed_apply (x : ∀ w, InfiniteLocalPoints K H w) :
    infinitePlacesEmbed R K H x = (infinitePlacesFiniteContinuousMulEquiv R K H).symm (x, 1) :=
  (rfl)

/-- The splitting sends `infinitePlacesEmbed x` to `(x, 1)`. -/
@[simp]
theorem infinitePlacesFiniteContinuousMulEquiv_infinitePlacesEmbed
    (x : ∀ w, InfiniteLocalPoints K H w) :
    infinitePlacesFiniteContinuousMulEquiv R K H (infinitePlacesEmbed R K H x) = (x, 1) := by
  rw [infinitePlacesEmbed_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The component of `infinitePlacesEmbed x` at an infinite place `w` is `x w`. -/
@[simp]
theorem infinitePlaceProjection_infinitePlacesEmbed (x : ∀ w, InfiniteLocalPoints K H w)
    (w : InfinitePlace K) :
    infinitePlaceProjection R K H w (infinitePlacesEmbed R K H x) = x w := by
  rw [infinitePlacesEmbed_apply,
    infinitePlaceProjection_infinitePlacesFiniteContinuousMulEquiv_symm]

/-- The finite component of `infinitePlacesEmbed x` is the identity point. -/
@[simp]
theorem finiteProjection_infinitePlacesEmbed (x : ∀ w, InfiniteLocalPoints K H w) :
    finiteProjection R K H (infinitePlacesEmbed R K H x) = 1 := by
  rw [infinitePlacesEmbed_apply, finiteProjection_infinitePlacesFiniteContinuousMulEquiv_symm]

/-- The component of `infinitePlacesEmbed x` at a finite place `v` is the identity point. -/
@[simp]
theorem localProjection_infinitePlacesEmbed (v : HeightOneSpectrum R)
    (x : ∀ w, InfiniteLocalPoints K H w) :
    localProjection R K H v (infinitePlacesEmbed R K H x) = 1 := by
  rw [localProjection_apply, finiteProjection_infinitePlacesEmbed, map_one]

/-- The embedding of the points at the infinite places into the adelic points is continuous. -/
@[fun_prop]
theorem continuous_infinitePlacesEmbed : Continuous (infinitePlacesEmbed R K H) := by
  simp only [funext infinitePlacesEmbed_apply]
  fun_prop

/-- `infinitePlacesEmbed` is a topological embedding: the projections to the infinite places give a
continuous left inverse. -/
theorem isEmbedding_infinitePlacesEmbed : Topology.IsEmbedding (infinitePlacesEmbed R K H) :=
  Function.LeftInverse.isEmbedding (f := fun y w ↦ infinitePlaceProjection R K H w y)
    (fun x ↦ funext (infinitePlaceProjection_infinitePlacesEmbed x))
    (continuous_pi continuous_infinitePlaceProjection) continuous_infinitePlacesEmbed

/-- `infinitePlacesEmbed` is injective. -/
theorem infinitePlacesEmbed_injective : Function.Injective (infinitePlacesEmbed R K H) :=
  isEmbedding_infinitePlacesEmbed.injective

/-- The image of `infinitePlacesEmbed` consists of the adelic points with trivial finite
component. -/
theorem mrange_infinitePlacesEmbed :
    MonoidHom.mrange (infinitePlacesEmbed R K H) = MonoidHom.mker (finiteProjection R K H) := by
  ext y
  rw [MonoidHom.mem_mker]
  constructor
  · rintro ⟨x, rfl⟩
    exact finiteProjection_infinitePlacesEmbed x
  · intro h
    refine ⟨(infinitePlacesFiniteContinuousMulEquiv R K H y).1, ?_⟩
    rw [infinitePlacesEmbed_apply, ContinuousMulEquiv.symm_apply_eq]
    exact Prod.ext rfl (by rw [infinitePlacesFiniteContinuousMulEquiv_apply_snd, h])

/-- An adelic point is in the image of `infinitePlacesEmbed` exactly when its finite component is
the identity point. -/
@[simp]
theorem exists_infinitePlacesEmbed_eq_iff {y : AdelicPoints R K H} :
    (∃ x, infinitePlacesEmbed R K H x = y) ↔ finiteProjection R K H y = 1 := by
  rw [← MonoidHom.mem_mrange, mrange_infinitePlacesEmbed, MonoidHom.mem_mker]

variable (R K H) in
/-- The embedding `G(K_∞) → G(𝔸_K)`, `y ↦ (y, 1)`, of an infinite point as the adelic point with
infinite component `y` and trivial finite component, through the splitting
`TauCeti.AdelicPoints.prodContinuousMulEquiv`. -/
noncomputable def infiniteEmbed : InfinitePoints K H →* AdelicPoints R K H :=
  (prodContinuousMulEquiv R K H).symm.toMonoidHom.comp (MonoidHom.inl _ _)

theorem infiniteEmbed_apply (y : InfinitePoints K H) :
    infiniteEmbed R K H y = (prodContinuousMulEquiv R K H).symm (y, 1) :=
  (rfl)

@[simp]
theorem infiniteEmbed_apply_apply (y : InfinitePoints K H) (h : H) :
    infiniteEmbed R K H y h = (y h, algebraMap K (FiniteAdeleRing R K) (Coalgebra.counit h)) := by
  rw [infiniteEmbed_apply, prodContinuousMulEquiv_symm_apply_apply, AlgHom.convOne_apply]

/-- The splitting sends `infiniteEmbed y` to `(y, 1)`. -/
theorem prodContinuousMulEquiv_infiniteEmbed (y : InfinitePoints K H) :
    prodContinuousMulEquiv R K H (infiniteEmbed R K H y) = (y, 1) :=
  (prodContinuousMulEquiv R K H).apply_symm_apply (y, 1)

/-- The infinite component of `infiniteEmbed y` is `y`. -/
@[simp]
theorem infiniteProjection_infiniteEmbed (y : InfinitePoints K H) :
    infiniteProjection R K H (infiniteEmbed R K H y) = y :=
  congr_arg Prod.fst ((prodContinuousMulEquiv_apply _).symm.trans
    (prodContinuousMulEquiv_infiniteEmbed y))

/-- The finite component of `infiniteEmbed y` is the identity point. -/
@[simp]
theorem finiteProjection_infiniteEmbed (y : InfinitePoints K H) :
    finiteProjection R K H (infiniteEmbed R K H y) = 1 :=
  congr_arg Prod.snd ((prodContinuousMulEquiv_apply _).symm.trans
    (prodContinuousMulEquiv_infiniteEmbed y))

/-- The embedding of infinite points into adelic points is continuous. -/
@[fun_prop]
theorem continuous_infiniteEmbed : Continuous (infiniteEmbed R K H) :=
  (prodContinuousMulEquiv R K H).symm.continuous.comp (continuous_id.prodMk continuous_const)

/-- The component of `infiniteEmbed y` at a finite place is the identity point. -/
@[simp]
theorem localProjection_infiniteEmbed (v : HeightOneSpectrum R) (y : InfinitePoints K H) :
    localProjection R K H v (infiniteEmbed R K H y) = 1 := by
  rw [localProjection_apply, finiteProjection_infiniteEmbed, map_one]

/-- The component of `infiniteEmbed y` at an infinite place `w` is the component of `y` at `w`. -/
@[simp]
theorem infinitePlaceProjection_infiniteEmbed (w : InfinitePlace K) (y : InfinitePoints K H) :
    infinitePlaceProjection R K H w (infiniteEmbed R K H y) = infiniteLocalProjection K H w y := by
  rw [infinitePlaceProjection_apply, infiniteProjection_infiniteEmbed]

/-- `infiniteEmbed` is injective: `infiniteProjection` is a left inverse. -/
theorem infiniteEmbed_injective : Function.Injective (infiniteEmbed R K H) :=
  Function.LeftInverse.injective infiniteProjection_infiniteEmbed

/-- The image of `infiniteEmbed` consists of the adelic points with trivial finite component. -/
theorem mrange_infiniteEmbed :
    MonoidHom.mrange (infiniteEmbed R K H) = MonoidHom.mker (finiteProjection R K H) := by
  ext x
  rw [MonoidHom.mem_mker]
  constructor
  · rintro ⟨y, rfl⟩
    exact finiteProjection_infiniteEmbed y
  · intro h
    exact ⟨infiniteProjection R K H x, ext_projection (infiniteProjection_infiniteEmbed _)
      (by rw [h, finiteProjection_infiniteEmbed])⟩

/-- An adelic point is in the image of `infiniteEmbed` exactly when its finite component is the
identity point. As a simp lemma, it rewrites the existence of an infinite preimage to the condition
that the finite component is the identity point. -/
@[simp]
theorem exists_infiniteEmbed_eq_iff {x : AdelicPoints R K H} :
    (∃ y, infiniteEmbed R K H y = x) ↔ finiteProjection R K H x = 1 := by
  rw [← MonoidHom.mem_mrange, mrange_infiniteEmbed, MonoidHom.mem_mker]

/-- `infiniteEmbed` is a topological embedding: it has the continuous left inverse
`infiniteProjection`. -/
theorem isEmbedding_infiniteEmbed : Topology.IsEmbedding (infiniteEmbed R K H) :=
  Function.LeftInverse.isEmbedding infiniteProjection_infiniteEmbed continuous_infiniteProjection
    continuous_infiniteEmbed

/-- Every adelic point is the product of its infinite and finite components. -/
@[simp]
theorem infiniteEmbed_mul_finiteEmbed_projection (x : AdelicPoints R K H) :
    infiniteEmbed R K H (infiniteProjection R K H x) *
      finiteEmbed R K H (finiteProjection R K H x) = x :=
  ext_projection (by simp) (by simp)

/-- Infinite and finite adelic points commute inside `G(𝔸_K)`. -/
theorem commute_infiniteEmbed_finiteEmbed (y : InfinitePoints K H) (x : FiniteAdelicPoints R K H) :
    Commute (infiniteEmbed R K H y) (finiteEmbed R K H x) :=
  ext_projection (by simp) (by simp)

section ChangeOfIntegers

variable (R K H) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]
  [Algebra.IsIntegral R B] [Algebra B K] [IsFractionRing B K] [IsScalarTower R B K]

/-- **Change of the ring of integers.** If `B / R` is an integral extension of Dedekind domains with
the same fraction field `K`, for example `𝓞 ℚ / ℤ`, then the finite adelic points formed with `R`
and with `B` are isomorphic. -/
noncomputable def finiteAdelicPointsExtensionContinuousMulEquiv :
    FiniteAdelicPoints R K H ≃ₜ* FiniteAdelicPoints B K H :=
  (finiteAdeleExtensionEquiv R K B).mapValueContinuousMulEquiv

variable {R K H B}

/-- On coordinates, the change of the ring of integers is the extension of finite adeles. -/
@[simp]
theorem finiteAdelicPointsExtensionContinuousMulEquiv_apply_apply (x : FiniteAdelicPoints R K H)
    (c : H) :
    (finiteAdelicPointsExtensionContinuousMulEquiv R K H B x).ofConv c =
      finiteAdeleExtension R K B K (x.ofConv c) := by
  simp [finiteAdelicPointsExtensionContinuousMulEquiv]

/-- On coordinates, the inverse of the change of the ring of integers is the inverse of the
extension of finite adeles. -/
@[simp]
theorem finiteAdelicPointsExtensionContinuousMulEquiv_symm_apply_apply
    (x : FiniteAdelicPoints B K H) (c : H) :
    ((finiteAdelicPointsExtensionContinuousMulEquiv R K H B).symm x).ofConv c =
      (finiteAdeleExtensionEquiv R K B).symm (x.ofConv c) := by
  simp [finiteAdelicPointsExtensionContinuousMulEquiv]

/-- Changing the ring of integers preserves the rational diagonal. -/
@[simp]
theorem finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal (g : WithConv (H →ₐ[K] K)) :
    finiteAdelicPointsExtensionContinuousMulEquiv R K H B (finiteDiagonal R K H g) =
      finiteDiagonal B K H g := by
  ext c
  simp [finiteDiagonal_def]

/-- The inverse of the change of the ring of integers preserves the rational diagonal. -/
@[simp]
theorem finiteAdelicPointsExtensionContinuousMulEquiv_symm_finiteDiagonal
    (g : WithConv (H →ₐ[K] K)) :
    (finiteAdelicPointsExtensionContinuousMulEquiv R K H B).symm (finiteDiagonal B K H g) =
      finiteDiagonal R K H g :=
  (ContinuousMulEquiv.symm_apply_eq _).2
    (finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal g).symm

variable {H' : Type*} [Semiring H'] [Bialgebra K H'] in
/-- The inverse of the change of the ring of integers is natural in the coordinate bialgebra. -/
theorem mapDomain_finiteAdelicPointsExtensionContinuousMulEquiv_symm (φ : H →ₐc[K] H')
    (x : FiniteAdelicPoints B K H') :
    BialgHom.mapDomain φ ((finiteAdelicPointsExtensionContinuousMulEquiv R K H' B).symm x) =
      (finiteAdelicPointsExtensionContinuousMulEquiv R K H B).symm (BialgHom.mapDomain φ x) := by
  ext c
  simp

end ChangeOfIntegers

end AdelicPoints

end TauCeti
