/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.RingTheory.KrullDimension.Equidimensional
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import Mathlib.AlgebraicGeometry.Artinian
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.Presentation

/-!
# Krull dimension of schemes and extension of the base field

The Krull dimension of a scheme is the topological Krull dimension of its underlying space. This
file computes it from an open cover and shows that it is unchanged by extending the base field:
if `X` is locally of finite type over a field `K` and `L / K` is a field extension, then
`X ×_{Spec K} Spec L` has the same Krull dimension as `X`.

The affine case is the commutative-algebra statement `dim (A ⊗[K] L) = dim A` for a finitely
generated `K`-algebra `A` (`TauCeti.ringKrullDim_tensorProduct_field_of_finiteType`); the general
case follows by covering `X` with affine opens, whose base changes cover the fibre product.

This is the input for the stability of fibrewise dimension bounds of morphisms under base change:
the fibre of a base change is the base change of a fibre along an extension of residue fields.
Likewise `X` is pure-dimensional of dimension `d` exactly when `X ×_{Spec K} Spec L` is: on affine
charts, the irreducible components of `Spec (L ⊗[K] A)` lie over those of `Spec A` and have the
same dimension (`TauCeti.isPureDimensional_primeSpectrum_tensorProduct_iff`).

On a scheme locally of finite type over a field, a nonempty open part `Z ∩ U` of an irreducible
closed subset `Z` has the Krull dimension of `Z`. On an affine chart this is the corresponding
statement for spectra of finitely generated algebras
(`TauCeti.topologicalKrullDim_inter_eq_of_finiteType`), and `Z` is covered by the charts it meets.
This is the input for the locality of pure-dimensionality on such schemes. Combined with Krull's
principal ideal theorem on the chart
(`TauCeti.topologicalKrullDim_le_topologicalKrullDim_inter_zeroLocus_singleton_add_one`), it shows
that a closed subset cut out on an affine chart by one function lowers the dimension of an
irreducible closed subset meeting it there by at most one.

On an irreducible scheme locally of finite type over a field, the local ring at every closed point
has the dimension of the scheme. On an affine chart `Spec A` this is the statement that every
maximal ideal of the finitely generated irreducible algebra `A` has height `dim A`
(`TauCeti.height_eq_ringKrullDim_of_isMaximal`), and the chart has the dimension of the scheme.

A quasi-compact scheme locally of finite type over a field, for instance a projective space,
has finite Krull dimension: it is covered by finitely many spectra of finitely generated
algebras (`TauCeti.finiteRingKrullDim_of_finiteType`). A preimmersion is a homeomorphism onto
its image, so it identifies the Krull dimension of its source with that of its image.

A locally closed subset of such a finite-type scheme has the dimension of its closure,
including for reducible schemes. The boundary of a nonempty locally closed subset has
strictly smaller dimension: its intersection with each component of the closure is a proper
closed subset. This supplies the dimension decrease for algebraic orbit boundaries without
an irreducibility assumption on the group.

## Main declarations

* `topologicalKrullDim_preimage_pullback_fst_eq_of_field`: the preimage of a closed subset under
  extension of the ground field has the same dimension as the subset.
* `AlgebraicGeometry.Scheme.Opens.topologicalKrullDim_compl_add_one_le_of_dense`: the complement
  of a dense open `U` of a locally Noetherian scheme satisfies `dim (X ∖ U) + 1 ≤ dim X`.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec`: the Krull dimension of an affine scheme
  `Spec R` equals `ringKrullDim R`.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover`: the Krull dimension of a
  scheme is the supremum of the Krull dimensions of the members of an open cover.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion`: the image of a
  preimmersion has the Krull dimension of its source.
* `AlgebraicGeometry.Scheme.IdealSheafData.topologicalKrullDim_subscheme`: the closed subscheme cut
  out by an ideal sheaf has the Krull dimension of the support of the ideal sheaf.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_subscheme_vanishingIdeal_closure_le_one`: the
  reduced closure of a codimension-one point of a scheme of dimension at most two has dimension at
  most one.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_opens_eq_iSup_ringKrullDim_stalk`: the Krull
  dimension of an open subscheme is the supremum of the dimensions of its local rings.
* `TauCeti.AlgebraicGeometry.Scheme.coheight_lt_top`: coheights are finite on a locally
  Noetherian scheme.
* `TauCeti.AlgebraicGeometry.Scheme.coheight_eq_of_ringKrullDim_stalk_eq`: a point whose local
  ring has Krull dimension `n` has coheight `n`.
* `TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_zero_iff_isOpen_singleton`: a point of a
  locally Noetherian scheme has local dimension zero exactly when it is isolated.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_preimage_SpecMap_eq_ringKrullDim_fiber`: the
  fibre over `p` of `Spec S ⟶ Spec R` has the Krull dimension of the fibre ring `κ(p) ⊗[R] S`.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType`: a quasi-compact
  scheme locally of finite type over a field has finite Krull dimension.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec_mvPolynomial`: affine space in finitely
  many variables `σ` over a Noetherian ring `R` has dimension `dim R + |σ|`.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field`: the Krull dimension
  of a scheme locally of finite type over a field is invariant under extension of the base field.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isPullback_Spec_map_of_field`: the same
  invariance for a base change given by a cartesian square.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType`: on a scheme
  locally of finite type over a field, a nonempty open part of an irreducible closed subset has
  the dimension of that subset.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_le_topologicalKrullDim_inter_add_one`: one local
  equation lowers the dimension of an irreducible closed subset by at most one.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType`:
  a nonempty open subspace of an irreducible scheme locally of finite type over a field has the
  dimension of the scheme.
* `TauCeti.AlgebraicGeometry.isPureDimensional_pullback_Spec_map_iff_of_field`: pure-dimensionality
  of a scheme locally of finite type over a field is invariant under extension of the base field.
* `TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed`: on an
  irreducible scheme locally of finite type over a field, the local ring at a closed point has the
  dimension of the scheme.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed`: a locally closed
  subset of a finite-type scheme over a field has the dimension of its closure.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_sdiff_lt_of_isLocallyClosed`: the boundary
  of a nonempty locally closed subset has strictly smaller dimension than the subset.

On `Spec R` for a Noetherian ring `R`, Krull's principal ideal theorem says that the local ring at
a prime spanned by a non-zero-divisor has dimension one
(`TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_one_of_asIdeal_eq_span_singleton`).

On any scheme, a closed set on which the local rings all have the same finite Krull dimension
consists of closed points, since a proper generization has a local ring of smaller dimension
(`TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ringKrullDim_stalk_eq`).

## References

* [Stacks Project, Tag 00P4](https://stacks.math.columbia.edu/tag/00P4), the pointwise form of the
  invariance of dimension under extension of the base field
-/

public section

open CategoryTheory Limits AlgebraicGeometry Topology

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- The Krull dimension of an affine scheme `Spec R` equals `ringKrullDim R`. -/
@[simp]
theorem topologicalKrullDim_Spec (R : CommRingCat.{u}) :
    topologicalKrullDim (Spec R) = ringKrullDim R :=
  -- The carrier of `Spec R` is `PrimeSpectrum R` by definition (`Scheme.Spec_carrier`), and no
  -- lemma bridges `topologicalKrullDim` across this equality.
  PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R

/-- The Krull dimension of a scheme is the supremum of the Krull dimensions of the members of an
open cover. -/
theorem topologicalKrullDim_eq_iSup_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    topologicalKrullDim X = ⨆ i, topologicalKrullDim (𝒰.X i) :=
  topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun i ↦ 𝒰.f i)
    (fun i ↦ (𝒰.f i).isOpenEmbedding) fun x ↦ (𝒰.exists_eq x).imp fun _ ↦ id

/-- A preimmersion, in particular an immersion, is a homeomorphism onto its image, so its source
has the Krull dimension of its image. -/
theorem topologicalKrullDim_range_of_isPreimmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsPreimmersion f] : topologicalKrullDim (Set.range f) = topologicalKrullDim X :=
  f.isEmbedding.toHomeomorph.symm.isHomeomorph.topologicalKrullDim_eq

/-- The closed subscheme cut out by an ideal sheaf has the Krull dimension of the support of the
ideal sheaf. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.topologicalKrullDim_subscheme
    {X : Scheme.{u}} (I : X.IdealSheafData) :
    topologicalKrullDim I.subscheme = topologicalKrullDim (I.support : Set X) := by
  rw [← topologicalKrullDim_range_of_isPreimmersion I.subschemeι, I.range_subschemeι]

/-- The reduced closure of a codimension-one point of a scheme of dimension at most two is a
scheme of dimension at most one. -/
theorem topologicalKrullDim_subscheme_vanishingIdeal_closure_le_one {X : Scheme.{u}}
    (hdim : topologicalKrullDim X ≤ 2) (η : CodimensionOnePoint X) :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure {(η : X)}, isClosed_closure⟩ : TopologicalSpace.Closeds X)).subscheme ≤ 1 := by
  rw [Scheme.IdealSheafData.topologicalKrullDim_subscheme,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  refine topologicalKrullDim_closure_singleton_le_of_not_isMax (d := 1) ?_ ?_
  · intro x
    exact WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim x).trans hdim)
  · exact Order.coheight_ne_zero.mp (by simp [η.property])

/-- The Krull dimension of an open subscheme `U` of `X` is the supremum of the Krull dimensions
of the local rings of `X` at the points of `U`. -/
theorem topologicalKrullDim_opens_eq_iSup_ringKrullDim_stalk {X : Scheme.{u}} (U : X.Opens) :
    topologicalKrullDim U = ⨆ x : U, ringKrullDim (X.presheaf.stalk x) := by
  -- `U` is the underlying space of the open subscheme `U.toScheme`, whose point `x` is sent to
  -- `x` itself by the inclusion `U.ι`
  refine (topologicalKrullDim_eq_iSup_coheight U.toScheme).trans (iSup_congr fun x ↦ ?_)
  rw [ringKrullDim_stalk_eq_coheight]
  exact congrArg _ (coheight_eq_of_isOpenImmersion U.ι (x := x)).symm

/-- On a locally Noetherian scheme every point has finite coheight: the coheight is the Krull
dimension of the Noetherian local ring at the point. -/
theorem Scheme.coheight_lt_top {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X) :
    Order.coheight x < ⊤ := by
  have h := ringKrullDim_lt_top (R := X.presheaf.stalk x)
  rwa [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_top, WithBot.coe_lt_coe] at h

/-- A point whose local ring has Krull dimension `n` has coheight `n`. -/
theorem Scheme.coheight_eq_of_ringKrullDim_stalk_eq {X : Scheme.{u}} {x : X} {n : ℕ∞}
    (h : ringKrullDim (X.presheaf.stalk x) = n) : Order.coheight x = n :=
  WithBot.coe_injective ((ringKrullDim_stalk_eq_coheight x).symm.trans h)

/-- **Krull's principal ideal theorem on `Spec`.** In a Noetherian ring, the local ring at a prime
spanned by a non-zero-divisor has Krull dimension one. -/
theorem ringKrullDim_stalk_eq_one_of_asIdeal_eq_span_singleton {R : CommRingCat.{u}}
    [IsNoetherianRing R] {x : Spec R} {r : R} (hx : x.asIdeal = Ideal.span {r})
    (hr : r ∈ nonZeroDivisors R) :
    ringKrullDim ((Spec R).presheaf.stalk x) = 1 := by
  have hu : ¬IsUnit r := fun h ↦ x.isPrime.ne_top (hx ▸ Ideal.span_singleton_eq_top.mpr h)
  rw [ringKrullDim_stalk_eq_coheight, ← idealHeight_eq_coheight, hx,
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hr hu]
  exact WithBot.coe_one

/-- **Points of constant finite local dimension are closed.** If the local rings at the points of
a closed set `Z` all have the same finite Krull dimension, every point of `Z` is closed: a proper
specialization of a point has a local ring of larger dimension. -/
theorem Scheme.isClosed_singleton_of_ringKrullDim_stalk_eq {X : Scheme.{u}} {Z : Set X}
    (hZ : IsClosed Z) {n : ℕ∞} (hn : n ≠ ⊤)
    (h : ∀ y ∈ Z, ringKrullDim (X.presheaf.stalk y) = n) {x : X} (hx : x ∈ Z) :
    IsClosed ({x} : Set X) := by
  refine closure_subset_iff_isClosed.mp fun y hy ↦ by_contra fun hne ↦ ?_
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  have hyZ : y ∈ Z := hZ.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hx) hy
  -- `x` is a proper generization of `y`, so its coheight is strictly smaller.
  have hlt : y < x := lt_of_le_not_ge hxy fun hyx ↦ hne (hxy.antisymm hyx).eq.symm
  have hx' := Scheme.coheight_eq_of_ringKrullDim_stalk_eq (h x hx)
  have := Order.coheight_strictAnti hlt (hx' ▸ hn.lt_top)
  rw [hx', Scheme.coheight_eq_of_ringKrullDim_stalk_eq (h y hyZ)] at this
  exact lt_irrefl _ this

/-- A point of a locally Noetherian scheme has local dimension zero exactly when it is
isolated. -/
theorem topologicalKrullDimAt_eq_zero_iff_isOpen_singleton {X : Scheme.{u}} [IsLocallyNoetherian X]
    (x : X) : topologicalKrullDimAt X x = 0 ↔ IsOpen ({x} : Set X) := by
  refine ⟨fun h ↦ ?_, topologicalKrullDimAt_eq_zero_of_isOpen_singleton⟩
  -- The infimum over open neighbourhoods is attained since WithBot ℕ∞ is well ordered.
  have : Nonempty {U : Set X // IsOpen U ∧ x ∈ U} := ⟨⟨Set.univ, isOpen_univ, Set.mem_univ x⟩⟩
  rw [topologicalKrullDimAt_eq_iInf, ciInf_eq_iff] at h
  obtain ⟨⟨U, hU, hx⟩, hdim⟩ := h.1
  let V : X.Opens := ⟨U, hU⟩
  -- The underlying space of the open subscheme V is the subtype U.
  have : IsLocallyArtinian V := .of_topologicalKrullDim_le_zero hdim.le
  have : DiscreteTopology U := IsLocallyArtinian.discreteTopology (X := V)
  simpa only [Set.image_singleton] using (isOpen_discrete ({⟨x, hx⟩} : Set U)).trans hU

/-- The set-theoretic fibre over `p` of the morphism `Spec S ⟶ Spec R` induced by an `R`-algebra
`S` has the Krull dimension of the fibre ring `κ(p) ⊗[R] S`. -/
theorem topologicalKrullDim_preimage_SpecMap_eq_ringKrullDim_fiber (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] (p : PrimeSpectrum R) :
    topologicalKrullDim ((Spec.map (CommRingCat.ofHom (algebraMap R S))) ⁻¹' {p}) =
      ringKrullDim (p.asIdeal.Fiber S) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  -- The underlying map of `Spec.map (CommRingCat.ofHom f)` is `PrimeSpectrum.comap f`.
  exact (PrimeSpectrum.preimageHomeomorphFiber R S p).isHomeomorph.topologicalKrullDim_eq

/-- A quasi-compact scheme locally of finite type over a field has finite Krull dimension. -/
theorem topologicalKrullDim_ne_top_of_locallyOfFiniteType {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [CompactSpace X] :
    topologicalKrullDim X ≠ ⊤ := by
  let 𝒰 := X.affineOpenCover.openCover.finiteSubcover
  -- Each member of the finite cover is the spectrum of a finitely generated `K`-algebra.
  have hchart (i : 𝒰.I₀) : topologicalKrullDim (𝒰.X i) ≠ ⊤ := by
    let j := X.affineOpenCover.openCover.idx i.val
    have hft : LocallyOfFiniteType (X.affineOpenCover.openCover.f j ≫ f) := inferInstance
    obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = X.affineOpenCover.openCover.f j ≫ f :=
      ⟨_, Spec.map_preimage _⟩
    let := φ.hom.toAlgebra
    have : Algebra.FiniteType K (X.affineOpenCover.X j) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ hft)
    rw [show 𝒰.X i = Spec (X.affineOpenCover.X j) from
      X.affineOpenCover.openCover.finiteSubcover_X i, topologicalKrullDim_Spec]
    cases subsingleton_or_nontrivial (X.affineOpenCover.X j)
    · rw [ringKrullDim_eq_bot_of_subsingleton]
      exact bot_ne_top
    · have := finiteRingKrullDim_of_finiteType K (X.affineOpenCover.X j)
      exact ringKrullDim_ne_top
  rw [topologicalKrullDim_eq_iSup_openCover 𝒰]
  cases isEmpty_or_nonempty 𝒰.I₀
  · rw [iSup_of_empty]
    exact bot_ne_top
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ topologicalKrullDim (𝒰.X i))
    rw [← hi]
    exact hchart i

/-- For a finitely generated algebra `A` over a field `K` and a field extension `L / K`, the fibre
product `Spec A ×_{Spec K} Spec L` has the Krull dimension of `A`. -/
theorem topologicalKrullDim_pullback_Spec_algebraMap (K L A : Type u) [Field K] [Field L]
    [CommRing A] [Algebra K L] [Algebra K A] [Algebra.FiniteType K A] :
    topologicalKrullDim (pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) : Scheme.{u}) = ringKrullDim A := by
  rw [(pullbackSpecIso K A L).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact (topologicalKrullDim_Spec _).trans <|
    (ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm K A L).toRingEquiv).trans
      (ringKrullDim_tensorProduct_field_of_finiteType L A)

/-- **The dimension of affine space.** Over a Noetherian ring `R`, the affine space
`Spec R[x_i]` in finitely many variables `σ` has dimension `dim R + |σ|`. -/
theorem topologicalKrullDim_Spec_mvPolynomial (σ R : Type*) [Finite σ] [CommRing R]
    [IsNoetherianRing R] :
    topologicalKrullDim (Spec (.of (MvPolynomial σ R))) = ringKrullDim R + Nat.card σ :=
  (topologicalKrullDim_Spec _).trans MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite

/-- The Krull dimension of an affine scheme locally of finite type over a field `K` is invariant
under extension of the base field. -/
private theorem topologicalKrullDim_pullback_Spec_of_field {K L : Type u} [Field K] [Field L]
    [Algebra K L] {A : CommRingCat.{u}} (g : Spec A ⟶ Spec (.of K)) [hg : LocallyOfFiniteType g] :
    topologicalKrullDim (pullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) : Scheme.{u}) =
      topologicalKrullDim (Spec A) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = g := ⟨_, Spec.map_preimage g⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType K A :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp ‹_›
  exact (topologicalKrullDim_pullback_Spec_algebraMap K L A).trans
    (topologicalKrullDim_Spec A).symm

/-- The Krull dimension of a scheme locally of finite type over a field `K` is invariant under
extension of the base field. -/
theorem topologicalKrullDim_pullback_Spec_map_of_field {K L : Type u} [Field K] [Field L]
    [Algebra K L] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    topologicalKrullDim (pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L))) : Scheme.{u}) =
      topologicalKrullDim X := by
  rw [topologicalKrullDim_eq_iSup_openCover
      (Scheme.Pullback.openCoverOfLeft X.affineOpenCover.openCover f _),
    topologicalKrullDim_eq_iSup_openCover X.affineOpenCover.openCover]
  refine iSup_congr fun (i : X.affineOpenCover.openCover.I₀) ↦ ?_
  have : LocallyOfFiniteType (X.affineOpenCover.openCover.f i ≫ f) := inferInstance
  exact topologicalKrullDim_pullback_Spec_of_field (A := X.affineOpenCover.X i) (hg := this) _

/-- Pullback along the projection from a field extension preserves the dimension of a closed
subset of a scheme locally of finite type over the original field. -/
theorem topologicalKrullDim_preimage_pullback_fst_eq_of_field {k : Type u} [Field k]
    (K : Type u) [Field K] [Algebra k K] (G : Over (Spec (.of k))) [LocallyOfFiniteType G.hom]
    (Z : TopologicalSpace.Closeds G.left) :
    topologicalKrullDim (pullback.fst G.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      ⁻¹' (Z : Set G.left)) = topologicalKrullDim Z := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let π := pullback.fst G.hom φ
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hr : Set.range I.subschemeι = (Z : Set G.left) := by
    rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hl : Set.range (I.comap π).subschemeι = π ⁻¹' (Z : Set G.left) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    exact congrArg (Set.preimage π) (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)
  calc
    _ = topologicalKrullDim (Set.range (I.comap π).subschemeι) :=
      congrArg (fun W : Set _ ↦ topologicalKrullDim W) hl.symm
    _ = topologicalKrullDim (I.comap π).subscheme :=
      topologicalKrullDim_range_of_isPreimmersion _
    _ = _ := (I.comapPullbackFstIso G.hom φ).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    _ = _ := topologicalKrullDim_pullback_Spec_map_of_field (L := K) (I.subschemeι ≫ G.hom)
    _ = _ := (topologicalKrullDim_range_of_isPreimmersion I.subschemeι).symm.trans
      (congrArg (fun W : Set G.left ↦ topologicalKrullDim W) hr)

/-- **Dimension under extension of the base field, for a cartesian square.** If `X'` is the base
change of a scheme `X` locally of finite type over a field `K` along `Spec K' ⟶ Spec K`, then
`X'` has the Krull dimension of `X`. -/
theorem topologicalKrullDim_eq_of_isPullback_Spec_map_of_field {K K' : Type u} [Field K]
    [Field K'] [Algebra K K'] {X X' : Scheme.{u}} {πX : X' ⟶ X} {sX' : X' ⟶ Spec (.of K')}
    {sX : X ⟶ Spec (.of K)} [LocallyOfFiniteType sX]
    (h : IsPullback πX sX' sX (Spec.map (CommRingCat.ofHom (algebraMap K K')))) :
    topologicalKrullDim X' = topologicalKrullDim X := by
  rw [h.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_pullback_Spec_map_of_field]

/-- On a scheme locally of finite type over a field, a nonempty open part `Z ∩ U` of an
irreducible closed subset `Z` has the Krull dimension of `Z`. -/
theorem topologicalKrullDim_inter_eq_of_locallyOfFiniteType {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] {Z U : Set X}
    (hZ : IsIrreducible Z) (hZc : IsClosed Z) (hU : IsOpen U) (hZU : (Z ∩ U).Nonempty) :
    topologicalKrullDim ↥(Z ∩ U) = topologicalKrullDim Z := by
  refine le_antisymm (IsEmbedding.inclusion Set.inter_subset_left).isInducing.topologicalKrullDim_le
    ?_
  let 𝒰 := X.affineOpenCover.openCover
  have he (i : 𝒰.I₀) : IsOpenEmbedding (𝒰.f i) := (𝒰.f i).isOpenEmbedding
  -- `Z` is covered by its preimages in the affine charts that meet it.
  let ι := {i : 𝒰.I₀ // (Z ∩ Set.range (𝒰.f i)).Nonempty}
  rw [topologicalKrullDim_eq_iSup_preimage_of_isOpenEmbedding Z (fun i : ι ↦ 𝒰.f i.val)
    (fun i ↦ he i.val) ?_]
  swap
  · intro z hz
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq z
    exact ⟨⟨i, z, hz, y, hy⟩, y, hy⟩
  refine iSup_le fun ⟨i, hi⟩ ↦ ?_
  -- Reduce the projection `↑⟨i, hi⟩` to `i`.
  dsimp only
  have hft : LocallyOfFiniteType (𝒰.f i ≫ f) := inferInstance
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = 𝒰.f i ≫ f := ⟨_, Spec.map_preimage _⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType K (X.affineOpenCover.X i) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ hft)
  -- Since `Z` is irreducible, the chart meets `Z ∩ U`, and the affine case applies; the
  -- underlying space of `Spec Aᵢ` is `PrimeSpectrum Aᵢ` by definition.
  obtain ⟨_, hxZ, ⟨x, rfl⟩, hxU⟩ := hZ.2 _ _ (he i).isOpen_range hU hi hZU
  calc topologicalKrullDim ↥((𝒰.f i) ⁻¹' Z)
      = topologicalKrullDim ↥((𝒰.f i) ⁻¹' Z ∩ (𝒰.f i) ⁻¹' U) :=
        (topologicalKrullDim_inter_eq_of_finiteType K (hZ.preimage (he i) hi)
          (hZc.preimage (𝒰.f i).continuous) (hU.preimage (𝒰.f i).continuous)
          ⟨x, hxZ, hxU⟩).symm
    _ ≤ topologicalKrullDim ↥(Z ∩ U) :=
        (((he i).isEmbedding.comp IsEmbedding.subtypeVal).codRestrict (Z ∩ U)
          fun y ↦ y.property).isInducing.topologicalKrullDim_le

/-- **Cutting by one local equation.** Let `X` be a scheme locally of finite type over a field and
`Z ⊆ X` an irreducible closed subset. Suppose a subset `H` of `X` is cut out on an affine chart
`g : Spec A ⟶ X` by one function `a`, that is `g⁻¹ H = V(a)`, and that `Z ∩ H` meets the chart.
Then `dim Z ≤ dim (Z ∩ H) + 1`. -/
theorem topologicalKrullDim_le_topologicalKrullDim_inter_add_one
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    {A : CommRingCat.{u}} (g : Spec A ⟶ X) [IsOpenImmersion g] (a : A) {Z H : Set X}
    (hZ : IsIrreducible Z) (hZc : IsClosed Z) (hH : g ⁻¹' H = PrimeSpectrum.zeroLocus {a})
    (hne : (Z ∩ H ∩ Set.range g).Nonempty) :
    topologicalKrullDim Z ≤ topologicalKrullDim ↥(Z ∩ H) + 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = g ≫ f := ⟨_, Spec.map_preimage _⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType K A :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ inferInstance)
  obtain ⟨_, ⟨hxZ, hxH⟩, x, rfl⟩ := hne
  have he := g.isOpenEmbedding
  -- The chart meets `Z` in a nonempty open part of `Z`, which has the dimension of `Z`; there the
  -- affine statement applies, and the underlying space of `Spec A` is `PrimeSpectrum A`.
  calc topologicalKrullDim Z = topologicalKrullDim ↥(g ⁻¹' Z) := by
        rw [he.isEmbedding.topologicalKrullDim_preimage,
          topologicalKrullDim_inter_eq_of_locallyOfFiniteType f hZ hZc he.isOpen_range
            ⟨_, hxZ, x, rfl⟩]
    _ ≤ topologicalKrullDim ↥(g ⁻¹' Z ∩ PrimeSpectrum.zeroLocus {a}) + 1 :=
        topologicalKrullDim_le_topologicalKrullDim_inter_zeroLocus_singleton_add_one K
          (hZ.preimage he ⟨_, hxZ, x, rfl⟩) (hZc.preimage g.continuous) a
          ⟨x, hxZ, hH ▸ hxH⟩
    _ ≤ topologicalKrullDim ↥(Z ∩ H) + 1 := by
        gcongr
        rw [← hH, ← Set.preimage_inter]
        exact (he.isEmbedding.comp IsEmbedding.subtypeVal).isInducing.codRestrict
          (s := Z ∩ H) (fun y ↦ y.property) |>.topologicalKrullDim_le

/-- A nonempty open subspace of an irreducible scheme locally of finite type over a field has
the Krull dimension of the scheme. -/
theorem topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [IrreducibleSpace X] {Y : Type*} [TopologicalSpace Y]
    [Nonempty Y] {g : Y → X} (hg : IsOpenEmbedding g) :
    topologicalKrullDim Y = topologicalKrullDim X := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have hdim := topologicalKrullDim_inter_eq_of_locallyOfFiniteType f
    (IrreducibleSpace.isIrreducible_univ X) isClosed_univ hg.isOpen_range
    ⟨g y, Set.mem_univ _, y, rfl⟩
  rw [Set.univ_inter] at hdim
  rw [(Homeomorph.Set.univ X).symm.isHomeomorph.topologicalKrullDim_eq, ← hdim]
  exact hg.toHomeomorph.isHomeomorph.topologicalKrullDim_eq

/-- The spectrum of a finitely generated algebra over a field `K` is pure-dimensional of dimension
`d` exactly when its base change to a field extension `L / K` is. -/
private theorem isPureDimensional_pullback_Spec_iff_of_field {K L : Type u} [Field K] [Field L]
    [Algebra K L] {A : CommRingCat.{u}} (g : Spec A ⟶ Spec (.of K)) [hg : LocallyOfFiniteType g]
    {d : ℕ} :
    IsPureDimensional d (pullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) : Scheme.{u})
      ↔ IsPureDimensional d (Spec A) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = g := ⟨_, Spec.map_preimage g⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType K A :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp ‹_›
  -- The underlying space of `Spec R` is `PrimeSpectrum R` by definition.
  exact (pullbackSpecIso K A L).hom.homeomorph.isPureDimensional_iff.trans <|
    (PrimeSpectrum.homeomorphOfRingEquiv (Algebra.TensorProduct.comm K A L).toRingEquiv
      |>.isPureDimensional_iff).trans (isPureDimensional_primeSpectrum_tensorProduct_iff L)

/-- A scheme locally of finite type over a field `K` is pure-dimensional of dimension `d` exactly
when its base change to a field extension `L / K` is. -/
theorem isPureDimensional_pullback_Spec_map_iff_of_field {K L : Type u} [Field K] [Field L]
    [Algebra K L] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] {d : ℕ} :
    IsPureDimensional d (pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L))) : Scheme.{u})
      ↔ IsPureDimensional d X := by
  let 𝒰 := X.affineOpenCover.openCover
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰 f (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  -- Both sides are local on the affine charts of `X` and on their base changes, since
  -- irreducible components of schemes locally of finite type over a field have open parts of
  -- full dimension.
  rw [isPureDimensional_iff_forall_of_isOpenEmbedding (fun Z hZ _ hU hZU ↦
      topologicalKrullDim_inter_eq_of_locallyOfFiniteType (pullback.snd f _) hZ.1
        (isClosed_of_mem_irreducibleComponents Z hZ) hU hZU)
      (fun i ↦ 𝒱.f i) (fun i ↦ (𝒱.f i).isOpenEmbedding) fun x ↦ (𝒱.exists_eq x).imp fun _ ↦ id,
    isPureDimensional_iff_forall_of_isOpenEmbedding (fun Z hZ _ hU hZU ↦
      topologicalKrullDim_inter_eq_of_locallyOfFiniteType f hZ.1
        (isClosed_of_mem_irreducibleComponents Z hZ) hU hZU)
      (fun i ↦ 𝒰.f i) (fun i ↦ (𝒰.f i).isOpenEmbedding) fun x ↦ (𝒰.exists_eq x).imp fun _ ↦ id]
  refine forall_congr' fun (i : 𝒰.I₀) ↦ ?_
  have : LocallyOfFiniteType (𝒰.f i ≫ f) := inferInstance
  exact isPureDimensional_pullback_Spec_iff_of_field (A := X.affineOpenCover.X i) (hg := this) _

/-- On an irreducible scheme `X` locally of finite type over a field, the local ring at a closed
point has the Krull dimension of `X`. -/
theorem ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [IrreducibleSpace X] {x : X}
    (hx : IsClosed {x}) :
    ringKrullDim (X.presheaf.stalk x) = topologicalKrullDim X := by
  -- Pass to an affine chart `Spec R` around `x`, in which `x` is a maximal ideal of the finitely
  -- generated `K`-algebra `R`; its height is `dim R`, and the chart has the dimension of `X`.
  obtain ⟨R, g, _, ⟨y, rfl⟩, -⟩ :=
    X.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) (by simp)
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = g ≫ f := ⟨_, Spec.map_preimage _⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType K R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ inferInstance)
  have : Nonempty (Spec R) := ⟨y⟩
  have : IrreducibleSpace (PrimeSpectrum R) := g.isOpenEmbedding.irreducibleSpace
  have hy : IsClosed ({y} : Set (Spec R)) := by
    have := hx.preimage g.continuous
    rwa [← Set.image_singleton, g.isOpenEmbedding.injective.preimage_image] at this
  have : y.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hy
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight,
    height_eq_ringKrullDim_of_isMaximal K, ← topologicalKrullDim_Spec]
  exact topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType f g.isOpenEmbedding

/-- A locally closed subset of a finite-type scheme over a field has the dimension of its
closure. Neither the subset nor its closure needs to be irreducible or nonempty. -/
theorem topologicalKrullDim_closure_of_isLocallyClosed {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [CompactSpace X]
    {s : Set X} (hs : IsLocallyClosed s) :
    topologicalKrullDim (closure s) = topologicalKrullDim s := by
  have : _root_.AlgebraicGeometry.IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  refine le_antisymm ?_
    (IsEmbedding.inclusion (subset_closure (s := s))).isInducing.topologicalKrullDim_le
  rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
  refine iSup_le fun C ↦ ?_
  let Z : Set X := Subtype.val '' C.val
  have hZ : IsIrreducible Z := C.property.1.image _ continuous_subtypeVal.continuousOn
  have hZc : IsClosed Z := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ C.property)
  have hd : Dense ((Subtype.val : closure s → X) ⁻¹' s) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr (subset_closure (s := s))]
  obtain ⟨V, hV, hVne, hVC⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C.val
        C.property
  obtain ⟨y, hyV, hys⟩ := hd.inter_open_nonempty V hV hVne
  have hZU : (Z ∩ coborder s).Nonempty :=
    ⟨y.val, ⟨y, hVC hyV, rfl⟩, subset_coborder hys⟩
  have hsub : Z ∩ coborder s ⊆ s := by
    rintro x ⟨⟨z, _, rfl⟩, hx⟩
    have hz : z.val ∈ coborder s ∩ closure s := ⟨hx, z.property⟩
    simpa only [coborder_inter_closure] using hz
  calc
    topologicalKrullDim C.val = topologicalKrullDim Z :=
      IsEmbedding.subtypeVal.homeomorphImage C.val |>.isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim ↥(Z ∩ coborder s) :=
      (topologicalKrullDim_inter_eq_of_locallyOfFiniteType f hZ hZc hs.isOpen_coborder hZU).symm
    _ ≤ topologicalKrullDim s := (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le

/-- The boundary of a nonempty locally closed subset of a finite-type scheme over a field has
strictly smaller dimension than the subset, including when its closure is reducible. -/
theorem topologicalKrullDim_closure_sdiff_lt_of_isLocallyClosed {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [CompactSpace X]
    {s : Set X} (hs : IsLocallyClosed s) (hne : s.Nonempty) :
    topologicalKrullDim ↥(closure s \ s) < topologicalKrullDim s := by
  have : _root_.AlgebraicGeometry.IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  rw [← topologicalKrullDim_closure_of_isLocallyClosed f hs]
  exact hs.topologicalKrullDim_closure_sdiff_lt hne
    (ne_top_of_le_ne_top (topologicalKrullDim_ne_top_of_locallyOfFiniteType f)
      (topologicalKrullDim_subspace_le X (closure s)))

/-- In a locally Noetherian scheme, the complement of a dense open `U` satisfies
`dim (X ∖ U) + 1 ≤ dim X`. Every irreducible component has nonempty interior, so the dense open
`U` meets it. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.topologicalKrullDim_compl_add_one_le_of_dense
    {X : Scheme.{u}} [IsLocallyNoetherian X] (U : X.Opens) (hU : Dense (U : Set X)) :
    topologicalKrullDim ↥(U : Set X)ᶜ + 1 ≤ topologicalKrullDim X :=
  U.isOpen.topologicalKrullDim_compl_add_one_le fun _ hC ↦
    (hU.inter_open_nonempty _ isOpen_interior
      (nonempty_interior_of_mem_irreducibleComponents hC)).mono
      (Set.inter_subset_inter_left _ interior_subset)

end AlgebraicGeometry

end TauCeti
