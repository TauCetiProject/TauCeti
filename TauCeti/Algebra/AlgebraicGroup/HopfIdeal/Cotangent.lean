/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation

/-!
# The conormal sequence of a closed affine subgroup

Let `I` be a Hopf ideal of a commutative Hopf algebra `H`. The quotient map `H ⟶ H/I` induces a
surjection on augmentation cotangent spaces. Its kernel is the image of `I` in the ambient
cotangent space, the conormal space of the corresponding closed subgroup at the identity. Thus
there is a short exact sequence over any commutative base ring

`N* ⟶ Tₑ*G ⟶ Tₑ*V(I) ⟶ 0`.

Dualizing recovers the injective differential constructed in
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent`. In finite dimension, rank-nullity gives
`dim Lie(V(I)) + dim N* = dim Lie(G)`.

## Main declarations

* `TauCeti.HopfIdeal.conormalSubspace`: the image of the defining Hopf ideal in the ambient
  augmentation cotangent space.
* `TauCeti.HopfIdeal.quotientCotangentMap`: the map on cotangent spaces induced by the quotient,
  the general cotangent map `TauCeti.Bialgebra.cotangentSpaceMap` of the quotient morphism.
* `TauCeti.HopfIdeal.quotientCotangentMap_toCotangent`: the quotient map on an augmentation-ideal
  representative.
* `TauCeti.HopfIdeal.cotangentLinearEquiv_comp_quotientCotangentMap`: dualizing the cotangent map
  gives the differential of the closed-subgroup inclusion.
* `TauCeti.HopfIdeal.quotientCotangentMap_surjective`: right exactness of the conormal sequence.
* `TauCeti.HopfIdeal.instFiniteCotangentSpaceQuotient`: the cotangent space of a closed
  subgroup is a finite module if that of the ambient group is.
* `TauCeti.HopfIdeal.ker_quotientCotangentMap`: its kernel is the conormal subspace.
* `TauCeti.HopfIdeal.quotientLieHom_surjective_iff_conormalSubspace_eq_bot`: the
  closed-subgroup differential is onto exactly when its conormal space vanishes.
* `TauCeti.HopfIdeal.conormalSubspace_eq_bot_iff_toIdeal_le_sq_augmentationIdeal`: conormal
  vanishing means that the defining ideal has no linear term at the identity.
* `TauCeti.HopfIdeal.instFiniteLieSubalgebra`, `TauCeti.HopfIdeal.instProjectiveLieSubalgebra`: if
  the cotangent space of the closed subgroup is finite projective, so is its Lie algebra.
* `TauCeti.HopfIdeal.finrank_quotientLie_add_finrank_conormal`: the resulting dimension formula,
  if the ambient cotangent space is finite-dimensional.
* `TauCeti.HopfIdeal.finrank_quotientLie_le`: under the same hypothesis, the resulting
  closed-subgroup dimension bound.
* `TauCeti.HopfIdeal.exists_maximal_finrank_quotientLie`: if the ambient cotangent space is
  finite-dimensional, every nonempty family of closed subgroups contains one of maximal Lie
  dimension.
* `TauCeti.HopfIdeal.finrank_quotientLie_antitone`: if the ambient cotangent space is
  finite-dimensional, inclusion of closed subgroups cannot increase Lie dimension.

## References

J. S. Milne, *Algebraic Groups* (2017), §10.a; the conormal sequence is the cotangent-space
form of the tangent inclusion of a closed subgroup. The surjectivity and kernel statements are
the special cases for the quotient morphism of the general
`TauCeti.Bialgebra.cotangentSpaceMap_surjective` and
`TauCeti.Bialgebra.ker_cotangentSpaceMap_of_surjective`.
-/

public section

namespace TauCeti

namespace HopfIdeal

universe u v w

variable {k : Type u} {H : Type v}

section Ring

variable [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- A Hopf ideal is contained in the augmentation ideal. -/
private theorem toIdeal_le_augmentationIdeal (I : HopfIdeal k H) :
    I.toIdeal ≤ Bialgebra.AugmentationIdeal k H := by
  have hI := toIdeal_le_toIdeal.mpr I.le_augmentation
  rw [augmentation_toIdeal] at hI
  exact hI

/-- The image of a closed subgroup's defining Hopf ideal in the ambient augmentation cotangent
space. This is the conormal space at the identity, equivalently
`I / (I ∩ (ker ε)²)` embedded in `(ker ε) / (ker ε)²`. -/
noncomputable def conormalSubspace (I : HopfIdeal k H) :
    Submodule k (Bialgebra.CotangentSpace k H) :=
  (I.toIdeal.restrictScalars k).map (Bialgebra.cotangentMap k H)

/-- Membership in the conormal subspace means being represented by an element of the defining
Hopf ideal. -/
@[simp]
theorem mem_conormalSubspace_iff (I : HopfIdeal k H)
    (x : Bialgebra.CotangentSpace k H) :
    x ∈ conormalSubspace I ↔
      ∃ y : H, y ∈ I.toIdeal ∧ Bialgebra.cotangentMap k H y = x := by
  rw [conormalSubspace, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- Enlarging the defining Hopf ideal enlarges the conormal space of the corresponding closed
subgroup at the identity. -/
theorem conormalSubspace_mono {I J : HopfIdeal k H} (hIJ : I ≤ J) :
    conormalSubspace I ≤ conormalSubspace J := by
  rw [conormalSubspace, conormalSubspace]
  exact Submodule.map_mono (Submodule.restrictScalars_mono k
    (HopfIdeal.toIdeal_le_toIdeal.mpr hIJ))

/-- The map on augmentation cotangent spaces induced by the quotient `H ⟶ H/I`: the cotangent
map of the quotient bialgebra morphism. -/
noncomputable def quotientCotangentMap (I : HopfIdeal k H) :
    Bialgebra.CotangentSpace k H →ₗ[k]
      Bialgebra.CotangentSpace k (H ⧸ I.toIdeal) :=
  Bialgebra.cotangentSpaceMap (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)

/-- The quotient cotangent map sends the first-order displacement of `x` to the first-order
displacement of its quotient class. -/
theorem quotientCotangentMap_cotangentMap (I : HopfIdeal k H) (x : H) :
    quotientCotangentMap I (Bialgebra.cotangentMap k H x) =
      Bialgebra.cotangentMap k (H ⧸ I.toIdeal) (Ideal.Quotient.mkₐ k I.toIdeal x) := by
  rw [quotientCotangentMap, Bialgebra.cotangentSpaceMap_cotangentMap,
    Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- The quotient cotangent map sends the class of an augmentation-ideal element to the class of
its image in the quotient. -/
@[simp]
theorem quotientCotangentMap_toCotangent (I : HopfIdeal k H)
    (x : Bialgebra.AugmentationIdeal k H) :
    quotientCotangentMap I
        ((Bialgebra.AugmentationIdeal k H).toCotangent x) =
      (Bialgebra.AugmentationIdeal k (H ⧸ I.toIdeal)).toCotangent
        ⟨algebraMap H (H ⧸ I.toIdeal) x, by
          have hx : Coalgebra.counit (R := k) (x : H) = 0 := x.property
          rw [Bialgebra.AugmentationIdeal, RingHom.mem_ker]
          simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Ideal.Quotient.algebraMap_eq, Bialgebra.counitAlgHom_apply,
            Bialgebra.Quotient.counit_mk] using hx⟩ := by
  rw [← Bialgebra.cotangentMap_augmentation, quotientCotangentMap_cotangentMap,
    ← Bialgebra.cotangentMap_augmentation, Ideal.Quotient.mkₐ_eq_mk]
  simp only [Ideal.Quotient.algebraMap_eq]

/-- Under cotangent duality, precomposition by the quotient cotangent map is the differential
of the closed-subgroup inclusion. -/
@[simp]
theorem cotangentLinearEquiv_comp_quotientCotangentMap
    {B : Type w} [CommRing B] [Algebra k B] (I : HopfIdeal k H)
    (f : Bialgebra.CotangentSpace k (H ⧸ I.toIdeal) →ₗ[k] B) :
    quotientLieHom (B := B) I
        (Derivation.cotangentLinearEquiv (R := k) (A := H ⧸ I.toIdeal) (B := B) f) =
      Derivation.cotangentLinearEquiv (R := k) (A := H) (B := B)
        (f.comp (quotientCotangentMap I)) := by
  rw [quotientLieHom_apply, quotientCotangentMap]
  exact (Derivation.cotangentLinearEquiv_comp_cotangentSpaceMap _ f).symm

/-- The map from the ambient cotangent space to the closed subgroup's cotangent space is
surjective. -/
theorem quotientCotangentMap_surjective (I : HopfIdeal k H) :
    Function.Surjective (quotientCotangentMap I) :=
  Bialgebra.cotangentSpaceMap_surjective (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal)

/-- The cotangent space of a closed subgroup at the identity is a finite module if that of the
ambient group is, as a quotient of it. -/
instance instFiniteCotangentSpaceQuotient (I : HopfIdeal k H)
    [Module.Finite k (Bialgebra.CotangentSpace k H)] :
    Module.Finite k (Bialgebra.CotangentSpace k (H ⧸ I.toIdeal)) :=
  .of_surjective _ (quotientCotangentMap_surjective I)

/-- The kernel of the quotient cotangent map is exactly the conormal subspace, giving the
exact conormal sequence of a closed affine subgroup at the identity. -/
theorem ker_quotientCotangentMap (I : HopfIdeal k H) :
    LinearMap.ker (quotientCotangentMap I) = conormalSubspace I := by
  have hker : RingHom.ker
      (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal : H →+* H ⧸ I.toIdeal) = I.toIdeal := by
    ext x
    rw [RingHom.mem_ker, RingHom.coe_coe, Bialgebra.Quotient.mkBialgHom_apply,
      Ideal.Quotient.eq_zero_iff_mem]
  rw [quotientCotangentMap, Bialgebra.ker_cotangentSpaceMap_of_surjective
    (Bialgebra.Quotient.mkBialgHom_surjective (R := k) I.toIdeal), hker, conormalSubspace]

/-- A closed subgroup has zero conormal space at the identity exactly when every element of its
defining ideal vanishes to second order there. -/
@[simp]
theorem conormalSubspace_eq_bot_iff_toIdeal_le_sq_augmentationIdeal
    (I : HopfIdeal k H) :
    conormalSubspace I = ⊥ ↔
      I.toIdeal ≤ Bialgebra.AugmentationIdeal k H ^ 2 := by
  constructor
  · intro hconormal x hx
    have hxconormal : Bialgebra.cotangentMap k H x ∈ conormalSubspace I :=
      (mem_conormalSubspace_iff I _).2 ⟨x, hx, rfl⟩
    rw [hconormal, Submodule.mem_bot] at hxconormal
    let x' : Bialgebra.AugmentationIdeal k H :=
      ⟨x, toIdeal_le_augmentationIdeal I hx⟩
    rw [Bialgebra.cotangentMap_augmentation (x := x')] at hxconormal
    exact
      ((Bialgebra.AugmentationIdeal k H).toCotangent_eq_zero x').1 hxconormal
  · intro hsquare
    apply le_bot_iff.1
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_conormalSubspace_iff I y).1 hy
    let x' : Bialgebra.AugmentationIdeal k H :=
      ⟨x, toIdeal_le_augmentationIdeal I hx⟩
    rw [Bialgebra.cotangentMap_augmentation (x := x'), Submodule.mem_bot,
      Ideal.toCotangent_eq_zero]
    exact hsquare hx

section LieSubalgebra

variable {B : Type w} [CommRing B] [Algebra k B] (I : HopfIdeal k H)
  [Module.Finite k (Bialgebra.CotangentSpace k (H ⧸ I.toIdeal))]
  [Module.Projective k (Bialgebra.CotangentSpace k (H ⧸ I.toIdeal))]

/-- The Lie algebra of a closed subgroup is a finite module if the cotangent space of the subgroup
at the identity is finite projective. -/
instance instFiniteLieSubalgebra : Module.Finite B (I.lieSubalgebra (B := B)) :=
  Module.Finite.equiv <|
    (Derivation.tangentScalarExtensionEquiv (R := k) (A := H ⧸ I.toIdeal) (B := B)).trans
      (I.quotientLieEquiv (B := B)).toLinearEquiv

/-- The Lie algebra of a closed subgroup is a projective module if the cotangent space of the
subgroup at the identity is finite projective. -/
instance instProjectiveLieSubalgebra : Module.Projective B (I.lieSubalgebra (B := B)) :=
  Module.Projective.of_equiv <|
    (Derivation.tangentScalarExtensionEquiv (R := k) (A := H ⧸ I.toIdeal) (B := B)).trans
      (I.quotientLieEquiv (B := B)).toLinearEquiv

end LieSubalgebra

end Ring

section Field

variable [Field k] [CommRing H] [HopfAlgebra k H]

/-- The differential of a closed-subgroup inclusion is surjective exactly when the subgroup has
zero conormal space at the identity. Equivalently, the inclusion is an infinitesimal equality at
the identity. -/
theorem quotientLieHom_surjective_iff_conormalSubspace_eq_bot
    (I : HopfIdeal k H) :
    Function.Surjective (quotientLieHom (B := k) I) ↔
      conormalSubspace I = ⊥ := by
  rw [← ker_quotientCotangentMap, LinearMap.ker_eq_bot]
  simpa only [Function.Surjective, quotientLieHom_apply, quotientCotangentMap] using
    (BialgHom.cotangentSpaceMap_injective_iff_derivationComp_surjective
      (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).symm

/-- The kernel of a Hopf-algebra morphism has zero conormal space when the differential of the
morphism is surjective. -/
theorem conormalSubspace_ker_eq_bot_of_derivationCompLieHom_surjective
    {K : Type w} [CommRing K] [HopfAlgebra k K] (f : H →ₐc[k] K)
    (hdf : Function.Surjective (derivationCompLieHom (B := k) f)) :
    conormalSubspace (ker f) = ⊥ := by
  have hinj := f.cotangentSpaceMap_injective_iff_derivationComp_surjective.mpr
    (by simpa only [Function.Surjective, derivationCompLieHom_apply] using hdf)
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (mem_conormalSubspace_iff _ y).1 hy
  apply hinj
  rw [Bialgebra.cotangentSpaceMap_cotangentMap, map_zero]
  have hfx : f x = 0 := (mem_ker f).mp hx
  rw [hfx, map_zero]

/-- In finite dimension, the dimension of the closed subgroup's cotangent space plus its
conormal dimension is the dimension of the ambient cotangent space. -/
theorem finrank_quotientCotangent_add_finrank_conormal (I : HopfIdeal k H)
    [FiniteDimensional k (Bialgebra.CotangentSpace k H)] :
    Module.finrank k (Bialgebra.CotangentSpace k (H ⧸ I.toIdeal)) +
        Module.finrank k (conormalSubspace I) =
      Module.finrank k (Bialgebra.CotangentSpace k H) := by
  rw [← LinearMap.finrank_range_add_finrank_ker (quotientCotangentMap I),
    ker_quotientCotangentMap]
  rw [LinearMap.range_eq_top.mpr (quotientCotangentMap_surjective I),
    finrank_top]

/-- For a finite-dimensional ambient cotangent space, the Lie algebra dimension of a closed
subgroup plus its conormal dimension is the Lie algebra dimension of the ambient group. -/
theorem finrank_quotientLie_add_finrank_conormal (I : HopfIdeal k H)
    [FiniteDimensional k (Bialgebra.CotangentSpace k H)] :
    Module.finrank k
          (Derivation k (H ⧸ I.toIdeal)
            (Bialgebra.CounitAlgebra k (H ⧸ I.toIdeal) k)) +
        Module.finrank k (conormalSubspace I) =
      Module.finrank k
        (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  have hquotient :
      Module.finrank k
          (Derivation k (H ⧸ I.toIdeal)
            (Bialgebra.CounitAlgebra k (H ⧸ I.toIdeal) k)) =
        Module.finrank k (Bialgebra.CotangentSpace k (H ⧸ I.toIdeal)) :=
    Derivation.finrank_eq_finrank_cotangentSpace
      (k := k) (H := H ⧸ I.toIdeal)
  have hambient :
      Module.finrank k
          (Derivation k H (Bialgebra.CounitAlgebra k H k)) =
        Module.finrank k (Bialgebra.CotangentSpace k H) :=
    Derivation.finrank_eq_finrank_cotangentSpace (k := k) (H := H)
  rw [hquotient, hambient]
  exact finrank_quotientCotangent_add_finrank_conormal I

/-- The Lie dimension of a closed subgroup is at most the Lie dimension of the ambient affine
group when the ambient cotangent space is finite-dimensional. -/
theorem finrank_quotientLie_le (I : HopfIdeal k H)
    [FiniteDimensional k (Bialgebra.CotangentSpace k H)] :
    Module.finrank k
        (Derivation k (H ⧸ I.toIdeal)
          (Bialgebra.CounitAlgebra k (H ⧸ I.toIdeal) k)) ≤
      Module.finrank k
        (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  have h := finrank_quotientLie_add_finrank_conormal I
  omega

/-- If the ambient cotangent space is finite-dimensional, every nonempty family of closed affine
subgroups contains one of maximal Lie dimension.

The family is specified by a predicate on its defining Hopf ideals. Its attained dimensions lie
in the finite interval from zero to the Lie dimension of the ambient group, so a maximum exists
without any finiteness assumption on the family itself. -/
theorem exists_maximal_finrank_quotientLie
    [FiniteDimensional k (Bialgebra.CotangentSpace k H)]
    (P : HopfIdeal k H → Prop) (hP : ∃ I, P I) :
    ∃ I : HopfIdeal k H, P I ∧
      ∀ J : HopfIdeal k H, P J →
        Module.finrank k
            (Derivation k (H ⧸ J.toIdeal)
              (Bialgebra.CounitAlgebra k (H ⧸ J.toIdeal) k)) ≤
          Module.finrank k
            (Derivation k (H ⧸ I.toIdeal)
              (Bialgebra.CounitAlgebra k (H ⧸ I.toIdeal) k)) := by
  let dimensions : Set ℕ := {n | ∃ I : HopfIdeal k H, P I ∧
    Module.finrank k
      (Derivation k (H ⧸ I.toIdeal)
        (Bialgebra.CounitAlgebra k (H ⧸ I.toIdeal) k)) = n}
  have hdimensions_finite : dimensions.Finite := by
    apply (Set.finite_Iic
      (Module.finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)))).subset
    rintro n ⟨I, _, rfl⟩
    exact finrank_quotientLie_le I
  have hdimensions_nonempty : dimensions.Nonempty := by
    obtain ⟨I, hI⟩ := hP
    exact ⟨_, I, hI, rfl⟩
  obtain ⟨n, hn, hnmax⟩ :=
    Set.exists_max_image dimensions id hdimensions_finite hdimensions_nonempty
  obtain ⟨I, hI, hIn⟩ := hn
  refine ⟨I, hI, fun J hJ ↦ ?_⟩
  have hJmem : Module.finrank k
      (Derivation k (H ⧸ J.toIdeal)
        (Bialgebra.CounitAlgebra k (H ⧸ J.toIdeal) k)) ∈ dimensions :=
    ⟨J, hJ, rfl⟩
  simpa only [id_eq, hIn] using hnmax _ hJmem

/-- If the ambient cotangent space is finite-dimensional, Lie dimension is antitone in the defining
Hopf ideal: if `I ≤ J`, then the closed subgroup cut out by `J` is contained in the one cut out by
`I`, so its Lie dimension is no larger. -/
theorem finrank_quotientLie_antitone
    [FiniteDimensional k (Bialgebra.CotangentSpace k H)] :
    Antitone fun I : HopfIdeal k H ↦
      Module.finrank k
        (Derivation k (H ⧸ I.toIdeal)
          (Bialgebra.CounitAlgebra k (H ⧸ I.toIdeal) k)) := by
  intro I J hIJ
  dsimp only
  have hI := finrank_quotientLie_add_finrank_conormal I
  have hJ := finrank_quotientLie_add_finrank_conormal J
  have hconormal : Module.finrank k (conormalSubspace I) ≤
      Module.finrank k (conormalSubspace J) :=
    Submodule.finrank_mono (conormalSubspace_mono hIJ)
  omega

end Field

end HopfIdeal

end TauCeti
