/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Equalizer
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.RingTheory.Derivation.Ideal

/-!
# The Lie algebra of a closed affine subgroup

A Hopf ideal `I` in a commutative Hopf algebra `H` presents the closed affine subgroup
`Spec (H ⧸ I) ↪ Spec H`. The differential of this inclusion is contravariantly induced by the
quotient bialgebra morphism `H → H ⧸ I`. This file identifies that differential as an injective
Lie algebra morphism and characterizes its image: it consists exactly of the counit-valued
derivations of `H` which vanish on `I`.

Thus the Lie algebra of the closed subgroup is canonically a Lie subalgebra of the Lie algebra of
the ambient group.

## Main declarations

* `TauCeti.HopfIdeal.quotientLieHom`: the coefficient-linear differential of the closed-subgroup
  inclusion.
* `TauCeti.HopfIdeal.lieSubalgebra`: its image in the ambient Lie algebra.
* `TauCeti.HopfIdeal.comap_cotangentLinearEquiv_lieSubalgebra`: under cotangent duality it is the
  image of the differential `Derivation.dualCotangentMap` of the inclusion.
* `TauCeti.HopfIdeal.derivationCompLieHom_mkQuotient`: the differential of the quotient morphism of
  the category of commutative Hopf algebras.
* `TauCeti.HopfIdeal.mem_lieSubalgebra_iff`,
  `TauCeti.HopfIdeal.mem_lieSubalgebra_iff_of_toIdeal_eq_span`: membership means vanishing on the
  Hopf ideal, or just on a chosen set of ideal generators.
* `TauCeti.HopfIdeal.lieSubalgebra_antitone`: a smaller closed subgroup has a smaller Lie
  algebra.
* `TauCeti.HopfIdeal.adDerivation_mem_lieSubalgebra`: the points of a closed subgroup preserve
  its Lie algebra under the adjoint action.
* `TauCeti.HopfIdeal.mapValueLinear_mem_lieSubalgebra`: changing coefficients along a linear map
  preserves the tangent Lie algebra.
* `TauCeti.HopfIdeal.mapValueLinear_mem_lieSubalgebra_iff`,
  `TauCeti.HopfIdeal.mapValue_mem_lieSubalgebra_iff`: membership in the tangent Lie algebra can be
  tested after an injective linear map, or algebra homomorphism, of coefficients.
* `TauCeti.HopfIdeal.dualNumberPoint_mem_quotientPointsSubgroup_iff`,
  `TauCeti.HopfIdeal.dualNumberTangentEquiv_mem_lieSubalgebra_iff`: the points `1 + ε x` of a
  closed subgroup, and its Lie algebra over the dual numbers.
* `TauCeti.HopfIdeal.mem_lieSubalgebra_sup_iff`, `TauCeti.HopfIdeal.mem_lieSubalgebra_sSup_iff`: a
  derivation lies in the tangent Lie algebra of an intersection of two, or arbitrarily many, closed
  subgroups exactly when it lies in the tangent Lie algebra of each.
* `TauCeti.HopfIdeal.mem_lieSubalgebra_equalizer_iff`: the Lie algebra of an equalizer is the
  equalizer of the differentials.
* `TauCeti.HopfIdeal.quotientLieEquiv`: the closed subgroup's Lie algebra is Lie-equivalent to
  that image.
* `TauCeti.HopfIdeal.quotientLieHom_quotientLieEquiv_symm` and
  `TauCeti.HopfIdeal.quotientLieEquiv_symm_mapValue`: the inverse equivalence is a section of the
  differential, and it commutes with extension of the coefficient algebra.
* `TauCeti.HopfIdeal.lie_eq_zero_of_mem_lieSubalgebra`: the Lie algebra of a commutative closed
  subgroup is abelian.
* `TauCeti.HopfIdeal.lieSubalgebra_map`: tangent Lie algebras commute with inverse images of
  closed subgroups under arbitrary group homomorphisms.
* `TauCeti.HopfIdeal.derivationComp_mem_lieSubalgebra_of_forall_eq_zero`: the differential of a
  homomorphism that factors through a closed subgroup has values in its tangent Lie algebra.
* `TauCeti.HopfIdeal.derivationComp_mem_lieSubalgebra_comapOfSurjective_iff`: along a closed
  immersion, the differential identifies the tangent Lie algebra of a closed subgroup with that of
  its image.
* `BialgHom.lieSubalgebra_kerOfSurjective`: the closed subgroup cut out by the kernel of a
  surjective coordinate map has the image of the differential as its Lie algebra.
* `TauCeti.HopfIdeal.lieSubalgebra_comapOfSurjective`: the Lie algebra of the image of a closed
  subgroup under a closed immersion is the image of its Lie algebra.

## References

This is the affine coordinate-ring description in J. S. Milne, *Algebraic Groups* (2017),
§10.a: the tangent space of a closed subgroup is the subspace of tangent derivations annihilating
its defining ideal. The Lie bracket and differential use Tau Ceti's convolution-derivation API;
the quotient Hopf algebra itself is Mathlib's `Bialgebra.Quotient` construction.
-/

public section

namespace TauCeti

open _root_.Coalgebra

universe u v w

namespace HopfIdeal

variable {R : Type u} {H : Type v} {B : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [CommRing B] [Algebra R B]

/-- The differential of the closed-subgroup inclusion presented by a Hopf ideal `I`.

On coordinate rings the inclusion is represented by the quotient bialgebra morphism
`H → H ⧸ I`; the differential therefore sends a derivation of the quotient to its
precomposition with the quotient map. -/
noncomputable def quotientLieHom (I : HopfIdeal R H) :
    Derivation R (H ⧸ I.toIdeal)
        (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B) →ₗ⁅B⁆
      Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  derivationCompLieHom (B := B) (Bialgebra.Quotient.mkBialgHom I.toIdeal)

/-- The differential of a closed-subgroup inclusion is precomposition with the quotient map. -/
theorem quotientLieHom_apply (I : HopfIdeal R H)
    (d : Derivation R (H ⧸ I.toIdeal)
      (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B)) :
    quotientLieHom I d =
      derivationComp (Bialgebra.Quotient.mkBialgHom I.toIdeal) d := by
  exact derivationCompLieHom_apply _ _

/-- The differential of a closed-subgroup inclusion intertwines the adjoint actions. -/
@[simp]
theorem quotientLieHom_adDerivation (I : HopfIdeal R H)
    (g : WithConv ((H ⧸ I.toIdeal) →ₐ[R]
      Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B))
    (d : Derivation R (H ⧸ I.toIdeal)
      (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B)) :
    quotientLieHom I (Derivation.adDerivation B g d) =
      Derivation.adDerivation B
        (BialgHom.mapDomain (A := Bialgebra.CounitAlgebra R H B)
          (Bialgebra.Quotient.mkBialgHom I.toIdeal) g)
        (quotientLieHom I d) := by
  rw [quotientLieHom_apply, quotientLieHom_apply]
  exact derivationComp_adDerivation _ g d

/-- The closed-subgroup differential acts by precomposition with the quotient map. -/
@[simp]
lemma quotientLieHom_apply_apply (I : HopfIdeal R H)
    (d : Derivation R (H ⧸ I.toIdeal)
      (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B)) (x : H) :
    quotientLieHom I d x =
      Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B
        (d (Ideal.Quotient.mkₐ R I.toIdeal x)) := by
  simp [quotientLieHom]
  rfl

/-- The closed-subgroup differential commutes with extension of the coefficient algebra. -/
@[simp]
theorem quotientLieHom_mapValue (I : HopfIdeal R H)
    {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (d : Derivation R (H ⧸ I.toIdeal)
      (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B)) :
    quotientLieHom I (Derivation.mapValue φ d) =
      Derivation.mapValue φ (quotientLieHom I d) := by
  ext x
  simp only [quotientLieHom_apply_apply, Derivation.mapValue_apply]
  exact Bialgebra.CounitAlgebra.algEquivSelf_map φ _

/-- The differential of a closed-subgroup inclusion is injective. -/
theorem quotientLieHom_injective (I : HopfIdeal R H) :
    Function.Injective (quotientLieHom (B := B) I) :=
  derivationCompLieHom_injective_of_surjective
    (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    Ideal.Quotient.mk_surjective

/-- The Lie subalgebra of the ambient tangent Lie algebra cut out by a Hopf ideal.

It is defined intrinsically as the range of the closed-subgroup differential; membership is
characterized without reference to this range by `mem_lieSubalgebra_iff`. -/
noncomputable def lieSubalgebra (I : HopfIdeal R H) :
    LieSubalgebra B (Derivation R H (Bialgebra.CounitAlgebra R H B)) :=
  (quotientLieHom (B := B) I).range

/-- The Lie subalgebra cut out by a Hopf ideal is the range of its quotient differential. -/
theorem lieSubalgebra_eq_range (I : HopfIdeal R H) :
    I.lieSubalgebra (B := B) = (I.quotientLieHom (B := B)).range := (rfl)

/-- Under cotangent duality, the Lie algebra of a closed subgroup is the image of the differential
of its inclusion. -/
theorem comap_cotangentLinearEquiv_lieSubalgebra (I : HopfIdeal R H) :
    (I.lieSubalgebra (B := R)).toSubmodule.comap
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap =
      LinearMap.range
        (Derivation.dualCotangentMap (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) := by
  rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_symm_eq_iff, I.lieSubalgebra_eq_range,
    LieHom.range_toSubmodule]
  exact LinearMap.map_range_eq_range_of_comp_eq _
    (Derivation.cotangentLinearEquiv (R := R) (B := R)).surjective <| LinearMap.ext fun y ↦
      (I.quotientLieHom_apply _).trans (Derivation.cotangentLinearEquiv_dualCotangentMap _ y).symm

/-- The differential of the quotient morphism `H ⟶ H ⧸ I` is the inclusion of the Lie algebra of the
closed subgroup. -/
-- Not a `simp` lemma: `mkQuotient` is an abbreviation, so `simp` rewrites its `hom` first.
theorem derivationCompLieHom_mkQuotient {H : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R H) :
    derivationCompLieHom (B := B) (CommHopfAlgCat.mkQuotient H I).hom = quotientLieHom I :=
  LieHom.ext fun d ↦ by
    rw [derivationCompLieHom_apply, quotientLieHom_apply, CommHopfAlgCat.hom_mkQuotient]

/-- The `R`-linear identification between the two copies of the coefficient ring used by the
ambient Hopf algebra and its quotient. -/
private noncomputable def coefficientLinearEquiv (I : HopfIdeal R H) :
    Bialgebra.CounitAlgebra R H B ≃ₗ[R]
      Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B :=
  (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearEquiv.trans
    (Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B).symm.toLinearEquiv

/-- The coefficient identification is the identity after forgetting the indexing Hopf algebra. -/
private lemma coefficientLinearEquiv_apply (I : HopfIdeal R H)
    (b : Bialgebra.CounitAlgebra R H B) :
    Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B
        (coefficientLinearEquiv I b) =
      Bialgebra.CounitAlgebra.algEquivSelf R H B b := by
  -- The composition is definitionally `old copy → B → new copy`; the public inverse law of the
  -- second equivalence is the stable way to discharge the synonym transport.
  change Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B
      ((Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B).symm
        (Bialgebra.CounitAlgebra.algEquivSelf R H B b)) =
    Bialgebra.CounitAlgebra.algEquivSelf R H B b
  exact (Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B).apply_symm_apply _

/-- The coefficient identification intertwines the scalar actions through the quotient map. -/
private lemma coefficientLinearEquiv_smul (I : HopfIdeal R H) (x : H)
    (b : Bialgebra.CounitAlgebra R H B) :
    coefficientLinearEquiv I (x • b) =
      Ideal.Quotient.mkₐ R I.toIdeal x • coefficientLinearEquiv I b := by
  apply (Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B).injective
  calc
    Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B
          (coefficientLinearEquiv I (x • b)) =
        Bialgebra.CounitAlgebra.algEquivSelf R H B (x • b) :=
      coefficientLinearEquiv_apply I (x • b)
    _ = algebraMap R B (counit (R := R) x) *
          Bialgebra.CounitAlgebra.algEquivSelf R H B b := by
      rw [Algebra.smul_def, map_mul, Bialgebra.CounitAlgebra.algebraMap_apply]
      rw [Bialgebra.CounitAlgebra.algEquivSelf_apply R H B
        (algebraMap R B (counit (R := R) x))]
    _ = algebraMap R B
          (counit (R := R) (Ideal.Quotient.mkₐ R I.toIdeal x)) *
            Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B
              (coefficientLinearEquiv I b) := by
      rw [coefficientLinearEquiv_apply]
      congr 1
    _ = Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B
          (Ideal.Quotient.mkₐ R I.toIdeal x • coefficientLinearEquiv I b) := by
      rw [Algebra.smul_def, map_mul, Bialgebra.CounitAlgebra.algebraMap_apply]
      rw [Bialgebra.CounitAlgebra.algEquivSelf_apply R (H ⧸ I.toIdeal) B
        (algebraMap R B (counit (R := R) (Ideal.Quotient.mkₐ R I.toIdeal x)))]

/-- A derivation which vanishes on `I` descends to the quotient `H ⧸ I`.

This is the linear quotient universal property together with the Leibniz rule on representatives.
It is an implementation of the reverse implication in `mem_lieSubalgebra_iff`; the canonical
public inverse is packaged by `quotientLieEquiv`. -/
private noncomputable def descendDerivation (I : HopfIdeal R H)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (hd : ∀ x ∈ I.toIdeal, d x = 0) :
    Derivation R (H ⧸ I.toIdeal)
      (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B) :=
  Derivation.mk'
    ((I.toIdeal.restrictScalars R).liftQ
      ((coefficientLinearEquiv I).toLinearMap.comp d.toLinearMap) fun x hx => by
      rw [LinearMap.mem_ker]
      exact (coefficientLinearEquiv I).map_eq_zero_iff.mpr (hd x hx))
    fun q₁ q₂ => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I.toIdeal q₁
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I.toIdeal q₂
      -- The quotient lift computes on representatives, but its application is hidden behind
      -- `Derivation.mk'`; restate that stable pointwise formula before using the public API.
      change coefficientLinearEquiv I (d (x * y)) =
        Ideal.Quotient.mkₐ R I.toIdeal x • coefficientLinearEquiv I (d y) +
          Ideal.Quotient.mkₐ R I.toIdeal y • coefficientLinearEquiv I (d x)
      rw [d.leibniz, map_add]
      rw [coefficientLinearEquiv_smul, coefficientLinearEquiv_smul]

/-- The descended derivation evaluates on a quotient class as the original derivation. -/
private lemma descendDerivation_mk (I : HopfIdeal R H)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (hd : ∀ x ∈ I.toIdeal, d x = 0) (x : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B
        (descendDerivation I d hd (Ideal.Quotient.mkₐ R I.toIdeal x)) =
      Bialgebra.CounitAlgebra.algEquivSelf R H B (d x) := by
  -- As above, this is the quotient-lift computation hidden behind `Derivation.mk'`.
  change Bialgebra.CounitAlgebra.algEquivSelf R (H ⧸ I.toIdeal) B
      (coefficientLinearEquiv I (d x)) =
    Bialgebra.CounitAlgebra.algEquivSelf R H B (d x)
  exact coefficientLinearEquiv_apply I (d x)

/-- A tangent derivation belongs to the Lie algebra of the closed subgroup defined by `I`
exactly when it vanishes on the defining Hopf ideal. -/
@[simp]
theorem mem_lieSubalgebra_iff (I : HopfIdeal R H)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    d ∈ lieSubalgebra (B := B) I ↔ ∀ x ∈ I.toIdeal, d x = 0 := by
  constructor
  · rw [lieSubalgebra, LieHom.mem_range]
    rintro ⟨e, rfl⟩ x hx
    rw [quotientLieHom_apply_apply]
    have hqx : Ideal.Quotient.mkₐ R I.toIdeal x = 0 := by
      simpa only [Ideal.Quotient.mkₐ_eq_mk] using
        (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    rw [hqx, map_zero]
    exact Bialgebra.CounitAlgebra.algEquivSelf_apply R (H ⧸ I.toIdeal) B 0
  · intro hd
    rw [lieSubalgebra, LieHom.mem_range]
    refine ⟨descendDerivation I d hd, Derivation.ext fun x => ?_⟩
    rw [quotientLieHom_apply_apply]
    exact (descendDerivation_mk I d hd x).trans
      (Bialgebra.CounitAlgebra.algEquivSelf_apply R H B (d x))

/-- The Lie algebra of a closed subgroup is stable under the adjoint action of the points of that
subgroup. For a normal subgroup the point may be an arbitrary point of the ambient group, see
`TauCeti.HopfIdeal.IsNormal.adDerivation_mem_lieSubalgebra`. -/
theorem adDerivation_mem_lieSubalgebra (I : HopfIdeal R H)
    {g : WithConv (H →ₐ[R] Bialgebra.CounitAlgebra R H B)} (hg : ∀ x ∈ I, g.ofConv x = 0)
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)} (hd : d ∈ I.lieSubalgebra (B := B)) :
    Derivation.adDerivation B g d ∈ I.lieSubalgebra (B := B) := by
  rw [lieSubalgebra_eq_range, LieHom.mem_range] at hd ⊢
  obtain ⟨d', rfl⟩ := hd
  obtain ⟨g', rfl⟩ := I.mem_range_mapDomain_mkBialgHom_iff.mpr hg
  -- The point `g'` has values in the counit algebra of `H`, and `quotientLieHom_adDerivation` takes
  -- one with values in that of `H ⧸ I`. Both are `B` with the same `R`-algebra structure.
  exact ⟨Derivation.adDerivation B (A := H ⧸ I.toIdeal) g' d', quotientLieHom_adDerivation I g' d'⟩

/-- Changing coefficients along a linear map preserves the tangent Lie algebra of a closed
subgroup. For instance a `ℚ`-linear form `ℝ → ℚ` turns a real tangent vector of a closed subgroup
over `ℚ` into a rational one. -/
theorem mapValueLinear_mem_lieSubalgebra (I : HopfIdeal R H)
    {C : Type*} [CommRing C] [Algebra R C] (f : B →ₗ[R] C)
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hd : d ∈ I.lieSubalgebra (B := B)) :
    Derivation.mapValueLinear f d ∈ I.lieSubalgebra (B := C) := by
  rw [mem_lieSubalgebra_iff] at hd ⊢
  intro x hx
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H C).injective
  rw [Derivation.algEquivSelf_mapValueLinear_apply, hd x hx, map_zero, map_zero, map_zero]

/-- Changing coefficients preserves the tangent Lie algebra of a closed subgroup. -/
theorem mapValue_mem_lieSubalgebra (I : HopfIdeal R H)
    {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hd : d ∈ I.lieSubalgebra (B := B)) :
    Derivation.mapValue φ d ∈ I.lieSubalgebra (B := C) :=
  Derivation.mapValueLinear_toLinearMap (A := H) φ ▸
    mapValueLinear_mem_lieSubalgebra I φ.toLinearMap hd

/-- **Tangency to a closed subgroup descends along injective linear maps** `f : B → C` of
coefficients: a `B`-valued tangent vector belongs to the Lie algebra of the subgroup exactly when
its image with values in `C` does. -/
theorem mapValueLinear_mem_lieSubalgebra_iff (I : HopfIdeal R H)
    {C : Type*} [CommRing C] [Algebra R C] {f : B →ₗ[R] C} (hf : Function.Injective f)
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    Derivation.mapValueLinear f d ∈ I.lieSubalgebra (B := C) ↔ d ∈ I.lieSubalgebra (B := B) := by
  rw [mem_lieSubalgebra_iff, mem_lieSubalgebra_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← map_eq_zero_iff _ (Bialgebra.CounitAlgebra.algEquivSelf R H C).injective,
    Derivation.algEquivSelf_mapValueLinear_apply, map_eq_zero_iff f hf,
    map_eq_zero_iff _ (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective]

/-- **Tangency to a closed subgroup descends along injective algebra homomorphisms** `φ : B → C` of
coefficients, the case of `mapValueLinear_mem_lieSubalgebra_iff` for change of coefficient
algebra. -/
theorem mapValue_mem_lieSubalgebra_iff (I : HopfIdeal R H)
    {C : Type*} [CommRing C] [Algebra R C] {φ : B →ₐ[R] C} (hφ : Function.Injective φ)
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    Derivation.mapValue φ d ∈ I.lieSubalgebra (B := C) ↔ d ∈ I.lieSubalgebra (B := B) :=
  Derivation.mapValueLinear_toLinearMap (A := H) φ ▸
    mapValueLinear_mem_lieSubalgebra_iff I (f := φ.toLinearMap) hφ

/-- The dual-number point of a tangent vector lies in a closed subgroup exactly when the
vector lies in that subgroup's Lie algebra. -/
theorem mem_quotientPointsSubgroup_derivationMulEquivTangentKer_iff
    (I : HopfIdeal R H) (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (derivationMulEquivTangentKer R H B (Multiplicative.ofAdd d)).val ∈
        CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
          (CommAlgCat.of R (DualNumber (Bialgebra.CounitAlgebra R H B))) ↔
      d ∈ I.lieSubalgebra (B := B) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, mem_lieSubalgebra_iff]
  constructor
  · intro h x hx
    have hz := congrArg TrivSqZeroExt.snd (h x (mem_toIdeal.mp hx))
    simpa only [derivationMulEquivTangentKer_apply_snd,
      toAdd_ofAdd, TrivSqZeroExt.snd_zero] using hz
  · intro h x hx
    apply TrivSqZeroExt.ext
    · rw [derivationMulEquivTangentKer_apply_fst]
      simp only [Bialgebra.CounitAlgebra.algebraMap_apply, I.counit_eq_zero hx,
        map_zero, TrivSqZeroExt.fst_zero]
      -- The two zeros use the inherited ring structure on the CounitAlgebra synonym
      -- and the original coefficient ring, respectively; they agree definitionally.
      rfl
    · rw [derivationMulEquivTangentKer_apply_snd]
      exact h x (mem_toIdeal.mpr hx)

/-- The dual-number point `1 + ε x`, with values in `B[ε]`, lies in a closed subgroup exactly when
the tangent vector `x` lies in that subgroup's Lie algebra. The version for points with values in
the dual numbers of the counit algebra is
`mem_quotientPointsSubgroup_derivationMulEquivTangentKer_iff`. -/
theorem dualNumberPoint_mem_quotientPointsSubgroup_iff (I : HopfIdeal R H)
    {x : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    x.dualNumberPoint ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
        (CommAlgCat.of R (DualNumber B)) ↔
      x ∈ I.lieSubalgebra (B := B) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, mem_lieSubalgebra_iff]
  refine forall₂_congr fun a ha ↦ ?_
  rw [Derivation.dualNumberPoint_apply, I.counit_eq_zero ha, map_zero,
    _root_.TrivSqZeroExt.inl_zero, zero_add,
    _root_.TrivSqZeroExt.inr_injective.eq_iff' (_root_.TrivSqZeroExt.inr_zero B),
    map_eq_zero_iff _ (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective]

/-- A tangent vector `A + ε C` over the dual numbers `B[ε]` lies in the Lie algebra of a closed
subgroup exactly when `A` and `C` do. -/
theorem dualNumberTangentEquiv_mem_lieSubalgebra_iff (I : HopfIdeal R H)
    {p : Derivation R H (Bialgebra.CounitAlgebra R H B) ×
      Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    Derivation.dualNumberTangentEquiv p ∈ I.lieSubalgebra (B := DualNumber B) ↔
      p.1 ∈ I.lieSubalgebra (B := B) ∧ p.2 ∈ I.lieSubalgebra (B := B) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · simpa using mapValue_mem_lieSubalgebra I (_root_.TrivSqZeroExt.fstHom R B B) h
  · simpa using
      mapValueLinear_mem_lieSubalgebra I ((_root_.TrivSqZeroExt.sndHom B B).restrictScalars R) h
  · rw [Derivation.dualNumberTangentEquiv_apply]
    exact add_mem (mapValue_mem_lieSubalgebra I _ h.1)
      (SMulMemClass.smul_mem _ (mapValue_mem_lieSubalgebra I _ h.2))

/-- The whole group, cut out by the zero Hopf ideal, has the whole Lie algebra. -/
@[simp]
theorem lieSubalgebra_bot : (⊥ : HopfIdeal R H).lieSubalgebra (B := B) = ⊤ := by
  rw [eq_top_iff]
  intro d _
  rw [mem_lieSubalgebra_iff]
  intro x hx
  rw [bot_toIdeal, Ideal.mem_bot] at hx
  rw [hx, map_zero]

/-- The identity subgroup has zero Lie algebra, over any commutative base ring. -/
@[simp]
theorem lieSubalgebra_augmentation :
    (augmentation R H).lieSubalgebra (B := B) = ⊥ := by
  apply eq_bot_iff.mpr
  intro d hd
  rw [mem_lieSubalgebra_iff] at hd
  rw [LieSubalgebra.mem_bot]
  ext x
  have hx := hd (x - algebraMap R H (Coalgebra.counit (R := R) x)) (by
    rw [mem_toIdeal, mem_augmentation]
    simp)
  simpa only [map_sub, d.map_algebraMap, sub_zero, _root_.zero_apply] using hx

/-- The tangent Lie algebra is antitone in the defining Hopf ideal: if `I ≤ J`, then the closed
subgroup cut out by `J` is contained in the one cut out by `I`, and so is its Lie algebra. -/
theorem lieSubalgebra_antitone :
    Antitone fun I : HopfIdeal R H ↦ I.lieSubalgebra (B := B) := by
  intro I J hIJ d hd
  rw [mem_lieSubalgebra_iff] at hd ⊢
  exact fun x hx ↦ hd x (hIJ hx)

/-- The Lie algebra of an intersection of closed subgroups is the intersection of their Lie
algebras. -/
theorem mem_lieSubalgebra_sSup_iff {s : Set (HopfIdeal R H)}
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    d ∈ (sSup s).lieSubalgebra (B := B) ↔ ∀ I ∈ s, d ∈ I.lieSubalgebra (B := B) := by
  refine ⟨fun hd I hI ↦ lieSubalgebra_antitone (le_sSup hI) hd, fun hd ↦ ?_⟩
  have h : (sSup s).toIdeal.restrictScalars R ≤ LinearMap.ker d.toLinearMap := by
    rw [sSup_toIdeal, Submodule.restrictScalars_iSup]
    exact iSup_le fun I ↦ (mem_lieSubalgebra_iff _ d).mp (hd I I.property)
  exact (mem_lieSubalgebra_iff _ d).mpr h

/-- The tangent Lie algebra cut out by a join of Hopf ideals consists of the derivations
belonging to both tangent Lie algebras. -/
theorem mem_lieSubalgebra_sup_iff (I J : HopfIdeal R H)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    d ∈ lieSubalgebra (B := B) (I ⊔ J) ↔
      d ∈ lieSubalgebra (B := B) I ∧ d ∈ lieSubalgebra (B := B) J := by
  rw [← sSup_pair, mem_lieSubalgebra_sSup_iff, Set.forall_mem_insert]
  simp only [Set.mem_singleton_iff, forall_eq]

/-- When a Hopf ideal is generated by `S`, membership in its tangent Lie subalgebra is equivalent
to vanishing of the derivation on the generators in `S`. -/
theorem mem_lieSubalgebra_iff_of_toIdeal_eq_span (I : HopfIdeal R H) {S : Set H}
    (hI : I.toIdeal = Ideal.span S)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    d ∈ lieSubalgebra (B := B) I ↔ ∀ x ∈ S, d x = 0 := by
  rw [mem_lieSubalgebra_iff]
  constructor
  · intro hd x hx
    apply hd x
    rw [hI]
    exact Ideal.subset_span hx
  · intro hd x hx
    apply Derivation.apply_eq_zero_of_mem_span d (hd := hd) (hx := hI ▸ hx)
    intro y hy m
    have hyε : Coalgebra.counit (R := R) y = 0 := by
      apply I.counit_eq_zero
      apply HopfIdeal.mem_toIdeal.mp
      rw [hI]
      exact Ideal.subset_span hy
    apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
    simp only [Bialgebra.CounitAlgebra.algEquivSelf_smul, hyε, map_zero, zero_mul]

/-- The Lie algebra of the equalizer of two group homomorphisms is the equalizer of their
differentials. This holds over any commutative base ring and with arbitrary coefficients.
Use this as an explicit rewrite: the general `mem_lieSubalgebra_iff` already simplifies
membership in the tangent Lie algebra of any closed subgroup. -/
theorem mem_lieSubalgebra_equalizer_iff {K : Type*} [CommRing K] [HopfAlgebra R K]
    (f g : K →ₐc[R] H) (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    d ∈ (equalizer f g).lieSubalgebra (B := B) ↔
      derivationCompLieHom (B := B) f d = derivationCompLieHom (B := B) g d := by
  rw [mem_lieSubalgebra_iff_of_toIdeal_eq_span _
    (equalizer_toIdeal.trans (equalizerIdeal_eq_span f g))]
  simp only [Set.forall_mem_range, map_sub, sub_eq_zero]
  constructor
  · intro h
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf R K B).injective
    simpa only [derivationCompLieHom_apply, algEquivSelf_derivationComp_apply,
      BialgHom.coe_toAlgHom] using
      congrArg (Bialgebra.CounitAlgebra.algEquivSelf R H B) (h a)
  · intro h a
    apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
    simpa only [derivationCompLieHom_apply, algEquivSelf_derivationComp_apply,
      BialgHom.coe_toAlgHom] using
      congrArg (fun e ↦ Bialgebra.CounitAlgebra.algEquivSelf R K B (e a)) h

/-- Taking the inverse image of a closed subgroup commutes with taking its tangent Lie
algebra. On coordinate rings the inverse image is presented by the image Hopf ideal.
No surjectivity assumption on the coordinate morphism is needed. -/
theorem lieSubalgebra_map {K : Type*} [CommRing K] [HopfAlgebra R K]
    (I : HopfIdeal R H) (f : H →ₐc[R] K) :
    lieSubalgebra (B := B) (I.map f) =
      (lieSubalgebra (B := B) I).comap (derivationCompLieHom (B := B) f) := by
  ext d
  rw [LieSubalgebra.mem_comap, derivationCompLieHom_apply, mem_lieSubalgebra_iff I]
  have hspan : (I.map f).toIdeal = Ideal.span (f '' (I.toIdeal : Set H)) := by
    rw [map_toIdeal]
    rfl
  rw [mem_lieSubalgebra_iff_of_toIdeal_eq_span _ hspan]
  simp only [Set.forall_mem_image, derivationComp_apply]
  exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩

/-- If a group homomorphism factors through the closed subgroup defined by `I`, that is, if its
coordinate morphism `f` vanishes on `I`, then its differential has values in the tangent Lie algebra
of that subgroup. -/
theorem derivationComp_mem_lieSubalgebra_of_forall_eq_zero {K : Type*} [CommRing K]
    [HopfAlgebra R K] {I : HopfIdeal R H} {f : H →ₐc[R] K} (hf : ∀ x ∈ I, f x = 0)
    (d : Derivation R K (Bialgebra.CounitAlgebra R K B)) :
    derivationComp (B := B) f d ∈ I.lieSubalgebra (B := B) := by
  rw [← derivationCompLieHom_apply, ← LieSubalgebra.mem_comap, ← lieSubalgebra_map,
    le_bot_iff.mp (map_le_iff.mpr fun x hx ↦ mem_bot.mpr (hf x hx)), lieSubalgebra_bot]
  exact LieSubalgebra.mem_top d

/-- Along a closed immersion given by a surjective coordinate morphism `f`, precomposition with `f`
identifies the tangent Lie algebra of a closed subgroup with that of its image (the subgroup cut
out by `J.comapOfSurjective f`). -/
theorem derivationComp_mem_lieSubalgebra_comapOfSurjective_iff {K : Type*} [CommRing K]
    [HopfAlgebra R K] (J : HopfIdeal R K) (f : H →ₐc[R] K) (hf : Function.Surjective f)
    (d : Derivation R K (Bialgebra.CounitAlgebra R K B)) :
    derivationComp (B := B) f d ∈ lieSubalgebra (B := B) (J.comapOfSurjective f hf) ↔
      d ∈ lieSubalgebra (B := B) J := by
  conv_rhs => rw [← map_comapOfSurjective J f hf]
  rw [lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply]

/-- **The Lie algebra of the image of a closed immersion is the image of its differential**: for
a surjective coordinate map `f : H → K`, the tangent vectors of the closed subgroup of `Spec H` cut
out by the kernel of `f` are the images of those of `Spec K`. -/
theorem _root_.BialgHom.lieSubalgebra_kerOfSurjective {K : Type*} [CommRing K] [HopfAlgebra R K]
    (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (kerOfSurjective f hf).lieSubalgebra (B := B) = (derivationCompLieHom (B := B) f).range := by
  let e := kerLiftBialgEquiv f hf
  have hfe : f = e.toBialgHom.comp
      (Bialgebra.Quotient.mkBialgHom (R := R) (kerOfSurjective f hf).toIdeal) := by
    rw [kerLiftBialgEquiv_toBialgHom, kerLiftBialgHom_comp_mkBialgHom]
  have hsurj : Function.Surjective (derivationComp (B := B) e.toBialgHom) := fun d ↦
    ⟨derivationComp (B := B) e.symm.toBialgHom d,
      derivationComp_derivationComp_eq_self_of_comp_eq_id _ _ e.symm_comp d⟩
  apply LieSubalgebra.ext
  intro d
  rw [lieSubalgebra_eq_range, LieHom.mem_range, LieHom.mem_range]
  conv_rhs => rw [hfe]
  simp only [quotientLieHom_apply, derivationCompLieHom_apply, derivationComp_comp,
    LinearMap.comp_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ let ⟨b, hb⟩ := hsurj a; ⟨b, by rw [hb, ha]⟩, fun ⟨b, hb⟩ ↦ ⟨_, hb⟩⟩

/-- **The Lie algebra of the image of a closed subgroup under a closed immersion** is the image of
its Lie algebra. The immersion `Spec K → Spec H` is given by a surjective coordinate map `f`, and
the subgroup of `Spec K` by the Hopf ideal `J`. -/
theorem lieSubalgebra_comapOfSurjective {K : Type*} [CommRing K] [HopfAlgebra R K]
    (J : HopfIdeal R K) (f : H →ₐc[R] K) (hf : Function.Surjective f) :
    (J.comapOfSurjective f hf).lieSubalgebra (B := B) =
      (J.lieSubalgebra (B := B)).map (derivationCompLieHom (B := B) f) := by
  apply LieSubalgebra.ext
  intro d
  rw [LieSubalgebra.mem_map]
  constructor
  · intro hd
    have hker : kerOfSurjective f hf ≤ J.comapOfSurjective f hf := by
      rw [← comapOfSurjective_bot f hf]
      exact comapOfSurjective_mono f hf bot_le
    have hd' : d ∈ (kerOfSurjective f hf).lieSubalgebra (B := B) := lieSubalgebra_antitone hker hd
    rw [f.lieSubalgebra_kerOfSurjective, LieHom.mem_range] at hd'
    obtain ⟨e, rfl⟩ := hd'
    rw [derivationCompLieHom_apply, derivationComp_mem_lieSubalgebra_comapOfSurjective_iff] at hd
    exact ⟨e, hd, rfl⟩
  · rintro ⟨e, he, rfl⟩
    rwa [derivationCompLieHom_apply, derivationComp_mem_lieSubalgebra_comapOfSurjective_iff]

/-- The Lie algebra of the quotient Hopf algebra is canonically Lie-equivalent to its image in
the ambient tangent Lie algebra. -/
noncomputable def quotientLieEquiv (I : HopfIdeal R H) :
    Derivation R (H ⧸ I.toIdeal)
        (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B) ≃ₗ⁅B⁆
      lieSubalgebra (B := B) I :=
  (quotientLieHom (B := B) I).equivRangeOfInjective (quotientLieHom_injective I)

/-- The canonical Lie equivalence sends a quotient derivation to its precomposition with the
quotient map. -/
@[simp]
theorem quotientLieEquiv_apply_coe (I : HopfIdeal R H)
    (d : Derivation R (H ⧸ I.toIdeal)
      (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B)) :
    (quotientLieEquiv (B := B) I d :
      Derivation R H (Bialgebra.CounitAlgebra R H B)) = quotientLieHom I d :=
  congrArg Subtype.val
    (LieHom.equivRangeOfInjective_apply (quotientLieHom (B := B) I)
      (quotientLieHom_injective I) d)

/-- The differential of the closed-subgroup inclusion sends the tangent vector of the subgroup
attached to `d` back to `d`. -/
@[simp]
theorem quotientLieHom_quotientLieEquiv_symm (I : HopfIdeal R H)
    (d : lieSubalgebra (B := B) I) :
    quotientLieHom I ((quotientLieEquiv I).symm d) = d := by
  rw [← quotientLieEquiv_apply_coe, LieEquiv.apply_symm_apply]

/-- Two tangent vectors of a commutative closed subgroup commute. -/
theorem lie_eq_zero_of_mem_lieSubalgebra {I : HopfIdeal R H}
    [Coalgebra.IsCocomm R (H ⧸ I.toIdeal)] {x y : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hx : x ∈ lieSubalgebra (B := B) I) (hy : y ∈ lieSubalgebra (B := B) I) : ⁅x, y⁆ = 0 := by
  have h := (quotientLieHom I).map_lie ((quotientLieEquiv I).symm ⟨x, hx⟩)
    ((quotientLieEquiv I).symm ⟨y, hy⟩)
  rw [trivial_lie_zero, map_zero, quotientLieHom_quotientLieEquiv_symm,
    quotientLieHom_quotientLieEquiv_symm] at h
  exact h.symm

/-- The inverse of the canonical Lie equivalence commutes with extension of the coefficient
algebra. -/
theorem quotientLieEquiv_symm_mapValue (I : HopfIdeal R H) {C : Type*} [CommRing C] [Algebra R C]
    (φ : B →ₐ[R] C) (d : lieSubalgebra (B := B) I) :
    (quotientLieEquiv I).symm
        ⟨Derivation.mapValue φ d, I.mapValue_mem_lieSubalgebra φ d.property⟩ =
      Derivation.mapValue φ ((quotientLieEquiv I).symm d) := by
  apply quotientLieHom_injective I
  rw [quotientLieHom_quotientLieEquiv_symm, quotientLieHom_mapValue,
    quotientLieHom_quotientLieEquiv_symm]

/-- Descending a tangent vector through a quotient identifies membership in the tangent Lie
algebra cut out by a mapped Hopf ideal with membership in the original tangent Lie algebra. -/
theorem quotientLieEquiv_symm_mem_lieSubalgebra_map_iff (I J : HopfIdeal R H)
    (d : lieSubalgebra (B := B) I) :
    (quotientLieEquiv I).symm d ∈
        (J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal)).lieSubalgebra ↔
      d.val ∈ J.lieSubalgebra := by
  rw [lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply,
    ← quotientLieHom_apply, quotientLieHom_quotientLieEquiv_symm]

/-- The inverse of the canonical Lie equivalence descends an ambient derivation by evaluating
on representatives of the quotient. -/
@[simp]
theorem quotientLieEquiv_symm_apply_mk (I : HopfIdeal R H)
    (d : lieSubalgebra (B := B) I) (x : H) :
    (quotientLieEquiv (B := B) I).symm d (Ideal.Quotient.mk I.toIdeal x) =
      (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) x := by
  have hx := congrArg (fun e : Derivation R H (Bialgebra.CounitAlgebra R H B) => e x)
    (quotientLieHom_quotientLieEquiv_symm I d)
  rw [quotientLieHom_apply_apply] at hx
  rw [← Ideal.Quotient.mkₐ_eq_mk (R₁ := R)]
  exact (Bialgebra.CounitAlgebra.algEquivSelf_apply R (H ⧸ I.toIdeal) B _).symm.trans hx

end HopfIdeal

end TauCeti
