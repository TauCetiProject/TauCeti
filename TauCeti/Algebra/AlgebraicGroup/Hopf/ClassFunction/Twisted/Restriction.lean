/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.FixedWeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Diagonalizable
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Restriction of twisted class functions to a diagonalizable subgroup

Let `G = Spec H` be an affine group over a commutative ring `R`, let `σ` be an endomorphism of `G`,
and let `D(X) → G` be a homomorphism from a diagonalizable group, given by `π : H →ₐc[R] R[X]`.
Suppose that `σ` acts on `D(X)` through an endomorphism `f` of the character group `X`. A twisted
class function of `G` for `σ` restricts to a twisted class function of `D(X)` for `f`, that is to an
element of the group algebra `R[X ^ f]` of the characters fixed by `f`.

The restriction has a further symmetry. Suppose that a point `n` of `G` with values in an algebra
`B` acts on `D(X)` through `w : X → X` and that `n σ(n)⁻¹` is the point of `D(X)` with character
`c`. Then the restriction `q` satisfies `q(w(t) c) = q(t)` over `B`. If `w` is injective, then its
coefficients satisfy `q_{w x} = c(x) q_x` in `B`. If `σ(n) = n`, then one can take `c = 1`. Suppose
that `Spec R` is connected and that `D(X)` is a closed subgroup. Then the automorphisms `w` that
come from rational points `n` with `σ(n) = n` form a subgroup `fixedWeylGroup σ π hπ` of the Weyl group. It commutes with `f`, so it
acts on `X ^ f`, and restriction is an algebra map from the twisted class functions to the
invariants `R[X ^ f] ^ W_σ`.

Let `G` be a connected reductive group over an algebraically closed field with a pinning, and let
`σ` be an automorphism of `G` that preserves this pinning. For the maximal torus of the pinning this
map is an isomorphism. That theorem is not proved here. The file only contains a criterion for
injectivity: it is enough that the coordinate map of `(t, g) ↦ g⁻¹ t σ(g)`, from `D(X) × G` to `G`,
is injective.

## Main definitions

* `BialgHom.twistedClassFunctionsRestrictFixed`: restriction as a map to `R[X ^ f]`.
* `BialgHom.twistedClassFunctionsRestrict`: restriction as a map to the invariants.

## Main results

* `BialgHom.ConjugatesBy.algebraMap_coeff_apply_of_mem_twistedClassFunctions`: the relation between the
  coefficients at `x` and `w x`.
* `BialgHom.twistedClassFunctionsRestrict_injective`: the criterion for injectivity.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965), §6,
  for the case `σ = 1`.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv
open scoped TensorProduct

namespace BialgHom

noncomputable section

variable {R H X : Type*} [CommGroup X] {f : X →* X}

section Fixed

variable [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] {σ : H →ₐc[R] H}
variable (π : H →ₐc[R] MonoidAlgebra R X)
  (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)

/-- **Restriction of twisted class functions to a diagonalizable group.** If `σ` acts on `D(X)`
through `f`, then the restriction of a twisted class function to `D(X)` is a combination of the
characters fixed by `f`. This is the resulting algebra map to `R[X ^ f]`. -/
def twistedClassFunctionsRestrictFixed :
    twistedClassFunctions σ →ₐ[R] MonoidAlgebra R (fixedSubgroup f) :=
  (fixedCharactersEquiv R f).symm.toAlgHom.comp (twistedClassFunctionsMap π hσ)

/-- The restriction to `D(X)` has the same coefficients as `π p`. -/
@[simp]
theorem coeff_twistedClassFunctionsRestrictFixed (p : twistedClassFunctions σ)
    (x : fixedSubgroup f) :
    (twistedClassFunctionsRestrictFixed π hσ p).coeff x = (π p).coeff x := by
  simp [twistedClassFunctionsRestrictFixed]

/-- The restriction to `D(X)`, as a function on `D(X)`, is `π p`. -/
@[simp]
theorem mapDomain_twistedClassFunctionsRestrictFixed (p : twistedClassFunctions σ) :
    MonoidAlgebra.mapDomain Subtype.val (twistedClassFunctionsRestrictFixed π hσ p) =
      π p := by
  rw [← MonoidAlgebra.coe_fixedCharactersEquiv, twistedClassFunctionsRestrictFixed,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
    coe_twistedClassFunctionsMap]

/-- The value of the restriction at the restriction to `X ^ f` of a character `χ` is the value of
the twisted class function at the point of `D(X)` with character `χ`. -/
theorem point_twistedClassFunctionsRestrictFixed {A : Type*} [CommSemiring A] [Algebra R A]
    (χ : X →* Aˣ) (p : twistedClassFunctions σ) :
    point (χ.comp (fixedSubgroup f).subtype) (twistedClassFunctionsRestrictFixed π hσ p) =
      (π.mapDomain (toConv (point χ))).ofConv p := by
  have h : point (R := R) (χ.comp (fixedSubgroup f).subtype) =
      (point χ).comp (MonoidAlgebra.mapDomainBialgHom R (fixedSubgroup f).subtype) := by
    simpa [pointsMap_apply, pointsMulEquiv_symm_apply] using
      congrArg ofConv (pointsMap_pointsMulEquiv_symm_apply (fixedSubgroup f).subtype χ).symm
  rw [mapDomain_apply_apply, ← mapDomain_twistedClassFunctionsRestrictFixed π hσ p, h,
    AlgHom.comp_apply, coe_toAlgHom, TauCeti.MonoidAlgebra.coe_mapDomainBialgHom,
    Subgroup.coe_subtype, ofConv_toConv]

/-- **A criterion for injectivity.** A twisted class function is determined by its restriction to
`D(X)` if the coordinate map of `(t, g) ↦ g⁻¹ t σ(g)`, from `D(X) × G` to `G`, is injective. -/
theorem twistedClassFunctionsRestrictFixed_injective
    (h : Function.Injective ((Algebra.TensorProduct.map (π : H →ₐ[R] MonoidAlgebra R X)
      (AlgHom.id R H)).comp (twoSidedTranslationCoactAlgHom (.id R H) σ))) :
    Function.Injective (twistedClassFunctionsRestrictFixed π hσ) := by
  intro p q hpq
  have hπ : π p = π q := by
    rw [← mapDomain_twistedClassFunctionsRestrictFixed π hσ p, hpq,
      mapDomain_twistedClassFunctionsRestrictFixed]
  refine Subtype.ext (h ?_)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, mem_twistedClassFunctions_iff.mp p.property,
    mem_twistedClassFunctions_iff.mp q.property]
  simp [hπ]

variable {π}

/-- Suppose that a point `n` with values in `B` acts on `D(X)` through `w`, and that `n σ(n)⁻¹` is the
point of `D(X)` with character `c`. Then the restriction `q` of a twisted class function satisfies
`q(w(t) c) = q(t)`, as a function over `B`. -/
theorem ConjugatesBy.mapDomain_charTwist_of_mem_twistedClassFunctions {B : Type*} [CommSemiring B]
    [Algebra R B] {n : WithConv (H →ₐ[R] B)} {w : X →* X} (h : π.ConjugatesBy n w) {c : X →* Bˣ}
    (hn : n * (σ.mapDomain n)⁻¹ = π.mapDomain (toConv (point c))) {p : H}
    (hp : p ∈ twistedClassFunctions σ) :
    MonoidAlgebra.mapDomain w
        (MonoidAlgebra.charTwist c (MonoidAlgebra.mapAlgHom X (Algebra.ofId R B) (π p))) =
      MonoidAlgebra.mapAlgHom X (Algebra.ofId R B) (π p) := by
  let ι := IsScalarTower.toAlgHom R B (MonoidAlgebra B X)
  let t := groupLikePoint R B (.id X)
  have ht : t.ofConv = MonoidAlgebra.mapAlgHom X (Algebra.ofId R B) := by
    ext x
    simp [t]
  -- The function `q(w(t) c)` for the universal point `t`.
  have hw : (pointsMap w t * AlgHom.mapValue ι (toConv (point c))).ofConv =
      (((MonoidAlgebra.mapDomainAlgHom B B w).comp
        (MonoidAlgebra.charTwist c).toAlgHom).restrictScalars R).comp
          (MonoidAlgebra.mapAlgHom X (Algebra.ofId R B)) := by
    refine MonoidAlgebra.algHom_ext (fun x ↦ ?_) (by ext)
    rw [MonoidAlgebra.convMul_algHom_single_one, pointsMap_groupLikePoint]
    simp [ι, MonoidAlgebra.single_mul_single]
  -- The twisted conjugate of `t` by `n` is `w(t) c`.
  have hpt : AlgHom.mapValue ι n * π.mapDomain t * (σ.mapDomain (AlgHom.mapValue ι n))⁻¹ =
      π.mapDomain (pointsMap w t * AlgHom.mapValue ι (toConv (point c))) :=
    calc
      _ = π.mapDomain (pointsMap w t) * AlgHom.mapValue ι (n * (σ.mapDomain n)⁻¹) := by
        rw [h.mapValue_mul_mapDomain, mapDomain_mapValue_apply, map_mul, map_inv, mul_assoc]
      _ = _ := by rw [hn, map_mul, mapDomain_mapValue_apply]
  have hq := apply_mul_mul_inv_of_mem_twistedClassFunctions hp (AlgHom.mapValue ι n)
    (π.mapDomain t)
  rw [hpt, mapDomain_apply_apply, mapDomain_apply_apply, hw, ht] at hq
  simpa using hq

/-- **The symmetry of the restriction of a twisted class function.** Suppose that a point `n` with
values in `B` acts on `D(X)` through an injective `w`, and that `n σ(n)⁻¹` is the point of `D(X)`
with character `c`. Then, in `B`, the coefficient at `w x` is `c x` times the coefficient at `x`. -/
theorem ConjugatesBy.algebraMap_coeff_apply_of_mem_twistedClassFunctions {B : Type*}
    [CommSemiring B] [Algebra R B] {n : WithConv (H →ₐ[R] B)} {w : X →* X}
    (h : π.ConjugatesBy n w) (hw : Function.Injective w) {c : X →* Bˣ}
    (hn : n * (σ.mapDomain n)⁻¹ = π.mapDomain (toConv (point c))) {p : H}
    (hp : p ∈ twistedClassFunctions σ) (x : X) :
    algebraMap R B ((π p).coeff (w x)) = c x * algebraMap R B ((π p).coeff x) := by
  have hq := congrArg (·.coeff (w x)) (h.mapDomain_charTwist_of_mem_twistedClassFunctions hn hp)
  simpa [MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hw,
    Algebra.ofId_apply] using hq.symm

end Fixed

section Weyl

variable [CommRing R] [CommRing H] [HopfAlgebra R H] [ConnectedSpace (PrimeSpectrum R)]
variable {σ : H →ₐc[R] H} {π : H →ₐc[R] MonoidAlgebra R X} {hπ : Function.Surjective π}

variable (hπ) in
/-- **Twisted class functions restrict to fixed Weyl invariants.** -/
theorem twistedClassFunctionsRestrictFixed_mem_fixedWeylInvariants
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) (p : twistedClassFunctions σ) :
    twistedClassFunctionsRestrictFixed π hσ p ∈ fixedWeylInvariants σ π hπ f := by
  refine mem_fixedWeylInvariants_iff.mpr fun w hw ↦ ?_
  obtain ⟨n, hn, h⟩ := mem_fixedWeylGroup_iff_exists_conjugatesBy.mp hw
  have hc : n * (σ.mapDomain n)⁻¹ = π.mapDomain (toConv (point (1 : X →* Rˣ))) := by
    rw [hn, mul_inv_cancel, ← pointsMulEquiv_symm_apply, map_one, map_one]
  rw [mapDomain_twistedClassFunctionsRestrictFixed, MonoidAlgebra.domCongr_eq_mapDomainRingHom,
    MonoidAlgebra.mapDomainRingHom_apply]
  simpa using h.mapDomain_charTwist_of_mem_twistedClassFunctions hc p.property

variable (π hπ) in
/-- **The twisted Chevalley restriction map**: restriction of twisted class functions to a closed
diagonalizable subgroup `D(X)`, as an algebra map to the fixed Weyl invariants in `R[X ^ f]`. -/
def twistedClassFunctionsRestrict
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) :
    twistedClassFunctions σ →ₐ[R] fixedWeylInvariants σ π hπ f :=
  (twistedClassFunctionsRestrictFixed π hσ).codRestrict _
    (twistedClassFunctionsRestrictFixed_mem_fixedWeylInvariants hπ hσ)

@[simp]
theorem coe_twistedClassFunctionsRestrict
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) (p : twistedClassFunctions σ) :
    (twistedClassFunctionsRestrict π hπ hσ p : MonoidAlgebra R (fixedSubgroup f)) =
      twistedClassFunctionsRestrictFixed π hσ p :=
  (rfl)

/-- **A criterion for injectivity.** The twisted Chevalley restriction map is injective if the
coordinate map of `(t, g) ↦ g⁻¹ t σ(g)`, from `D(X) × G` to `G`, is injective. -/
theorem twistedClassFunctionsRestrict_injective
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)
    (h : Function.Injective ((Algebra.TensorProduct.map (π : H →ₐ[R] MonoidAlgebra R X)
      (AlgHom.id R H)).comp (twoSidedTranslationCoactAlgHom (.id R H) σ))) :
    Function.Injective (twistedClassFunctionsRestrict π hπ hσ) := fun _ _ hpq ↦
  twistedClassFunctionsRestrictFixed_injective π hσ h (congrArg Subtype.val hpq)

end Weyl

end

end BialgHom
