/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.DividedPower
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.RingTheory.TensorProduct.Injective

/-!
# The divided-power operators of a homomorphism from the additive group shift weights

Let `G` be an affine monoid scheme over `R` with coordinate bialgebra `H`, and let
`x : 𝔾ₐ → G` be a homomorphism, given by a morphism `H → R[s] = SymmetricAlgebra R R`. Restricting
a representation `V` of `G` along `x` gives a representation of `𝔾ₐ`, hence a locally finite
divided-power family of operators on `V`
(`TauCeti.AdditiveGroup.comoduleEquivDividedPowerFamily`). These are the operators
`TauCeti.AdditiveGroup.dividedPower V x n`: the point `x(a)` acts on `V` by `∑ₙ aⁿ E⁽ⁿ⁾`, so
`E⁽ⁿ⁾ = dividedPower V x n` is the coefficient of `aⁿ` in the action of `x(a)`
(`TauCeti.AdditiveGroup.endOfPoint_comp_tmul_eq_finsum`).

Let moreover `D(X) → G` be a homomorphism from the diagonalizable monoid scheme with character
monoid `X`, given by `π : H → R[X]`, so that `V` is the direct sum of its weight submodules
`V_χ = TauCeti.DiagonalizableGroup.weightSpace V π χ`. Suppose that `D(X)` normalizes `x` through
a character `α : X`, in the sense that

`t · x(a) = x(α(t) a) · t`

for all points `t` of `D(X)` and `a` of `𝔾ₐ` with values in a commutative `R`-algebra
(`BialgHom.HasConjugationWeight`; when `X` is a group this reads `t x(a) t⁻¹ = x(α(t) a)`). Then
the divided-power operators shift weights by multiples of `α`:

`E⁽ⁿ⁾ V_χ ⊆ V_(χ αⁿ)`

(`BialgHom.HasConjugationWeight.dividedPower_mem_weightSpace`). For a root subgroup `x_α` of a
split reductive group and its split maximal torus these are the operators `E_α⁽ⁿ⁾` and the
inclusions `E_α⁽ⁿ⁾ V_λ ⊆ V_(λ + nα)` of the highest weight theory.

The weight shift is a consequence of a commutation relation between distributions. A linear
functional `φ` on `R[X]` and the `n`-th coefficient functional `γₙ` on `R[s]` pull back to
elements of the convolution algebra of `H`, which acts on every representation of `G`, and
normalization through `α` gives

`φ * γₙ = γₙ * (αⁿ · φ)`,

where `αⁿ · φ` is `φ` precomposed with multiplication by `αⁿ`
(`BialgHom.HasConjugationWeight.convPrecomp_mul_convPrecomp_coeff`). Applied to the functional
picking out the coefficient of a character, this says how the weight projections move past
`E⁽ⁿ⁾`.

## Main definitions

* `BialgHom.HasConjugationWeight`: a homomorphism `𝔾ₐ → G` is normalized by a homomorphism
  `D(X) → G` through the character `α`.

## Main results

* `BialgHom.HasConjugationWeight.mapDomain_mul_mapDomain` and
  `BialgHom.hasConjugationWeight_iff_forall`: normalization through `α` holds for the points
  with values in every commutative algebra, and can be checked on them.
* `BialgHom.hasConjugationWeight_mapDomainBialgHom_comp_iff`: conjugation weights can be computed
  after composition with a homomorphism `D(X) → D(Y)` given by an injective map `Y → X`.
* `BialgHom.HasConjugationWeight.pointsHom_mul_mapDomain`: if `X` is a group, then a cocharacter `ψ`
  of `D(X)` acts on `x` through its pairing with `α`, by `ψ(u) x(a) = x(u ^ ⟨α, ψ⟩ a) ψ(u)`.
* `BialgHom.HasConjugationWeight.eq_of_surjective`: over a nonzero ring, a closed immersion
  `𝔾ₐ → G` is normalized through at most one character.
* `BialgHom.HasConjugationWeight.conjugate_mapDomain`: conjugation by the generic point of the
  cocharacter `λ` of `ψ` is `λ(t) x(a) λ(t)⁻¹ = x(t ^ ⟨α, ψ⟩ a)` over Laurent polynomials.
* `BialgHom.HasConjugationWeight.comp_pointConjugationBialgEquiv`: if `n⁻¹` acts on `D(X)` through
  `w`, then the conjugate of `x` by `n` is normalized through `w α`.
* `BialgHom.HasConjugationWeight.convPrecomp_mul_convPrecomp_coeff`: the commutation relation
  `φ * γₙ = γₙ * (αⁿ · φ)` in the convolution algebra.
* `BialgHom.HasConjugationWeight.dividedPower_mem_weightSpace`: **the operator `E⁽ⁿ⁾` maps the
  `χ`-weight submodule into the `χ αⁿ`-weight submodule.**

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.7.11 and I.7.14–I.7.18
  (the action of distributions on a representation and the adjoint action on distributions),
  II.1.2 (root homomorphisms, `t x_α(a) t⁻¹ = x_α(α(t) a)`) and II.1.19 (the weight shift
  `X_α,ₙ M_λ ⊆ M_(λ + nα)`).
-/

public section

open SymmetricAlgebra WithConv
open scoped TensorProduct

namespace BialgHom

open TauCeti TauCeti.AdditiveGroup

universe u v w

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
variable {X : Type w} [CommMonoid X]

/-- **A homomorphism from the additive group normalized by a diagonalizable monoid scheme
through a character.** Let `x : H → R[s]` and `π : H → R[X]` be the coordinate morphisms of
homomorphisms `𝔾ₐ → G` and `D(X) → G`, and let `α : X`. The condition is that

`t · x(a) = x(α(t) a) · t`

for all points `t` of `D(X)` and `a` of `𝔾ₐ` with values in a commutative `R`-algebra
(`BialgHom.HasConjugationWeight.mapDomain_mul_mapDomain`); when `X` is a group this says that
conjugation by `t` multiplies the parameter of `x` by `α(t)`. It is stated for the universal
points, with values in `R[X] ⊗ R[s]`, which is equivalent
(`BialgHom.hasConjugationWeight_iff_forall`). -/
def HasConjugationWeight (x : H →ₐc[R] SymmetricAlgebra R R) (π : H →ₐc[R] MonoidAlgebra R X)
    (α : X) : Prop :=
  π.mapDomain (toConv (Algebra.TensorProduct.includeLeft :
        MonoidAlgebra R X →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R)) *
      x.mapDomain (toConv Algebra.TensorProduct.includeRight) =
    x.mapDomain (gaPointsMulEquiv.symm
        (Multiplicative.ofAdd (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))) *
      π.mapDomain (toConv Algebra.TensorProduct.includeLeft)

variable {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}

/-- Normalization through `α` is the relation `t · x(a) = x(α(t) a) · t` for the universal
points `t` of `D(X)` and `a` of `𝔾ₐ`, with values in `R[X] ⊗ R[s]`. -/
theorem hasConjugationWeight_iff :
    x.HasConjugationWeight π α ↔
      π.mapDomain (toConv (Algebra.TensorProduct.includeLeft :
            MonoidAlgebra R X →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R)) *
          x.mapDomain (toConv Algebra.TensorProduct.includeRight) =
        x.mapDomain (gaPointsMulEquiv.symm
            (Multiplicative.ofAdd (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))) *
          π.mapDomain (toConv Algebra.TensorProduct.includeLeft) :=
  Iff.rfl

/-- **Normalization through a character, on points.** If `D(X)` normalizes `x : 𝔾ₐ → G` through
`α`, then `t · x(a) = x(α(t) a) · t` for every point `t` of `D(X)` and every `a` in a commutative
`R`-algebra. -/
theorem HasConjugationWeight.mapDomain_mul_mapDomain (h : x.HasConjugationWeight π α)
    {A : Type*} [CommSemiring A] [Algebra R A] (t : WithConv (MonoidAlgebra R X →ₐ[R] A))
    (a : A) :
    π.mapDomain t * x.mapDomain (gaPointsMulEquiv.symm (Multiplicative.ofAdd a)) =
      x.mapDomain (gaPointsMulEquiv.symm
          (Multiplicative.ofAdd (t.ofConv (MonoidAlgebra.single α 1) * a))) *
        π.mapDomain t := by
  -- Specialize the universal points along the algebra map `R[X] ⊗ R[s] → A` given by `t`, `a`.
  set c : WithConv (SymmetricAlgebra R R →ₐ[R] A) :=
    gaPointsMulEquiv.symm (Multiplicative.ofAdd a) with hc
  set φ : MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R →ₐ[R] A :=
    Algebra.TensorProduct.productMap t.ofConv c.ofConv with hφ
  have hl : _root_.AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeLeft) = t := by
    rw [_root_.AlgHom.mapValue_apply, ofConv_toConv, hφ,
      Algebra.TensorProduct.productMap_left, toConv_ofConv]
  have hr : _root_.AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeRight) = c := by
    rw [_root_.AlgHom.mapValue_apply, ofConv_toConv, hφ,
      Algebra.TensorProduct.productMap_right, toConv_ofConv]
  have hs : _root_.AlgHom.mapValue φ (gaPointsMulEquiv.symm
        (Multiplicative.ofAdd (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))) =
      (gaPointsMulEquiv (R := R)).symm
        (Multiplicative.ofAdd (t.ofConv (MonoidAlgebra.single α 1) * a)) := by
    rw [mapValue_gaPointsMulEquiv_symm_apply, toAdd_ofAdd, hφ,
      Algebra.TensorProduct.productMap_apply_tmul, hc, gaPointsMulEquiv_symm_apply_ι,
      toAdd_ofAdd]
  have key := congrArg (_root_.AlgHom.mapValue φ) (hasConjugationWeight_iff.mp h)
  rwa [map_mul, map_mul, ← mapDomain_mapValue_apply, ← mapDomain_mapValue_apply,
    ← mapDomain_mapValue_apply, hl, hr, hs] at key

/-- **Normalization through a character can be checked on points.** The homomorphism
`x : 𝔾ₐ → G` is normalized by `D(X)` through `α` exactly when `t · x(a) = x(α(t) a) · t` for
every point `t` of `D(X)` and every `a` in a commutative `R`-algebra. -/
theorem hasConjugationWeight_iff_forall :
    x.HasConjugationWeight π α ↔
      ∀ (A : Type (max u w)) [CommSemiring A] [Algebra R A]
        (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) (a : A),
        π.mapDomain t * x.mapDomain (gaPointsMulEquiv.symm (Multiplicative.ofAdd a)) =
          x.mapDomain (gaPointsMulEquiv.symm
              (Multiplicative.ofAdd (t.ofConv (MonoidAlgebra.single α 1) * a))) *
            π.mapDomain t := by
  refine ⟨fun h A _ _ t a ↦ h.mapDomain_mul_mapDomain t a, fun h ↦ ?_⟩
  have hr : (gaPointsMulEquiv.symm (Multiplicative.ofAdd
        ((1 : MonoidAlgebra R X) ⊗ₜ[R] ι R R 1)) :
      WithConv (SymmetricAlgebra R R →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R)) =
      toConv Algebra.TensorProduct.includeRight := by
    rw [MulEquiv.symm_apply_eq, ← ofAdd_toAdd (gaPointsMulEquiv _), toAdd_gaPointsMulEquiv,
      ofConv_toConv, Algebra.TensorProduct.includeRight_apply]
  have key := h _ (toConv Algebra.TensorProduct.includeLeft)
    ((1 : MonoidAlgebra R X) ⊗ₜ[R] ι R R 1)
  rwa [hr, ofConv_toConv, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at key

/-- Normalization through a character is preserved by a homomorphism `G → G'`: if `D(X)`
normalizes `x : 𝔾ₐ → G` through `α`, then it normalizes the composite `𝔾ₐ → G → G'` through `α`.
Here `f` is the coordinate morphism of `G → G'`. -/
theorem HasConjugationWeight.comp {H' : Type*} [Semiring H'] [Bialgebra R H']
    (h : x.HasConjugationWeight π α) (f : H' →ₐc[R] H) :
    (x.comp f).HasConjugationWeight (π.comp f) α := by
  rw [hasConjugationWeight_iff, mapDomain_comp, mapDomain_comp, MonoidHom.comp_apply,
    MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, ← map_mul,
    hasConjugationWeight_iff.mp h]

/-- Normalization through a character can be checked after a closed immersion `G → G'`: if `D(X)`
normalizes the composite `𝔾ₐ → G → G'` through `α`, then it normalizes `𝔾ₐ → G` through `α`. This is
the converse of `BialgHom.HasConjugationWeight.comp` for a surjective coordinate morphism `f`. -/
theorem HasConjugationWeight.of_comp {H' : Type*} [Semiring H'] [Bialgebra R H']
    {f : H' →ₐc[R] H} (hf : Function.Surjective f)
    (h : (x.comp f).HasConjugationWeight (π.comp f) α) : x.HasConjugationWeight π α := by
  rw [hasConjugationWeight_iff] at h ⊢
  apply mapDomain_injective_of_surjective f hf
  simpa only [mapDomain_comp, MonoidHom.comp_apply, ← map_mul] using h

/-- Normalization through a character is preserved by a homomorphism `D(Y) → D(X)`: if `D(X)`
normalizes `x : 𝔾ₐ → G` through `α`, then `D(Y)` normalizes `x` through the pullback of `α`.
Here `f : X → Y` is the homomorphism of character monoids. -/
theorem HasConjugationWeight.mapDomainBialgHom_comp {Y : Type*} [CommMonoid Y]
    (h : x.HasConjugationWeight π α) (f : X →* Y) :
    x.HasConjugationWeight ((MonoidAlgebra.mapDomainBialgHom R f).comp π) (f α) := by
  refine hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
  rw [mapDomain_comp, MonoidHom.comp_apply, h.mapDomain_mul_mapDomain]
  simp

/-- **Conjugation weights under a homomorphism of diagonalizable monoid schemes with injective
character map.** Let `D(X) → D(Y) → G` be given by an injective `p : Y →* X` and by `ρ`. Then `D(X)`
normalizes `x : 𝔾ₐ → G` through `p β` exactly when `D(Y)` normalizes it through `β`. Points of
`D(Y)` need not lift to `D(X)`, but the coordinate map `R[Y] → R[X]` is injective, so
`D(X) → D(Y)` is an epimorphism in the category of affine schemes over `R`. -/
theorem hasConjugationWeight_mapDomainBialgHom_comp_iff {R H X Y : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [CommMonoid X] [CommMonoid Y] {x : H →ₐc[R] SymmetricAlgebra R R}
    {ρ : H →ₐc[R] MonoidAlgebra R Y} {p : Y →* X} (hp : Function.Injective p) {β : Y} :
    x.HasConjugationWeight ((MonoidAlgebra.mapDomainBialgHom R p).comp ρ) (p β) ↔
      x.HasConjugationWeight ρ β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapDomainBialgHom_comp p⟩
  -- Compare the universal points after the injection `R[Y] ⊗ R[s] → R[X] ⊗ R[s]`.
  let j : MonoidAlgebra R Y ⊗[R] SymmetricAlgebra R R →ₐ[R]
      MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R :=
    Algebra.TensorProduct.map (MonoidAlgebra.mapDomainBialgHom R p).toAlgHom (.id R _)
  have hj : Function.Injective j := Algebra.TensorProduct.map_id_injective _
    (MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hp)
  have hl : AlgHom.mapValue j (toConv Algebra.TensorProduct.includeLeft) =
      (MonoidAlgebra.mapDomainBialgHom R p).mapDomain
        (toConv Algebra.TensorProduct.includeLeft) := by
    ext; simp [j]
  have hr : AlgHom.mapValue j (toConv Algebra.TensorProduct.includeRight) =
      toConv Algebra.TensorProduct.includeRight := by
    ext; simp [j]
  have hβ : j (MonoidAlgebra.single β 1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1) =
      MonoidAlgebra.single (p β) 1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1 := by simp [j]
  refine hasConjugationWeight_iff.mpr (AlgHom.mapValue_injective hj ?_)
  simp only [map_mul, ← mapDomain_mapValue_apply, hl, hr,
    mapValue_gaPointsMulEquiv_symm_apply, toAdd_ofAdd, hβ]
  simpa only [mapDomain_comp, MonoidHom.comp_apply] using hasConjugationWeight_iff.mp h

/-- **A cocharacter acts through its pairing with the character.** If the diagonalizable group
`D(X)` normalizes `x : 𝔾ₐ → G` through `α`, then `ψ(u) x(a) = x(u ^ ⟨α, ψ⟩ a) ψ(u)` for every
cocharacter `ψ` of `D(X)` and every unit `u`. -/
theorem HasConjugationWeight.pointsHom_mul_mapDomain {R H X A : Type*} [CommRing R] [CommRing H]
    [Bialgebra R H] [CommGroup X] [CommRing A] [Algebra R A] {x : H →ₐc[R] SymmetricAlgebra R R}
    {π : H →ₐc[R] MonoidAlgebra R X} {α : X} (h : x.HasConjugationWeight π α)
    (ψ : X →* Multiplicative ℤ) (u : Aˣ) (a : A) :
    Cocharacter.pointsHom A (π.cocharacter ψ) u * x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) =
      x.mapDomain (gaPointsMulEquiv.symm
          (.ofAdd (↑(u ^ DiagonalizableGroup.pairing α ψ) * a))) *
        Cocharacter.pointsHom A (π.cocharacter ψ) u := by
  rw [pointsHom_cocharacter, h.mapDomain_mul_mapDomain, ← DiagonalizableGroup.charOfPoint_apply_coe,
    ← DiagonalizableGroup.pointsMulEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom]

open Cocharacter LaurentPolynomial in
/-- The point `x(a)` of a homomorphism `x` from `𝔾ₐ`, as a constant point over Laurent polynomials,
is `x` of the constant `a`. -/
theorem constPoint_mapDomain_gaPointsMulEquiv_symm {A : Type*} [CommSemiring A] [Algebra R A]
    (x : H →ₐc[R] SymmetricAlgebra R R) (a : A) :
    constPoint A (x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a))) =
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (C a))) := by
  rw [constPoint_apply, ← AlgHom.mapValue_apply, mapValue_mapDomain_gaPointsMulEquiv_symm,
    IsScalarTower.coe_toAlgHom', ← LaurentPolynomial.C_eq_algebraMap]

open Cocharacter LaurentPolynomial in
/-- **Conjugation of a subgroup `𝔾ₐ` by a cocharacter.** Let `x : 𝔾ₐ → G` be a homomorphism that
`D(X)` normalizes through the character `α`, and let `λ` be the cocharacter of `G` given by a
cocharacter `ψ` of `D(X)`. Then `λ(t) x(a) λ(t)⁻¹ = x(t ^ ⟨α, ψ⟩ a)` over Laurent polynomials. -/
theorem HasConjugationWeight.conjugate_mapDomain {R H X A : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommRing A] [Algebra R A]
    {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}
    (h : x.HasConjugationWeight π α) (ψ : X →* Multiplicative ℤ) (a : A) :
    conjugate A (π.cocharacter ψ) (x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a))) =
      x.mapDomain (gaPointsMulEquiv.symm
        (.ofAdd (T (DiagonalizableGroup.pairing α ψ) * C a))) := by
  rw [conjugate_apply, constPoint_mapDomain_gaPointsMulEquiv_symm, genericPoint_eq_pointsHom,
    h.pointsHom_mul_mapDomain ψ (genericUnit A) (C a), mul_inv_cancel_right]
  simp

/-- **Conjugation of a homomorphism of weight `α`.** Suppose that `D(X)` normalizes `x : 𝔾ₐ → G`
through `α`, and let `n` be a rational point of `G` such that `n⁻¹` acts on `D(X)` through `w`. Then
`D(X)` normalizes `a ↦ n x(a) n⁻¹` through `w α`. For a root group `x` and a representative `n` of a
Weyl group element this is a root group of the conjugate root. -/
theorem HasConjugationWeight.comp_pointConjugationBialgEquiv {R H X : Type*} [CommSemiring R]
    [CommSemiring H] [HopfAlgebra R H] [CommGroup X] {x : H →ₐc[R] SymmetricAlgebra R R}
    {π : H →ₐc[R] MonoidAlgebra R X} {α : X} (hx : x.HasConjugationWeight π α)
    {n : WithConv (H →ₐ[R] R)} {w : X →* X} (hn : π.ConjugatesBy n⁻¹ w) :
    (x.comp (HopfAlgebra.pointConjugationBialgEquiv n).toBialgHom).HasConjugationWeight π
      (w α) := by
  -- Conjugation by `n` carries the pullback of `π` along `w` back to `π`.
  have hπ : ((MonoidAlgebra.mapDomainBialgHom R w).comp π).comp
      (HopfAlgebra.pointConjugationBialgEquiv n).toBialgHom = π := by
    have h := congrArg (·.comp (HopfAlgebra.pointConjugationAlgHom n))
      (conjugatesBy_iff_comp_pointConjugationAlgHom.mp hn)
    simp only [AlgHom.comp_assoc,
      HopfAlgebra.pointConjugationAlgHom_inv_comp_pointConjugationAlgHom, AlgHom.comp_id] at h
    refine BialgHom.ext fun a ↦ ?_
    simpa [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom,
      MonoidAlgebra.coe_mapDomainBialgHom] using (AlgHom.congr_fun h a).symm
  simpa only [hπ] using
    (hx.mapDomainBialgHom_comp w).comp (HopfAlgebra.pointConjugationBialgEquiv n).toBialgHom

/-- **The weight of a closed immersion is unique.** If `x : 𝔾ₐ → G` is a closed immersion over a
nonzero ring and `D(X)` normalizes `x` through `α` and through `β`, then `α = β`. -/
theorem HasConjugationWeight.eq_of_surjective {R H X : Type*} [CommSemiring R] [Nontrivial R]
    [Semiring H] [HopfAlgebra R H] [CommMonoid X] {x : H →ₐc[R] SymmetricAlgebra R R}
    {π : H →ₐc[R] MonoidAlgebra R X} {α β : X} (hα : x.HasConjugationWeight π α)
    (hβ : x.HasConjugationWeight π β) (hx : Function.Surjective x) : α = β := by
  -- Compare the two relations at the universal points, and cancel the point of `D(X)`.
  have h := (Group.isUnit (π.mapDomain (toConv (Algebra.TensorProduct.includeLeft :
    MonoidAlgebra R X →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R)))).mul_right_cancel
      ((hasConjugationWeight_iff.mp hα).symm.trans (hasConjugationWeight_iff.mp hβ))
  have h' := Multiplicative.ofAdd.injective
    (gaPointsMulEquiv.symm.injective (mapDomain_injective_of_surjective x hx h))
  -- The coefficient of `s` on the right factor of `R[X] ⊗ R[s]` recovers the character.
  have h'' := congrArg
    (TensorProduct.rid R _ ∘ LinearMap.lTensor (MonoidAlgebra R X) (coeff R 1)) h'
  simp only [Function.comp_apply, LinearMap.lTensor_tmul, coeff_ι, ite_true,
    TensorProduct.rid_tmul, one_smul] at h''
  exact MonoidAlgebra.of_injective h''

section Distribution

/-- The pairing of `R[X] ⊗ R[s]` with a functional `φ` on `R[X]` and the `n`-th coefficient
functional on `R[s]`, evaluated on the product of a universal point of `𝔾ₐ` rescaled by `α`
and an element of `R[X]`. -/
private theorem mul'_map_coeff_scaledPoint_mul (φ : MonoidAlgebra R X →ₗ[R] R) (α : X) (n : ℕ)
    (m : MonoidAlgebra R X) (p : SymmetricAlgebra R R) :
    LinearMap.mul' R R (TensorProduct.map φ (coeff R n)
        (((gaPointsMulEquiv (R := R)).symm (Multiplicative.ofAdd
            (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))).ofConv p * m ⊗ₜ[R] 1)) =
      coeff R n p * φ (MonoidAlgebra.single (α ^ n) 1 * m) := by
  set τ : SymmetricAlgebra R R →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R :=
    (gaPointsMulEquiv.symm (Multiplicative.ofAdd
      (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1))).ofConv with hτ
  -- Both sides are linear in `p`: compare them on the monomials `sᵏ`.
  refine DFunLike.congr_fun (f := LinearMap.mul' R R ∘ₗ TensorProduct.map φ (coeff R n) ∘ₗ
      LinearMap.mulRight R (m ⊗ₜ[R] (1 : SymmetricAlgebra R R)) ∘ₗ τ.toLinearMap)
    (g := φ (MonoidAlgebra.single (α ^ n) 1 * m) • coeff R n)
    ((monomialBasis R).ext fun k ↦ ?_) p |>.trans (mul_comm _ _)
  have hk : τ (ι R R 1 ^ k) = MonoidAlgebra.single (α ^ k) (1 : R) ⊗ₜ[R] (ι R R 1 ^ k) := by
    rw [map_pow, hτ, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd,
      Algebra.TensorProduct.tmul_pow, MonoidAlgebra.single_pow, one_pow]
  -- On `sᵏ` both sides are `φ (αᵏ m)` when `k = n`, and vanish otherwise.
  rw [monomialBasis_apply]
  obtain rfl | hkn := eq_or_ne k n
  · simp [hk, coeff_pow]
  · simp [hk, coeff_pow, hkn]

/-- **Distributions of the additive group and of a diagonalizable monoid scheme commute up to a
twist by the weight.** Let `D(X)` normalize `x : 𝔾ₐ → G` through `α`, let `φ` be a linear
functional on `R[X]`, and let `γₙ` be the `n`-th coefficient functional on `R[s]`. In the
convolution algebra of the coordinate bialgebra of `G`, the pullbacks satisfy
`φ * γₙ = γₙ * (αⁿ · φ)`, where `αⁿ · φ` is `φ` precomposed with multiplication by `αⁿ`. -/
theorem HasConjugationWeight.convPrecomp_mul_convPrecomp_coeff (h : x.HasConjugationWeight π α)
    (φ : MonoidAlgebra R X →ₗ[R] R) (n : ℕ) :
    π.toCoalgHom.convPrecomp (toConv φ) * x.toCoalgHom.convPrecomp (toConv (coeff R n)) =
      x.toCoalgHom.convPrecomp (toConv (coeff R n)) *
        π.toCoalgHom.convPrecomp
          (toConv (φ ∘ₗ LinearMap.mulLeft R (MonoidAlgebra.single (α ^ n) (1 : R)))) := by
  -- The underlying linear map of a convolution product of two points.
  have hmul (g₁ g₂ : WithConv (H →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R)) :
      (g₁ * g₂).ofConv.toLinearMap =
        LinearMap.mul' R _ ∘ₗ
          TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ Coalgebra.comul := by
    have hb := _root_.AlgHom.toLinearMap_convMul g₁ g₂
    rw [LinearMap.convMul_def] at hb
    exact toConv_injective hb
  -- Pair both sides of the relation between the universal points with `φ ⊗ γₙ`.
  have key := congrArg (fun g : WithConv (H →ₐ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R) ↦
    LinearMap.mul' R R ∘ₗ TensorProduct.map φ (coeff R n) ∘ₗ g.ofConv.toLinearMap)
    (hasConjugationWeight_iff.mp h)
  simp only [hmul] at key
  have hl : LinearMap.mul' R R ∘ₗ TensorProduct.map φ (coeff R n) ∘ₗ
        LinearMap.mul' R (MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R) ∘ₗ
        TensorProduct.map
          (π.mapDomain (toConv (Algebra.TensorProduct.includeLeft : MonoidAlgebra R X →ₐ[R]
            MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R))).ofConv.toLinearMap
          (x.mapDomain (toConv Algebra.TensorProduct.includeRight)).ofConv.toLinearMap =
      LinearMap.mul' R R ∘ₗ TensorProduct.map (π.toCoalgHom.convPrecomp (toConv φ)).ofConv
        (x.toCoalgHom.convPrecomp (toConv (coeff R n))).ofConv :=
    TensorProduct.ext' fun a b ↦ by simp
  have hr : LinearMap.mul' R R ∘ₗ TensorProduct.map φ (coeff R n) ∘ₗ
        LinearMap.mul' R (MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R) ∘ₗ
        TensorProduct.map
          (x.mapDomain (gaPointsMulEquiv.symm (Multiplicative.ofAdd
            (MonoidAlgebra.single α (1 : R) ⊗ₜ[R] ι R R 1)))).ofConv.toLinearMap
          (π.mapDomain (toConv (Algebra.TensorProduct.includeLeft : MonoidAlgebra R X →ₐ[R]
            MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R))).ofConv.toLinearMap =
      LinearMap.mul' R R ∘ₗ
        TensorProduct.map (x.toCoalgHom.convPrecomp (toConv (coeff R n))).ofConv
          (π.toCoalgHom.convPrecomp (toConv
            (φ ∘ₗ LinearMap.mulLeft R (MonoidAlgebra.single (α ^ n) (1 : R))))).ofConv :=
    TensorProduct.ext' fun a b ↦ by
      -- Evaluating both sides at `a ⊗ b` leaves the pairing of `φ ⊗ γₙ` with the product of
      -- the rescaled universal point at `x a` and `π b ⊗ 1` on the left, and
      -- `γₙ (x a) * φ (αⁿ * π b)` on the right.
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply, mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, CoalgHom.convPrecomp_apply_ofConv,
        LinearMap.coe_ofClass, coe_toCoalgHom, LinearMap.mulLeft_apply]
      exact mul'_map_coeff_scaledPoint_mul φ α n (π b) (x a)
  refine WithConv.ofConv_injective ?_
  rw [LinearMap.convMul_def, LinearMap.convMul_def, ofConv_toConv, ofConv_toConv,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← hl, ← hr]
  simpa only [LinearMap.comp_assoc] using key

end Distribution

section WeightShift

variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **The divided-power operators of a homomorphism from the additive group shift weights.** If
`D(X)` normalizes `x : 𝔾ₐ → G` through `α`, then on every representation of `G` the operator
`E⁽ⁿ⁾` maps the `χ`-weight submodule into the `χ αⁿ`-weight submodule. -/
theorem HasConjugationWeight.dividedPower_mem_weightSpace (h : x.HasConjugationWeight π α)
    (n : ℕ) {χ : X} {v : V} (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom χ) :
    dividedPower V x.toCoalgHom n v ∈
      DiagonalizableGroup.weightSpace V π.toCoalgHom (χ * α ^ n) := by
  -- The projection onto the weight `χ αⁿ` fixes `E⁽ⁿ⁾ v`: move it past `E⁽ⁿ⁾`.
  have key : Comodule.convolutionAction (M := V)
        (π.toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff R X (χ * α ^ n))))
        (dividedPower V x.toCoalgHom n v) = dividedPower V x.toCoalgHom n v := by
    -- The functional `αⁿ · γ`, for `γ` the coefficient of `χ αⁿ`, takes the value `1` at `χ`.
    have hχ : (Comodule.monoidCoeff R X (χ * α ^ n) ∘ₗ
        LinearMap.mulLeft R (MonoidAlgebra.single (α ^ n) (1 : R))) (MonoidAlgebra.single χ 1) =
        1 := by
      simp [MonoidAlgebra.single_mul_single, mul_comm]
    rw [dividedPower_eq_convolutionAction, ← mul_apply_eq_comp, ← map_mul,
      h.convPrecomp_mul_convPrecomp_coeff, map_mul, mul_apply_eq_comp,
      DiagonalizableGroup.convolutionAction_convPrecomp_of_mem_weightSpace hv, hχ, one_smul]
  rw [← key]
  exact DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace _ _ _

/-- The divided-power operator `E⁽ⁿ⁾` of a homomorphism from the additive group normalized
through `α` maps the `χ`-weight submodule into the `χ αⁿ`-weight submodule. -/
theorem HasConjugationWeight.map_dividedPower_weightSpace_le (h : x.HasConjugationWeight π α)
    (n : ℕ) (χ : X) :
    (DiagonalizableGroup.weightSpace V π.toCoalgHom χ).map (dividedPower V x.toCoalgHom n) ≤
      DiagonalizableGroup.weightSpace V π.toCoalgHom (χ * α ^ n) :=
  Submodule.map_le_iff_le_comap.mpr fun _ hv ↦ h.dividedPower_mem_weightSpace n hv

end WeightShift

end BialgHom
