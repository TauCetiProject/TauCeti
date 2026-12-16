/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.DividedPower
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Divided-power operators of a homomorphism from the additive group, and their weight shift

Let `G` be an affine monoid scheme over `R` with coordinate bialgebra `H`, and let
`x : 𝔾ₐ → G` be a homomorphism, given by a morphism `H → R[s] = SymmetricAlgebra R R`. Restricting
a representation `V` of `G` along `x` gives a representation of `𝔾ₐ`, hence a locally finite
divided-power family of operators on `V`
(`TauCeti.AdditiveGroup.comoduleEquivDividedPowerFamily`). This file names these operators,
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

* `TauCeti.AdditiveGroup.dividedPower`: the divided-power operators `E⁽ⁿ⁾` on a comodule of a
  coalgebra morphism to the coordinate algebra of `𝔾ₐ`.
* `BialgHom.HasConjugationWeight`: a homomorphism `𝔾ₐ → G` is normalized by a homomorphism
  `D(X) → G` through the character `α`.

## Main results

* `TauCeti.AdditiveGroup.isDividedPowerFamily_dividedPower`: the operators `E⁽ⁿ⁾` are a locally
  finite divided-power family.
* `TauCeti.AdditiveGroup.endOfPoint_comp_tmul_eq_finsum`: the point `x(a)` acts by
  `∑ₙ aⁿ E⁽ⁿ⁾`.
* `BialgHom.HasConjugationWeight.mapDomain_mul_mapDomain` and
  `BialgHom.hasConjugationWeight_iff_forall`: normalization through `α` holds for the points
  with values in every commutative algebra, and can be checked on them.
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

namespace TauCeti.AdditiveGroup

universe u v w

section DividedPower

variable {R : Type u} [CommSemiring R]
variable {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable (V : Type w) [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- **The `n`-th divided-power operator of a homomorphism from the additive group.** For a
coalgebra morphism `x : C → R[s]` to the coordinate algebra of `𝔾ₐ` and a right `C`-comodule `V`
with coaction `ρ`, this is the operator `E⁽ⁿ⁾` with `(id ⊗ x) (ρ v) = ∑ₙ E⁽ⁿ⁾ v ⊗ sⁿ`.

If `C` is the coordinate bialgebra of an affine monoid scheme `G`, then `x` is the coordinate
morphism of a homomorphism `𝔾ₐ → G`, `V` is a representation of `G`, and `E⁽ⁿ⁾` is the
coefficient of `aⁿ` in the action of the point `x(a)`
(`TauCeti.AdditiveGroup.endOfPoint_comp_tmul_eq_finsum`). -/
noncomputable def dividedPower (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ) : Module.End R V :=
  Comodule.coactComponent (R := R) (C := C) (M := V) (coeff R n ∘ₗ x.toLinearMap)

variable {V} in
/-- The `n`-th divided-power operator contracts the coaction against the `n`-th coefficient
functional of `R[s]` pulled back along `x`. -/
theorem dividedPower_apply (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ) (v : V) :
    dividedPower V x n v =
      _root_.LinearMap.tensorComponent (coeff R n ∘ₗ x.toLinearMap)
        (Comodule.coact (R := R) (C := C) v) :=
  Comodule.coactComponent_apply _ v

/-- The divided-power operators of `x` are the divided-power components of the coaction of the
comodule corestricted along `x`. -/
theorem dividedPower_eq_coactComponent (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ) :
    letI : Comodule R (SymmetricAlgebra R R) V := Comodule.Corestrict (M := V) x
    dividedPower V x n = coactComponent R V n := by
  let : Comodule R (SymmetricAlgebra R R) V := Comodule.Corestrict (M := V) x
  ext v
  rw [dividedPower_apply, coactComponent_apply, Comodule.corestrict_coact_apply,
    _root_.LinearMap.tensorComponent_map, LinearMap.id_apply]

/-- The `n`-th divided-power operator of `x` is the action of the `n`-th coefficient functional
of `R[s]`, pulled back along `x` to the convolution algebra of `C`. -/
theorem dividedPower_eq_convolutionAction (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ) :
    dividedPower V x n =
      Comodule.convolutionAction (M := V) (x.convPrecomp (toConv (coeff R n))) := by
  ext v
  rw [dividedPower_apply, Comodule.convolutionAction_apply]
  simp

/-- **The divided-power operators of a homomorphism from the additive group are a locally finite
divided-power family**: `E⁽⁰⁾ = 1`, `E⁽ⁱ⁾ E⁽ʲ⁾ = (i + j choose i) E⁽ⁱ⁺ʲ⁾`, and each vector is
killed by all but finitely many `E⁽ⁿ⁾`. -/
theorem isDividedPowerFamily_dividedPower (x : C →ₗc[R] SymmetricAlgebra R R) :
    IsDividedPowerFamily (dividedPower V x) := by
  let : Comodule R (SymmetricAlgebra R R) V := Comodule.Corestrict (M := V) x
  rw [funext (dividedPower_eq_coactComponent V x)]
  exact isDividedPowerFamily_coactComponent R V

/-- The divided-power operators of the identity of `𝔾ₐ` are the divided-power components of the
coaction. -/
@[simp]
theorem dividedPower_id (V : Type w) [AddCommMonoid V] [Module R V]
    [Comodule R (SymmetricAlgebra R R) V] (n : ℕ) :
    dividedPower V (CoalgHom.id R (SymmetricAlgebra R R)) n = coactComponent R V n := by
  ext v
  rw [dividedPower_apply, coactComponent_apply]
  simp

variable {V} in
/-- A morphism of comodules commutes with the divided-power operators. -/
theorem _root_.TauCeti.Comodule.Hom.map_dividedPower {W : Type*} [AddCommMonoid W] [Module R W]
    [Comodule R C W] (f : Comodule.Hom R C V W) (x : C →ₗc[R] SymmetricAlgebra R R) (n : ℕ)
    (v : V) : f (dividedPower V x n v) = dividedPower W x n (f v) :=
  f.map_coactComponent _ v

end DividedPower

section Points

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
variable (V : Type w) [AddCommMonoid V] [Module R V] [Comodule R H V]
variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- **A point of the additive group acts through the divided-power operators.** For a
homomorphism `x : 𝔾ₐ → G` and a point `g` of `𝔾ₐ` with parameter `g s`, the point `x(g)` of `G`
sends `a ⊗ v` to `∑ₙ a (g s)ⁿ ⊗ E⁽ⁿ⁾ v`, a sum with finitely many nonzero terms. -/
theorem endOfPoint_comp_tmul_eq_finsum (x : H →ₐc[R] SymmetricAlgebra R R)
    (g : SymmetricAlgebra R R →ₐ[R] A) (a : A) (v : V) :
    Comodule.endOfPoint V (g.comp (x : H →ₐ[R] SymmetricAlgebra R R)) (a ⊗ₜ[R] v) =
      ∑ᶠ n, (a * g (ι R R 1) ^ n) ⊗ₜ[R] dividedPower V x.toCoalgHom n v := by
  let : Comodule R (SymmetricAlgebra R R) V := Comodule.Corestrict (M := V) x.toCoalgHom
  have hN (n : ℕ) : coactDecomposition R V v n = dividedPower V x.toCoalgHom n v := by
    rw [coactDecomposition_apply, dividedPower_eq_coactComponent]
  rw [← Comodule.endOfPoint_corestrict x g, endOfPoint_tmul_eq_sum, Finsupp.sum,
    finsum_eq_sum_of_support_subset]
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [hN]
  · intro n hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hN]
    exact fun h0 ↦ hn (by simp only [h0, TensorProduct.tmul_zero])

end Points

end TauCeti.AdditiveGroup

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
  rw [monomialBasis_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, hk, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, TensorProduct.map_tmul, LinearMap.mul'_apply, coeff_pow, LinearMap.smul_apply,
    coeff_pow, smul_eq_mul]
  split_ifs with hkn
  · rw [hkn]
  · rw [mul_zero, mul_zero]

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
      simpa using mul'_map_coeff_scaledPoint_mul φ α n (π b) (x a)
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
    rw [dividedPower_eq_convolutionAction, ← mul_apply_eq_comp, ← map_mul,
      h.convPrecomp_mul_convPrecomp_coeff, map_mul, mul_apply_eq_comp,
      DiagonalizableGroup.convolutionAction_convPrecomp_of_mem_weightSpace hv,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, MonoidAlgebra.single_mul_single, mul_one,
      Comodule.monoidCoeff_apply, mul_comm (α ^ n) χ, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, one_smul]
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
