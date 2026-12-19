/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Basic

/-!
# Distributions of order at most one

Let `A` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid scheme `G`,
with counit `ε` and augmentation ideal `I`. A linear functional `μ` on `A` is a distribution of
order at most one, that is, vanishes on `I ^ 2`, exactly when it satisfies the Leibniz rule at
the identity

  `μ (a * b) = ε a * μ b + μ a * ε b - ε a * ε b * μ 1`.

When `μ 1 = 0` this says that `μ` is a point derivation at the identity, a tangent vector. In
general `μ` is the sum of the multiple `μ 1 • ε` of the counit and a tangent vector: writing `da`
for the class of `a - ε a` in the cotangent space `I ⧸ I ^ 2`, every distribution of order at
most one is `a ↦ r * ε a + f (da)` for a unique scalar `r` and a unique functional `f` on the
cotangent space. So

  `Dist_1(G) ≃ R × (I ⧸ I ^ 2)*`,

and the distributions of order at most one vanishing at `1` are the tangent space at the
identity, the Lie algebra of `G` when `G` is a group
(compare `Derivation.cotangentLinearEquiv`).

## Main declarations

* `TauCeti.Bialgebra.mem_distributions_one_iff`: the Leibniz rule characterizes the
  distributions of order at most one.
* `TauCeti.Bialgebra.firstOrderDistribution`: the distribution `a ↦ r * ε a + f (da)`.
* `TauCeti.Bialgebra.distributionsOneEquiv`: the distributions of order at most one are the sum
  of the scalars and the dual of the cotangent space, with
  `TauCeti.Bialgebra.fst_distributionsOneEquiv` and
  `TauCeti.Bialgebra.snd_distributionsOneEquiv_cotangentMap`; it is inverse to
  `TauCeti.Bialgebra.firstOrderDistribution`
  (`TauCeti.Bialgebra.firstOrderDistribution_distributionsOneEquiv`,
  `TauCeti.Bialgebra.distributionsOneEquiv_firstOrderDistribution`).

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §7.1, §7.7.
-/

public section

open TensorProduct WithConv Coalgebra

namespace TauCeti

namespace Bialgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Bialgebra R A]

/-- A tangent vector at the identity, a functional `f` on the cotangent space, defines the
distribution `a ↦ f (da)` of order at most one, where `da` is the first-order displacement of
`a` from the identity. -/
@[simp]
theorem toConv_comp_cotangentMap_mem_distributions_one (f : Module.Dual R (CotangentSpace R A)) :
    toConv (f ∘ₗ cotangentMap R A) ∈ distributions R A 1 :=
  mem_distributions_iff.2 fun x hx ↦ by
    have hx' : x ∈ AugmentationIdeal R A := Ideal.pow_le_self (Nat.succ_ne_zero 1) hx
    rw [ofConv_toConv, LinearMap.comp_apply, ← Subtype.coe_mk x hx', cotangentMap_augmentation,
      (Ideal.toCotangent_eq_zero _ _).2 hx, map_zero]

/-- The distribution of order at most one with value `r` at `1` and tangent vector `f`: the
functional `a ↦ r * ε a + f (da)`, where `ε` is the counit and `da` is the first-order
displacement of `a` from the identity. -/
noncomputable def firstOrderDistribution :
    R × Module.Dual R (CotangentSpace R A) →ₗ[R] distributions R A 1 where
  toFun p := ⟨p.fst • 1 + toConv (p.snd ∘ₗ cotangentMap R A),
    add_mem (Submodule.smul_mem _ _ (one_mem_distributions R A 1))
      (toConv_comp_cotangentMap_mem_distributions_one R A p.snd)⟩
  map_add' p q := Subtype.ext <| by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, LinearMap.add_comp, toConv_add,
      Submodule.coe_add]
    abel
  map_smul' r p := Subtype.ext <| by
    simp [mul_smul, LinearMap.smul_comp, smul_add]

variable {R A}

/-- The value of a first-order distribution: `a ↦ r * ε a + f (da)`. -/
@[simp]
theorem ofConv_firstOrderDistribution_apply (p : R × Module.Dual R (CotangentSpace R A))
    (a : A) :
    (firstOrderDistribution R A p : ConvolutionDual R A).ofConv a =
      p.fst * counit (R := R) a + p.snd (cotangentMap R A a) := by
  simp [firstOrderDistribution]

variable (R A)

/-- A first-order distribution determines its value at `1` and its tangent vector. -/
theorem firstOrderDistribution_injective : Function.Injective (firstOrderDistribution R A) := by
  refine (injective_iff_map_eq_zero (firstOrderDistribution R A)).2 fun p hp ↦ ?_
  have h (a : A) : p.fst * counit (R := R) a + p.snd (cotangentMap R A a) = 0 := by
    rw [← ofConv_firstOrderDistribution_apply, hp, Submodule.coe_zero, ofConv_zero,
      LinearMap.zero_apply]
  have h1 : p.fst = 0 := by simpa using h 1
  refine Prod.ext h1 (LinearMap.ext fun c ↦ ?_)
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R A c
  simpa [h1] using h a

/-- Every distribution of order at most one is a first-order distribution: its tangent vector
is its restriction to the augmentation ideal, which vanishes on the square of that ideal. -/
theorem firstOrderDistribution_surjective :
    Function.Surjective (firstOrderDistribution R A) := by
  intro μ
  have hμ := mem_distributions_iff.1 μ.property
  let f : Module.Dual R (CotangentSpace R A) :=
    Ideal.Cotangent.lift ((μ : ConvolutionDual R A).ofConv ∘ₗ
      (AugmentationIdeal R A).subtype.restrictScalars R) fun x y ↦
        hμ _ (by rw [pow_two]; exact Ideal.mul_mem_mul x.property y.property)
  refine ⟨((μ : ConvolutionDual R A).ofConv 1, f),
    Subtype.ext <| WithConv.ext <| LinearMap.ext fun a ↦ ?_⟩
  simp only [ofConv_firstOrderDistribution_apply, cotangentMap_apply, f,
    Ideal.Cotangent.lift_toCotangent, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Submodule.subtype_apply, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
  ring

/-- The distributions of order at most one are the sum of the scalars and the tangent space at
the identity: a distribution `μ` corresponds to its value `μ 1` and its tangent vector, the
functional induced by `μ` on the cotangent space. -/
noncomputable def distributionsOneEquiv :
    distributions R A 1 ≃ₗ[R] R × Module.Dual R (CotangentSpace R A) :=
  (LinearEquiv.ofBijective (firstOrderDistribution R A)
    ⟨firstOrderDistribution_injective R A, firstOrderDistribution_surjective R A⟩).symm

variable {R A}

/-- The inverse of `distributionsOneEquiv` is `firstOrderDistribution`. -/
@[simp]
theorem distributionsOneEquiv_symm_apply (p : R × Module.Dual R (CotangentSpace R A)) :
    (distributionsOneEquiv R A).symm p = firstOrderDistribution R A p := by
  rw [distributionsOneEquiv, LinearEquiv.symm_symm]
  exact LinearEquiv.ofBijective_apply (firstOrderDistribution R A) p

/-- A distribution of order at most one is the first-order distribution of its scalar and
tangent parts. -/
@[simp]
theorem firstOrderDistribution_distributionsOneEquiv (μ : distributions R A 1) :
    firstOrderDistribution R A (distributionsOneEquiv R A μ) = μ := by
  rw [← distributionsOneEquiv_symm_apply, LinearEquiv.symm_apply_apply]

/-- The scalar and tangent parts of the first-order distribution of `p` are the components of
`p`. -/
@[simp]
theorem distributionsOneEquiv_firstOrderDistribution
    (p : R × Module.Dual R (CotangentSpace R A)) :
    distributionsOneEquiv R A (firstOrderDistribution R A p) = p := by
  rw [← distributionsOneEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- The scalar part of a distribution of order at most one is its value at `1`. -/
@[simp]
theorem fst_distributionsOneEquiv (μ : distributions R A 1) :
    (distributionsOneEquiv R A μ).fst = (μ : ConvolutionDual R A).ofConv 1 := by
  conv_rhs => rw [← firstOrderDistribution_distributionsOneEquiv μ]
  rw [ofConv_firstOrderDistribution_apply, _root_.Bialgebra.counit_one, mul_one, cotangentMap_one,
    map_zero, add_zero]

/-- The tangent vector of a distribution `μ` of order at most one takes the first-order
displacement of `a` to `μ a - ε a * μ 1`. -/
@[simp]
theorem snd_distributionsOneEquiv_cotangentMap (μ : distributions R A 1) (a : A) :
    (distributionsOneEquiv R A μ).snd (cotangentMap R A a) =
      (μ : ConvolutionDual R A).ofConv a -
        counit (R := R) a * (μ : ConvolutionDual R A).ofConv 1 := by
  conv_rhs => rw [← firstOrderDistribution_distributionsOneEquiv μ]
  simp only [ofConv_firstOrderDistribution_apply, cotangentMap_one, map_zero,
    _root_.Bialgebra.counit_one, add_zero, mul_one]
  ring

/-- A functional `μ` is a distribution of order at most one exactly when it satisfies the
Leibniz rule at the identity,
`μ (a * b) = ε a * μ b + μ a * ε b - ε a * ε b * μ 1`, where `ε` is the counit. For `μ 1 = 0`
this says that `μ` is a point derivation at the identity. -/
theorem mem_distributions_one_iff {μ : ConvolutionDual R A} :
    μ ∈ distributions R A 1 ↔ ∀ a b : A, μ.ofConv (a * b) =
      counit (R := R) a * μ.ofConv b + μ.ofConv a * counit (R := R) b -
        counit (R := R) a * counit (R := R) b * μ.ofConv 1 := by
  refine ⟨fun hμ a b ↦ ?_, fun h ↦ mem_distributions_iff.2 fun x hx ↦ ?_⟩
  · obtain ⟨p, hp⟩ := firstOrderDistribution_surjective R A ⟨μ, hμ⟩
    obtain rfl : (firstOrderDistribution R A p : ConvolutionDual R A) = μ := congrArg Subtype.val hp
    simp only [ofConv_firstOrderDistribution_apply, cotangentMap_mul, cotangentMap_one, map_add,
      map_smul, map_zero, smul_eq_mul, _root_.Bialgebra.counit_mul, _root_.Bialgebra.counit_one]
    ring
  · rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) fun x y hx hy ↦ by
      rw [map_add, hx, hy, add_zero]
    have ha' : counit (R := R) a = 0 := by simpa [RingHom.mem_ker] using ha
    have hb' : counit (R := R) b = 0 := by simpa [RingHom.mem_ker] using hb
    rw [h, ha', hb']
    ring

end Bialgebra

end TauCeti
