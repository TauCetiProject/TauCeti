/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import TauCeti.Algebra.AlgebraicGroup.Distribution.AugmentationPower
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Coalgebra.Convolution.Opposite
import TauCeti.RingTheory.Ideal.IsAugmentation
import TauCeti.RingTheory.Ideal.Quotient.Finite

/-!
# The algebra of distributions of an affine monoid scheme

Let `A` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid scheme `G`
over `R`, and let `I` be its augmentation ideal, the ideal of functions vanishing at the
identity. A *distribution on `G` of order at most `n`*, supported at the identity, is a linear
functional on `A` vanishing on `I ^ (n + 1)`; equivalently, a linear functional on the algebra
`A ⧸ I ^ (n + 1)` of jets of order `n` at the identity. The distributions of order at most `n`
form an increasing chain of submodules `Dist_n(G)` of the dual of `A`, with union `Dist(G)`.

The dual of the coalgebra `A` is an algebra under convolution, `μ * ν = (μ ⊗ ν) ∘ Δ`, whose
unit is the counit, the evaluation at the identity. The comultiplication maps
`I ^ (n + m + 1)` into `I ^ (n + 1) ⊗ A + A ⊗ I ^ (m + 1)`, so

  `Dist_n(G) * Dist_m(G) ⊆ Dist_(n + m)(G)`,

and `Dist(G)` is a subalgebra of the convolution dual, filtered by the order: the *algebra of
distributions* of `G`, also called its hyperalgebra. The distributions of order `0` are the
multiples of the counit, and those of order at most one are described in
`TauCeti.Algebra.AlgebraicGroup.Distribution.FirstOrder`: they are the sum of the scalars and
the tangent space at the identity.

For an algebraic group over a field of characteristic zero the algebra of distributions is the
universal enveloping algebra of the Lie algebra. In positive characteristic the image of the
enveloping algebra can be strictly smaller: for the additive group the algebra of distributions
has the basis of divided powers of the invariant derivation, which the powers of that derivation
do not span. A rational representation of `G` induces a module over `Dist(G)`, and this action
extends the action of the Lie algebra. For an infinitesimal group, such as a Frobenius kernel,
some power of `I` vanishes and `Dist(G)` is the whole dual of `A`.

A morphism of bialgebras `f : A →ₐc[R] B`, that is, a morphism of monoid schemes from the
spectrum of `B` to the spectrum of `A`, pushes distributions forward by precomposition, and
this is a morphism of filtered algebras.

## Main declarations

* `TauCeti.Bialgebra.distributions`: the distributions of order at most `n`, a submodule of the
  convolution dual, with `TauCeti.Bialgebra.mem_distributions_iff`.
* `TauCeti.Bialgebra.distributions_mono`, `TauCeti.Bialgebra.one_mem_distributions`: the order
  filtration is increasing and contains the counit.
* `TauCeti.Bialgebra.distributions_zero`: the distributions of order `0` are the multiples of
  the counit.
* `TauCeti.Bialgebra.moduleFinite_quotient_augmentationIdeal_pow`: the jets are finite over `R`
  when the augmentation ideal is finitely generated.
* `TauCeti.Bialgebra.distributionsEquivDual`: the distributions of order at most `n` are the
  functionals on the jets of order `n`.
* `TauCeti.Bialgebra.mul_mem_distributions`: the convolution of distributions of orders at most
  `n` and `m` has order at most `n + m`; `TauCeti.Bialgebra.pow_mem_distributions`. The order
  filtration is a `SetLike.GradedMonoid`.
* `TauCeti.Bialgebra.lie_mem_distributions`: the commutator of distributions of orders at most
  `n` and `m` has order at most `n + m - 1`.
* `TauCeti.Bialgebra.distributionAlgebra`: the algebra of distributions, a subalgebra of the
  convolution dual, with `TauCeti.Bialgebra.mem_distributionAlgebra_iff` and
  `TauCeti.Bialgebra.toSubmodule_distributionAlgebra`: it is the union of the order filtration.
* `TauCeti.Bialgebra.exists_forall_mem_distributions`: finitely many distributions have a
  common bound on their orders.
* `TauCeti.Bialgebra.distributionAlgebra_eq_top_of_pow_eq_bot`: every functional is a
  distribution when a power of the augmentation ideal vanishes.
* `BialgHom.distributionAlgebraMap`: the push-forward of distributions along a morphism of
  bialgebras, with `BialgHom.distributionAlgebraMap_id`, `BialgHom.distributionAlgebraMap_comp`,
  `BialgHom.distributionAlgebraMap_mem_distributions` and
  `BialgHom.distributionAlgebraMap_injective`.
* `BialgHom.distributionAlgebraMap_mem_distributions_iff`,
  `BialgHom.mem_range_distributionAlgebraMap_iff`: along a surjective morphism of bialgebras,
  that is, along a closed immersion of monoid schemes, the push-forward reflects the order, and
  its image consists of the distributions vanishing on the kernel of the morphism.
* `AlgHom.toConv_comp_mem_distributions`: precomposition with a morphism of algebras that
  commutes with the counits, such as the antipode of a Hopf algebra, preserves the order.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §7.1–7.9.
* Tau Ceti pull request #56522: the definition of `TauCeti.Bialgebra.distributions` as the dual
  annihilator of `I ^ (n + 1)` transported to the convolution dual follows it.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace Bialgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Bialgebra R A]

/-- The distributions of order at most `n` on the affine monoid scheme with coordinate ring `A`:
the linear functionals on `A` vanishing on the `(n + 1)`-st power of the augmentation ideal, as a
submodule of the convolution dual of `A`. -/
def distributions (n : ℕ) : Submodule R (ConvolutionDual R A) :=
  ((AugmentationIdeal R A ^ (n + 1)).restrictScalars R).dualAnnihilator.comap
    (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap

variable {R A}

/-- A functional is a distribution of order at most `n` exactly when it vanishes on the
`(n + 1)`-st power of the augmentation ideal.

The `simp` priority is low so that membership lemmas for particular distributions, such as
`one_mem_distributions`, apply before this unfolding. -/
@[simp low]
theorem mem_distributions_iff {n : ℕ} {μ : ConvolutionDual R A} :
    μ ∈ distributions R A n ↔ ∀ x ∈ AugmentationIdeal R A ^ (n + 1), μ.ofConv x = 0 := by
  simp [distributions, Submodule.mem_dualAnnihilator]

variable (R A)

/-- The order filtration is increasing. -/
theorem distributions_mono : Monotone (distributions R A) := fun _ _ h _ hμ ↦
  mem_distributions_iff.2 fun x hx ↦
    mem_distributions_iff.1 hμ x (Ideal.pow_le_pow_right (Nat.succ_le_succ h) hx)

/-- The counit, the unit of the convolution dual, is a distribution of every order: it is the
evaluation at the identity. -/
@[simp]
theorem one_mem_distributions (n : ℕ) : (1 : ConvolutionDual R A) ∈ distributions R A n :=
  mem_distributions_iff.2 fun x hx ↦ by
    rw [LinearMap.ofConv_one_eq_counit]
    simpa [RingHom.mem_ker] using Ideal.pow_le_self n.succ_ne_zero hx

/-- The scalar multiples of the counit are distributions of every order. -/
@[simp]
theorem algebraMap_mem_distributions (r : R) (n : ℕ) :
    algebraMap R (ConvolutionDual R A) r ∈ distributions R A n := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (distributions R A n).smul_mem r (one_mem_distributions R A n)

variable {R A}

/-- A distribution of order `0` is determined by its value at `1`: it is that multiple of the
counit. -/
theorem ofConv_apply_of_mem_distributions_zero {μ : ConvolutionDual R A}
    (hμ : μ ∈ distributions R A 0) (a : A) :
    μ.ofConv a = Coalgebra.counit (R := R) a * μ.ofConv 1 := by
  have h := mem_distributions_iff.1 hμ _ <| by
    rw [zero_add, pow_one]
    exact (_root_.Bialgebra.counitAlgHom R A).sub_algebraMap_apply_mem_ker a
  rw [map_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] at h
  rw [h, _root_.Bialgebra.counitAlgHom_apply]

variable (R A)

/-- The distributions of order `0` are the scalar multiples of the counit. -/
theorem distributions_zero : distributions R A 0 = R ∙ (1 : ConvolutionDual R A) := by
  refine le_antisymm (fun μ hμ ↦ Submodule.mem_span_singleton.2 ⟨μ.ofConv 1, ?_⟩)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (one_mem_distributions R A 0))
  ext a
  simp [ofConv_apply_of_mem_distributions_zero hμ a, mul_comm]

/-- If the `(n + 1)`-st power of the augmentation ideal vanishes, every functional is a
distribution of order at most `n`. This is the case of an infinitesimal group scheme. -/
theorem distributions_eq_top_of_pow_eq_bot {n : ℕ}
    (h : AugmentationIdeal R A ^ (n + 1) = ⊥) : distributions R A n = ⊤ :=
  top_unique fun μ _ ↦ mem_distributions_iff.2 fun x hx ↦ by
    rw [h, Ideal.mem_bot] at hx
    rw [hx, map_zero]

/-! ### Duality with jets -/

variable {R A} in
/-- The algebras `A ⧸ I ^ n` of jets at the identity are finite over `R` when the augmentation
ideal `I` is finitely generated. -/
theorem moduleFinite_quotient_augmentationIdeal_pow (h : (AugmentationIdeal R A).FG) (n : ℕ) :
    Module.Finite R (A ⧸ AugmentationIdeal R A ^ n) := by
  have : Module.Finite A (AugmentationIdeal R A) := Module.Finite.iff_fg.2 h
  have : Module.Finite R (A ⧸ AugmentationIdeal R A) :=
    Module.Finite.equiv (Ideal.quotientKerAlgEquivOfSurjective
      (f := _root_.Bialgebra.counitAlgHom R A)
      _root_.Bialgebra.counit_surjective).symm.toLinearEquiv
  exact Ideal.moduleFinite_quotient_pow _ n

/-- The distributions of order at most `n` are the linear functionals on the algebra
`A ⧸ I ^ (n + 1)` of jets of order `n` at the identity, where `I` is the augmentation ideal. -/
noncomputable def distributionsEquivDual (n : ℕ) :
    distributions R A n ≃ₗ[R] Module.Dual R (A ⧸ AugmentationIdeal R A ^ (n + 1)) :=
  ((WithConv.linearEquiv R (Module.Dual R A)).ofSubmodule'
      ((AugmentationIdeal R A ^ (n + 1)).restrictScalars R).dualAnnihilator).trans
    (((AugmentationIdeal R A ^ (n + 1)).restrictScalars R).dualQuotEquivDualAnnihilator.symm.trans
      (Submodule.Quotient.restrictScalarsEquiv R (AugmentationIdeal R A ^ (n + 1))).symm.dualMap)

variable {R A}

/-- The functional on jets attached to a distribution takes the class of `a` to the value of
the distribution at `a`. -/
@[simp]
theorem distributionsEquivDual_apply_mk {n : ℕ} (μ : distributions R A n) (a : A) :
    distributionsEquivDual R A n μ (Ideal.Quotient.mk _ a) =
      (μ : ConvolutionDual R A).ofConv a := by
  -- Unfolding the filtration to a preimage lets the rewriting lemmas see the composite.
  unfold distributionsEquivDual
  unfold distributions at μ ⊢
  simp only [← Ideal.Quotient.mk_eq_mk, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
  -- What remains is the evaluation of an element of the dual annihilator, which Mathlib defines
  -- as the evaluation of the underlying functional without stating a rewriting lemma.
  rfl

/-- The distribution attached to a functional on jets takes `a` to the value of the functional
at the class of `a`. -/
@[simp]
theorem ofConv_distributionsEquivDual_symm_apply {n : ℕ}
    (φ : Module.Dual R (A ⧸ AugmentationIdeal R A ^ (n + 1))) (a : A) :
    (((distributionsEquivDual R A n).symm φ : distributions R A n) :
      ConvolutionDual R A).ofConv a = φ (Ideal.Quotient.mk _ a) := by
  obtain ⟨μ, rfl⟩ := (distributionsEquivDual R A n).surjective φ
  rw [LinearEquiv.symm_apply_apply, distributionsEquivDual_apply_mk]

/-- A distribution of order at most `n` factors through the jets of order `n`. -/
theorem ofConv_eq_distributionsEquivDual_comp {n : ℕ} (μ : distributions R A n) :
    (μ : ConvolutionDual R A).ofConv =
      distributionsEquivDual R A n μ ∘ₗ
        (Ideal.Quotient.mkₐ R (AugmentationIdeal R A ^ (n + 1))).toLinearMap :=
  LinearMap.ext fun a ↦ (distributionsEquivDual_apply_mk μ a).symm

/-! ### Convolution -/

/-- The convolution of a distribution of order at most `n` with a distribution of order at most
`m` is a distribution of order at most `n + m`. -/
theorem mul_mem_distributions {n m : ℕ} {μ ν : ConvolutionDual R A}
    (hμ : μ ∈ distributions R A n) (hν : ν ∈ distributions R A m) :
    μ * ν ∈ distributions R A (n + m) := by
  refine mem_distributions_iff.2 fun x hx ↦ ?_
  -- the comultiplication of `x` dies in the tensor product of the two jet algebras
  have h := map_mkₐ_comul_eq_zero_of_mem_augmentationIdeal_pow (R := R) hx
  rw [← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq] at h
  rw [LinearMap.convMul_apply, ofConv_eq_distributionsEquivDual_comp ⟨μ, hμ⟩,
    ofConv_eq_distributionsEquivDual_comp ⟨ν, hν⟩, TensorProduct.map_comp, LinearMap.comp_apply,
    h, map_zero, map_zero]

variable (R A) in
/-- The product of the submodules of distributions of orders at most `n` and `m` consists of
distributions of order at most `n + m`. -/
theorem distributions_mul_le (n m : ℕ) :
    distributions R A n * distributions R A m ≤ distributions R A (n + m) :=
  Submodule.mul_le.2 fun _ hμ _ hν ↦ mul_mem_distributions hμ hν

variable (R A) in
/-- The order filtration of the distributions is multiplicative: the counit has order `0`, and
convolution adds orders. -/
instance distributions_gradedMonoid : SetLike.GradedMonoid (distributions R A) where
  one_mem := one_mem_distributions R A 0
  mul_mem _ _ _ _ := mul_mem_distributions

/-- The `k`-th convolution power of a distribution of order at most `n` has order at most
`k * n`. -/
theorem pow_mem_distributions {n : ℕ} {μ : ConvolutionDual R A} (hμ : μ ∈ distributions R A n)
    (k : ℕ) : μ ^ k ∈ distributions R A (k * n) := by
  simpa only [smul_eq_mul] using SetLike.pow_mem_graded k hμ

/-- The commutator of a distribution of order at most `n` with a distribution of order at most
`m` is a distribution of order at most `n + m - 1`: the algebra of distributions of an affine
monoid scheme is commutative up to terms of lower order. -/
theorem lie_mem_distributions {n m : ℕ} {μ ν : ConvolutionDual R A}
    (hμ : μ ∈ distributions R A n) (hν : ν ∈ distributions R A m) :
    ⁅μ, ν⁆ ∈ distributions R A (n + m - 1) := by
  refine mem_distributions_iff.2 fun x hx ↦ ?_
  -- the comultiplication of `x` and its opposite agree in the tensor product of the jet algebras
  have h := map_mkₐ_comm_comul_eq_of_mem_augmentationIdeal_pow (R := R) (n := m) (m := n)
    (Ideal.pow_le_pow_right (by omega) hx)
  rw [← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply (p := Coalgebra.comul x),
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq] at h
  -- convolution in the opposite order is convolution along the opposite comultiplication, and
  -- `ν ⊗ μ` factors through the tensor product of the jet algebras
  rw [Ring.lie_def, WithConv.ofConv_sub, LinearMap.sub_apply, sub_eq_zero,
    WithConv.convMul_apply_eq_mul'_map_comm_comul, LinearMap.convMul_apply,
    ofConv_eq_distributionsEquivDual_comp ⟨μ, hμ⟩, ofConv_eq_distributionsEquivDual_comp ⟨ν, hν⟩,
    TensorProduct.map_comp, LinearMap.comp_apply, LinearMap.comp_apply, h]

variable (R A)

/-- The algebra of distributions of the affine monoid scheme with coordinate ring `A`: the
functionals on `A` vanishing on some power of the augmentation ideal, a subalgebra of the
convolution dual of `A`. It is the subalgebra spanned by the order filtration, which is the
union of that filtration (`toSubmodule_distributionAlgebra`). -/
noncomputable def distributionAlgebra : Subalgebra R (ConvolutionDual R A) :=
  (DirectSum.coeAlgHom (distributions R A)).range

/-- The algebra of distributions is the union of its order filtration. -/
theorem toSubmodule_distributionAlgebra :
    Subalgebra.toSubmodule (distributionAlgebra R A) = ⨆ n, distributions R A n :=
  (Submodule.iSup_eq_toSubmodule_range (distributions R A)).symm

variable {R A}

/-- A functional is a distribution exactly when it is a distribution of some finite order. -/
@[simp]
theorem mem_distributionAlgebra_iff {μ : ConvolutionDual R A} :
    μ ∈ distributionAlgebra R A ↔ ∃ n, μ ∈ distributions R A n := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_distributionAlgebra,
    Submodule.mem_iSup_of_directed _ (distributions_mono R A).directed_le]

/-- Finitely many distributions have a common bound on their orders. -/
theorem exists_forall_mem_distributions (s : Finset (distributionAlgebra R A)) :
    ∃ n, ∀ μ ∈ s, (μ : ConvolutionDual R A) ∈ distributions R A n := by
  choose f hf using fun μ : distributionAlgebra R A ↦ mem_distributionAlgebra_iff.1 μ.property
  exact ⟨s.sup f, fun μ hμ ↦ distributions_mono R A (Finset.le_sup hμ) (hf μ)⟩

variable (R A)

/-- The distributions of order at most `n` are distributions. -/
theorem distributions_le_distributionAlgebra (n : ℕ) :
    distributions R A n ≤ Subalgebra.toSubmodule (distributionAlgebra R A) :=
  fun _ hμ ↦ mem_distributionAlgebra_iff.2 ⟨n, hμ⟩

/-- If some power of the augmentation ideal vanishes, every functional is a distribution. This
is the case of an infinitesimal group scheme, whose algebra of distributions is the whole dual
of its coordinate ring. -/
theorem distributionAlgebra_eq_top_of_pow_eq_bot {n : ℕ}
    (h : AugmentationIdeal R A ^ (n + 1) = ⊥) : distributionAlgebra R A = ⊤ :=
  top_unique fun _ _ ↦ mem_distributionAlgebra_iff.2
    ⟨n, distributions_eq_top_of_pow_eq_bot R A h ▸ Submodule.mem_top⟩

end Bialgebra

end TauCeti

/-! ### Functoriality -/

namespace AlgHom

open TauCeti.Bialgebra TauCeti

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

/-- Precomposition with a morphism of algebras `f : A →ₐ[R] B` that commutes with the counits
maps the distributions of order at most `n` on `B` to distributions of order at most `n` on `A`.
Besides morphisms of bialgebras, this applies to the antipode of a commutative Hopf algebra. -/
theorem toConv_comp_mem_distributions (f : A →ₐ[R] B)
    (hf : (_root_.Bialgebra.counitAlgHom R B).comp f = _root_.Bialgebra.counitAlgHom R A)
    {n : ℕ} {μ : ConvolutionDual R B} (hμ : μ ∈ distributions R B n) :
    toConv (μ.ofConv ∘ₗ f.toLinearMap) ∈ distributions R A n :=
  mem_distributions_iff.2 fun x hx ↦
    mem_distributions_iff.1 hμ (f x) (f.apply_mem_augmentationIdeal_pow hf hx)

/-- Push-forward along a counit-preserving algebra map on distributions of arbitrary order. -/
noncomputable def distributionLinearMap (f : A →ₐ[R] B)
    (hε : (Bialgebra.counitAlgHom R B).comp f = Bialgebra.counitAlgHom R A) :
    distributionAlgebra R B →ₗ[R] distributionAlgebra R A :=
  ((WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap.comp
    (f.toLinearMap.dualMap.comp
      ((WithConv.linearEquiv R (Module.Dual R B)).toLinearMap.comp
        (distributionAlgebra R B).val.toLinearMap))).codRestrict
    (distributionAlgebra R A).toSubmodule fun μ ↦ by
      obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.mp μ.property
      exact mem_distributionAlgebra_iff.mpr ⟨n, f.toConv_comp_mem_distributions hε hn⟩

@[simp]
theorem ofConv_distributionLinearMap_apply (f : A →ₐ[R] B)
    (hε : (Bialgebra.counitAlgHom R B).comp f = Bialgebra.counitAlgHom R A)
    (μ : distributionAlgebra R B) (a : A) :
    (f.distributionLinearMap hε μ).val.ofConv a = μ.val.ofConv (f a) := by
  -- The restriction uses the underlying submodule of the distribution subalgebra.
  dsimp only [distributionLinearMap]
  erw [LinearMap.codRestrict_apply]
  simp

/-- Push-forward along a counit-preserving algebra map preserves the order filtration. -/
theorem distributionLinearMap_mem_distributions (f : A →ₐ[R] B)
    (hε : (Bialgebra.counitAlgHom R B).comp f = Bialgebra.counitAlgHom R A)
    {n : ℕ} {μ : distributionAlgebra R B} (hμ : μ.val ∈ distributions R B n) :
    (f.distributionLinearMap hε μ).val ∈ distributions R A n := by
  have hm : (f.distributionLinearMap hε μ).val = toConv (μ.val.ofConv ∘ₗ f.toLinearMap) :=
    ofConv_injective (LinearMap.ext (f.ofConv_distributionLinearMap_apply hε μ))
  exact hm.symm ▸ f.toConv_comp_mem_distributions hε hμ

/-- Push-forward along the identity algebra map is the identity. -/
@[simp]
theorem distributionLinearMap_id :
    (AlgHom.id R A).distributionLinearMap (by simp) = LinearMap.id :=
  LinearMap.ext fun _ ↦ Subtype.ext <| WithConv.ext <| LinearMap.ext fun _ ↦ by simp

/-- Push-forward along counit-preserving algebra maps respects composition. -/
theorem distributionLinearMap_comp {C : Type*} [CommRing C] [Bialgebra R C]
    (g : B →ₐ[R] C) (f : A →ₐ[R] B)
    (hg : (Bialgebra.counitAlgHom R C).comp g = Bialgebra.counitAlgHom R B)
    (hf : (Bialgebra.counitAlgHom R B).comp f = Bialgebra.counitAlgHom R A) :
    (g.comp f).distributionLinearMap (by rw [← AlgHom.comp_assoc, hg, hf]) =
      (f.distributionLinearMap hf).comp (g.distributionLinearMap hg) :=
  LinearMap.ext fun _ ↦ Subtype.ext <| WithConv.ext <| LinearMap.ext fun _ ↦ by simp

end AlgHom

namespace BialgHom

open TauCeti.Bialgebra TauCeti

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Bialgebra R A] [Bialgebra R B] [Bialgebra R C]

/-- Precomposition with a morphism of bialgebras `f : A →ₐc[R] B` maps the distributions of
order at most `n` on `B` to distributions of order at most `n` on `A`: this is the push-forward
of distributions along the morphism of monoid schemes given by `f`. -/
theorem convPrecomp_mem_distributions (f : A →ₐc[R] B) {n : ℕ} {μ : ConvolutionDual R B}
    (hμ : μ ∈ distributions R B n) :
    CoalgHom.convPrecomp f.toCoalgHom μ ∈ distributions R A n :=
  (f : A →ₐ[R] B).toConv_comp_mem_distributions f.counitAlgHom_comp hμ

/-- The push-forward of distributions along the morphism of monoid schemes given by a morphism
of bialgebras `f : A →ₐc[R] B`: precomposition with `f`, a morphism of algebras from the
distributions on `B` to the distributions on `A`. -/
noncomputable def distributionAlgebraMap (f : A →ₐc[R] B) :
    distributionAlgebra R B →ₐ[R] distributionAlgebra R A :=
  ((CoalgHom.convPrecomp f.toCoalgHom).comp (distributionAlgebra R B).val).codRestrict
    (distributionAlgebra R A) fun μ ↦ by
      obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.1 μ.property
      exact mem_distributionAlgebra_iff.2 ⟨n, f.convPrecomp_mem_distributions hn⟩

/-- The push-forward of a distribution `μ` along `f` is, as a functional, the precomposition of
`μ` with `f`. -/
-- Not a `simp` lemma: `ofConv_distributionAlgebraMap_apply` evaluates the left-hand side.
theorem coe_distributionAlgebraMap (f : A →ₐc[R] B) (μ : distributionAlgebra R B) :
    (f.distributionAlgebraMap μ : ConvolutionDual R A) = CoalgHom.convPrecomp f.toCoalgHom μ := by
  rw [distributionAlgebraMap, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The push-forward of a distribution `μ` along `f` takes `a` to the value of `μ` at `f a`. -/
@[simp]
theorem ofConv_distributionAlgebraMap_apply (f : A →ₐc[R] B) (μ : distributionAlgebra R B)
    (a : A) :
    (f.distributionAlgebraMap μ : ConvolutionDual R A).ofConv a =
      (μ : ConvolutionDual R B).ofConv (f a) := by
  simp [distributionAlgebraMap]

/-- For a bialgebra map, linear push-forward is the underlying linear map of algebra
push-forward. -/
@[simp]
theorem distributionLinearMap_toAlgHom (f : A →ₐc[R] B) :
    (f : A →ₐ[R] B).distributionLinearMap f.counitAlgHom_comp =
      f.distributionAlgebraMap.toLinearMap :=
  LinearMap.ext fun _ ↦ Subtype.ext <| WithConv.ext <| LinearMap.ext fun _ ↦ by simp

/-- The push-forward along `f` preserves the order filtration. -/
theorem distributionAlgebraMap_mem_distributions (f : A →ₐc[R] B) {n : ℕ}
    {μ : distributionAlgebra R B} (hμ : (μ : ConvolutionDual R B) ∈ distributions R B n) :
    (f.distributionAlgebraMap μ : ConvolutionDual R A) ∈ distributions R A n :=
  f.convPrecomp_mem_distributions hμ

/-- The push-forward of distributions along the identity is the identity. -/
@[simp]
theorem distributionAlgebraMap_id :
    (BialgHom.id R A).distributionAlgebraMap = AlgHom.id R (distributionAlgebra R A) :=
  AlgHom.ext fun _ ↦ Subtype.ext <| WithConv.ext <| LinearMap.ext fun _ ↦ by simp

/-- The push-forward of distributions is compatible with composition. -/
theorem distributionAlgebraMap_comp (g : B →ₐc[R] C) (f : A →ₐc[R] B) :
    (g.comp f).distributionAlgebraMap =
      f.distributionAlgebraMap.comp g.distributionAlgebraMap :=
  AlgHom.ext fun _ ↦ Subtype.ext <| WithConv.ext <| LinearMap.ext fun _ ↦ by simp

/-- The push-forward of distributions along a surjective morphism of bialgebras, that is, along
a closed immersion of monoid schemes, is injective: the distributions on a closed submonoid are
distributions on the ambient monoid. -/
theorem distributionAlgebraMap_injective {f : A →ₐc[R] B} (hf : Function.Surjective f) :
    Function.Injective f.distributionAlgebraMap := fun _ _ h ↦
  Subtype.ext <| CoalgHom.convPrecomp_injective (h := f.toCoalgHom) hf (congrArg Subtype.val h)

/-- Along a surjective morphism of bialgebras `f : A →ₐc[R] B`, that is, along a closed immersion
of monoid schemes, the push-forward reflects the order of distributions: a functional on `B` is a
distribution of order at most `n` exactly when its push-forward is one on `A`. -/
theorem convPrecomp_mem_distributions_iff {f : A →ₐc[R] B} (hf : Function.Surjective f) {n : ℕ}
    {μ : ConvolutionDual R B} :
    CoalgHom.convPrecomp f.toCoalgHom μ ∈ distributions R A n ↔ μ ∈ distributions R B n := by
  refine ⟨fun h ↦ mem_distributions_iff.2 fun x hx ↦ ?_, f.convPrecomp_mem_distributions⟩
  rw [← map_augmentationIdeal_of_surjective hf, ← Ideal.map_pow] at hx
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective (f : A →+* B) hf).1 hx
  have h' := mem_distributions_iff.1 h a ha
  rwa [CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply] at h'

/-- The push-forward along a surjective morphism of bialgebras reflects the order filtration. -/
theorem distributionAlgebraMap_mem_distributions_iff {f : A →ₐc[R] B}
    (hf : Function.Surjective f) {n : ℕ} {μ : distributionAlgebra R B} :
    (f.distributionAlgebraMap μ : ConvolutionDual R A) ∈ distributions R A n ↔
      (μ : ConvolutionDual R B) ∈ distributions R B n := by
  rw [coe_distributionAlgebraMap, convPrecomp_mem_distributions_iff hf]

/-- **The distributions on a closed submonoid are the distributions on the ambient monoid that
vanish on its ideal.** A distribution on `A` is the push-forward of a distribution along a
surjective morphism of bialgebras `f : A →ₐc[R] B` exactly when it vanishes on the kernel of
`f`. -/
theorem mem_range_distributionAlgebraMap_iff {f : A →ₐc[R] B} (hf : Function.Surjective f)
    {μ : distributionAlgebra R A} :
    μ ∈ f.distributionAlgebraMap.range ↔
      ∀ a, f a = 0 → (μ : ConvolutionDual R A).ofConv a = 0 := by
  refine ⟨fun hμ a ha ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ν, rfl⟩ := (AlgHom.mem_range _).1 hμ
    rw [ofConv_distributionAlgebraMap_apply, ha, map_zero]
  · have hμ : (μ : ConvolutionDual R A).ofConv ∈ LinearMap.range f.toLinearMap.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ hf]
      exact (Submodule.mem_dualAnnihilator _).2 fun a ha ↦ h a (LinearMap.mem_ker.1 ha)
    obtain ⟨ν, hν⟩ := hμ
    have hpre : CoalgHom.convPrecomp f.toCoalgHom (toConv ν) = μ :=
      WithConv.ext <| by
        rw [CoalgHom.convPrecomp_apply_ofConv, ofConv_toConv, ← CoalgHom.toLinearMap_eq_ofClass,
          ← LinearMap.dualMap_apply', hν]
    obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.1 μ.property
    rw [← hpre, convPrecomp_mem_distributions_iff hf] at hn
    exact ⟨⟨toConv ν, mem_distributionAlgebra_iff.2 ⟨n, hn⟩⟩,
      Subtype.ext <| (f.coe_distributionAlgebraMap _).trans hpre⟩

end BialgHom
