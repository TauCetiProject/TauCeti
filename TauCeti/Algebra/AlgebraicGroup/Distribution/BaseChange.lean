/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Basic
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Algebra
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Directed

/-!
# Base change of jets and distributions

For a commutative bialgebra `A` over a commutative ring `R`, the jets at the identity are
`A ⧸ I ^ (n + 1)`, where `I` is the augmentation ideal. Their formation commutes with every
scalar extension `R → S`, without a flatness hypothesis on either algebra. This follows from
right exactness of tensor products and the fact that the counit is split by the unit.

When the jets are finite projective over `R`, their duals commute with scalar extension too.
Thus distributions of each order commute with arbitrary base change under this hypothesis.
The comparison sends `s ⊗ μ` to the distribution whose value at `t ⊗ a` is
`s * t * algebraMap R S (μ a)`. No smoothness or finite type is needed for the jet comparison;
finite projectivity is an explicit hypothesis only for the comparison of duals.

The comparisons of the finite orders assemble to a morphism of `S`-algebras
`TauCeti.Bialgebra.distributionAlgebraBaseChange` from `S ⊗[R] Dist(G)` to `Dist(G_S)`, where `G`
is the affine monoid scheme with coordinate ring `A`. When the jets of every order are finite
projective it is an equivalence, `TauCeti.Bialgebra.distributionAlgebraBaseChangeEquiv`: the
algebra of distributions is the union of its order filtration, and scalar extension commutes
with this union. So the algebra of distributions of a smooth group scheme over `ℤ`, whose jets
are finite free, determines the algebra of distributions of each of its scalar extensions.

## Main declarations

* `TauCeti.Bialgebra.jetBaseChangeEquiv`: jets commute with scalar extension.
* `TauCeti.Bialgebra.distributionsBaseChange` and
  `TauCeti.Bialgebra.distributionsBaseChangeEquiv`: scalar extension of the distributions of
  order at most `n`.
* `TauCeti.Bialgebra.distributionAlgebraBaseChange`: scalar extension of the algebra of
  distributions, characterized by `TauCeti.Bialgebra.ofConv_distributionAlgebraBaseChange_tmul`.
* `TauCeti.Bialgebra.coe_distributionAlgebraBaseChange_baseChange_inclusion`: it restricts to
  `distributionsBaseChange` on the distributions of order at most `n`.
* `TauCeti.Bialgebra.distributionAlgebraBaseChangeEquiv`: the equivalence for finite projective
  jets; `TauCeti.Bialgebra.distributionAlgebraBaseChange_bijective_of_fg` for a finitely
  generated augmentation ideal and projective jets (automatic over a field).
* `BialgHom.distributionAlgebraMap_comp_distributionAlgebraBaseChange`: naturality in the monoid
  scheme.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §7.1–7.4.
-/

public section

open scoped TensorProduct

namespace TauCeti.Bialgebra

variable (R S A : Type*) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Bialgebra R A]

/-- Jets at the identity commute with arbitrary base change, as algebras. -/
noncomputable def jetBaseChangeEquiv (n : ℕ) :
    S ⊗[R] (A ⧸ AugmentationIdeal R A ^ (n + 1)) ≃ₐ[S]
      (S ⊗[R] A) ⧸ AugmentationIdeal S (S ⊗[R] A) ^ (n + 1) :=
  (Algebra.TensorProduct.tensorQuotientEquiv S A S
    (AugmentationIdeal R A ^ (n + 1))).trans
      (Ideal.quotientEquivAlgOfEq S (by
        rw [Ideal.map_pow, augmentationIdeal_baseChange]))

variable {R S A}

/-- The jet comparison sends the tensor of a scalar and the class of `a` to the class of
their tensor. -/
@[simp]
theorem jetBaseChangeEquiv_tmul_mk (n : ℕ) (s : S) (a : A) :
    jetBaseChangeEquiv R S A n (s ⊗ₜ[R] Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (s ⊗ₜ[R] a) := by
  simp [jetBaseChangeEquiv, Ideal.quotientEquivAlgOfEq_mk]

/-- The inverse jet comparison on the class of a pure tensor. -/
@[simp]
theorem jetBaseChangeEquiv_symm_mk_tmul (n : ℕ) (s : S) (a : A) :
    (jetBaseChangeEquiv R S A n).symm (Ideal.Quotient.mk _ (s ⊗ₜ[R] a)) =
      s ⊗ₜ[R] Ideal.Quotient.mk _ a :=
  (jetBaseChangeEquiv R S A n).symm_apply_eq.mpr (jetBaseChangeEquiv_tmul_mk n s a).symm

variable (R S A)

/-- Scalar extension of distributions of order at most `n`. It is an equivalence when the
order-`n` jet module is finite projective. -/
noncomputable def distributionsBaseChange (n : ℕ) :
    S ⊗[R] distributions R A n →ₗ[S] distributions S (S ⊗[R] A) n :=
  (distributionsEquivDual S (S ⊗[R] A) n).symm.toLinearMap ∘ₗ
    (jetBaseChangeEquiv R S A n).symm.toLinearEquiv.dualMap.toLinearMap ∘ₗ
    Module.Dual.baseChangeEvaluation ∘ₗ
    (distributionsEquivDual R A n).toLinearMap.baseChange S

variable {R S A}

/-- Scalar extension of a distribution evaluates on pure tensors by scalar extension of its
values. This formula characterizes the base-change map. -/
@[simp]
theorem ofConv_distributionsBaseChange_tmul (n : ℕ) (s t : S) (μ : distributions R A n)
    (a : A) :
    (distributionsBaseChange R S A n (s ⊗ₜ[R] μ) : ConvolutionDual S (S ⊗[R] A)).ofConv
        (t ⊗ₜ[R] a) = s * t * algebraMap R S ((μ : ConvolutionDual R A).ofConv a) := by
  simp [distributionsBaseChange, LinearEquiv.dualMap_apply]

/-- The base-change comparisons commute with the inclusions of the order filtration. -/
theorem distributionsBaseChange_inclusion {n m : ℕ} (h : n ≤ m)
    (z : S ⊗[R] distributions R A n) :
    Submodule.inclusion (distributions_mono S (S ⊗[R] A) h)
        (distributionsBaseChange R S A n z) =
      distributionsBaseChange R S A m
        ((Submodule.inclusion (distributions_mono R A h)).baseChange S z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s μ =>
    apply Subtype.ext
    apply WithConv.ext
    refine TensorProduct.AlgebraTensorModule.ext fun t a ↦ ?_
    simp
  | add z w hz hw => simp only [map_add, hz, hw]

/-- Scalar extension of a multiple of the counit is the same multiple of the new counit. -/
@[simp]
theorem coe_distributionsBaseChange_tmul_one (n : ℕ) (s : S) :
    (distributionsBaseChange R S A n
      (s ⊗ₜ[R] (⟨1, one_mem_distributions R A n⟩ : distributions R A n)) :
        ConvolutionDual S (S ⊗[R] A)) = s • 1 := by
  apply WithConv.ext
  refine TensorProduct.AlgebraTensorModule.ext fun t a ↦ ?_
  simp [Algebra.smul_def, mul_comm, mul_assoc]

variable (R S A)

/-- Distributions of order at most `n` commute with every scalar extension when the jets of
order `n` are finite projective. -/
noncomputable def distributionsBaseChangeEquiv (n : ℕ)
    [Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    S ⊗[R] distributions R A n ≃ₗ[S] distributions S (S ⊗[R] A) n :=
  ((distributionsEquivDual R A n).baseChange R S _ _).trans
    (Module.Dual.baseChangeEvaluationEquiv.trans
      ((jetBaseChangeEquiv R S A n).symm.toLinearEquiv.dualMap.trans
        (distributionsEquivDual S (S ⊗[R] A) n).symm))

variable {R S A}

/-- The finite-projective equivalence is the canonical base-change map. -/
@[simp]
theorem distributionsBaseChangeEquiv_toLinearMap (n : ℕ)
    [Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    (distributionsBaseChangeEquiv R S A n).toLinearMap = distributionsBaseChange R S A n := by
  simp only [distributionsBaseChangeEquiv, distributionsBaseChange, LinearEquiv.coe_trans,
    LinearEquiv.coe_baseChange, Module.Dual.baseChangeEvaluationEquiv_toLinearMap,
    LinearMap.comp_assoc]

/-- The equivalence acts by the canonical scalar-extension map. -/
@[simp]
theorem distributionsBaseChangeEquiv_apply (n : ℕ)
    [Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    (z : S ⊗[R] distributions R A n) :
    distributionsBaseChangeEquiv R S A n z = distributionsBaseChange R S A n z :=
  LinearMap.congr_fun (distributionsBaseChangeEquiv_toLinearMap n) z

/-! ### Jets of the scalar extension -/

/-- The jets of a scalar extension are finite when the jets of the original monoid scheme
are. -/
instance (n : ℕ) [Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    Module.Finite S ((S ⊗[R] A) ⧸ AugmentationIdeal S (S ⊗[R] A) ^ (n + 1)) :=
  Module.Finite.equiv (jetBaseChangeEquiv R S A n).toLinearEquiv

/-- The jets of a scalar extension are projective when the jets of the original monoid scheme
are. -/
instance (n : ℕ) [Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    Module.Projective S ((S ⊗[R] A) ⧸ AugmentationIdeal S (S ⊗[R] A) ^ (n + 1)) :=
  Module.Projective.of_equiv (jetBaseChangeEquiv R S A n).toLinearEquiv

/-! ### Scalar extension of the algebra of distributions -/

variable (R S A)

/-- The scalar extension of distributions of order at most `n` is the restriction of the scalar
extension of all functionals, `TauCeti.ConvolutionDual.baseChangeAlgHom`. -/
theorem coe_distributionsBaseChange (n : ℕ) (z : S ⊗[R] distributions R A n) :
    (distributionsBaseChange R S A n z : ConvolutionDual S (S ⊗[R] A)) =
      ConvolutionDual.baseChangeAlgHom R S A ((distributions R A n).subtype.baseChange S z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s μ =>
    apply WithConv.ext
    refine TensorProduct.AlgebraTensorModule.ext fun t a ↦ ?_
    simp
  | add z w hz hw => simp only [map_add, Submodule.coe_add, hz, hw]

variable {R A} in
/-- The scalar extension of a distribution of order at most `n` is a distribution of order at
most `n` on the scalar extension. -/
theorem baseChangeAlgHom_tmul_mem_distributions (s : S) {n : ℕ} {μ : ConvolutionDual R A}
    (hμ : μ ∈ distributions R A n) :
    ConvolutionDual.baseChangeAlgHom R S A (s ⊗ₜ[R] μ) ∈ distributions S (S ⊗[R] A) n := by
  have h := (distributionsBaseChange R S A n (s ⊗ₜ[R] ⟨μ, hμ⟩)).property
  rwa [coe_distributionsBaseChange, LinearMap.baseChange_tmul] at h

/-- **Scalar extension of the algebra of distributions.** For a commutative `R`-algebra `S`, the
morphism of `S`-algebras from the scalar extension of the algebra of distributions of `G` to the
algebra of distributions of the scalar extension `G_S`. It sends `s ⊗ μ` to the distribution
whose value at `t ⊗ a` is `s * t * algebraMap R S (μ a)`.

It is an equivalence when the jets of `G` are finite projective
(`TauCeti.Bialgebra.distributionAlgebraBaseChangeEquiv`). -/
noncomputable def distributionAlgebraBaseChange :
    S ⊗[R] distributionAlgebra R A →ₐ[S] distributionAlgebra S (S ⊗[R] A) :=
  ((ConvolutionDual.baseChangeAlgHom R S A).comp
    (Algebra.TensorProduct.map (AlgHom.id S S) (distributionAlgebra R A).val)).codRestrict
    (distributionAlgebra S (S ⊗[R] A)) fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul s μ =>
        obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.1 μ.property
        exact mem_distributionAlgebra_iff.2 ⟨n, baseChangeAlgHom_tmul_mem_distributions S s hn⟩
      | add z w hz hw => simpa only [map_add] using add_mem hz hw

variable {R S A}

/-- The functional underlying a scalar-extended distribution is the scalar extension of the
underlying tensor of functionals. -/
theorem coe_distributionAlgebraBaseChange (z : S ⊗[R] distributionAlgebra R A) :
    (distributionAlgebraBaseChange R S A z : ConvolutionDual S (S ⊗[R] A)) =
      ConvolutionDual.baseChangeAlgHom R S A
        (Algebra.TensorProduct.map (AlgHom.id S S) (distributionAlgebra R A).val z) := by
  simp [distributionAlgebraBaseChange]

/-- Scalar extension of a distribution evaluates on pure tensors by scalar extension of its
values. This formula characterizes `distributionAlgebraBaseChange`. -/
@[simp]
theorem ofConv_distributionAlgebraBaseChange_tmul (s t : S) (μ : distributionAlgebra R A)
    (a : A) :
    (distributionAlgebraBaseChange R S A (s ⊗ₜ[R] μ) : ConvolutionDual S (S ⊗[R] A)).ofConv
        (t ⊗ₜ[R] a) = s * t * algebraMap R S ((μ : ConvolutionDual R A).ofConv a) := by
  simp [coe_distributionAlgebraBaseChange]

/-- Scalar extension of distributions preserves the order filtration. -/
theorem distributionAlgebraBaseChange_tmul_mem_distributions (s : S) {n : ℕ}
    {μ : distributionAlgebra R A} (hμ : (μ : ConvolutionDual R A) ∈ distributions R A n) :
    (distributionAlgebraBaseChange R S A (s ⊗ₜ[R] μ) : ConvolutionDual S (S ⊗[R] A)) ∈
      distributions S (S ⊗[R] A) n := by
  simpa [coe_distributionAlgebraBaseChange] using baseChangeAlgHom_tmul_mem_distributions S s hμ

/-- On the scalar extension of the distributions of order at most `n`, scalar extension of the
algebra of distributions is the scalar extension `distributionsBaseChange` of that order. -/
theorem coe_distributionAlgebraBaseChange_baseChange_inclusion (n : ℕ)
    (w : S ⊗[R] distributions R A n) :
    (distributionAlgebraBaseChange R S A
        ((Submodule.inclusion (distributions_le_distributionAlgebra R A n)).baseChange S w) :
      ConvolutionDual S (S ⊗[R] A)) = distributionsBaseChange R S A n w := by
  rw [coe_distributionsBaseChange, coe_distributionAlgebraBaseChange]
  congr 1
  induction w using TensorProduct.inductionOn with
  | tmul s μ => simp
  | add z w hz hw => simp only [map_add, hz, hw]

variable (S) in
/-- Every element of the scalar extension of the algebra of distributions comes from the scalar
extension of the distributions of some finite order. -/
theorem exists_baseChange_inclusion_distributions_eq (z : S ⊗[R] distributionAlgebra R A) :
    ∃ (n : ℕ) (w : S ⊗[R] distributions R A n),
      (Submodule.inclusion (distributions_le_distributionAlgebra R A n)).baseChange S w = z := by
  obtain ⟨n, w, rfl⟩ := TensorProduct.exists_mem_range_lTensor_subtype_of_directed
    (fun n ↦ (distributions R A n).submoduleOf (Subalgebra.toSubmodule (distributionAlgebra R A)))
    (Monotone.directed_le fun _ _ h ↦ Submodule.comap_mono (distributions_mono R A h))
    (eq_top_iff.2 fun μ _ ↦
      (mem_distributionAlgebra_iff.1 μ.property).elim fun n hn ↦ Submodule.mem_iSup_of_mem n hn) z
  refine ⟨n, (Submodule.submoduleOfEquivOfLe
    (distributions_le_distributionAlgebra R A n)).toLinearMap.baseChange S w, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.baseChange_eq_lTensor]
  -- The inclusion of `distributions R A n`, composed with `submoduleOfEquivOfLe`, is the
  -- inclusion of the submodule of `distributionAlgebra R A` that it defines.
  rfl

/-! ### Finite projective jets -/

section FiniteProjective

variable [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]

/-- Scalar extension of the algebra of distributions is injective when the jets of `G` of every
order are finite projective. No flatness of `S` is needed. -/
theorem distributionAlgebraBaseChange_injective :
    Function.Injective (distributionAlgebraBaseChange R S A) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨n, w, rfl⟩ := exists_baseChange_inclusion_distributions_eq S z
  have hw : distributionsBaseChangeEquiv R S A n w = 0 := Subtype.ext <| by
    rw [distributionsBaseChangeEquiv_apply,
      ← coe_distributionAlgebraBaseChange_baseChange_inclusion, hz, ZeroMemClass.coe_zero,
      ZeroMemClass.coe_zero]
  rw [(distributionsBaseChangeEquiv R S A n).map_eq_zero_iff.1 hw, map_zero]

/-- Scalar extension of the algebra of distributions is surjective when the jets of `G` of every
order are finite projective. -/
theorem distributionAlgebraBaseChange_surjective :
    Function.Surjective (distributionAlgebraBaseChange R S A) := fun ξ ↦ by
  obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.1 ξ.property
  refine ⟨(Submodule.inclusion (distributions_le_distributionAlgebra R A n)).baseChange S
    ((distributionsBaseChangeEquiv R S A n).symm ⟨ξ, hn⟩), Subtype.ext ?_⟩
  rw [coe_distributionAlgebraBaseChange_baseChange_inclusion, ← distributionsBaseChangeEquiv_apply,
    LinearEquiv.apply_symm_apply]

variable (R S A) in
/-- **The algebra of distributions commutes with base change.** When the jets of `G` of every
order are finite projective over `R`, the algebra of distributions of the scalar extension `G_S`
is the scalar extension of the algebra of distributions of `G`, for every commutative
`R`-algebra `S`. -/
noncomputable def distributionAlgebraBaseChangeEquiv :
    S ⊗[R] distributionAlgebra R A ≃ₐ[S] distributionAlgebra S (S ⊗[R] A) :=
  AlgEquiv.ofBijective (distributionAlgebraBaseChange R S A)
    ⟨distributionAlgebraBaseChange_injective, distributionAlgebraBaseChange_surjective⟩

/-- The identification of `S ⊗ Dist(G)` with `Dist(G_S)` is scalar extension of
distributions. -/
@[simp]
theorem distributionAlgebraBaseChangeEquiv_apply (z : S ⊗[R] distributionAlgebra R A) :
    distributionAlgebraBaseChangeEquiv R S A z = distributionAlgebraBaseChange R S A z :=
  AlgEquiv.ofBijective_apply _ _ z

/-- The morphism of algebras underlying the identification of `S ⊗ Dist(G)` with `Dist(G_S)` is
scalar extension of distributions. -/
@[simp]
theorem coe_distributionAlgebraBaseChangeEquiv :
    (distributionAlgebraBaseChangeEquiv R S A :
        S ⊗[R] distributionAlgebra R A →ₐ[S] distributionAlgebra S (S ⊗[R] A)) =
      distributionAlgebraBaseChange R S A :=
  AlgHom.ext distributionAlgebraBaseChangeEquiv_apply

/-- The inverse of the identification of `S ⊗ Dist(G)` with `Dist(G_S)` recovers a tensor from
its scalar extension. -/
@[simp]
theorem distributionAlgebraBaseChangeEquiv_symm_apply_distributionAlgebraBaseChange
    (z : S ⊗[R] distributionAlgebra R A) :
    (distributionAlgebraBaseChangeEquiv R S A).symm (distributionAlgebraBaseChange R S A z) = z :=
  (distributionAlgebraBaseChangeEquiv R S A).symm_apply_apply z

/-- The scalar extension of the tensor corresponding to a distribution on `G_S` under the
identification of `S ⊗ Dist(G)` with `Dist(G_S)` is that distribution. -/
@[simp]
theorem distributionAlgebraBaseChange_distributionAlgebraBaseChangeEquiv_symm_apply
    (ξ : distributionAlgebra S (S ⊗[R] A)) :
    distributionAlgebraBaseChange R S A ((distributionAlgebraBaseChangeEquiv R S A).symm ξ) = ξ :=
  (distributionAlgebraBaseChangeEquiv_apply _).symm.trans
    ((distributionAlgebraBaseChangeEquiv R S A).apply_symm_apply ξ)

end FiniteProjective

/-- Scalar extension of the algebra of distributions is bijective when the augmentation ideal of
`G` is finitely generated and the jets of `G` are projective. Over a field the second condition
always holds, so this is the case of an algebraic monoid `G` over a field and an arbitrary
extension of the base field. -/
theorem distributionAlgebraBaseChange_bijective_of_fg
    [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    (h : (AugmentationIdeal R A).FG) :
    Function.Bijective (distributionAlgebraBaseChange R S A) :=
  have (n : ℕ) : Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1)) :=
    moduleFinite_quotient_augmentationIdeal_pow h (n + 1)
  ⟨distributionAlgebraBaseChange_injective, distributionAlgebraBaseChange_surjective⟩

end TauCeti.Bialgebra

namespace BialgHom

open TauCeti TauCeti.Bialgebra

variable {R A B : Type*} (S : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Bialgebra R A] [Bialgebra R B]

/-- Scalar extension of distributions is natural: it commutes with the push-forward along a
morphism of monoid schemes and along its scalar extension. -/
theorem distributionAlgebraMap_comp_distributionAlgebraBaseChange (f : A →ₐc[R] B) :
    (Bialgebra.TensorProduct.map (BialgHom.id S S) f).distributionAlgebraMap.comp
        (distributionAlgebraBaseChange R S B) =
      (distributionAlgebraBaseChange R S A).comp
        (Algebra.TensorProduct.map (AlgHom.id S S) f.distributionAlgebraMap) := by
  refine AlgHom.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul s μ =>
    refine Subtype.ext <| WithConv.ext <| TensorProduct.AlgebraTensorModule.ext fun t a ↦ ?_
    simp
  | add z w hz hw => simp only [map_add, hz, hw]

end BialgHom
