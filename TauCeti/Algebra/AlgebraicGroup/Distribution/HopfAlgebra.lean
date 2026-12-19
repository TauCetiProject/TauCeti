/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Product
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The Hopf algebra of distributions

Let `A` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid scheme `G`
over `R`, whose jets `A ⧸ I ^ (n + 1)` at the identity are finite projective `R`-modules, where
`I` is the augmentation ideal. This holds for an algebraic group over a field, and for a smooth
group scheme over `ℤ`, whose jets are finite free.

The algebra of distributions `Dist(G)` is then a cocommutative bialgebra, and a Hopf algebra when
`G` is a group scheme. The comultiplication is the push-forward of distributions along the
diagonal `G → G × G`, the morphism of schemes given by the multiplication `A ⊗ A → A`, followed by
the identification `Dist(G × G) ≃ Dist(G) ⊗ Dist(G)` of
`TauCeti.Bialgebra.distributionAlgebraTensorEquiv`. Concretely, the comultiplication of `μ` is the
unique tensor `∑ μᵢ' ⊗ μᵢ''` with

  `μ (a * b) = ∑ μᵢ' a * μᵢ'' b`   for all `a b : A`,

the counit is evaluation at `1`, the identity of `G`, and the antipode is precomposition with the
antipode of `A`, the push-forward along the inversion of `G`. Each axiom is checked after the
injective exterior product into functionals on `A ⊗ A` (or `A ⊗ (A ⊗ A)` for coassociativity),
where it is transposed from the associativity, unit, commutativity or antipode laws of `A`. The
comultiplication is a morphism of algebras because the multiplication `A ⊗ A → A` of a
commutative bialgebra is a morphism of bialgebras (`Bialgebra.mulBialgHom`). Cocommutativity of
`Dist(G)` comes from the commutativity of `A`.

The push-forward of distributions along a morphism of monoid schemes is a morphism of bialgebras
(`BialgHom.distributionAlgebraBialgHom`).

Over a field, the coalgebra structure of a subspace of the finite dual can also be obtained from
`TauCeti.ConvolutionDual.IsSubcoalgebra.coalgebra`; the construction here works over every
commutative base ring, as is needed for the integral form `Dist_ℤ(G)` of a Chevalley group.

## Main declarations

* `TauCeti.Bialgebra.distributionAlgebraComul`: the comultiplication, characterized by
  `TauCeti.Bialgebra.distributionAlgebraComul_eq_iff`.
* `TauCeti.Bialgebra.distributionAlgebraCounit`: the counit, evaluation at `1`.
* `TauCeti.Bialgebra.instBialgebraDistributionAlgebra` and
  `TauCeti.Bialgebra.instIsCocommDistributionAlgebra`: `Dist(G)` is a cocommutative bialgebra.
* `TauCeti.Bialgebra.distributionAlgebraAntipode` and
  `TauCeti.Bialgebra.instHopfAlgebraDistributionAlgebra`: `Dist(G)` is a Hopf algebra for an
  affine group scheme `G`.
* `BialgHom.distributionAlgebraBialgHom`: the push-forward of distributions as a morphism of
  bialgebras.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §7.7.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace Bialgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A]

/-! ### The counit -/

variable (R A) in
/-- The counit of the algebra of distributions: evaluation at `1`, the identity of the monoid
scheme. It is a morphism of algebras, since the comultiplication of `A` takes `1` to `1 ⊗ 1`. -/
noncomputable def distributionAlgebraCounit : distributionAlgebra R A →ₐ[R] R :=
  AlgHom.ofLinearMap
    (Module.Dual.eval R A 1 ∘ₗ (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap ∘ₗ
      (distributionAlgebra R A).val.toLinearMap)
    (by simp) fun μ ν ↦ by simp [Algebra.TensorProduct.one_def]

/-- The counit of the algebra of distributions is evaluation at `1`. -/
@[simp]
theorem distributionAlgebraCounit_apply (μ : distributionAlgebra R A) :
    distributionAlgebraCounit R A μ = (μ : ConvolutionDual R A).ofConv 1 :=
  (rfl)

/-! ### Evaluation of tensors of distributions -/

/-- The exterior product of a tensor with its legs swapped is the exterior product of the tensor
evaluated with its arguments swapped. -/
private theorem ofConv_distributionAlgebraTensor_comm
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (a b : A) :
    (distributionAlgebraTensor R A A (TensorProduct.comm R _ _ t) :
        ConvolutionDual R (A ⊗[R] A)).ofConv (a ⊗ₜ[R] b) =
      (distributionAlgebraTensor R A A t : ConvolutionDual R (A ⊗[R] A)).ofConv
        (b ⊗ₜ[R] a) := by
  induction t with
  | tmul μ ν => simp [mul_comm]
  | add s t hs ht => simp_all

/-- Contracting the left leg of a tensor of distributions with the counit evaluates its exterior
product at `1 ⊗ b`. -/
private theorem ofConv_lid_map_distributionAlgebraCounit
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (b : A) :
    ((Algebra.TensorProduct.lid R _ (Algebra.TensorProduct.map (distributionAlgebraCounit R A)
        (AlgHom.id R _) t) : distributionAlgebra R A) : ConvolutionDual R A).ofConv b =
      (distributionAlgebraTensor R A A t : ConvolutionDual R (A ⊗[R] A)).ofConv
        (1 ⊗ₜ[R] b) := by
  induction t with
  | tmul μ ν => simp
  | add s t hs ht => simp_all

/-- Contracting the right leg of a tensor of distributions with the counit evaluates its exterior
product at `a ⊗ 1`. -/
private theorem ofConv_rid_map_distributionAlgebraCounit
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (a : A) :
    ((Algebra.TensorProduct.rid R R _ (Algebra.TensorProduct.map (AlgHom.id R _)
        (distributionAlgebraCounit R A) t) : distributionAlgebra R A) :
          ConvolutionDual R A).ofConv a =
      (distributionAlgebraTensor R A A t : ConvolutionDual R (A ⊗[R] A)).ofConv
        (a ⊗ₜ[R] 1) := by
  induction t with
  | tmul μ ν => simp [mul_comm]
  | add s t hs ht => simp_all

/-! ### The comultiplication -/

variable [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]

variable (R A) in
/-- The comultiplication of the algebra of distributions: the push-forward of distributions along
the diagonal of the monoid scheme, given by the multiplication `A ⊗ A → A`, followed by the
identification of the distributions on `G × G` with `Dist(G) ⊗ Dist(G)`. It sends `μ` to the
unique tensor `∑ μᵢ' ⊗ μᵢ''` with `μ (a * b) = ∑ μᵢ' a * μᵢ'' b`
(`TauCeti.Bialgebra.distributionAlgebraComul_eq_iff`). -/
noncomputable def distributionAlgebraComul :
    distributionAlgebra R A →ₐ[R] distributionAlgebra R A ⊗[R] distributionAlgebra R A :=
  (distributionAlgebraTensorEquiv R A A).symm.toAlgHom.comp
    (_root_.Bialgebra.mulBialgHom R A).distributionAlgebraMap

/-- The exterior product of the comultiplication of `μ` is the push-forward of `μ` along the
diagonal. -/
@[simp]
theorem distributionAlgebraTensor_distributionAlgebraComul (μ : distributionAlgebra R A) :
    distributionAlgebraTensor R A A (distributionAlgebraComul R A μ) =
      (_root_.Bialgebra.mulBialgHom R A).distributionAlgebraMap μ := by
  simp [distributionAlgebraComul]

/-- **The comultiplication of distributions.** The comultiplication of `μ` is the tensor `t` of
`Dist(G) ⊗ Dist(G)` exactly when the exterior product of `t` takes `a ⊗ b` to `μ (a * b)` for all
`a b : A`. -/
theorem distributionAlgebraComul_eq_iff {μ : distributionAlgebra R A}
    {t : distributionAlgebra R A ⊗[R] distributionAlgebra R A} :
    distributionAlgebraComul R A μ = t ↔
      ∀ a b : A, (distributionAlgebraTensor R A A t : ConvolutionDual R (A ⊗[R] A)).ofConv
        (a ⊗ₜ[R] b) = (μ : ConvolutionDual R A).ofConv (a * b) := by
  refine ⟨fun h a b ↦ by simp [← h], fun h ↦ distributionAlgebraTensor_injective <|
    Subtype.ext <| ofConv_injective <| TensorProduct.ext' fun a b ↦ ?_⟩
  simp [h]

variable (R A) in
/-- The exterior product on triple tensors of distributions, the injective map
`Dist(G) ⊗ (Dist(G) ⊗ Dist(G)) → Dist(G × (G × G))` used to check coassociativity. -/
private noncomputable def tripleDistributionAlgebraTensor :
    distributionAlgebra R A ⊗[R] (distributionAlgebra R A ⊗[R] distributionAlgebra R A) →ₐ[R]
      distributionAlgebra R (A ⊗[R] (A ⊗[R] A)) :=
  (distributionAlgebraTensor R A (A ⊗[R] A)).comp
    (Algebra.TensorProduct.congr AlgEquiv.refl (distributionAlgebraTensorEquiv R A A)).toAlgHom

private theorem tripleDistributionAlgebraTensor_injective :
    Function.Injective (tripleDistributionAlgebraTensor R A) :=
  distributionAlgebraTensor_injective.comp (AlgEquiv.injective _)

private theorem ofConv_tripleDistributionAlgebraTensor_tmul (μ : distributionAlgebra R A)
    (s : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (a : A) (w : A ⊗[R] A) :
    (tripleDistributionAlgebraTensor R A (μ ⊗ₜ[R] s) :
        ConvolutionDual R (A ⊗[R] (A ⊗[R] A))).ofConv (a ⊗ₜ[R] w) =
      (μ : ConvolutionDual R A).ofConv a *
        (distributionAlgebraTensor R A A s : ConvolutionDual R (A ⊗[R] A)).ofConv w := by
  simp [tripleDistributionAlgebraTensor]

private theorem ofConv_tripleDistributionAlgebraTensor_assoc_tmul
    (s : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (ν : distributionAlgebra R A)
    (a b c : A) :
    (tripleDistributionAlgebraTensor R A (Algebra.TensorProduct.assoc R R R _ _ _ (s ⊗ₜ[R] ν)) :
        ConvolutionDual R (A ⊗[R] (A ⊗[R] A))).ofConv (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      (distributionAlgebraTensor R A A s : ConvolutionDual R (A ⊗[R] A)).ofConv (a ⊗ₜ[R] b) *
        (ν : ConvolutionDual R A).ofConv c := by
  induction s with
  | tmul μ μ' => simp [ofConv_tripleDistributionAlgebraTensor_tmul, mul_assoc]
  | add s t hs ht => simp_all [TensorProduct.add_tmul, add_mul]

/-- Applying the comultiplication to the right leg of a tensor of distributions evaluates its
exterior product at `a ⊗ (b * c)`. -/
private theorem ofConv_tripleDistributionAlgebraTensor_map_id_comul
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (a b c : A) :
    (tripleDistributionAlgebraTensor R A (Algebra.TensorProduct.map (AlgHom.id R _)
        (distributionAlgebraComul R A) t) :
          ConvolutionDual R (A ⊗[R] (A ⊗[R] A))).ofConv (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      (distributionAlgebraTensor R A A t : ConvolutionDual R (A ⊗[R] A)).ofConv
        (a ⊗ₜ[R] (b * c)) := by
  induction t with
  | tmul μ ν => simp [ofConv_tripleDistributionAlgebraTensor_tmul]
  | add s t hs ht => simp_all

/-- Applying the comultiplication to the left leg of a tensor of distributions and reassociating
evaluates its exterior product at `(a * b) ⊗ c`. -/
private theorem ofConv_tripleDistributionAlgebraTensor_assoc_map_comul_id
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (a b c : A) :
    (tripleDistributionAlgebraTensor R A (Algebra.TensorProduct.assoc R R R _ _ _
        (Algebra.TensorProduct.map (distributionAlgebraComul R A) (AlgHom.id R _) t)) :
          ConvolutionDual R (A ⊗[R] (A ⊗[R] A))).ofConv (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      (distributionAlgebraTensor R A A t : ConvolutionDual R (A ⊗[R] A)).ofConv
        ((a * b) ⊗ₜ[R] c) := by
  induction t with
  | tmul μ ν => simp [ofConv_tripleDistributionAlgebraTensor_assoc_tmul]
  | add s t hs ht => simp_all

/-! ### The bialgebra of distributions -/

/-- The comultiplication of distributions is coassociative, transposing the associativity of the
multiplication of `A`. -/
theorem distributionAlgebraComul_coassoc :
    (Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
        ((Algebra.TensorProduct.map (distributionAlgebraComul R A) (AlgHom.id R _)).comp
          (distributionAlgebraComul R A)) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (distributionAlgebraComul R A)).comp
        (distributionAlgebraComul R A) := by
  refine AlgHom.ext fun μ ↦ tripleDistributionAlgebraTensor_injective <| Subtype.ext <|
    ofConv_injective <| TensorProduct.ext_threefold' fun a b c ↦ ?_
  simp [ofConv_tripleDistributionAlgebraTensor_assoc_map_comul_id,
    ofConv_tripleDistributionAlgebraTensor_map_id_comul, mul_assoc]

/-- Applying the counit to the left leg of the comultiplication of distributions gives back the
distribution, transposing the left unit law of `A`. -/
theorem map_distributionAlgebraCounit_id_comp_distributionAlgebraComul :
    (Algebra.TensorProduct.map (distributionAlgebraCounit R A) (AlgHom.id R _)).comp
        (distributionAlgebraComul R A) =
      (Algebra.TensorProduct.lid R (distributionAlgebra R A)).symm := by
  refine AlgHom.ext fun μ ↦ (Algebra.TensorProduct.lid R _).injective <| Subtype.ext <|
    ofConv_injective <| LinearMap.ext fun b ↦ ?_
  simp [ofConv_lid_map_distributionAlgebraCounit]

/-- Applying the counit to the right leg of the comultiplication of distributions gives back the
distribution, transposing the right unit law of `A`. -/
theorem map_id_distributionAlgebraCounit_comp_distributionAlgebraComul :
    (Algebra.TensorProduct.map (AlgHom.id R _) (distributionAlgebraCounit R A)).comp
        (distributionAlgebraComul R A) =
      (Algebra.TensorProduct.rid R R (distributionAlgebra R A)).symm := by
  refine AlgHom.ext fun μ ↦ (Algebra.TensorProduct.rid R R _).injective <| Subtype.ext <|
    ofConv_injective <| LinearMap.ext fun a ↦ ?_
  simp [ofConv_rid_map_distributionAlgebraCounit]

/-- **The bialgebra of distributions.** When the jets of `G` are finite projective, the algebra
of distributions is a bialgebra, with comultiplication `TauCeti.Bialgebra.distributionAlgebraComul`
transposed from the multiplication of `A` and counit `TauCeti.Bialgebra.distributionAlgebraCounit`,
evaluation at `1`. -/
noncomputable instance instBialgebraDistributionAlgebra : Bialgebra R (distributionAlgebra R A) :=
  .ofAlgHom (distributionAlgebraComul R A) (distributionAlgebraCounit R A)
    distributionAlgebraComul_coassoc
    map_distributionAlgebraCounit_id_comp_distributionAlgebraComul
    map_id_distributionAlgebraCounit_comp_distributionAlgebraComul

/-- The comultiplication of the bialgebra of distributions is
`TauCeti.Bialgebra.distributionAlgebraComul`. -/
@[simp]
theorem comul_distributionAlgebra (μ : distributionAlgebra R A) :
    Coalgebra.comul (R := R) μ = distributionAlgebraComul R A μ :=
  (rfl)

/-- The counit of the bialgebra of distributions is evaluation at `1`. -/
@[simp]
theorem counit_distributionAlgebra (μ : distributionAlgebra R A) :
    Coalgebra.counit (R := R) μ = (μ : ConvolutionDual R A).ofConv 1 :=
  (rfl)

/-- **The bialgebra of distributions is cocommutative**, because the coordinate ring `A` is
commutative. -/
instance instIsCocommDistributionAlgebra : Coalgebra.IsCocomm R (distributionAlgebra R A) where
  comm_comp_comul := LinearMap.ext fun μ ↦ by
    refine ((distributionAlgebraComul_eq_iff (μ := μ)).2 fun a b ↦ ?_).symm
    simpa [mul_comm] using ofConv_distributionAlgebraTensor_comm
      (distributionAlgebraComul R A μ) a b

end Bialgebra

end TauCeti

/-! ### Functoriality -/

namespace BialgHom

open TauCeti.Bialgebra TauCeti

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

/-- The push-forward of a tensor of distributions along `f` leg by leg evaluates its exterior
product at the image under `f ⊗ f`. -/
private theorem ofConv_distributionAlgebraTensor_map_distributionAlgebraMap (f : A →ₐc[R] B)
    (t : distributionAlgebra R B ⊗[R] distributionAlgebra R B) (a b : A) :
    (distributionAlgebraTensor R A A (Algebra.TensorProduct.map f.distributionAlgebraMap
        f.distributionAlgebraMap t) : ConvolutionDual R (A ⊗[R] A)).ofConv (a ⊗ₜ[R] b) =
      (distributionAlgebraTensor R B B t : ConvolutionDual R (B ⊗[R] B)).ofConv
        (f a ⊗ₜ[R] f b) := by
  induction t with
  | tmul μ ν => simp
  | add s t hs ht => simp_all

variable [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [∀ n, Module.Finite R (B ⧸ AugmentationIdeal R B ^ (n + 1))]
  [∀ n, Module.Projective R (B ⧸ AugmentationIdeal R B ^ (n + 1))]

/-- **The push-forward of distributions is a morphism of bialgebras.** The push-forward along the
morphism of monoid schemes given by a morphism of bialgebras `f : A →ₐc[R] B` respects the
comultiplication and the counit of the algebras of distributions. -/
noncomputable def distributionAlgebraBialgHom (f : A →ₐc[R] B) :
    distributionAlgebra R B →ₐc[R] distributionAlgebra R A :=
  .ofAlgHom f.distributionAlgebraMap (AlgHom.ext fun μ ↦ by simp) <| AlgHom.ext fun μ ↦ by
    refine ((distributionAlgebraComul_eq_iff (A := A)).2 fun a b ↦ ?_).symm
    simp [ofConv_distributionAlgebraTensor_map_distributionAlgebraMap]

/-- The underlying morphism of algebras of `BialgHom.distributionAlgebraBialgHom f` is the
push-forward `BialgHom.distributionAlgebraMap f`. -/
@[simp]
theorem toAlgHom_distributionAlgebraBialgHom (f : A →ₐc[R] B) :
    (f.distributionAlgebraBialgHom : distributionAlgebra R B →ₐ[R] distributionAlgebra R A) =
      f.distributionAlgebraMap :=
  (rfl)

/-- The push-forward of distributions as a morphism of bialgebras evaluates as the push-forward
`BialgHom.distributionAlgebraMap f`. -/
@[simp]
theorem distributionAlgebraBialgHom_apply (f : A →ₐc[R] B) (μ : distributionAlgebra R B) :
    f.distributionAlgebraBialgHom μ = f.distributionAlgebraMap μ :=
  (rfl)

end BialgHom

/-! ### The antipode -/

namespace TauCeti

namespace Bialgebra

variable {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]

variable (R A) in
/-- The antipode of the algebra of distributions: precomposition with the antipode of `A`, the
push-forward of distributions along the inversion of the group scheme. -/
noncomputable def distributionAlgebraAntipode :
    distributionAlgebra R A →ₗ[R] distributionAlgebra R A where
  toFun μ := ⟨toConv ((μ : ConvolutionDual R A).ofConv ∘ₗ HopfAlgebraStruct.antipode R), by
    obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.1 μ.property
    exact mem_distributionAlgebra_iff.2 ⟨n, AlgHom.toConv_comp_mem_distributions _
      AlgHom.counitAlgHom_comp_antipodeAlgHom hn⟩⟩
  map_add' _ _ := Subtype.ext <| ofConv_injective <| LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| ofConv_injective <| LinearMap.ext fun _ ↦ by simp

/-- The antipode of a distribution `μ` takes `a` to the value of `μ` at the antipode of `a`. -/
@[simp]
theorem ofConv_distributionAlgebraAntipode_apply (μ : distributionAlgebra R A) (a : A) :
    (distributionAlgebraAntipode R A μ : ConvolutionDual R A).ofConv a =
      (μ : ConvolutionDual R A).ofConv (HopfAlgebraStruct.antipode R a) :=
  (rfl)

/-- The antipode preserves the order filtration. -/
theorem distributionAlgebraAntipode_mem_distributions {n : ℕ} {μ : distributionAlgebra R A}
    (hμ : (μ : ConvolutionDual R A) ∈ distributions R A n) :
    (distributionAlgebraAntipode R A μ : ConvolutionDual R A) ∈ distributions R A n :=
  (HopfAlgebra.antipodeAlgHom R A).toConv_comp_mem_distributions
    AlgHom.counitAlgHom_comp_antipodeAlgHom hμ

/-- Let `f` and `g` be linear endomorphisms of the distributions given by precomposition with
linear endomorphisms `p` and `q` of `A`. Multiplying the legs of a tensor of distributions after
applying `f ⊗ g` evaluates its exterior product at `(p ⊗ q) (Δ a)`. -/
private theorem ofConv_mul'_map {f g : distributionAlgebra R A →ₗ[R] distributionAlgebra R A}
    {p q : A →ₗ[R] A}
    (hf : ∀ μ a, (f μ : ConvolutionDual R A).ofConv a = (μ : ConvolutionDual R A).ofConv (p a))
    (hg : ∀ μ a, (g μ : ConvolutionDual R A).ofConv a = (μ : ConvolutionDual R A).ofConv (q a))
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (a : A) :
    ((LinearMap.mul' R (distributionAlgebra R A) (TensorProduct.map f g t) :
        distributionAlgebra R A) : ConvolutionDual R A).ofConv a =
      (distributionAlgebraTensor R A A t : ConvolutionDual R (A ⊗[R] A)).ofConv
        (TensorProduct.map p q (Coalgebra.comul (R := R) a)) := by
  induction t with
  | tmul μ ν =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, MulMemClass.coe_mul,
      LinearMap.convMul_apply, coe_distributionAlgebraTensor_tmul]
    generalize CoalgebraStruct.comul (R := R) a = w
    induction w using TensorProduct.inductionOn <;> simp [*]
  | add s t hs ht => simp_all

/-- Multiplying the legs of a tensor of distributions after applying the antipode to the left leg
evaluates its exterior product at `(S ⊗ id) (Δ a)`. -/
private theorem ofConv_mul'_rTensor_distributionAlgebraAntipode
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (a : A) :
    ((LinearMap.mul' R (distributionAlgebra R A)
        ((distributionAlgebraAntipode R A).rTensor _ t) : distributionAlgebra R A) :
          ConvolutionDual R A).ofConv a =
      (distributionAlgebraTensor R A A t : ConvolutionDual R (A ⊗[R] A)).ofConv
        ((HopfAlgebraStruct.antipode R).rTensor A (Coalgebra.comul (R := R) a)) :=
  ofConv_mul'_map (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) t a

/-- Multiplying the legs of a tensor of distributions after applying the antipode to the right leg
evaluates its exterior product at `(id ⊗ S) (Δ a)`. -/
private theorem ofConv_mul'_lTensor_distributionAlgebraAntipode
    (t : distributionAlgebra R A ⊗[R] distributionAlgebra R A) (a : A) :
    ((LinearMap.mul' R (distributionAlgebra R A)
        ((distributionAlgebraAntipode R A).lTensor _ t) : distributionAlgebra R A) :
          ConvolutionDual R A).ofConv a =
      (distributionAlgebraTensor R A A t : ConvolutionDual R (A ⊗[R] A)).ofConv
        ((HopfAlgebraStruct.antipode R).lTensor A (Coalgebra.comul (R := R) a)) :=
  ofConv_mul'_map (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) t a

variable [∀ n, Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
  [∀ n, Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]

/-- **The Hopf algebra of distributions.** For an affine group scheme whose jets are finite
projective, the bialgebra of distributions is a Hopf algebra, with antipode
`TauCeti.Bialgebra.distributionAlgebraAntipode`, precomposition with the antipode of `A`. -/
noncomputable instance instHopfAlgebraDistributionAlgebra :
    HopfAlgebra R (distributionAlgebra R A) where
  antipode := distributionAlgebraAntipode R A
  mul_antipode_rTensor_comul := LinearMap.ext fun μ ↦ Subtype.ext <| ofConv_injective <|
    LinearMap.ext fun a ↦ by
      simp [ofConv_mul'_rTensor_distributionAlgebraAntipode, Algebra.algebraMap_eq_smul_one,
        mul_comm]
  mul_antipode_lTensor_comul := LinearMap.ext fun μ ↦ Subtype.ext <| ofConv_injective <|
    LinearMap.ext fun a ↦ by
      simp [ofConv_mul'_lTensor_distributionAlgebraAntipode, Algebra.algebraMap_eq_smul_one,
        mul_comm]

/-- The antipode of the Hopf algebra of distributions is
`TauCeti.Bialgebra.distributionAlgebraAntipode`. -/
@[simp]
theorem antipode_distributionAlgebra (μ : distributionAlgebra R A) :
    HopfAlgebraStruct.antipode R μ = distributionAlgebraAntipode R A μ :=
  (rfl)

end Bialgebra

end TauCeti
