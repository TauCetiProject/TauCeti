/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Adic.Orthonormalizable
public import TauCeti.RingTheory.AdicCompletion.CofinitelyGenerated
public import TauCeti.RingTheory.AdicCompletion.Flat.LinearMap
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient.SMulTop
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RepresentationTheory.Smooth.TensorTorsion
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Completed tensor products of a representation with a coefficient module

Let `A` be a commutative ring, `I` an ideal of `A` and `ρ` a representation of `G` on an
`A`-module `V`. The operators `ρ g` extend to the `I`-adic completion of `V`, which gives the
representation `Representation.adicCompletion ρ I`. For an `A`-module `X`, the completion of
`V ⊗ X`, with `G` acting through `V`, is the completed tensor product `V ⊗̂ X`
(`Representation.completedTensor ρ I X`).

Let `ϖ : A`, let `V` be flat over `A`, let `M` be a finitely presented `A`-module, and let `X` be a
`ϖ`-adically complete `A`-module on which `ϖ` is regular and whose reduction `X ⧸ ϖ X` is Artinian.
The main result is the `G`-equivariant isomorphism

`V ⊗̂ Hom(M, X) ≃ Hom(M, V ⊗̂ X)`

of `ϖ`-adically completed tensor products (`Representation.completedTensorLinearMapEquiv`). For
`M = A ⧸ J` it computes the `J`-torsion of `V ⊗̂ X` as `V ⊗̂ X[J]`.

If `A` is a Noetherian local ring and `ϖ` is the image of a coefficient uniformizer, then the
hypotheses hold for `M` finitely generated and `X` cofinitely generated
(`TauCeti.IsCofinitelyGenerated`). Orthonormalizable modules over a Noetherian ring are flat
(`TauCeti.IsOrthonormalizable.flat`), so the isomorphism
`Representation.completedTensorLinearMapEquivOfIsCofinitelyGenerated` applies to every
orthonormalizable admissible representation (`Representation.IsOrthonormalizableAdmissible`), which
is Emerton's statement.

Reducing `V ⊗̂ X` modulo `ϖⁿ` gives `V ⊗ (X ⧸ ϖⁿ X)` as a representation
(`Representation.completedTensorQuotSMulTopEquiv`). Consequently, over a Noetherian local ring, if
`V` is flat with smooth reductions `V ⧸ 𝔪ⁿ V` and admissible `V ⧸ 𝔪 V`, then `V ⊗̂ X` is
uniformizer-adically admissible for every cofinitely generated `X`
(`Representation.isUniformizerAdicallyAdmissible_completedTensor`). This applies to every
orthonormalizable admissible representation, which is Emerton's Lemma 3.1.16. Thus completed tensor
products with cofinitely generated modules carry the integral-isomorphism criterion
`TauCeti.UniformizerAdicallyAdmissibleRep.isIso_iff_injective_residualSocle_map`.

## Main definitions

* `Representation.adicCompletion ρ I`: the action on the `I`-adic completion.
* `Representation.completedTensor ρ I X`: the action on the completed tensor product with `X`.
* `Representation.completedTensorLinearMapEquiv`: the isomorphism above.
* `Representation.completedTensorLinearMapEquivOfIsCofinitelyGenerated`: the isomorphism for a
  cofinitely generated module over a Noetherian local ring.
* `Representation.completedTensorQuotSMulTopEquiv`: the reductions of `V ⊗̂ X`.

## Main results

* `Representation.isUniformizerAdicallyAdmissible_completedTensor`: `V ⊗̂ X` is
  uniformizer-adically admissible.
* `Representation.IsOrthonormalizableAdmissible.isUniformizerAdicallyAdmissible_completedTensor`:
  the case of an orthonormalizable admissible representation.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Lemmas 3.1.16 and 3.1.17.
-/

public section

open IsLocalRing TensorProduct TauCeti

namespace Representation

section Monoid

variable {A G V : Type*} [CommRing A] [Monoid G] [AddCommGroup V] [Module A V]

/-- The action of `G` on the `I`-adic completion of a representation: the operators are the
completions of the operators `ρ g`. -/
noncomputable def adicCompletion (ρ : Representation A G V) (I : Ideal A) :
    Representation A G (AdicCompletion I V) :=
  ((Module.End.restrictScalarsRingHom A (AdicCompletion I A) (AdicCompletion I V)).comp
    (AdicCompletion.mapEnd I V)).toMonoidHom.comp ρ

theorem adicCompletion_apply (ρ : Representation A G V) (I : Ideal A) (g : G)
    (x : AdicCompletion I V) : ρ.adicCompletion I g x = AdicCompletion.map I (ρ g) x := by
  simp [adicCompletion]

/-- The canonical map to the completion is equivariant. -/
@[simp]
theorem adicCompletion_apply_of (ρ : Representation A G V) (I : Ideal A) (g : G) (v : V) :
    ρ.adicCompletion I g (AdicCompletion.of I V v) = AdicCompletion.of I V (ρ g v) := by
  rw [adicCompletion_apply, AdicCompletion.map_of]

/-- The `I`-adically completed tensor product `V ⊗̂ X` of a representation with a coefficient module
`X`, on which `G` acts trivially. -/
noncomputable def completedTensor (ρ : Representation A G V) (I : Ideal A) (X : Type*)
    [AddCommGroup X] [Module A X] : Representation A G (AdicCompletion I (V ⊗[A] X)) :=
  (ρ.tprod (trivial A G X)).adicCompletion I

variable {X : Type*} [AddCommGroup X] [Module A X]

theorem completedTensor_apply (ρ : Representation A G V) (I : Ideal A) (g : G)
    (x : AdicCompletion I (V ⊗[A] X)) :
    ρ.completedTensor I X g x = AdicCompletion.map I ((ρ g).rTensor X) x := by
  rw [completedTensor, adicCompletion_apply, tprod_apply, isTrivial_def (trivial A G X),
    LinearMap.rTensor_def]

/-- The action on the completed tensor product sends `v ⊗ x` to `ρ g v ⊗ x`. -/
@[simp]
theorem completedTensor_apply_of_tmul (ρ : Representation A G V) (I : Ideal A) (g : G) (v : V)
    (x : X) : ρ.completedTensor I X g (AdicCompletion.of I _ (v ⊗ₜ x)) =
      AdicCompletion.of I _ (ρ g v ⊗ₜ x) := by
  rw [completedTensor_apply, AdicCompletion.map_of, LinearMap.rTensor_tmul]

variable (V) in
/-- The linear equivalence `V ⊗ (X ⧸ s X) ≃ (V ⊗̂ X) ⧸ s` underlying
`Representation.completedTensorQuotSMulTopEquiv`. -/
private noncomputable def completedTensorQuotSMulTopLinearEquiv (ϖ : A) (X : Type*)
    [AddCommGroup X] [Module A X] {s : A} {n : ℕ} (hs : Ideal.span {s} = Ideal.span {ϖ} ^ n) :
    V ⊗[A] QuotSMulTop s X ≃ₗ[A] QuotSMulTop s (AdicCompletion (Ideal.span {ϖ}) (V ⊗[A] X)) :=
  (Submodule.quotEquivOfEq _ _ (by rw [← hs, Submodule.ideal_span_singleton_smul])).lTensor V ≪≫ₗ
    tensorQuotSMulTopEquiv V X _ ≪≫ₗ
    (AdicCompletion.evalQuotientEquiv
      (show (Ideal.span {ϖ}).FG from Submodule.fg_span_singleton ϖ) (V ⊗[A] X) n).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by rw [← hs, Submodule.ideal_span_singleton_smul])

private theorem completedTensorQuotSMulTopLinearEquiv_tmul_mk (ϖ : A) {s : A} {n : ℕ}
    (hs : Ideal.span {s} = Ideal.span {ϖ} ^ n) (v : V) (x : X) :
    completedTensorQuotSMulTopLinearEquiv V ϖ X hs (v ⊗ₜ Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (AdicCompletion.of (Ideal.span {ϖ}) _ (v ⊗ₜ x)) := by
  simp [completedTensorQuotSMulTopLinearEquiv]

/-- **Reductions of a completed tensor product.** Reducing the `ϖ`-adically completed tensor
product `V ⊗̂ X` modulo a generator `s` of `(ϖ)ⁿ`, such as `ϖⁿ`, gives `V ⊗ (X ⧸ s X)`, as
representations: the class of the image of `v ⊗ x` corresponds to `v ⊗ [x]`
(`Representation.completedTensorQuotSMulTopEquiv_mk_of_tmul`). -/
noncomputable def completedTensorQuotSMulTopEquiv (ρ : Representation A G V) (ϖ : A) (X : Type*)
    [AddCommGroup X] [Module A X] {s : A} {n : ℕ} (hs : Ideal.span {s} = Ideal.span {ϖ} ^ n) :
    ((ρ.completedTensor (Ideal.span {ϖ}) X).quotSMulTop s).Equiv
      (ρ.tprod (trivial A G (QuotSMulTop s X))) :=
  (Equiv.mk (completedTensorQuotSMulTopLinearEquiv V ϖ X hs) fun g ↦
    TensorProduct.ext' fun v y ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      simp only [LinearMap.comp_apply, tprod_apply, TensorProduct.map_tmul, trivial_apply,
        LinearEquiv.coe_toLinearMap, completedTensorQuotSMulTopLinearEquiv_tmul_mk,
        quotSMulTop_apply_mk, completedTensor_apply_of_tmul]).symm

/-- The inverse of `Representation.completedTensorQuotSMulTopEquiv` sends `v ⊗ [x]` to the class of
the image of `v ⊗ x`. -/
@[simp]
theorem completedTensorQuotSMulTopEquiv_symm_tmul_mk (ρ : Representation A G V) (ϖ : A)
    {s : A} {n : ℕ} (hs : Ideal.span {s} = Ideal.span {ϖ} ^ n) (v : V) (x : X) :
    (ρ.completedTensorQuotSMulTopEquiv ϖ X hs).symm (v ⊗ₜ Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (AdicCompletion.of (Ideal.span {ϖ}) _ (v ⊗ₜ x)) := by
  simp only [completedTensorQuotSMulTopEquiv, Equiv.mk_symm, Equiv.mk_apply,
    LinearEquiv.symm_symm, completedTensorQuotSMulTopLinearEquiv_tmul_mk]

/-- `Representation.completedTensorQuotSMulTopEquiv` sends the class of the image of `v ⊗ x` to
`v ⊗ [x]`. -/
@[simp]
theorem completedTensorQuotSMulTopEquiv_mk_of_tmul (ρ : Representation A G V) (ϖ : A)
    {s : A} {n : ℕ} (hs : Ideal.span {s} = Ideal.span {ϖ} ^ n) (v : V) (x : X) :
    ρ.completedTensorQuotSMulTopEquiv ϖ X hs
        (Submodule.Quotient.mk (AdicCompletion.of (Ideal.span {ϖ}) _ (v ⊗ₜ x))) =
      v ⊗ₜ Submodule.Quotient.mk x := by
  rw [← completedTensorQuotSMulTopEquiv_symm_tmul_mk ρ ϖ hs v x, Equiv.apply_symm_apply]

end Monoid

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]

/-- **`Hom(M, -)` commutes with completed tensor products of representations.** Let `ρ` be a
representation on a flat module `V` over a commutative ring `A`, let `M` be a finitely presented
`A`-module, and let `X` be a `ϖ`-adically complete `A`-module such that `ϖ` is regular on `X` and
`X ⧸ ϖ X` is Artinian. Then `V ⊗̂ Hom(M, X)` is isomorphic to `Hom(M, V ⊗̂ X)` as a representation,
where `G` acts through `V` on both sides. The isomorphism sends `v ⊗ f` to `m ↦ v ⊗ f m`. -/
noncomputable def completedTensorLinearMapEquiv (ρ : Representation A G V) [Module.Flat A V]
    {ϖ : A} (M : Type*) {X : Type*} [AddCommGroup M] [Module A M] [Module.FinitePresentation A M]
    [AddCommGroup X] [Module A X] [IsAdicComplete (Ideal.span {ϖ}) X]
    [IsArtinian A (QuotSMulTop ϖ X)] (hX : IsSMulRegular X ϖ) :
    (ρ.completedTensor (Ideal.span {ϖ}) (M →ₗ[A] X)).Equiv
      ((trivial A G M).linHom (ρ.completedTensor (Ideal.span {ϖ}) X)) :=
  .mk ((AdicCompletion.tensorHomEquivHomTensor M V hX).restrictScalars A) fun g ↦
    LinearMap.ext fun x ↦ LinearMap.ext fun m ↦ by
      have hid : LinearMap.compRight A (LinearMap.id : X →ₗ[A] X) =
          (LinearMap.id : (M →ₗ[A] X) →ₗ[A] M →ₗ[A] X) :=
        LinearMap.ext fun f ↦ by
          rw [LinearMap.compRight_apply, LinearMap.id_comp, LinearMap.id_apply]
      have hmap : (ρ g).rTensor (M →ₗ[A] X) =
          TensorProduct.map (ρ g) (LinearMap.compRight A (LinearMap.id : X →ₗ[A] X)) := by
        rw [hid, LinearMap.rTensor_def]
      simp [completedTensor_apply, hmap, AdicCompletion.tensorHomToHomTensor_map,
        ← LinearMap.rTensor_def]

@[simp]
theorem completedTensorLinearMapEquiv_apply (ρ : Representation A G V) [Module.Flat A V]
    {ϖ : A} (M : Type*) {X : Type*} [AddCommGroup M] [Module A M] [Module.FinitePresentation A M]
    [AddCommGroup X] [Module A X] [IsAdicComplete (Ideal.span {ϖ}) X]
    [IsArtinian A (QuotSMulTop ϖ X)] (hX : IsSMulRegular X ϖ)
    (x : AdicCompletion (Ideal.span {ϖ}) (V ⊗[A] (M →ₗ[A] X))) :
    ρ.completedTensorLinearMapEquiv M hX x =
      AdicCompletion.tensorHomToHomTensor (Ideal.span {ϖ}) M V X x :=
  AdicCompletion.tensorHomEquivHomTensor_apply hX x

/-- **Emerton's Lemma 3.1.17.** Over a Noetherian local ring, `V ⊗̂ Hom(M, X) ≃ Hom(M, V ⊗̂ X)` as
representations for `V` flat, for instance orthonormalizable admissible, `M` finitely generated and
`X` cofinitely generated. This is `Representation.completedTensorLinearMapEquiv` for these
modules. -/
noncomputable def completedTensorLinearMapEquivOfIsCofinitelyGenerated [IsLocalRing A]
    [IsNoetherianRing A] (ρ : Representation A G V) [Module.Flat A V] (ϖ : A) (M X : Type*)
    [AddCommGroup M] [Module A M] [Module.Finite A M] [AddCommGroup X] [Module A X]
    [h : IsCofinitelyGenerated ϖ X] :
    (ρ.completedTensor (Ideal.span {ϖ}) (M →ₗ[A] X)).Equiv
      ((trivial A G M).linHom (ρ.completedTensor (Ideal.span {ϖ}) X)) :=
  have := h.isAdicComplete
  have := IsCofinitelyGenerated.isArtinian_quotSMulTop ϖ X
  have := Module.finitePresentation_of_finite A M
  ρ.completedTensorLinearMapEquiv M h.isSMulRegular

@[simp]
theorem completedTensorLinearMapEquivOfIsCofinitelyGenerated_apply [IsLocalRing A]
    [IsNoetherianRing A] (ρ : Representation A G V) [Module.Flat A V] (ϖ : A) (M X : Type*)
    [AddCommGroup M] [Module A M] [Module.Finite A M] [AddCommGroup X] [Module A X]
    [h : IsCofinitelyGenerated ϖ X] (x : AdicCompletion (Ideal.span {ϖ}) (V ⊗[A] (M →ₗ[A] X))) :
    ρ.completedTensorLinearMapEquivOfIsCofinitelyGenerated ϖ M X x =
      AdicCompletion.tensorHomToHomTensor (Ideal.span {ϖ}) M V X x :=
  have := h.isAdicComplete
  have := IsCofinitelyGenerated.isArtinian_quotSMulTop ϖ X
  have := Module.finitePresentation_of_finite A M
  ρ.completedTensorLinearMapEquiv_apply M h.isSMulRegular x


section Admissible

variable [IsLocalRing A] [IsNoetherianRing A] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **Emerton's Lemma 3.1.16.** Let `A` be a Noetherian local ring with maximal ideal `𝔪` and let
`ρ` be a representation on a flat `A`-module `V` whose reductions `V ⧸ 𝔪ⁿ V` are smooth, with
`V ⧸ 𝔪 V` admissible. For every cofinitely generated `A`-module `X`, the `ϖ`-adically completed
tensor product `V ⊗̂ X` is uniformizer-adically admissible. -/
theorem isUniformizerAdicallyAdmissible_completedTensor (ρ : Representation A G V)
    [Module.Flat A V] (hρ : ∀ n : ℕ, IsSmooth (ρ.quotientSMulTop (maximalIdeal A ^ n)))
    [IsAdmissible (ρ.quotientSMulTop (maximalIdeal A))] (ϖ : A) (X : Type*) [AddCommGroup X]
    [Module A X] [hX : IsCofinitelyGenerated ϖ X] :
    (ρ.completedTensor (Ideal.span {ϖ}) X).IsUniformizerAdicallyAdmissible ϖ := by
  have hprimary (n : ℕ) : (maximalIdeal A).primaryComponent (QuotSMulTop (ϖ ^ n) X) = ⊤ := by
    have := IsCofinitelyGenerated.primaryComponent_quotient_pow_smul_top_eq_top ϖ X n
    rwa [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at this
  let E (n : ℕ) := ρ.completedTensorQuotSMulTopEquiv ϖ X (Ideal.span_singleton_pow ϖ n).symm
  refine ⟨AdicCompletion.isAdicComplete
    (show (Ideal.span {ϖ}).FG from Submodule.fg_span_singleton ϖ), ⟨0, ?_⟩, fun n ↦ ?_,
    fun n ↦ ?_, ?_⟩
  · -- `ϖ` is regular on `V ⊗ X` by flatness, hence on its completion.
    rw [Ideal.primaryComponent_eq_bot_of_isSMulRegular (Ideal.mem_span_singleton_self ϖ)
      (hX.isSMulRegular.lTensor V).adicCompletion]
    exact bot_le
  · exact (E n).isSmooth_iff.2
      (isSmooth_tprod_trivial_of_primaryComponent_eq_top ρ _ hρ (hprimary n))
  · refine Submodule.eq_top_iff'.2 fun z ↦ ?_
    let e := (E n).toLinearEquiv
    rw [← e.symm_apply_apply z]
    exact Ideal.primaryComponent_map_mem _ e.symm.toLinearMap
      ⟨e z, primaryComponent_tensorProduct_eq_top_right V (hprimary n) ▸ Submodule.mem_top⟩
  · -- The residual socle embeds into that of `V ⊗ (X ⧸ ϖ X)`, which is admissible.
    have := hX.finite_socle
    have := isAdmissible_torsionByIdeal_tprod_trivial ρ (N := QuotSMulTop ϖ X)
      (IsNoetherian.noetherian (maximalIdeal A))
    let e := ρ.completedTensorQuotSMulTopEquiv ϖ X (pow_one (Ideal.span {ϖ})).symm
    exact IsAdmissible.of_injective (e.toIntertwiningMap.torsionByIdeal (maximalIdeal A))
      (IntertwiningMap.injective_torsionByIdeal
        (by rw [Equiv.coe_toIntertwiningMap]; exact e.injective) _)

/-- **Emerton's Lemma 3.1.16 for orthonormalizable admissible representations.** Over a Noetherian
local ring, the `ϖ`-adically completed tensor product of an orthonormalizable admissible
representation with a cofinitely generated module is uniformizer-adically admissible. -/
instance IsOrthonormalizableAdmissible.isUniformizerAdicallyAdmissible_completedTensor
    (ρ : Representation A G V) [h : ρ.IsOrthonormalizableAdmissible (maximalIdeal A)] (ϖ : A)
    (X : Type*) [AddCommGroup X] [Module A X] [IsCofinitelyGenerated ϖ X] :
    (ρ.completedTensor (Ideal.span {ϖ}) X).IsUniformizerAdicallyAdmissible ϖ :=
  have := h.isOrthonormalizable.flat (maximalIdeal A)
  have : IsAdmissible (ρ.quotientSMulTop (maximalIdeal A)) := by
    rw [← pow_one (maximalIdeal A)]
    exact h.isAdmissible_quotientSMulTop 1
  Representation.isUniformizerAdicallyAdmissible_completedTensor ρ
    (fun n ↦ (h.isAdmissible_quotientSMulTop n).toIsSmooth) ϖ X

end Admissible

end Representation
