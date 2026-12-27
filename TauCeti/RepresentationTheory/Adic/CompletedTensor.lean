/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RingTheory.AdicCompletion.CofinitelyGenerated
public import TauCeti.RingTheory.AdicCompletion.Flat.LinearMap
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.AdicCompletion.Map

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

## Main definitions

* `Representation.adicCompletion ρ I`: the action on the `I`-adic completion.
* `Representation.completedTensor ρ I X`: the action on the completed tensor product with `X`.
* `Representation.completedTensorLinearMapEquiv`: the isomorphism above.
* `Representation.completedTensorLinearMapEquivOfIsCofinitelyGenerated`: the isomorphism for a
  cofinitely generated module over a Noetherian local ring.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Lemma 3.1.17.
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

end Representation
