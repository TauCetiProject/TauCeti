/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.GaloisDescent
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
import TauCeti.Algebra.Module.Torsion.Free.Quotient

/-!
# Homomorphisms from the slope protorus to a nonsplit torus

Let `L / k` be a Galois extension with group `Γ`, and let `T` be a group of multiplicative type
over `k` that splits over `L`, for instance a torus, with coordinate Hopf algebra `H`. Its
characters over `L` form the `Γ`-module `X(T)` of group-like elements of `L ⊗[k] H`, and its
rational cocharacters form the `Γ`-module `X_*(T) ⊗ ℚ`, where `X_*(T) = Hom(X(T), ℤ)` carries the
contragredient action and `ℚ` the trivial one.

This file proves that, when `X(T)` is finitely generated, the homomorphisms `D → T` over `k` from
the slope protorus are the `Γ`-invariant rational cocharacters. The slope protorus is split over
`k`, so the Galois group acts trivially on its characters `ℚ`; this is why the invariants are those
of the action on `X_*(T)` alone.

## Main declarations

* `TauCeti.SlopeProtorus.rationalCocharacterRepresentation k L H`: the action of `Γ` on
  `X_*(T) ⊗ ℚ`.
* `TauCeti.SlopeProtorus.mem_invariants_rationalCocharacterRepresentation_iff`: a rational
  cocharacter is invariant exactly when pairing with it is a `Γ`-invariant function on `X(T)`.
* `TauCeti.SlopeProtorus.invariantRationalCocharacterAddEquiv`: **`Hom(D, T) = (X_*(T) ⊗ ℚ)^Γ`**.
* `TauCeti.SlopeProtorus.toAdd_splitCharacterMap_invariantRationalCocharacterAddEquiv`: the
  homomorphism attached to `x` restricts the character `χ` to the character of slope `⟨x, χ⟩`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, §1.1.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23.
-/

public section

open Multiplicative WithConv
open scoped TensorProduct

namespace TauCeti.SlopeProtorus

section Representation

variable (k L H : Type*) [CommRing k] [CommRing L] [Algebra k L] [CommRing H] [HopfAlgebra k H]

/-- The Galois action on the rational cocharacters `X_*(T) ⊗ ℚ` of a group `T` of multiplicative
type with coordinate Hopf algebra `H`: contragredient to the action on the characters of `T` over
`L`, and trivial on `ℚ`. -/
noncomputable abbrev rationalCocharacterRepresentation :
    Representation ℤ (L ≃ₐ[k] L)
      (Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ) :=
  (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] H))).dual.tprod
    (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ)

variable {k L H}

/-- A rational cocharacter is Galois invariant exactly when pairing with it is a Galois-invariant
function on characters. -/
theorem mem_invariants_rationalCocharacterRepresentation_iff
    {x : Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ} :
    x ∈ (rationalCocharacterRepresentation k L H).invariants ↔
      ∀ (σ : L ≃ₐ[k] L) (χ : GroupLike L (L ⊗[k] H)),
        dualTensorHom ℤ _ ℚ x (.ofMul (σ • χ)) = dualTensorHom ℤ _ ℚ x (.ofMul χ) := by
  have hcomm (σ : L ≃ₐ[k] L) (χ : GroupLike L (L ⊗[k] H)) :
      dualTensorHom ℤ _ ℚ (rationalCocharacterRepresentation k L H σ x) (.ofMul χ) =
        dualTensorHom ℤ _ ℚ x (.ofMul (σ⁻¹ • χ)) := by
    have h := LinearMap.congr_fun (LinearMap.congr_fun (Representation.dualTensorHom_comm
      (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] H)))
      (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ) σ) x) (.ofMul χ)
    simpa only [LinearMap.comp_apply, Representation.linHom_apply, Representation.trivial_apply,
      Representation.tprod_apply, Representation.ofMulDistribMulAction_apply_apply,
      toMul_ofMul] using h
  rw [Representation.mem_invariants]
  constructor
  · intro h σ χ
    rw [← h σ, hcomm, inv_smul_smul, h σ]
  · intro h σ
    refine dualTensorHom_injective_of_isFractionRing _ _ _ (LinearMap.ext fun χ ↦ ?_)
    exact (hcomm σ χ.toMul).trans (h σ⁻¹ χ.toMul)

end Representation

variable {k L H : Type*} [Field k] [Field L] [Algebra k L] [CommRing H] [HopfAlgebra k H]
  [Module.Finite ℤ (Additive (GroupLike L (L ⊗[k] H)))]

/-- Rational cocharacters are homomorphisms from characters to `ℚ`, written multiplicatively. -/
private noncomputable def rationalCocharacterEquivMonoidHom :
    Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ ≃
      (GroupLike L (L ⊗[k] H) →* Multiplicative ℚ) :=
  ((LinearEquiv.ofBijective (dualTensorHom ℤ _ ℚ)
    dualTensorHom_bijective_of_isTorsionFree).toEquiv.trans
      (addMonoidHomLequivInt ℤ).symm.toEquiv).trans AddMonoidHom.toMultiplicativeRight

private theorem toAdd_rationalCocharacterEquivMonoidHom_apply
    (x : Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ) (χ : GroupLike L (L ⊗[k] H)) :
    (rationalCocharacterEquivMonoidHom x χ).toAdd = dualTensorHom ℤ _ ℚ x (.ofMul χ) :=
  rfl

variable [IsGalois k L]

/-- The bijection underlying `invariantRationalCocharacterAddEquiv`, in the direction in which it
is visibly additive. -/
private noncomputable def bialgHomEquivInvariants
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤) :
    Additive (WithConv (H →ₐc[k] CoordinateRing k)) ≃
      (rationalCocharacterRepresentation k L H).invariants :=
  ((Additive.toMul.trans (WithConv.equiv _)).trans
    (DiagonalizableGroup.homEquivGaloisInvariant (Multiplicative ℚ) hspan)).trans
    (rationalCocharacterEquivMonoidHom.subtypeEquiv fun _ ↦
      mem_invariants_rationalCocharacterRepresentation_iff).symm

private theorem dualTensorHom_bialgHomEquivInvariants_apply
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (F : Additive (WithConv (H →ₐc[k] CoordinateRing k))) (χ : GroupLike L (L ⊗[k] H)) :
    dualTensorHom ℤ _ ℚ (bialgHomEquivInvariants hspan F).val (.ofMul χ) =
      (F.toMul.ofConv.splitCharacterMap L χ).toAdd := by
  have h : rationalCocharacterEquivMonoidHom (bialgHomEquivInvariants hspan F).val =
      F.toMul.ofConv.splitCharacterMap L :=
    (congrArg Subtype.val ((rationalCocharacterEquivMonoidHom.subtypeEquiv fun _ ↦
      mem_invariants_rationalCocharacterRepresentation_iff).apply_symm_apply
        (DiagonalizableGroup.homEquivGaloisInvariant (Multiplicative ℚ) hspan
          F.toMul.ofConv))).trans
      (DiagonalizableGroup.coe_homEquivGaloisInvariant_apply hspan F.toMul.ofConv)
  rw [← toAdd_rationalCocharacterEquivMonoidHom_apply, h]

/-- **`Hom(D, T) = (X_*(T) ⊗ ℚ)^Γ`.** Let `L / k` be Galois with group `Γ`, and let `T` be the group
with coordinate Hopf algebra `H`. Suppose that `L ⊗[k] H` is spanned by its group-like elements,
which form a finitely generated group. Then the homomorphisms over `k` from the slope protorus to
`T` are the `Γ`-invariant rational cocharacters of `T`. This applies to every torus over `k` split
by `L`. -/
noncomputable def invariantRationalCocharacterAddEquiv [Coalgebra.IsCocomm k H]
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤) :
    (rationalCocharacterRepresentation k L H).invariants ≃+
      Additive (WithConv (H →ₐc[k] CoordinateRing k)) :=
  AddEquiv.symm
    { bialgHomEquivInvariants hspan with
      map_add' := fun F G ↦ by
        refine Subtype.ext (dualTensorHom_bijective_of_isTorsionFree.injective
          (LinearMap.ext fun χ ↦ ?_))
        have h := dualTensorHom_bialgHomEquivInvariants_apply hspan (χ := χ.toMul)
        rw [ofMul_toMul] at h
        simp only [Equiv.toFun_as_coe, Submodule.coe_add, map_add, LinearMap.add_apply, h,
          toMul_add, BialgHom.splitCharacterMap_convMul, mul_apply, toAdd_mul] }

/-- The homomorphism `D → T` attached to the invariant rational cocharacter `x` restricts the
character `χ` of `T` to the character of `D` of slope `⟨x, χ⟩`. -/
@[simp]
theorem toAdd_splitCharacterMap_invariantRationalCocharacterAddEquiv [Coalgebra.IsCocomm k H]
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (x : (rationalCocharacterRepresentation k L H).invariants) (χ : GroupLike L (L ⊗[k] H)) :
    ((invariantRationalCocharacterAddEquiv hspan x).toMul.ofConv.splitCharacterMap L χ).toAdd =
      dualTensorHom ℤ _ ℚ x.val (.ofMul χ) := by
  rw [← dualTensorHom_bialgHomEquivInvariants_apply hspan]
  exact congrArg (fun y ↦ dualTensorHom ℤ _ ℚ y.val (.ofMul χ))
    ((bialgHomEquivInvariants hspan).apply_symm_apply x)

end TauCeti.SlopeProtorus
