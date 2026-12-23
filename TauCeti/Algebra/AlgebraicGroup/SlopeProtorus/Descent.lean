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
import TauCeti.LinearAlgebra.Contraction.FractionRing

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
* `TauCeti.SlopeProtorus.dualTensorHom_rationalCocharacterRepresentation_apply`: this action is
  adjoint to the action on characters.
* `TauCeti.SlopeProtorus.mem_invariants_rationalCocharacterRepresentation_iff`: a rational
  cocharacter is invariant exactly when pairing with it is a `Γ`-invariant function on `X(T)`.
* `TauCeti.SlopeProtorus.invariantRationalCocharacterAddEquiv`: **`Hom(D, T) = (X_*(T) ⊗ ℚ)^Γ`**.
* `TauCeti.SlopeProtorus.toAdd_splitCharacterMap_scale_comp`: the slope of a character along
  `r F` is `r` times its slope along `F`.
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
noncomputable def rationalCocharacterRepresentation :
    Representation ℤ (L ≃ₐ[k] L)
      (Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ) :=
  (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] H))).dual.tprod
    (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ)

/-- The Galois action on rational cocharacters is the tensor product of the contragredient of the
action on characters with the trivial representation on `ℚ`. -/
theorem rationalCocharacterRepresentation_def : rationalCocharacterRepresentation k L H =
    (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] H))).dual.tprod
      (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ) :=
  (rfl)

variable {k L H}

/-- **The Galois action is adjoint to the action on characters**: pairing `σ x` with the character
`χ` is pairing `x` with `σ⁻¹ χ`. -/
@[simp]
theorem dualTensorHom_rationalCocharacterRepresentation_apply (σ : L ≃ₐ[k] L)
    (x : Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ) (χ : GroupLike L (L ⊗[k] H)) :
    dualTensorHom ℤ _ ℚ (rationalCocharacterRepresentation k L H σ x) (.ofMul χ) =
      dualTensorHom ℤ _ ℚ x (.ofMul (σ⁻¹ • χ)) := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun (Representation.dualTensorHom_comm
    (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] H)))
    (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ) σ) x) (.ofMul χ)
  simpa only [rationalCocharacterRepresentation_def, LinearMap.comp_apply,
    Representation.linHom_apply, Representation.trivial_apply, Representation.tprod_apply,
    Representation.ofMulDistribMulAction_apply_apply, toMul_ofMul] using h

/-- A rational cocharacter is Galois invariant exactly when pairing with it is a Galois-invariant
function on characters. -/
theorem mem_invariants_rationalCocharacterRepresentation_iff
    {x : Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ} :
    x ∈ (rationalCocharacterRepresentation k L H).invariants ↔
      ∀ (σ : L ≃ₐ[k] L) (χ : GroupLike L (L ⊗[k] H)),
        dualTensorHom ℤ _ ℚ x (.ofMul (σ • χ)) = dualTensorHom ℤ _ ℚ x (.ofMul χ) := by
  rw [Representation.mem_invariants]
  constructor
  · intro h σ χ
    rw [← h σ, dualTensorHom_rationalCocharacterRepresentation_apply, inv_smul_smul, h σ]
  · intro h σ
    refine dualTensorHom_injective_of_isFractionRing _ _ _ (LinearMap.ext fun χ ↦ ?_)
    rw [← ofMul_toMul χ, dualTensorHom_rationalCocharacterRepresentation_apply, h σ⁻¹]

end Representation

/-- Replacing a homomorphism `F : D → T` by its multiple `r F` multiplies the slopes of the
restrictions of the characters of `T` by `r`. -/
@[simp]
theorem toAdd_splitCharacterMap_scale_comp {k L H : Type*} [CommSemiring k] [CommRing L]
    [ConnectedSpace (PrimeSpectrum L)] [Algebra k L] [Semiring H] [Bialgebra k H] (r : ℚ)
    (F : H →ₐc[k] CoordinateRing k) (χ : GroupLike L (L ⊗[k] H)) :
    (((scale k r).comp F).splitCharacterMap L χ).toAdd = (F.splitCharacterMap L χ).toAdd * r := by
  rw [scale_def, toDiagonalizable_def, BialgHom.splitCharacterMap_mapDomainBialgHom_comp]
  simp

variable {k L H : Type*} [Field k] [Field L] [Algebra k L] [CommRing H] [HopfAlgebra k H]
  [Module.Finite ℤ (Additive (GroupLike L (L ⊗[k] H)))]

/-- Rational cocharacters are homomorphisms from characters to `ℚ`, written multiplicatively. -/
private noncomputable def rationalCocharacterEquivMonoidHom :
    Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ ≃
      (GroupLike L (L ⊗[k] H) →* Multiplicative ℚ) :=
  ((dualTensorHomEquivOfIsTorsionFree ℤ _ ℚ).trans
    (addMonoidHomLequivInt ℤ).symm).toEquiv.trans AddMonoidHom.toMultiplicativeRight

private theorem toAdd_rationalCocharacterEquivMonoidHom_apply
    (x : Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ) (χ : GroupLike L (L ⊗[k] H)) :
    (rationalCocharacterEquivMonoidHom x χ).toAdd = dualTensorHom ℤ _ ℚ x (.ofMul χ) := by
  simp [rationalCocharacterEquivMonoidHom]

/-- A rational cocharacter is Galois invariant exactly when the corresponding homomorphism from
characters to `ℚ` is. -/
private theorem mem_invariants_iff_rationalCocharacterEquivMonoidHom
    (x : Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ) :
    x ∈ (rationalCocharacterRepresentation k L H).invariants ↔
      ∀ (σ : L ≃ₐ[k] L) (χ : GroupLike L (L ⊗[k] H)),
        rationalCocharacterEquivMonoidHom x (σ • χ) = rationalCocharacterEquivMonoidHom x χ := by
  simp only [mem_invariants_rationalCocharacterRepresentation_iff,
    ← toAdd_rationalCocharacterEquivMonoidHom_apply, toAdd.injective.eq_iff]

variable [IsGalois k L]

/-- The bijection underlying `invariantRationalCocharacterAddEquiv`, in the direction in which it
is visibly additive. -/
private noncomputable def bialgHomEquivInvariants
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤) :
    Additive (WithConv (H →ₐc[k] CoordinateRing k)) ≃
      (rationalCocharacterRepresentation k L H).invariants :=
  ((Additive.toMul.trans (WithConv.equiv _)).trans
    (DiagonalizableGroup.homEquivGaloisInvariant (Multiplicative ℚ) hspan)).trans
    (rationalCocharacterEquivMonoidHom.subtypeEquiv
      mem_invariants_iff_rationalCocharacterEquivMonoidHom).symm

/-- The invariant rational cocharacter of `F`, regarded as a homomorphism from characters to `ℚ`,
is the map of characters induced by `F`. -/
private theorem rationalCocharacterEquivMonoidHom_bialgHomEquivInvariants
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (F : Additive (WithConv (H →ₐc[k] CoordinateRing k))) :
    rationalCocharacterEquivMonoidHom (bialgHomEquivInvariants hspan F).val =
      F.toMul.ofConv.splitCharacterMap L := by
  simp [bialgHomEquivInvariants, Equiv.subtypeEquiv_symm]

private theorem dualTensorHom_bialgHomEquivInvariants_apply
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (F : Additive (WithConv (H →ₐc[k] CoordinateRing k))) (χ : GroupLike L (L ⊗[k] H)) :
    dualTensorHom ℤ _ ℚ (bialgHomEquivInvariants hspan F).val (.ofMul χ) =
      (F.toMul.ofConv.splitCharacterMap L χ).toAdd := by
  rw [← toAdd_rationalCocharacterEquivMonoidHom_apply,
    rationalCocharacterEquivMonoidHom_bialgHomEquivInvariants]

/-- **`Hom(D, T) = (X_*(T) ⊗ ℚ)^Γ`.** Let `L / k` be Galois with group `Γ`, and let `T` be the group
with coordinate Hopf algebra `H`. Suppose that `L ⊗[k] H` is spanned by its group-like elements,
which form a finitely generated group. Then the homomorphisms over `k` from the slope protorus to
`T` are the `Γ`-invariant rational cocharacters of `T`. This applies to every torus over `k` split
by `L`. -/
noncomputable def invariantRationalCocharacterAddEquiv [Coalgebra.IsCocomm k H]
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤) :
    (rationalCocharacterRepresentation k L H).invariants ≃+
      Additive (WithConv (H →ₐc[k] CoordinateRing k)) :=
  .symm <| .mk' (bialgHomEquivInvariants hspan) fun F G ↦ by
    refine Subtype.ext (dualTensorHom_bijective_of_isTorsionFree.injective
      (LinearMap.ext fun χ ↦ ?_))
    have h := dualTensorHom_bialgHomEquivInvariants_apply hspan (χ := χ.toMul)
    rw [ofMul_toMul] at h
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, h, toMul_add,
      BialgHom.splitCharacterMap_convMul, mul_apply, toAdd_mul]

/-- As a function, `invariantRationalCocharacterAddEquiv` is the inverse of
`bialgHomEquivInvariants`, by construction. -/
private theorem invariantRationalCocharacterAddEquiv_eq_symm [Coalgebra.IsCocomm k H]
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (x : (rationalCocharacterRepresentation k L H).invariants) :
    invariantRationalCocharacterAddEquiv hspan x = (bialgHomEquivInvariants hspan).symm x :=
  rfl

/-- The homomorphism `D → T` attached to the invariant rational cocharacter `x` restricts the
character `χ` of `T` to the character of `D` of slope `⟨x, χ⟩`. -/
@[simp]
theorem toAdd_splitCharacterMap_invariantRationalCocharacterAddEquiv [Coalgebra.IsCocomm k H]
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (x : (rationalCocharacterRepresentation k L H).invariants) (χ : GroupLike L (L ⊗[k] H)) :
    ((invariantRationalCocharacterAddEquiv hspan x).toMul.ofConv.splitCharacterMap L χ).toAdd =
      dualTensorHom ℤ _ ℚ x.val (.ofMul χ) := by
  rw [← dualTensorHom_bialgHomEquivInvariants_apply hspan,
    invariantRationalCocharacterAddEquiv_eq_symm, Equiv.apply_symm_apply]

/-- The invariant rational cocharacter corresponding to a homomorphism `F : D → T` pairs with the
character `χ` of `T` to the slope of the restriction of `χ` along `F`. -/
@[simp]
theorem dualTensorHom_invariantRationalCocharacterAddEquiv_symm [Coalgebra.IsCocomm k H]
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (F : Additive (WithConv (H →ₐc[k] CoordinateRing k))) (χ : GroupLike L (L ⊗[k] H)) :
    dualTensorHom ℤ _ ℚ ((invariantRationalCocharacterAddEquiv hspan).symm F).val (.ofMul χ) =
      (F.toMul.ofConv.splitCharacterMap L χ).toAdd := by
  rw [← toAdd_splitCharacterMap_invariantRationalCocharacterAddEquiv hspan,
    AddEquiv.apply_symm_apply]

end TauCeti.SlopeProtorus
