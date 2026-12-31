/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.BarResolution.Functoriality
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Tensor.Hom

/-!
# The box tensor product `M ⊠_I P` through the bar resolution of `M`

Let `P = ^B P_A` be a left bounded type `DA` bimodule (`TauCeti.TypeDAStructure.IsLeftBounded`) over
a ring of characteristic two, where `(B, dB)` is a differential algebra whose idempotents `ιB s` are
cycles, and let `M` be a strictly unital type `A` module over `B`, with no bound on its operations.
This file shows that, when `1` is a strict unit of `M` acting as the identity, `M ⊠_I P` is homotopy
equivalent, as an `A∞` module over `A`, to the box tensor product of `P` with a differential module:
the normalized bar resolution `Bar M` of `M`
(`TauCeti.UngradedAInfinityRightModule.normalizedBarResolution`). That `1` is a strict unit is
automatic when it lies in the span of the idempotents `ιB s`.

The point of the replacement is that the box tensor product with a differential module `(N, dN)` is
an ordinary tensor product, with no sums over cuts of the inputs: its operations are
`m₁ ψ = dN ψ + ψ ⬝ δ₀` and `m_{n+1}(ψ, a₁, …, aₙ) = ψ ⬝ δₙ(a₁, …, aₙ)`, the restrictions of those of
`TauCeti.TypeDAStructure.boxModule`
(`TauCeti.TypeDAStructure.typeABoxModule_toUngradedAInfinityRightModule`).

The equivalence is given by the morphisms induced by the section `M → Bar M` and the augmentation
`Bar M → M`. The augmentation retracts the section when `1` is a strict unit of `M` acting as the
identity, and, with no condition on `1`, the section after the augmentation is homotopic to the
identity. The section, the augmentation and this homotopy have components with any number of inputs,
whether or not the operations of `M` are bounded, so they only induce maps of box tensor products
because `P` is left bounded. The section is strictly natural in `M`: a strictly unital morphism `f`
of type `A` modules induces a map `Bar f` of differential modules, and the morphisms
`M ⊠_I P → Bar M ⊠_I P` commute with those induced by `f` and `Bar f`.

## Main definitions

* `TauCeti.TypeDAStructure.typeABoxTensorBarSection` and
  `TauCeti.TypeDAStructure.typeABoxTensorBarAugmentation`: the morphisms `M ⊠_I P → Bar M ⊠_I P` and
  `Bar M ⊠_I P → M ⊠_I P`.
* `TauCeti.TypeDAStructure.typeABoxTensorBarHomotopy`: the homotopy between the composite
  `Bar M ⊠_I P → M ⊠_I P → Bar M ⊠_I P` and the identity.

## Main results

* `TauCeti.TypeDAStructure.typeABoxTensorBarAugmentation_comp_typeABoxTensorBarSection`: the
  composite `M ⊠_I P → Bar M ⊠_I P → M ⊠_I P` is the identity when `1` is a strict unit of `M`
  acting as the identity.
* `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorBarSection`,
  `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorBarAugmentation` and
  `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorBarHomotopy`: these maps are strictly
  unital for the idempotents of `A` when `P` is.
* `TauCeti.TypeDAStructure.typeABoxTensorHom_normalizedBarMap_comp_typeABoxTensorBarSection`: the
  morphism `M ⊠_I P → Bar M ⊠_I P` is natural in `M`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products under one-sided boundedness, and their comparison with the `A∞` tensor
  product).
-/

public section

namespace TauCeti

open UngradedAInfinityRightModule

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y} {M : Type*} [AddCommGroup M] [Module R M]

variable {Mm : UngradedAInfinityRightModule dB M} (hP : P.IsLeftBounded)
  (hdB : IsUngradedDGAlgebra dB) (hMu : Mm.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)

/-- **The morphism `M ⊠_I P → Bar M ⊠_I P`** induced by the section of the normalized bar resolution
of `M`, for a left bounded `P`. -/
noncomputable def typeABoxTensorBarSection :
    UngradedAInfinityRightModuleHom (P.typeABoxTensorModule hMu hdι (.inl hP))
      (P.typeABoxTensorModule (Mm.isStrictlyUnital_normalizedBarResolution (ι := ιB) hdB ιB) hdι
        (.inl hP)) :=
  P.typeABoxTensorHom (Mm.normalizedBarSection ιB hdB) hMu
    (Mm.isStrictlyUnital_normalizedBarResolution (ι := ιB) hdB ιB) hdι
    (Mm.isStrictlyUnital_normalizedBarSection hdB) (.inl hP) (.inl hP) (.inl hP)

/-- The components of `M ⊠_I P → Bar M ⊠_I P` are those induced by the section. -/
@[simp]
theorem coe_typeABoxTensorBarSection_map_apply (n : ℕ) (a : Fin n → A)
    (ψ : P.typeABoxTensor Mm) :
    ((typeABoxTensorBarSection hP hdB hMu hdι).map n a ψ : Y → Mm.NormalizedBarCarrier ιB) =
      P.typeABoxMapOfHom (Mm.normalizedBarSection ιB hdB) n a ψ :=
  coe_typeABoxTensorHom_map_apply ..

/-- **The morphism `Bar M ⊠_I P → M ⊠_I P`** induced by the augmentation of the normalized bar
resolution of `M`, for a left bounded `P`. -/
noncomputable def typeABoxTensorBarAugmentation :
    UngradedAInfinityRightModuleHom
      (P.typeABoxTensorModule (Mm.isStrictlyUnital_normalizedBarResolution (ι := ιB) hdB ιB) hdι
        (.inl hP))
      (P.typeABoxTensorModule hMu hdι (.inl hP)) :=
  P.typeABoxTensorHom (normalizedBarAugmentation hdB hMu)
    (Mm.isStrictlyUnital_normalizedBarResolution (ι := ιB) hdB ιB) hMu hdι
    (isStrictlyUnital_normalizedBarAugmentation hdB hMu) (.inl hP) (.inl hP) (.inl hP)

/-- The components of `Bar M ⊠_I P → M ⊠_I P` are those induced by the augmentation. -/
@[simp]
theorem coe_typeABoxTensorBarAugmentation_map_apply (n : ℕ) (a : Fin n → A)
    (ψ : P.typeABoxTensor (Mm.normalizedBarResolution ιB hdB)) :
    ((typeABoxTensorBarAugmentation hP hdB hMu hdι).map n a ψ : Y → M) =
      P.typeABoxMapOfHom (normalizedBarAugmentation hdB hMu) n a ψ :=
  coe_typeABoxTensorHom_map_apply ..

/-- **The composite `M ⊠_I P → Bar M ⊠_I P → M ⊠_I P` is the identity** when `1` is a strict unit of
`M` and acts on `M` as the identity. The first condition holds when `1` lies in the span of the
idempotents `ιB s` (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.of_forall_mem_span`). -/
theorem typeABoxTensorBarAugmentation_comp_typeABoxTensorBarSection
    (hu : Mm.IsStrictlyUnital fun _ : Unit => (1 : B)) (hone : ∀ m, Mm.act 1 (fun _ => 1) m = m) :
    (typeABoxTensorBarAugmentation hP hdB hMu hdι).comp (typeABoxTensorBarSection hP hdB hMu hdι) =
      UngradedAInfinityRightModuleHom.id (P.typeABoxTensorModule hMu hdι (.inl hP)) := by
  rw [typeABoxTensorBarAugmentation, typeABoxTensorBarSection,
    ← typeABoxTensorHom_comp _ _ _ _ _ _ _ _ _ _ _ _ _ (.inl hP)]
  simp only [normalizedBarAugmentation_comp_normalizedBarSection hdB hMu hu hone,
    typeABoxTensorHom_id]

/-- **The composite `Bar M ⊠_I P → M ⊠_I P → Bar M ⊠_I P` is homotopic to the identity**, through
the homotopy induced by `TauCeti.UngradedAInfinityRightModule.normalizedBarHomotopy`. When `1` is a
strict unit of `M` acting as the identity, this and
`TauCeti.TypeDAStructure.typeABoxTensorBarAugmentation_comp_typeABoxTensorBarSection` show that
`M ⊠_I P` and `Bar M ⊠_I P` are homotopy equivalent `A∞` modules over `A`, for every left bounded
`P`, whether or not the operations of `M` are bounded. -/
noncomputable def typeABoxTensorBarHomotopy :
    UngradedAInfinityRightModuleHom.Homotopy
      ((typeABoxTensorBarSection hP hdB hMu hdι).comp
        (typeABoxTensorBarAugmentation hP hdB hMu hdι))
      (UngradedAInfinityRightModuleHom.id (P.typeABoxTensorModule
        (Mm.isStrictlyUnital_normalizedBarResolution (ι := ιB) hdB ιB) hdι (.inl hP))) :=
  P.typeABoxTensorHomotopyId _ _ (normalizedBarHomotopy hdB hMu) _ _ hdι _ _
    (isStrictlyUnital_normalizedBarHomotopy hdB hMu) _ _ _ _ (.inl hP)

/-- The components of the homotopy between `Bar M ⊠_I P → M ⊠_I P → Bar M ⊠_I P` and the identity
are those induced by the homotopy of the normalized bar resolution. -/
@[simp]
theorem coe_typeABoxTensorBarHomotopy_map_apply (n : ℕ) (a : Fin n → A)
    (ψ : P.typeABoxTensor (Mm.normalizedBarResolution ιB hdB)) :
    ((typeABoxTensorBarHomotopy hP hdB hMu hdι).map n a ψ : Y → Mm.NormalizedBarCarrier ιB) =
      (P.typeABoxHomotopy (normalizedBarHomotopy hdB hMu) (.inl hP) (.inl hP) (.inl hP) (.inl hP)
        (.inl hP)).map n a ψ := by
  rw [typeABoxTensorBarHomotopy, typeABoxTensorHomotopyId_map,
    coe_typeABoxTensorHomotopy_map_apply]

/-- **The morphism `M ⊠_I P → Bar M ⊠_I P` is natural in `M`**: for a strictly unital morphism `f`
from `M` to `M'`, with induced map `Bar f` of normalized bar resolutions, it carries `f ⊠_I P` to
`Bar f ⊠_I P`. -/
theorem typeABoxTensorHom_normalizedBarMap_comp_typeABoxTensorBarSection {M' : Type*}
    [AddCommGroup M'] [Module R M'] {Mm' : UngradedAInfinityRightModule dB M'}
    (hMu' : Mm'.IsStrictlyUnital ιB) {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιB) :
    (P.typeABoxTensorHom
        ((Mm.isUngradedDGRightModule_normalizedBarDifferential ιB
          hdB).toUngradedAInfinityRightModuleHom
            (Mm'.isUngradedDGRightModule_normalizedBarDifferential ιB hdB) (f.normalizedBarMap hf)
            (UngradedAInfinityRightModuleHom.normalizedBarMap_normalizedBarDifferential hf hdB))
        (Mm.isStrictlyUnital_normalizedBarResolution (ι := ιB) hdB ιB)
        (Mm'.isStrictlyUnital_normalizedBarResolution (ι := ιB) hdB ιB) hdι
        (IsUngradedDGRightModule.isStrictlyUnital_toUngradedAInfinityRightModuleHom ..)
        (.inl hP) (.inl hP) (.inl hP)).comp (typeABoxTensorBarSection hP hdB hMu hdι) =
      (typeABoxTensorBarSection hP hdB hMu' hdι).comp
        (P.typeABoxTensorHom f hMu hMu' hdι hf (.inl hP) (.inl hP) (.inl hP)) := by
  rw [typeABoxTensorBarSection, typeABoxTensorBarSection,
    ← typeABoxTensorHom_comp _ _ _ _ _ _ _ _ _ _ _ _ _ (.inl hP),
    ← typeABoxTensorHom_comp _ _ _ _ _ _ _ _ _ _ _ _ _ (.inl hP)]
  simp only [UngradedAInfinityRightModuleHom.normalizedBarMap_comp_normalizedBarSection]

section StrictUnit

variable {T : Type*} [DecidableEq T] {ιA : T → A} {idemA : Y → T}

/-- The morphism `M ⊠_I P → Bar M ⊠_I P` is strictly unital for the idempotents of `A` when `P`
is. -/
theorem isStrictlyUnital_typeABoxTensorBarSection (hPu : P.IsStrictlyUnital ιA idemA) :
    (typeABoxTensorBarSection hP hdB hMu hdι).IsStrictlyUnital ιA :=
  isStrictlyUnital_typeABoxTensorHom hPu ..

/-- The morphism `Bar M ⊠_I P → M ⊠_I P` is strictly unital for the idempotents of `A` when `P`
is. -/
theorem isStrictlyUnital_typeABoxTensorBarAugmentation (hPu : P.IsStrictlyUnital ιA idemA) :
    (typeABoxTensorBarAugmentation hP hdB hMu hdι).IsStrictlyUnital ιA :=
  isStrictlyUnital_typeABoxTensorHom hPu ..

/-- The homotopy between `Bar M ⊠_I P → M ⊠_I P → Bar M ⊠_I P` and the identity is strictly unital
for the idempotents of `A` when `P` is. -/
theorem isStrictlyUnital_typeABoxTensorBarHomotopy (hPu : P.IsStrictlyUnital ιA idemA) :
    (typeABoxTensorBarHomotopy hP hdB hMu hdι).IsStrictlyUnital ιA :=
  isStrictlyUnital_typeABoxTensorHomotopyId hPu ..

end StrictUnit

end TypeDAStructure

end TauCeti
