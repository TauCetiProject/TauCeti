/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Convolution

/-!
# The cocycle-twisted convolution ⋆-algebra and its L¹ norm

For a point-norm continuous action `α` of a topological group `G` on a C⋆-algebra `A`, a
normalized continuous central multiplier cocycle `ω : CentralCocycle α`, and a measure `μ` on `G`,
`TwistedConvolutionAlgebra ω μ` is an abbreviation for `CompactlySupportedL1 ω A μ`, wrapping
`C_c(G, A)` under separate hypotheses for each layer of structure:

* **Product**: under `[IsTopologicalGroup G] [OpensMeasurableSpace G]` and
  `[IsFiniteMeasureOnCompacts μ]`, `ω.convolution μ` gives `NonUnitalNonAssocRing` and
  `ℂ`-bilinearity, upgrading to `NonUnitalRing` when `[MeasurableMul G]` and
  `[μ.IsMulLeftInvariant]` also hold.
* **Involution**: under `[IsTopologicalGroup G] [LocallyCompactSpace G]`, `ω.involution` gives
  `InvolutiveStar` and `StarModule ℂ`, upgrading to `StarRing` when `[OpensMeasurableSpace G]`,
  `[MeasurableMul G]`, `[IsFiniteMeasureOnCompacts μ]`, and `[μ.IsMulLeftInvariant]` also hold.
* **Seminorm, norm, and star isometry**: `CompactlySupportedL1` gives the Bochner `L¹` seminorm
  `∫ s, ‖f s‖ ∂μ` (`SeminormedAddCommGroup`, `NormedSpace`) for `[OpensMeasurableSpace G]` and
  `[IsFiniteMeasureOnCompacts μ]`. Adding `[IsTopologicalGroup G] [MeasurableMul G]` and
  `[μ.IsMulLeftInvariant]` makes it a `NonUnitalSeminormedRing`, and additionally assuming full
  support (`[μ.IsOpenPosMeasure]`) upgrades the seminorm to a `NonUnitalNormedRing`. Adding
  `[LocallyCompactSpace G] [BorelSpace G] [μ.IsMulLeftInvariant]` gives `NormedStarGroup`, so the
  uniform completion `UniformSpace.Completion (TwistedConvolutionAlgebra ω μ)` is the
  cocycle-twisted `L¹` Banach ⋆-algebra `L¹(G, A, α, ω)`.

When `G` is a weakly locally compact `R₁` Borel space and `μ` is finite on compact sets and inner
regular for compact sets on sets of finite measure, `CompactlySupportedL1.completionEquivL1`
identifies this completion isometrically with Bochner `Lp A 1 μ`. At `ω = 1`, `untwistStarAlgEquiv`
and `untwistRingEquiv` identify `TwistedConvolutionAlgebra 1 μ` and `ConvolutionAlgebra α μ`
isometrically while preserving addition, multiplication, `ℂ`-scalar multiplication, and (under
`LocallyCompactSpace` for `untwistStarAlgEquiv`) the star involution; these convolution products
do not require associativity (`NonUnitalNonAssocRing`) under `[IsTopologicalGroup G]`
`[OpensMeasurableSpace G]` and `[IsFiniteMeasureOnCompacts μ]` alone, and become associative
(`NonUnitalRing`, making `untwistRingEquiv` and `untwistStarAlgEquiv` equivalences of associative
rings and ⋆-algebras) when `[MeasurableMul G]` and `[μ.IsMulLeftInvariant]` also hold. Without group
continuity or left invariance, `untwistLIE` specializes `CompactlySupportedL1.retagLIE` as an
isometric `ℂ`-linear equivalence.

## Main definitions

* `TauCeti.CStarAction.TwistedConvolutionAlgebra`: tagged `CompactlySupportedL1` wrapper on
  `C_c(G, A)` carrying the `ω`-twisted convolution product, involution, and `L¹` seminorm under
  the layer hypotheses above.
* `TauCeti.CStarAction.TwistedConvolutionAlgebra.untwistLIE`: isometric `ℂ`-linear equivalence
  `TwistedConvolutionAlgebra (1 : CentralCocycle α) μ ≃ₗᵢ[ℂ] ConvolutionAlgebra α μ`, defined as
  `CompactlySupportedL1.retagLIE (1 : CentralCocycle α) α A μ ℂ`.
* `TauCeti.CStarAction.TwistedConvolutionAlgebra.untwistRingEquiv`: isometric equivalence
  `TwistedConvolutionAlgebra (1 : CentralCocycle α) μ ≃+* ConvolutionAlgebra α μ` preserving
  addition, multiplication, and `ℂ`-scalars without local compactness (an associative-ring
  equivalence once `[MeasurableMul G]` and `[μ.IsMulLeftInvariant]` hold).
* `TauCeti.CStarAction.TwistedConvolutionAlgebra.untwistStarAlgEquiv`: isometric equivalence
  `TwistedConvolutionAlgebra (1 : CentralCocycle α) μ ≃⋆ₐ[ℂ] ConvolutionAlgebra α μ` preserving
  addition, multiplication, `ℂ`-scalars, and star under `[LocallyCompactSpace G]` (an associative
  nonunital ⋆-algebra equivalence once `[MeasurableMul G]` and `[μ.IsMulLeftInvariant]` hold).

## References

* J. Packer and I. Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc. Cambridge
  Philos. Soc. 106 (1989), 293–311, Section 2.
* D. P. Williams, *Crossed Products of C*-Algebras*, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory UniformSpace
open scoped CompactlySupported

namespace TauCeti.CStarAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A] [MeasurableSpace G]

/-- Tagged `CompactlySupportedL1` wrapper around `C_c(G, A)` carrying the cocycle-twisted
convolution product `ω.convolution μ` (under `[IsTopologicalGroup G] [OpensMeasurableSpace G]` and
`[IsFiniteMeasureOnCompacts μ]`, associative with `[MeasurableMul G] [μ.IsMulLeftInvariant]`), the
twisted involution `ω.involution` (under `[IsTopologicalGroup G] [LocallyCompactSpace G]`, a
`StarRing` with `[OpensMeasurableSpace G] [MeasurableMul G] [IsFiniteMeasureOnCompacts μ]` and
`[μ.IsMulLeftInvariant]`), and the Bochner `L¹` seminorm `∫ s, ‖f s‖ ∂μ` (normed when
`[μ.IsOpenPosMeasure]` also holds). -/
abbrev TwistedConvolutionAlgebra {α : CStarAction G A} (ω : CentralCocycle α)
    (μ : Measure G) : Type _ :=
  CompactlySupportedL1 ω A μ

namespace TwistedConvolutionAlgebra

variable {α : CStarAction G A} {ω : CentralCocycle α} {μ : Measure G}

/-! ### Cocycle-twisted convolution product -/

section Mul

variable [IsTopologicalGroup G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

instance : Mul (TwistedConvolutionAlgebra ω μ) where
  mul f g := CompactlySupportedL1.ofFun (ω.convolution μ f.toFun g.toFun)

@[simp] theorem toFun_mul (f g : TwistedConvolutionAlgebra ω μ) :
    (f * g).toFun = ω.convolution μ f.toFun g.toFun := (rfl)

@[simp] theorem ofFun_convolution (f g : C_c(G, A)) :
    (CompactlySupportedL1.ofFun (ω.convolution μ f g) : TwistedConvolutionAlgebra ω μ) =
      CompactlySupportedL1.ofFun f * CompactlySupportedL1.ofFun g := (rfl)

instance : NonUnitalNonAssocRing (TwistedConvolutionAlgebra ω μ) :=
  CompactlySupportedL1.nonUnitalNonAssocRingOf (fun f g => ω.convolution μ f g) toFun_mul
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ => by simp) (fun _ => by simp)

instance :
    IsScalarTower ℂ (TwistedConvolutionAlgebra ω μ) (TwistedConvolutionAlgebra ω μ) :=
  CompactlySupportedL1.isScalarTowerOf (fun f g => ω.convolution μ f g) toFun_mul
    fun _ _ _ => by simp

instance :
    SMulCommClass ℂ (TwistedConvolutionAlgebra ω μ) (TwistedConvolutionAlgebra ω μ) :=
  CompactlySupportedL1.smulCommClassOf (fun f g => ω.convolution μ f g) toFun_mul
    fun _ _ _ => by simp

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

instance instNonUnitalRing : NonUnitalRing (TwistedConvolutionAlgebra ω μ) :=
  CompactlySupportedL1.nonUnitalRingOf (fun f g => ω.convolution μ f g) toFun_mul
    fun _ _ _ => by simp [CentralCocycle.convolution_assoc]

end Mul

/-! ### Cocycle-twisted involution -/

section Star

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

instance : Star (TwistedConvolutionAlgebra ω μ) where
  star f := CompactlySupportedL1.ofFun (ω.involution f.toFun)

@[simp] theorem toFun_star (f : TwistedConvolutionAlgebra ω μ) :
    (star f).toFun = ω.involution f.toFun := (rfl)

@[simp] theorem ofFun_involution (f : C_c(G, A)) :
    (CompactlySupportedL1.ofFun (ω.involution f) : TwistedConvolutionAlgebra ω μ) =
      star (CompactlySupportedL1.ofFun f) := (rfl)

instance : InvolutiveStar (TwistedConvolutionAlgebra ω μ) :=
  CompactlySupportedL1.involutiveStarOf ω.involution toFun_star fun _ => by simp

instance : StarModule ℂ (TwistedConvolutionAlgebra ω μ) :=
  CompactlySupportedL1.starModuleOf ω.involution toFun_star fun _ _ => by simp

variable [OpensMeasurableSpace G] [MeasurableMul G] [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant]

instance instStarRing : StarRing (TwistedConvolutionAlgebra ω μ) :=
  CompactlySupportedL1.starRingOf (fun f g => ω.convolution μ f g) ω.involution toFun_mul
    toFun_star (fun _ _ => by simp) fun _ _ => by
      simp [CentralCocycle.involution_convolution]

end Star

/-! ### Bochner L¹ seminorm and norm -/

section Normed

variable [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

section Multiplication

variable [IsTopologicalGroup G] [MeasurableMul G] [μ.IsMulLeftInvariant]

instance : NonUnitalSeminormedRing (TwistedConvolutionAlgebra ω μ) where
  __ : SeminormedAddCommGroup (TwistedConvolutionAlgebra ω μ) := inferInstance
  __ : NonUnitalRing (TwistedConvolutionAlgebra ω μ) := inferInstance
  norm_mul_le := CompactlySupportedL1.norm_mul_le_of (fun f g => ω.convolution μ f g) toFun_mul
    (fun f g => ω.integral_norm_convolution_le μ f g)

end Multiplication

section FullSupport

variable [μ.IsOpenPosMeasure] [IsTopologicalGroup G] [MeasurableMul G] [μ.IsMulLeftInvariant]

instance : NonUnitalNormedRing (TwistedConvolutionAlgebra ω μ) where
  __ : NonUnitalSeminormedRing (TwistedConvolutionAlgebra ω μ) := inferInstance
  __ : NormedAddCommGroup (TwistedConvolutionAlgebra ω μ) := inferInstance

end FullSupport

end Normed

section NormedStar

variable [IsFiniteMeasureOnCompacts μ] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [BorelSpace G] [μ.IsMulLeftInvariant]

/-- For a left-invariant Borel measure finite on compact sets on a locally compact topological
group, `TwistedConvolutionAlgebra ω μ` is a seminormed ⋆-algebra (`‖star f‖ = ‖f‖` by Mathlib's
generic `norm_star`). -/
instance : NormedStarGroup (TwistedConvolutionAlgebra ω μ) :=
  CompactlySupportedL1.normedStarGroupOf ω.involution toFun_star (ω.integral_norm_involution μ)

end NormedStar

/-! ### Comparison with the untwisted convolution algebra at `ω = 1` -/

section UntwistedLIE

variable (α μ) [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

/-- For the trivial cocycle `1 : CentralCocycle α`, the canonical identification of underlying
functions is `CompactlySupportedL1.retagLIE (1 : CentralCocycle α) α A μ ℂ`, yielding a complex
linear isometric equivalence `TwistedConvolutionAlgebra 1 μ ≃ₗᵢ[ℂ] ConvolutionAlgebra α μ`,
without requiring group continuity of the topology or local compactness. -/
abbrev untwistLIE :
    TwistedConvolutionAlgebra (1 : CentralCocycle α) μ ≃ₗᵢ[ℂ] ConvolutionAlgebra α μ :=
  CompactlySupportedL1.retagLIE (1 : CentralCocycle α) α A μ ℂ

end UntwistedLIE

section Untwisted

variable (α μ) [IsTopologicalGroup G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

/-- For the trivial cocycle `1 : CentralCocycle α`, `untwistRingEquiv` identifies the addition,
multiplication, and (via `untwistRingEquiv_smul`) complex scalar multiplication of
`TwistedConvolutionAlgebra 1 μ` and `ConvolutionAlgebra α μ` isometrically, without requiring
local compactness. Both sides satisfy `NonUnitalNonAssocRing` in general, and become associative
(`NonUnitalRing`, making `untwistRingEquiv` an isometric associative-ring equivalence) when
`[MeasurableMul G]` and `[μ.IsMulLeftInvariant]` also hold. -/
def untwistRingEquiv :
    TwistedConvolutionAlgebra (1 : CentralCocycle α) μ ≃+* ConvolutionAlgebra α μ where
  toFun f := CompactlySupportedL1.ofFun f.toFun
  invFun f := CompactlySupportedL1.ofFun f.toFun
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by ext1; simp
  map_mul' _ _ := by ext1; simp

@[simp] theorem toFun_untwistRingEquiv
    (f : TwistedConvolutionAlgebra (1 : CentralCocycle α) μ) :
    (untwistRingEquiv α μ f).toFun = f.toFun := (rfl)

@[simp] theorem toFun_untwistRingEquiv_symm (f : ConvolutionAlgebra α μ) :
    ((untwistRingEquiv α μ).symm f).toFun = f.toFun := (rfl)

@[simp] theorem untwistRingEquiv_smul (c : ℂ)
    (f : TwistedConvolutionAlgebra (1 : CentralCocycle α) μ) :
    untwistRingEquiv α μ (c • f) = c • untwistRingEquiv α μ f := by
  ext1; simp

@[simp] theorem untwistRingEquiv_symm_smul (c : ℂ) (f : ConvolutionAlgebra α μ) :
    (untwistRingEquiv α μ).symm (c • f) = c • (untwistRingEquiv α μ).symm f := by
  ext1; simp

@[simp] theorem norm_untwistRingEquiv
    (f : TwistedConvolutionAlgebra (1 : CentralCocycle α) μ) :
    ‖untwistRingEquiv α μ f‖ = ‖f‖ := by
  simp [CompactlySupportedL1.norm_eq_integral_norm, toFun_untwistRingEquiv]

@[simp] theorem norm_untwistRingEquiv_symm (f : ConvolutionAlgebra α μ) :
    ‖(untwistRingEquiv α μ).symm f‖ = ‖f‖ := by
  simp [CompactlySupportedL1.norm_eq_integral_norm, toFun_untwistRingEquiv_symm]

section LocallyCompact

variable [LocallyCompactSpace G]

/-- For the trivial cocycle `1 : CentralCocycle α` over a locally compact group,
`untwistRingEquiv` upgrades to an isometric `ℂ`-linear equivalence
`TwistedConvolutionAlgebra 1 μ ≃⋆ₐ[ℂ] ConvolutionAlgebra α μ` preserving addition, multiplication,
and star (an associative nonunital ⋆-algebra equivalence once `[MeasurableMul G]` and
`[μ.IsMulLeftInvariant]` make both convolution products associative). -/
def untwistStarAlgEquiv :
    TwistedConvolutionAlgebra (1 : CentralCocycle α) μ ≃⋆ₐ[ℂ]
      ConvolutionAlgebra α μ where
  __ := untwistRingEquiv α μ
  map_smul' := untwistRingEquiv_smul α μ
  map_star' _ := by ext1; simp

@[simp] theorem toRingEquiv_untwistStarAlgEquiv :
    (untwistStarAlgEquiv α μ).toRingEquiv = untwistRingEquiv α μ := (rfl)

@[simp] theorem toFun_untwistStarAlgEquiv
    (f : TwistedConvolutionAlgebra (1 : CentralCocycle α) μ) :
    (untwistStarAlgEquiv α μ f).toFun = f.toFun := (rfl)

@[simp] theorem toFun_untwistStarAlgEquiv_symm (f : ConvolutionAlgebra α μ) :
    ((untwistStarAlgEquiv α μ).symm f).toFun = f.toFun := (rfl)

@[simp] theorem norm_untwistStarAlgEquiv
    (f : TwistedConvolutionAlgebra (1 : CentralCocycle α) μ) :
    ‖untwistStarAlgEquiv α μ f‖ = ‖f‖ :=
  norm_untwistRingEquiv α μ f

@[simp] theorem norm_untwistStarAlgEquiv_symm (f : ConvolutionAlgebra α μ) :
    ‖(untwistStarAlgEquiv α μ).symm f‖ = ‖f‖ :=
  norm_untwistRingEquiv_symm α μ f

end LocallyCompact

end Untwisted

end TwistedConvolutionAlgebra

end TauCeti.CStarAction
