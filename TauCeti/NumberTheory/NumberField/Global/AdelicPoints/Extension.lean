/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic

/-!
# Extension of finite adelic points

Let `B / R` be an extension of Dedekind domains with fraction fields `L / F`, and let `G = Spec H`
be an affine monoid or group scheme over `F`. This file compares the finite adelic points of `G`
over `F` and over `L`. If `B` is integral over `R`, the extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})` is
a closed embedding, and it is compatible with the diagonals `G(F) → G(𝔸_{F,f})` and
`G(L) → G(𝔸_{L,f})`.

The points of `G` in the finite adeles of `L` need an `F`-algebra structure on
`FiniteAdeleRing B L`. It is an instance argument here, and `IsScalarTower F L _` says that it is
the one that comes from the `L`-algebra structure.

## Main definitions

* `TauCeti.AdelicPoints.FiniteAdelicPointsOver`: the points `G(𝔸_{L,f})` of a scheme `G` over `F`.
* `TauCeti.AdelicPoints.finiteAdelicPointsExtension`: the extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})`.
* `TauCeti.AdelicPoints.finiteDiagonalOver`: the diagonal `G(L) → G(𝔸_{L,f})`.

## Main results

* `TauCeti.AdelicPoints.isClosedEmbedding_finiteAdelicPointsExtension`: the extension map is a
  closed embedding.
* `TauCeti.AdelicPoints.finiteAdelicPointsExtension_finiteDiagonal`: the extension map is compatible
  with the diagonals.
-/

public section

open IsDedekindDomain Topology WithConv

namespace TauCeti.AdelicPoints

variable (R F B L H : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra F L] [Semiring H] [Bialgebra F H]
  [Algebra F (FiniteAdeleRing B L)]

/-- The points `G(𝔸_{L,f}) = WithConv (H →ₐ[F] 𝔸_{L,f})` of `G = Spec H`, a scheme over `F`, over
the finite adele ring of an extension `L` of `F`, with the convolution product and the point
topology. -/
abbrev FiniteAdelicPointsOver := WithConv (H →ₐ[F] FiniteAdeleRing B L)

variable [IsScalarTower F L (FiniteAdeleRing B L)]

/-- The diagonal `G(L) → G(𝔸_{L,f})` for a scheme `G` over `F` and an extension `L` of `F`. -/
noncomputable def finiteDiagonalOver :
    WithConv (H →ₐ[F] L) →* FiniteAdelicPointsOver F B L H :=
  AlgHom.mapValue ((Algebra.ofId L (FiniteAdeleRing B L)).restrictScalars F)

section

variable [Algebra R B] [Algebra.IsIntegral R B] [Algebra R L] [IsScalarTower R F L]
  [IsScalarTower R B L]

/-- The extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})`, which composes a point with the extension map
`𝔸_{F,f} → 𝔸_{L,f}` of finite adeles. -/
noncomputable def finiteAdelicPointsExtension :
    FiniteAdelicPoints R F H →* FiniteAdelicPointsOver F B L H :=
  AlgHom.mapValue (finiteAdeleExtensionAlgHom R F B L)

end

variable {R F B L H}

/-- The diagonal `G(L) → G(𝔸_{L,f})` is change of coefficients along `L → 𝔸_{L,f}`. -/
theorem finiteDiagonalOver_def :
    finiteDiagonalOver F B L H =
      AlgHom.mapValue ((Algebra.ofId L (FiniteAdeleRing B L)).restrictScalars F) :=
  (rfl)

/-- On coordinates, the diagonal `G(L) → G(𝔸_{L,f})` is the diagonal `L → 𝔸_{L,f}`. -/
@[simp]
theorem finiteDiagonalOver_apply_apply (g : WithConv (H →ₐ[F] L)) (h : H) :
    (finiteDiagonalOver F B L H g).ofConv h = algebraMap L (FiniteAdeleRing B L) (g.ofConv h) := by
  simp [finiteDiagonalOver]

/-- When `B` is not a field, the diagonal `G(L) → G(𝔸_{L,f})` is injective. -/
theorem finiteDiagonalOver_injective (hB : ¬IsField B) :
    Function.Injective (finiteDiagonalOver F B L H) :=
  AlgHom.mapValue_injective (FiniteAdeleRing.algebraMap_injective L hB)

variable {H' : Type*} [Semiring H'] [Bialgebra F H']

/-- The diagonal `G(L) → G(𝔸_{L,f})` is natural in `G`. -/
theorem mapDomain_finiteDiagonalOver (φ : H →ₐc[F] H') (g : WithConv (H' →ₐ[F] L)) :
    BialgHom.mapDomain φ (finiteDiagonalOver F B L H' g) =
      finiteDiagonalOver F B L H (BialgHom.mapDomain φ g) :=
  BialgHom.mapDomain_mapValue_apply φ _ g

variable [Algebra R B] [Algebra.IsIntegral R B] [Algebra R L] [IsScalarTower R F L]
  [IsScalarTower R B L]

/-- The extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})` is change of coefficients along
`𝔸_{F,f} → 𝔸_{L,f}`. -/
theorem finiteAdelicPointsExtension_def :
    finiteAdelicPointsExtension R F B L H =
      AlgHom.mapValue (finiteAdeleExtensionAlgHom R F B L) :=
  (rfl)

/-- On coordinates, the extension map of points is the extension map of finite adeles. -/
@[simp]
theorem finiteAdelicPointsExtension_apply_apply (x : FiniteAdelicPoints R F H) (h : H) :
    (finiteAdelicPointsExtension R F B L H x).ofConv h =
      finiteAdeleExtension R F B L (x.ofConv h) := by
  simp [finiteAdelicPointsExtension]

/-- The extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})` is natural in `G`. -/
theorem mapDomain_finiteAdelicPointsExtension (φ : H →ₐc[F] H') (x : FiniteAdelicPoints R F H') :
    BialgHom.mapDomain φ (finiteAdelicPointsExtension R F B L H' x) =
      finiteAdelicPointsExtension R F B L H (BialgHom.mapDomain φ x) :=
  BialgHom.mapDomain_mapValue_apply φ _ x

variable (R F B L H) in
/-- The extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})` is a closed embedding. -/
theorem isClosedEmbedding_finiteAdelicPointsExtension :
    IsClosedEmbedding (finiteAdelicPointsExtension R F B L H) :=
  AlgHom.isClosedEmbedding_mapValue <| by
    simpa using isClosedEmbedding_finiteAdeleExtension R F B L

/-- The extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})` is continuous. -/
@[continuity, fun_prop]
theorem continuous_finiteAdelicPointsExtension :
    Continuous (finiteAdelicPointsExtension R F B L H) :=
  (isClosedEmbedding_finiteAdelicPointsExtension R F B L H).continuous

/-- The two maps `G(F) → G(𝔸_{F,f}) → G(𝔸_{L,f})` and `G(F) → G(L) → G(𝔸_{L,f})` agree. -/
@[simp]
theorem finiteAdelicPointsExtension_finiteDiagonal (g : WithConv (H →ₐ[F] F)) :
    finiteAdelicPointsExtension R F B L H (finiteDiagonal R F H g) =
      finiteDiagonalOver F B L H (AlgHom.mapValue (Algebra.ofId F L) g) := by
  ext h
  simp

end TauCeti.AdelicPoints
