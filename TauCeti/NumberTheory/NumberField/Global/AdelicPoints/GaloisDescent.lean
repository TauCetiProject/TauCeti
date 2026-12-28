/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Galois descent for finite adelic points

Let `L / F` be an extension of number fields and let `G = Spec H` be an affine monoid or group
scheme over `F`. This file compares the finite adelic points of `G` over `F` and over `L`. The
extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})` is a closed embedding, and it is compatible with the
diagonals `G(F) → G(𝔸_{F,f})` and `G(L) → G(𝔸_{L,f})`. The automorphisms of `L / F` act on
`G(𝔸_{L,f})`. Inside `G(𝔸_{L,f})` one has

```text
G(F) = G(L) ∩ G(𝔸_{F,f}),   and   G(𝔸_{F,f}) = G(𝔸_{L,f})^Γ
```

if `L / F` is Galois with group `Γ`.

The extension map and the diagonal are defined for an extension of Dedekind domains `B / R` with
fraction fields `L / F`. The points of `G` in the finite adeles of `L` need an `F`-algebra structure
on `FiniteAdeleRing B L`. It is an instance argument here, and `IsScalarTower F L _` says that it is
the one that comes from the `L`-algebra structure.

## Main definitions

* `TauCeti.AdelicPoints.FiniteAdelicPointsOver`: the points `G(𝔸_{L,f})` of a scheme `G` over `F`.
* `TauCeti.AdelicPoints.finiteAdelicPointsExtension`: the extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})`.
* `TauCeti.AdelicPoints.finiteDiagonalOver`: the diagonal `G(L) → G(𝔸_{L,f})`.
* `TauCeti.AdelicPoints.finiteAdelicPointsGaloisAction`: the action of the automorphisms of `L / F`
  on `G(𝔸_{L,f})`.

## Main results

* `TauCeti.AdelicPoints.isClosedEmbedding_finiteAdelicPointsExtension`: the extension map is a
  closed embedding.
* `TauCeti.AdelicPoints.finiteAdelicPointsExtension_finiteDiagonal`: the extension map is compatible
  with the diagonals.
* `TauCeti.AdelicPoints.finiteAdelicPointsGaloisAction_finiteAdelicPointsExtension`: the
  automorphisms of `L / F` fix the points that come from `G(𝔸_{F,f})`.
* `TauCeti.AdelicPoints.mem_mrange_finiteAdelicPointsExtension_iff`: for `L / F` Galois, a point of
  `G(𝔸_{L,f})` comes from `G(𝔸_{F,f})` if and only if it is fixed by the Galois group.
* `TauCeti.AdelicPoints.mrange_finiteDiagonal_eq_comap`: a point of `G(𝔸_{F,f})` is rational if and
  only if it is rational over `L`.
-/

public section

open IsDedekindDomain NumberField Topology WithConv
open TauCeti.GlobalNumberFields TauCeti.PointTopology

namespace TauCeti.AdelicPoints

section Extension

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

/-- The two maps `G(F) → G(𝔸_{F,f}) → G(𝔸_{L,f})` and `G(F) → G(L) → G(𝔸_{L,f})` agree. -/
theorem finiteAdelicPointsExtension_finiteDiagonal (g : WithConv (H →ₐ[F] F)) :
    finiteAdelicPointsExtension R F B L H (finiteDiagonal R F H g) =
      finiteDiagonalOver F B L H (AlgHom.mapValue (Algebra.ofId F L) g) := by
  ext h
  simp

end Extension

section Galois

variable (F L H : Type*) [Field F] [Field L] [NumberField L] [Algebra F L] [Semiring H]
  [Bialgebra F H] [Algebra F (FiniteAdeleRing (𝓞 L) L)]
  [IsScalarTower F L (FiniteAdeleRing (𝓞 L) L)]

/-- The action of the automorphisms of `L / F` on `G(𝔸_{L,f})`, for a scheme `G` over `F`. It
composes a point with the action on the finite adeles of `L`. -/
noncomputable def finiteAdelicPointsGaloisAction :
    (L ≃ₐ[F] L) →* MulAut (FiniteAdelicPointsOver F (𝓞 L) L H) where
  toFun s := (AlgEquiv.ofCommutes (finiteAdeleGaloisAction F L s) fun x ↦ by
    rw [IsScalarTower.algebraMap_apply F L, finiteAdeleGaloisAction_algebraMap,
      AlgEquiv.commutes]).mapValueMulEquiv
  map_one' := by ext x h; simp
  map_mul' s t := by ext x h; simp

variable {F L H}

/-- On coordinates, the Galois action on points is the Galois action on finite adeles. -/
@[simp]
theorem finiteAdelicPointsGaloisAction_apply_apply (s : L ≃ₐ[F] L)
    (x : FiniteAdelicPointsOver F (𝓞 L) L H) (h : H) :
    (finiteAdelicPointsGaloisAction F L H s x).ofConv h =
      finiteAdeleGaloisAction F L s (x.ofConv h) := by
  simp [finiteAdelicPointsGaloisAction]

/-- Every automorphism of `L / F` acts continuously on `G(𝔸_{L,f})`. -/
theorem continuous_finiteAdelicPointsGaloisAction (s : L ≃ₐ[F] L) :
    Continuous (finiteAdelicPointsGaloisAction F L H s) :=
  continuous_withConv_iff.2 fun h ↦ by
    simp only [finiteAdelicPointsGaloisAction_apply_apply, finiteAdeleGaloisAction_apply]
    exact (continuous_finiteAdeleEquiv L L _).comp (continuous_eval_ofConv h)

/-- The Galois action on `G(𝔸_{L,f})` is natural in `G`. -/
theorem mapDomain_finiteAdelicPointsGaloisAction {H' : Type*} [Semiring H'] [Bialgebra F H']
    (φ : H →ₐc[F] H') (s : L ≃ₐ[F] L) (x : FiniteAdelicPointsOver F (𝓞 L) L H') :
    BialgHom.mapDomain φ (finiteAdelicPointsGaloisAction F L H' s x) =
      finiteAdelicPointsGaloisAction F L H s (BialgHom.mapDomain φ x) := by
  ext h
  simp

/-- The diagonal `G(L) → G(𝔸_{L,f})` is Galois equivariant. -/
theorem finiteAdelicPointsGaloisAction_finiteDiagonalOver (s : L ≃ₐ[F] L)
    (g : WithConv (H →ₐ[F] L)) :
    finiteAdelicPointsGaloisAction F L H s (finiteDiagonalOver F (𝓞 L) L H g) =
      finiteDiagonalOver F (𝓞 L) L H (AlgHom.mapValue (s : L →ₐ[F] L) g) := by
  ext h
  simp

variable [NumberField F]

/-- Every automorphism of `L / F` fixes the points of `G(𝔸_{L,f})` that come from `G(𝔸_{F,f})`. The
extension `L / F` need not be Galois. -/
@[simp]
theorem finiteAdelicPointsGaloisAction_finiteAdelicPointsExtension (s : L ≃ₐ[F] L)
    (x : FiniteAdelicPoints (𝓞 F) F H) :
    finiteAdelicPointsGaloisAction F L H s (finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H x) =
      finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H x := by
  ext h
  simp [finiteAdeleGaloisAction_finiteAdeleExtension]

/-- A point of `G(𝔸_{F,f})` is rational if and only if it is rational over `L`. The extension
`L / F` need not be Galois. -/
theorem mrange_finiteDiagonal_eq_comap :
    MonoidHom.mrange (finiteDiagonal (𝓞 F) F H) =
      (MonoidHom.mrange (finiteDiagonalOver F (𝓞 L) L H)).comap
        (finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H) := by
  refine le_antisymm ?_ fun y ⟨z, hz⟩ ↦ ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, (finiteAdelicPointsExtension_finiteDiagonal g).symm⟩
  obtain ⟨g, rfl⟩ := (AlgHom.mem_mrange_mapValue_iff (φ := Algebra.ofId F L)
    (algebraMap F L).injective).2 fun h ↦
      (mem_range_algebraMap_iff_exists_finiteAdeleExtension_eq F L).2
        ⟨y.ofConv h, by simpa using (DFunLike.congr_fun (congrArg ofConv hz) h).symm⟩
  exact ⟨g, (isClosedEmbedding_finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H).injective
    ((finiteAdelicPointsExtension_finiteDiagonal g).trans hz)⟩

variable [IsGalois F L]

/-- **Galois descent for finite adelic points.** For a Galois extension `L / F`, a point of
`G(𝔸_{L,f})` comes from `G(𝔸_{F,f})` if and only if it is fixed by the Galois group. -/
theorem mem_mrange_finiteAdelicPointsExtension_iff {x : FiniteAdelicPointsOver F (𝓞 L) L H} :
    x ∈ MonoidHom.mrange (finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H) ↔
      ∀ s, finiteAdelicPointsGaloisAction F L H s x = x := by
  rw [finiteAdelicPointsExtension_def, AlgHom.mem_mrange_mapValue_iff <| by
    simpa using finiteAdeleExtension_injective (𝓞 F) F (𝓞 L) L]
  simp only [AlgHom.mem_range, coe_finiteAdeleExtensionAlgHom, ← RingHom.mem_range,
    mem_range_finiteAdeleExtension_iff]
  rw [forall_comm]
  refine forall_congr' fun s ↦ ?_
  rw [← WithConv.ofConv_injective.eq_iff, AlgHom.ext_iff]
  simp only [finiteAdelicPointsGaloisAction_apply_apply]

end Galois

end TauCeti.AdelicPoints
