/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Extension
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent

/-!
# Galois descent for finite adelic points

Let `L / F` be an extension of number fields and let `G = Spec H` be an affine monoid or group
scheme over `F`. The automorphisms of `L / F` act on `G(𝔸_{L,f})`. This file describes the images of
the diagonals and of the extension map `G(𝔸_{F,f}) → G(𝔸_{L,f})` of
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Extension`. Inside `G(𝔸_{L,f})` one has

```text
G(F) = G(L) ∩ G(𝔸_{F,f}),   and   G(𝔸_{F,f}) = G(𝔸_{L,f})^Γ
```

if `L / F` is Galois with group `Γ`.

## Main definitions

* `TauCeti.AdelicPoints.finiteAdelicPointsGaloisAction`: the action of the automorphisms of `L / F`
  on `G(𝔸_{L,f})`.

## Main results

* `TauCeti.AdelicPoints.finiteAdelicPointsGaloisAction_finiteAdelicPointsExtension`: the
  automorphisms of `L / F` fix the points that come from `G(𝔸_{F,f})`.
* `TauCeti.AdelicPoints.mem_mrange_finiteAdelicPointsExtension_iff`: for `L / F` Galois, a point of
  `G(𝔸_{L,f})` comes from `G(𝔸_{F,f})` if and only if it is fixed by the Galois group.
* `TauCeti.AdelicPoints.mrange_finiteDiagonal_eq_comap`: a point of `G(𝔸_{F,f})` is rational if and
  only if it is rational over `L`. `TauCeti.AdelicPoints.range_finiteDiagonal_eq_comap` is the form
  for subgroups, if `G` is a group scheme.
-/

public section

open IsDedekindDomain NumberField WithConv
open TauCeti.GlobalNumberFields

namespace TauCeti.AdelicPoints

variable (F L H : Type*) [Field F] [Field L] [NumberField L] [Algebra F L] [Semiring H]
  [Bialgebra F H] [Algebra F (FiniteAdeleRing (𝓞 L) L)]
  [IsScalarTower F L (FiniteAdeleRing (𝓞 L) L)]

/-- The action of the automorphisms of `L / F` on `G(𝔸_{L,f})`, for a scheme `G` over `F`. It
composes a point with the action on the finite adeles of `L`. -/
noncomputable def finiteAdelicPointsGaloisAction :
    (L ≃ₐ[F] L) →* MulAut (FiniteAdelicPointsOver F (𝓞 L) L H) where
  toFun s := (finiteAdeleGaloisActionAlgEquiv F L s).mapValueMulEquiv
  map_one' := by ext x h; simp
  map_mul' s t := by ext x h; simp

variable {F L H}

/-- The Galois action on `G(𝔸_{L,f})` is change of coefficients along the Galois action on
`𝔸_{L,f}`. -/
theorem finiteAdelicPointsGaloisAction_apply (s : L ≃ₐ[F] L)
    (x : FiniteAdelicPointsOver F (𝓞 L) L H) :
    finiteAdelicPointsGaloisAction F L H s x =
      AlgHom.mapValue (finiteAdeleGaloisActionAlgEquiv F L s :
        FiniteAdeleRing (𝓞 L) L →ₐ[F] FiniteAdeleRing (𝓞 L) L) x :=
  AlgEquiv.mapValueMulEquiv_apply _ x

/-- On coordinates, the Galois action on points is the Galois action on finite adeles. -/
@[simp]
theorem finiteAdelicPointsGaloisAction_apply_apply (s : L ≃ₐ[F] L)
    (x : FiniteAdelicPointsOver F (𝓞 L) L H) (h : H) :
    (finiteAdelicPointsGaloisAction F L H s x).ofConv h =
      finiteAdeleGaloisAction F L s (x.ofConv h) := by
  simp [finiteAdelicPointsGaloisAction]

/-- Every automorphism of `L / F` acts continuously on `G(𝔸_{L,f})`. -/
@[continuity, fun_prop]
theorem continuous_finiteAdelicPointsGaloisAction (s : L ≃ₐ[F] L) :
    Continuous (finiteAdelicPointsGaloisAction F L H s) := by
  rw [funext (finiteAdelicPointsGaloisAction_apply s)]
  exact AlgHom.continuous_mapValue <| by
    simpa [funext (finiteAdeleGaloisAction_apply F L s)] using
      continuous_finiteAdeleEquiv L L s.toRingEquiv

/-- The Galois action on `G(𝔸_{L,f})` is natural in `G`. -/
theorem mapDomain_finiteAdelicPointsGaloisAction {H' : Type*} [Semiring H'] [Bialgebra F H']
    (φ : H →ₐc[F] H') (s : L ≃ₐ[F] L) (x : FiniteAdelicPointsOver F (𝓞 L) L H') :
    BialgHom.mapDomain φ (finiteAdelicPointsGaloisAction F L H' s x) =
      finiteAdelicPointsGaloisAction F L H s (BialgHom.mapDomain φ x) := by
  simp only [finiteAdelicPointsGaloisAction_apply, BialgHom.mapDomain_mapValue_apply]

/-- The diagonal `G(L) → G(𝔸_{L,f})` is Galois equivariant. -/
@[simp]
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

/-- For a group scheme, a point of `G(𝔸_{F,f})` is rational if and only if it is rational over `L`:
the form of `mrange_finiteDiagonal_eq_comap` for subgroups. -/
theorem range_finiteDiagonal_eq_comap {H : Type*} [Semiring H] [HopfAlgebra F H] :
    (finiteDiagonal (𝓞 F) F H).range =
      (finiteDiagonalOver F (𝓞 L) L H).range.comap
        (finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H) := by
  ext x
  simpa only [MonoidHom.mem_range, Subgroup.mem_comap, MonoidHom.mem_mrange,
    Submonoid.mem_comap] using SetLike.ext_iff.1 (mrange_finiteDiagonal_eq_comap (L := L)) x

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

end TauCeti.AdelicPoints
