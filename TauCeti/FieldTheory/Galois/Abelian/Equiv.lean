/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
import TauCeti.Algebra.Algebra.Equiv

/-!
# Transporting abelian Galois extensions along ring equivalences

Mathlib's `IsGalois.of_equiv_equiv` transports the Galois property along a commuting square of
ring equivalences `(f : K ≃+* K', g : L ≃+* L')`. Conjugation by `(f, g)` also identifies the
automorphism groups `Gal(L/K)` and `Gal(L'/K')` as groups (`RingEquiv.algAutCongr`), so
commutativity of the Galois group transports across the same square.

## Main results

* `IsAbelianGalois.of_equiv_equiv`: if `L/K` is abelian Galois, then so is `L'/K'` along any
  compatible pair of ring equivalences.
* `IsAbelianGalois.iff_of_equiv_equiv`: equivalence of `IsAbelianGalois` across a commuting square
  of ring equivalences.
* `RingEquiv.mapIntermediateField` and `RingEquiv.mapIntermediateFieldEquiv`: transporting an
  intermediate field `F` of `Ω/K` along compatible ring equivalences `(σ : K ≃+* K', ρ : Ω ≃+* Ω')`,
  preserving `IsAbelianGalois` (`RingEquiv.isAbelianGalois_mapIntermediateField`) and
  `FiniteDimensional` (`RingEquiv.finiteDimensional_mapIntermediateField`).
-/

public section

namespace IsAbelianGalois

variable {K L K' L' : Type*} [Field K] [Field L] [Algebra K L]
  [Field K'] [Field L'] [Algebra K' L']

/-- **Abelian Galois extensions transport along compatible ring equivalences.** Given ring
isomorphisms `f : K ≃+* K'` and `g : L ≃+* L'` commuting with `algebraMap`, if `L/K` is abelian
Galois then so is `L'/K'`. -/
theorem of_equiv_equiv [IsAbelianGalois K L] (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp (f : K →+* K') = (g : L →+* L').comp (algebraMap K L)) :
    IsAbelianGalois K' L' :=
  have := IsGalois.of_equiv_equiv (f := f) (g := g) hcomp
  have := (RingEquiv.algAutCongr f g fun c ↦ (RingHom.congr_fun hcomp c).symm)
    |>.surjective.isMulCommutative
  {}

/-- **Abelian Galoisness is invariant under compatible ring equivalences.** -/
theorem iff_of_equiv_equiv (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp (f : K →+* K') = (g : L →+* L').comp (algebraMap K L)) :
    IsAbelianGalois K L ↔ IsAbelianGalois K' L' :=
  ⟨fun _ ↦ of_equiv_equiv f g hcomp,
    fun _ ↦ of_equiv_equiv f.symm g.symm <| RingHom.ext fun x ↦
      g.eq_symm_apply.mpr <| by simpa using (RingHom.congr_fun hcomp (f.symm x)).symm⟩

end IsAbelianGalois

namespace RingEquiv

variable {K K' Ω Ω' : Type*} [Field K] [Field K'] [Field Ω] [Field Ω']
  [Algebra K Ω] [Algebra K' Ω']

/-- **Transport of an intermediate field along compatible ring equivalences.** Given ring
isomorphisms `σ : K ≃+* K'` and `ρ : Ω ≃+* Ω'` commuting with `algebraMap`, the image of an
intermediate field `F` of `Ω/K` under `ρ` is an intermediate field of `Ω'/K'`. -/
def mapIntermediateField (σ : K ≃+* K') (ρ : Ω ≃+* Ω')
    (hρ : ∀ c : K, ρ (algebraMap K Ω c) = algebraMap K' Ω' (σ c))
    (F : IntermediateField K Ω) : IntermediateField K' Ω' :=
  { F.toSubfield.map (ρ : Ω →+* Ω') with
    algebraMap_mem' := fun c ↦
      ⟨algebraMap K Ω (σ.symm c), F.algebraMap_mem _, by
        rw [RingHom.coe_coe, hρ, σ.apply_symm_apply]⟩ }

/-- Membership in `RingEquiv.mapIntermediateField`. -/
@[simp]
theorem mem_mapIntermediateField (σ : K ≃+* K') (ρ : Ω ≃+* Ω')
    (hρ : ∀ c : K, ρ (algebraMap K Ω c) = algebraMap K' Ω' (σ c))
    (F : IntermediateField K Ω) {x : Ω'} :
    x ∈ σ.mapIntermediateField ρ hρ F ↔ ∃ y ∈ F, ρ y = x :=
  Iff.rfl

/-- The ring equivalence `F ≃+* σ.mapIntermediateField ρ hρ F` obtained by restricting `ρ`. -/
def mapIntermediateFieldEquiv (σ : K ≃+* K') (ρ : Ω ≃+* Ω')
    (hρ : ∀ c : K, ρ (algebraMap K Ω c) = algebraMap K' Ω' (σ c))
    (F : IntermediateField K Ω) : F ≃+* σ.mapIntermediateField ρ hρ F :=
  ρ.restrict F (σ.mapIntermediateField ρ hρ F) fun y ↦
    ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨_, hz, hzy⟩ ↦ ρ.injective hzy ▸ hz⟩

/-- Evaluating `RingEquiv.mapIntermediateFieldEquiv` agrees with `ρ` on the ambient field. -/
@[simp]
theorem coe_mapIntermediateFieldEquiv (σ : K ≃+* K') (ρ : Ω ≃+* Ω')
    (hρ : ∀ c : K, ρ (algebraMap K Ω c) = algebraMap K' Ω' (σ c))
    (F : IntermediateField K Ω) (x : F) :
    (σ.mapIntermediateFieldEquiv ρ hρ F x : Ω') = ρ x :=
  (rfl)

/-- Evaluating the inverse of `RingEquiv.mapIntermediateFieldEquiv` agrees with `ρ.symm` on the
ambient field. -/
@[simp]
theorem coe_mapIntermediateFieldEquiv_symm (σ : K ≃+* K') (ρ : Ω ≃+* Ω')
    (hρ : ∀ c : K, ρ (algebraMap K Ω c) = algebraMap K' Ω' (σ c))
    (F : IntermediateField K Ω) (x : σ.mapIntermediateField ρ hρ F) :
    ((σ.mapIntermediateFieldEquiv ρ hρ F).symm x : Ω) = ρ.symm x :=
  ρ.injective <|
    (coe_mapIntermediateFieldEquiv σ ρ hρ F _).symm.trans <|
      (congrArg Subtype.val ((σ.mapIntermediateFieldEquiv ρ hρ F).apply_symm_apply x)).trans
        (ρ.apply_symm_apply x.val).symm

/-- `RingEquiv.mapIntermediateFieldEquiv` intertwines `algebraMap` with `σ`. -/
theorem mapIntermediateFieldEquiv_algebraMap (σ : K ≃+* K') (ρ : Ω ≃+* Ω')
    (hρ : ∀ c : K, ρ (algebraMap K Ω c) = algebraMap K' Ω' (σ c))
    (F : IntermediateField K Ω) (c : K) :
    σ.mapIntermediateFieldEquiv ρ hρ F (algebraMap K F c) =
      algebraMap K' (σ.mapIntermediateField ρ hρ F) (σ c) :=
  Subtype.ext (hρ c)

/-- Transporting an abelian Galois intermediate field along compatible ring equivalences yields an
abelian Galois intermediate field. -/
theorem isAbelianGalois_mapIntermediateField (σ : K ≃+* K') (ρ : Ω ≃+* Ω')
    (hρ : ∀ c : K, ρ (algebraMap K Ω c) = algebraMap K' Ω' (σ c))
    (F : IntermediateField K Ω) [IsAbelianGalois K F] :
    IsAbelianGalois K' (σ.mapIntermediateField ρ hρ F) :=
  IsAbelianGalois.of_equiv_equiv σ (σ.mapIntermediateFieldEquiv ρ hρ F) <|
    RingHom.ext fun c ↦ (σ.mapIntermediateFieldEquiv_algebraMap ρ hρ F c).symm

/-- Transporting a finite-dimensional intermediate field along compatible ring equivalences yields
a finite-dimensional intermediate field. -/
theorem finiteDimensional_mapIntermediateField (σ : K ≃+* K') (ρ : Ω ≃+* Ω')
    (hρ : ∀ c : K, ρ (algebraMap K Ω c) = algebraMap K' Ω' (σ c))
    (F : IntermediateField K Ω) [FiniteDimensional K F] :
    FiniteDimensional K' (σ.mapIntermediateField ρ hρ F) := by
  have : RingHomSurjective (σ : K →+* K') := ⟨σ.surjective⟩
  let e := σ.mapIntermediateFieldEquiv ρ hρ F
  let f : F →ₛₗ[(σ : K →+* K')] σ.mapIntermediateField ρ hρ F :=
    { e.toAddMonoidHom with
      map_smul' := fun c x ↦ by
        simp [Algebra.smul_def, e, mapIntermediateFieldEquiv_algebraMap] }
  exact Module.Finite.of_surjective f e.surjective

end RingEquiv

end
