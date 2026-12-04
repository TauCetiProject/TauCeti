/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over

/-!
# The standard integral model of a split torus

For a commutative ring `O` with an algebra map to a commutative ring `K`, the split torus
`𝔾_m^n` over `O`, with coordinate algebra `O[ℤⁿ]`, is a smooth affine `O`-model of `𝔾_m^n` over
`K` (`TauCeti.IntegralModel.SmoothModel.splitTorus`). When `O` is local and `K` is a field the
model is reductive, so its integral points satisfy `TauCeti.IntegralModel.IsHyperspecialSubgroup`.
Its integral points are the points of `𝔾_m^n` over `K` whose coordinates are units of `O`: when
`O → K` is injective they form the group `(Oˣ)ⁿ`.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.splitTorus`: the standard model of `𝔾_m^n`.
* `TauCeti.IntegralModel.SmoothModel.isReductive_splitTorus`: it is reductive over a local ring
  with a field `K`.
* `TauCeti.IntegralModel.SmoothModel.isHyperspecialSubgroup_splitTorus`: its integral points
  satisfy `IsHyperspecialSubgroup`.
* `TauCeti.IntegralModel.mem_integralPoints_monoidAlgebra_iff`: an integral point of the group
  algebra `O[G]` of a commutative group is a point whose character takes values in `Oˣ`.
* `TauCeti.IntegralModel.SmoothModel.mem_integralPoints_splitTorus_iff`: a point of `𝔾_m^n` over
  `K` is integral for the standard model exactly when its coordinates come from `Oˣ`.
* `TauCeti.IntegralModel.SmoothModel.integralPointsSplitTorusEquiv`: when `O → K` is injective,
  the integral points of the standard model are `(Oˣ)ⁿ`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.IntegralModel

section MonoidAlgebra

variable {O K : Type*} [CommRing O] [CommRing K] [Algebra O K] {G : Type*} [CommGroup G]

/-- The character of the base change of an `O`-point of `O[G]` is the character of that point
followed by `Oˣ → Kˣ`. -/
theorem baseChangePointsMulEquiv_pointsBaseChange (f : WithConv (MonoidAlgebra O G →ₐ[O] O)) :
    DiagonalizableGroup.baseChangePointsMulEquiv
        (AlgHom.pointsBaseChange (k := O) (A := MonoidAlgebra O G) K f) =
      (Units.map (algebraMap O K : O →* K)).comp (DiagonalizableGroup.pointsMulEquiv f) := by
  ext g
  simp [DiagonalizableGroup.pointsMulEquiv_apply]

/-- **Integral points of a diagonalizable group.** A point of `K ⊗[O] O[G]` over `K` is integral
exactly when its character `G →* Kˣ` factors through `Oˣ → Kˣ`. -/
theorem mem_integralPoints_monoidAlgebra_iff (φ : WithConv (K ⊗[O] MonoidAlgebra O G →ₐ[K] K)) :
    φ ∈ integralPoints O K (MonoidAlgebra O G) ↔
      ∃ χ : G →* Oˣ, (Units.map (algebraMap O K : O →* K)).comp χ =
        DiagonalizableGroup.baseChangePointsMulEquiv φ := by
  rw [mem_integralPoints_iff_exists]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, (baseChangePointsMulEquiv_pointsBaseChange f).symm⟩
  · rintro ⟨χ, hχ⟩
    refine ⟨DiagonalizableGroup.pointsMulEquiv.symm χ,
      DiagonalizableGroup.baseChangePointsMulEquiv.injective ?_⟩
    rw [baseChangePointsMulEquiv_pointsBaseChange, MulEquiv.apply_symm_apply, hχ]

end MonoidAlgebra

namespace SmoothModel

universe u

section CommRing

variable (O K : Type u) [CommRing O] [CommRing K] [Algebra O K]

/-- The standard smooth model `𝔾_{m,O}^n` of `𝔾_{m,K}^n`, with coordinate algebra `O[ℤⁿ]` and
generic fiber identified by `K ⊗[O] O[ℤⁿ] ≅ K[ℤⁿ]`. -/
noncomputable def splitTorus (n : ℕ) :
    SmoothModel O K
      (DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (ULift.{u} (Fin n)))) where
  coord := DiagonalizableGroup.coordinateRing O (SplitTorus.characterGroup (ULift.{u} (Fin n)))
  smooth := SplitTorus.algebraSmooth_coordinateRing O _
  genericFiberIso := DiagonalizableGroup.baseChangeCoordinateRingIso O K _

/-- The coordinate algebra of the standard model is the coordinate algebra of `𝔾_m^n` over
`O`. -/
@[simp]
theorem splitTorus_coord (n : ℕ) :
    (splitTorus O K n).coord =
      DiagonalizableGroup.coordinateRing O (SplitTorus.characterGroup (ULift.{u} (Fin n))) :=
  (rfl)

/-- The generic fiber isomorphism of the standard model is the base change isomorphism of the
group algebra, transported along `splitTorus_coord`. -/
@[simp]
theorem splitTorus_genericFiberIso (n : ℕ) :
    (splitTorus O K n).genericFiberIso =
      eqToIso (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := K))
        (splitTorus_coord O K n)) ≪≫
        DiagonalizableGroup.baseChangeCoordinateRingIso O K _ := by
  -- `splitTorus_coord` holds by `rfl`, so the transport `eqToHom` is the identity.
  ext1
  exact (Category.id_comp _).symm

end CommRing

section LocalRing

variable (O K : Type u) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]

/-- **The standard model `𝔾_{m,O}^n` is a reductive model of `𝔾_{m,K}^n`.** -/
theorem isReductive_splitTorus (n : ℕ) : (splitTorus O K n).IsReductive :=
  isReductive_of_reductiveCommHopfAlgPropertyOver
    (SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing O n)

/-- The two selected base changes of the standard model of `𝔾_m^n` are geometrically connected. -/
theorem hasConnectedFibers_splitTorus (n : ℕ) : (splitTorus O K n).HasConnectedFibers :=
  (isReductive_splitTorus O K n).hasConnectedFibers

/-- The integral points of the standard model `𝔾_{m,O}^n` satisfy `IsHyperspecialSubgroup O`. -/
theorem isHyperspecialSubgroup_splitTorus (n : ℕ) :
    IsHyperspecialSubgroup O (splitTorus O K n).integralPoints :=
  (isReductive_splitTorus O K n).isHyperspecialSubgroup

end LocalRing

section Points

variable {O K : Type u} [CommRing O] [CommRing K] [Algebra O K] {n : ℕ}

/-- **The integral points of `𝔾_{m,O}^n` are `(Oˣ)ⁿ`.** A `K`-point `g` of `𝔾_m^n` is integral for
the standard model exactly when each of its coordinates `SplitTorus.pointsMulEquiv g i ∈ Kˣ` is
the image of a unit of `O`. -/
theorem mem_integralPoints_splitTorus_iff
    (g : WithConv (DiagonalizableGroup.coordinateRing K
      (SplitTorus.characterGroup (ULift.{u} (Fin n))) →ₐ[K] K)) :
    g ∈ (splitTorus O K n).integralPoints ↔
      ∀ i, SplitTorus.pointsMulEquiv g i ∈ (Units.map (algebraMap O K : O →* K)).range := by
  rw [mem_integralPoints_iff_mapDomain]
  refine (mem_integralPoints_monoidAlgebra_iff _).trans ?_
  have key : DiagonalizableGroup.baseChangePointsMulEquiv
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom
        (splitTorus O K n).genericFiberIso.hom) g) = DiagonalizableGroup.pointsMulEquiv g :=
    DiagonalizableGroup.baseChangePointsMulEquiv_mapDomain_scalarTensorBialgEquiv g
  rw [key, SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv]
  constructor
  · rintro ⟨χ, hχ⟩ i
    exact ⟨freeAbelianCharEquiv χ i, by rw [← hχ, freeAbelianCharEquiv_comp]⟩
  · intro h
    choose u hu using h
    refine ⟨freeAbelianCharEquiv.symm u, freeAbelianCharEquiv.injective (funext fun i ↦ ?_)⟩
    rw [freeAbelianCharEquiv_comp, MulEquiv.apply_symm_apply, hu]

variable (O K n)

/-- The `K`-points of `𝔾_m^n` with coordinates in `Oˣ`, as a homomorphism from `(Oˣ)ⁿ` into the
integral points of the standard model. -/
noncomputable def unitsToIntegralPointsSplitTorus :
    (ULift.{u} (Fin n) → Oˣ) →* (splitTorus O K n).integralPoints :=
  ((SplitTorus.pointsMulEquiv (R := K) (A := K) (σ := ULift.{u} (Fin n))).symm.toMonoidHom.comp
      (MonoidHom.compLeft (Units.map (algebraMap O K : O →* K)) _)).codRestrict _
    fun u ↦ (mem_integralPoints_splitTorus_iff _).2 fun i ↦ ⟨u i, by
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        MulEquiv.apply_symm_apply, MonoidHom.compLeft_apply]⟩

/-- The coordinates of `unitsToIntegralPointsSplitTorus O K n u` are the images of `u` in `Kˣ`. -/
@[simp]
theorem pointsMulEquiv_unitsToIntegralPointsSplitTorus (u : ULift.{u} (Fin n) → Oˣ)
    (i : ULift.{u} (Fin n)) :
    SplitTorus.pointsMulEquiv (unitsToIntegralPointsSplitTorus O K n u).val i =
      Units.map (algebraMap O K : O →* K) (u i) := by
  change SplitTorus.pointsMulEquiv ((SplitTorus.pointsMulEquiv (R := K) (A := K)
    (σ := ULift.{u} (Fin n))).symm _) i = _
  rw [MulEquiv.apply_symm_apply]
  rfl

variable [FaithfulSMul O K]

/-- When `O → K` is injective, `(Oˣ)ⁿ` maps isomorphically onto the integral points of the
standard model of `𝔾_m^n`. -/
theorem bijective_unitsToIntegralPointsSplitTorus :
    Function.Bijective (unitsToIntegralPointsSplitTorus O K n) := by
  have hinj : Function.Injective (Units.map (algebraMap O K : O →* K)) :=
    Units.map_injective (FaithfulSMul.algebraMap_injective O K)
  refine ⟨fun u v huv ↦ funext fun i ↦ hinj ?_, fun g ↦ ?_⟩
  · have := congrArg (fun g ↦ SplitTorus.pointsMulEquiv g.val i) huv
    rwa [pointsMulEquiv_unitsToIntegralPointsSplitTorus,
      pointsMulEquiv_unitsToIntegralPointsSplitTorus] at this
  · choose u hu using (mem_integralPoints_splitTorus_iff g.val).1 g.property
    refine ⟨u, Subtype.ext (SplitTorus.pointsMulEquiv.injective (funext fun i ↦ ?_))⟩
    rw [pointsMulEquiv_unitsToIntegralPointsSplitTorus, hu]

/-- **The integral points of `𝔾_{m,O}^n` are `(Oˣ)ⁿ`**, when `O → K` is injective: the
coordinates of an integral point are units of `O`. -/
noncomputable def integralPointsSplitTorusEquiv :
    (splitTorus O K n).integralPoints ≃* (ULift.{u} (Fin n) → Oˣ) :=
  (MulEquiv.ofBijective _ (bijective_unitsToIntegralPointsSplitTorus O K n)).symm

/-- The `i`-th coordinate of an integral point of `𝔾_{m,O}^n`, mapped to `Kˣ`, is its `i`-th
coordinate as a point of `𝔾_m^n` over `K`. -/
@[simp]
theorem units_map_integralPointsSplitTorusEquiv_apply (g : (splitTorus O K n).integralPoints)
    (i : ULift.{u} (Fin n)) :
    Units.map (algebraMap O K : O →* K) (integralPointsSplitTorusEquiv O K n g i) =
      SplitTorus.pointsMulEquiv g.val i := by
  have h := (MulEquiv.ofBijective _
    (bijective_unitsToIntegralPointsSplitTorus O K n)).apply_symm_apply g
  rw [MulEquiv.ofBijective_apply] at h
  rw [← pointsMulEquiv_unitsToIntegralPointsSplitTorus]
  exact congrArg (fun x : (splitTorus O K n).integralPoints ↦ SplitTorus.pointsMulEquiv x.val i) h

end Points

end SmoothModel

end TauCeti.IntegralModel
