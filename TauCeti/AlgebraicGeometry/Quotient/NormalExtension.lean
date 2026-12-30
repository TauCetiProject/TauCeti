/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import TauCeti.AlgebraicGeometry.Quotient.Affine
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The automorphisms of a normal field extension acting on its spectrum

Let `L / K` be a normal extension of fields, finite or infinite and not necessarily separable. Two
points of `Spec L` with values in a domain and the same image in `Spec K` differ by an automorphism
of `L / K` (`TauCeti.AffineInvariantQuotient.exists_comp_specComap_eq_of_normal`). So the graphs of
the automorphisms cover `Spec L ×_K Spec L`
(`TauCeti.AffineInvariantQuotient.iUnion_range_lift_specComap`). This scheme is in general neither
a disjoint union of the graphs nor reduced.

For a finite group acting on a ring, the analogue of the first statement for the invariant quotient
is `TauCeti.AffineInvariantQuotient.exists_comp_specComap_eq`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AffineInvariantQuotient

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Two points of a normal extension `L / K` with values in a domain `Ω` that agree on `K` differ by
an automorphism of `L / K`. -/
theorem exists_comp_specComap_eq_of_normal [Normal K L] {Ω : Type u} [CommRing Ω] [IsDomain Ω]
    {x₁ x₂ : Spec (.of Ω) ⟶ Spec (.of L)}
    (h : x₁ ≫ Spec.algebraMap K L = x₂ ≫ Spec.algebraMap K L) :
    ∃ σ : Gal(L/K), x₁ ≫ specComap L Gal(L/K) σ = x₂ := by
  obtain ⟨φ₁, rfl⟩ := Spec.map_surjective x₁
  obtain ⟨φ₂, rfl⟩ := Spec.map_surjective x₂
  let j := algebraMap Ω (FractionRing Ω)
  let : Algebra L (FractionRing Ω) := (j.comp φ₁.hom).toAlgebra
  let : Algebra K (FractionRing Ω) := ((j.comp φ₁.hom).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L (FractionRing Ω) := .of_algebraMap_eq' rfl
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  let ψ : L →ₐ[K] FractionRing Ω :=
    { j.comp φ₂.hom with
      commutes' := fun a ↦ congr(j (($(Spec.map_injective h)).hom a)).symm }
  refine ⟨ψ.restrictNormal' L, ?_⟩
  rw [specComap_algEquiv, ← Spec.map_comp]
  have hψ (a : L) : ψ.restrictNormal' L a = ψ.restrictNormal L a := by
    simp [AlgHom.restrictNormal']
  -- `L` acts on `FractionRing Ω` through `j ∘ φ₁`, and `ψ` is `j ∘ φ₂`, by definition.
  have h' (a : L) : j (φ₁.hom (ψ.restrictNormal' L a)) = j (φ₂.hom a) := by
    rw [hψ]
    exact ψ.restrictNormal_commutes L a
  congr 1
  ext a
  exact IsFractionRing.injective Ω (FractionRing Ω) (h' a)

/-- For a normal extension `L / K`, the graphs of the automorphisms of `L / K` cover
`Spec L ×_K Spec L`. -/
theorem iUnion_range_lift_specComap [Normal K L] :
    ⋃ σ : Gal(L/K), Set.range (pullback.lift (f := Spec.algebraMap K L) (g := Spec.algebraMap K L)
      (𝟙 _) (specComap L Gal(L/K) σ) (by simp)) = Set.univ := by
  refine Set.eq_univ_of_forall fun s ↦ ?_
  let S := pullback (Spec.algebraMap K L) (Spec.algebraMap K L)
  let x : Spec (S.residueField s) ⟶ S := S.fromSpecResidueField s
  have h : (x ≫ pullback.fst _ _) ≫ Spec.algebraMap K L =
      (x ≫ pullback.snd _ _) ≫ Spec.algebraMap K L := by
    simp only [Category.assoc, pullback.condition]
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(L/K), (x ≫ pullback.fst _ _) ≫ specComap L Gal(L/K) σ =
      x ≫ pullback.snd _ _ :=
    exists_comp_specComap_eq_of_normal h
  have hx : (x ≫ pullback.fst _ _) ≫ pullback.lift (𝟙 (Spec (.of L)))
      (specComap L Gal(L/K) σ) (by simp) = x := by
    apply pullback.hom_ext
    · simp
    · rw [Category.assoc, pullback.lift_snd, hσ]
  obtain ⟨p, hp⟩ : s ∈ Set.range x := by
    rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff]
  exact Set.mem_iUnion.mpr ⟨σ, (x ≫ pullback.fst _ _) p,
    (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg (· p) hx).trans hp)⟩

end TauCeti.AffineInvariantQuotient
