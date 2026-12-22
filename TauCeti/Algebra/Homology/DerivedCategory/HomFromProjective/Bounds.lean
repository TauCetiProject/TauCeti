/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Cohomological bounds and maps out of K-projective complexes

Let `C` be an abelian category. A K-projective complex `P` vanishing in degrees `< a` has no
nonzero morphism in `D(C)` to an object with cohomology in degrees `< a`: such an object is
represented by a complex vanishing in degrees `≥ a`, and morphisms out of `P` are represented by
chain maps. If instead `M` has cohomology in degrees `≤ b`, a morphism `P ⟶ M` which is an
epimorphism on `Hᵇ` can be replaced by one from the single term `Pᵇ[-b]`, still an epimorphism on
`Hᵇ`; the cone of the new morphism has cohomology in degrees `< b` only
(`DerivedCategory.isLE_obj₃_of_epi`). These are the two halves of the induction which peels off the
top cohomology of an object using projective objects.

## Main results

* `DerivedCategory.leftOrthogonal_le_Q_obj`: a K-projective complex vanishing below `a` is left
  orthogonal to the objects with cohomology in degrees `< a`.
* `DerivedCategory.exists_epi_homologyFunctor_map_singleFunctor`: the replacement of a morphism
  out of a K-projective complex by a morphism out of one of its terms.
-/

public section

open CategoryTheory Limits Pretriangulated HomologicalComplex

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A K-projective complex vanishing in degrees `< a` has no nonzero morphisms in the derived
category to objects whose cohomology is concentrated in degrees `≤ b`, for `b < a`. -/
theorem leftOrthogonal_le_Q_obj (P : CochainComplex C ℤ) [P.IsKProjective] {a b : ℤ} (hab : b < a)
    [P.IsStrictlyGE a] : (TStructure.t.le b).leftOrthogonal (Q.obj P) := by
  intro M f hM
  have : M.IsLE b := ⟨hM⟩
  obtain ⟨L, _, ⟨e⟩⟩ := M.exists_iso_Q_obj_of_isLE b
  obtain ⟨φ, hφ⟩ := CochainComplex.IsKProjective.Q_map_surjective P L (f ≫ e.hom)
  have hφ₀ : φ = 0 := by
    ext i
    obtain hi | hi := lt_or_ge i a
    · exact (P.isZero_of_isStrictlyGE a i hi).eq_of_src _ _
    · exact (L.isZero_of_isStrictlyLE b i (by lia)).eq_of_tgt _ _
  rw [← cancel_mono e.hom, ← hφ, hφ₀, Functor.map_zero, zero_comp]

/-- Let `M` be an object of the derived category with cohomology in degrees `≤ b`. If a morphism
`P ⟶ M` from a K-projective complex `P` is an epimorphism on `Hᵇ`, then so is some morphism
`Pᵇ[-b] ⟶ M` from the term of `P` in degree `b`. -/
theorem exists_epi_homologyFunctor_map_singleFunctor (P : CochainComplex C ℤ) [P.IsKProjective]
    {M : DerivedCategory C} (b : ℤ) [M.IsLE b] (f : Q.obj P ⟶ M)
    [Epi ((homologyFunctor C b).map f)] :
    ∃ g : (singleFunctor C b).obj (P.X b) ⟶ M, Epi ((homologyFunctor C b).map g) := by
  obtain ⟨L, _, ⟨e⟩⟩ := M.exists_iso_Q_obj_of_isLE b
  obtain ⟨φ, hφ⟩ := CochainComplex.IsKProjective.Q_map_surjective P L (f ≫ e.hom)
  -- As `L` vanishes above `b`, the component `φᵇ` is a chain map from `Pᵇ` placed in degree `b`.
  let ψ : (single C (.up ℤ) b).obj (P.X b) ⟶ L := mkHomFromSingle (φ.f b) fun k hk ↦
    (L.isZero_of_isStrictlyLE b k (by simp at hk; lia)).eq_of_tgt _ _
  have hφe : Epi (homologyMap φ b) := by
    rw [← epi_homologyFunctor_map_Q_map_iff, hφ, Functor.map_comp]
    infer_instance
  have hψ : Epi (homologyMap ψ b) := by
    -- The cycles of `P` map to `Hᵇ(L)` through `ψ`, and this is an epimorphism.
    let k : P.cycles b ⟶ ((single C (.up ℤ) b).obj (P.X b)).cycles b :=
      liftCycles _ (P.iCycles b ≫ (singleObjXSelf (.up ℤ) b (P.X b)).inv) (b + 1) (by simp)
        (by simp)
    have hk : k ≫ cyclesMap ψ b = cyclesMap φ b := by
      rw [← cancel_mono (L.iCycles b)]
      simp [k, ψ]
    have : Epi ((k ≫ homologyπ _ b) ≫ homologyMap ψ b) := by
      rw [Category.assoc, homologyπ_naturality, reassoc_of% hk, ← homologyπ_naturality]
      infer_instance
    exact epi_of_epi (k ≫ homologyπ _ b) _
  refine ⟨(singleFunctorIsoCompQ C b).hom.app _ ≫ Q.map ψ ≫ e.inv, ?_⟩
  have := (epi_homologyFunctor_map_Q_map_iff ψ b).2 hψ
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

end DerivedCategory
