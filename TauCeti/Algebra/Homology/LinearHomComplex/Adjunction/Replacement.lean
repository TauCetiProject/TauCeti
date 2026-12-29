/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Adjunction
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
import TauCeti.Algebra.Homology.LinearHomComplex.KInjective

/-!
# Adjunction on Hom complexes with K-injective replacement

The termwise Hom-complex adjunction compares the Hom complex out of a
K-injective replacement of `F(K)` with the Hom complex from `K` to `G(I)`.
The comparison is a quasi-isomorphism when `I` is K-injective. When the
left adjoint is exact, the termwise right adjoint preserves
K-injectivity, so both complexes compute the derived Hom complexes.
-/

public noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex TauCeti

namespace CategoryTheory.Adjunction

universe u₁ u₂ v w

variable {C : Type u₁} {D : Type u₂} [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Abelian D] [IsGrothendieckAbelian.{w} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)

local notation "Fℤ" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "Gℤ" => Functor.mapHomologicalComplex G (ComplexShape.up ℤ)

/-- On Hom complexes, the derived adjunction is precomposition with the replacement
of the left image followed by transposition along the original adjunction. -/
def linearHomComplexReplacementMap (K : CochainComplex C ℤ) (I : CochainComplex D ℤ) :
    linearHomComplex ℤ ((injectiveReplacement D).obj ((Fℤ).obj K)) I ⟶
      linearHomComplex ℤ K ((Gℤ).obj I) :=
  linearHomComplexPrecomp ℤ ((ιInjectiveReplacement D).app ((Fℤ).obj K)) I ≫
    (adj.linearHomComplexIso K I).hom

/-- The Hom-complex comparison of the derived adjunction transposes each component after
precomposing it with the corresponding component of the replacement of the left image. -/
@[simp]
theorem linearHomComplexReplacementMap_f_v (K : CochainComplex C ℤ) (I : CochainComplex D ℤ)
    {n : ℤ} (z : Cochain ((injectiveReplacement D).obj ((Fℤ).obj K)) I n)
    (p q : ℤ) (hpq : p + n = q) :
    (dsimp% only [linearHomComplex_X]
      (((adj.linearHomComplexReplacementMap K I).f n).hom z).v p q hpq) =
      adj.homEquiv (K.X p) (I.X q)
        ((((ιInjectiveReplacement D).app ((Fℤ).obj K)).f p) ≫ z.v p q hpq) := by
  simp only [linearHomComplexReplacementMap, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [Adjunction.linearHomComplexIso_hom_f_v, linearHomComplexPrecomp_f_apply]
  simp only [Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq, Cochain.ofHom_v]

/-- The derived adjunction comparison is natural in the source complex. -/
@[reassoc]
theorem linearHomComplexReplacementMap_naturality_left {K K' : CochainComplex C ℤ}
    (a : K ⟶ K') (I : CochainComplex D ℤ) :
    linearHomComplexPrecomp ℤ ((injectiveReplacement D).map ((Fℤ).map a)) I ≫
        adj.linearHomComplexReplacementMap K I =
      adj.linearHomComplexReplacementMap K' I ≫ linearHomComplexPrecomp ℤ a ((Gℤ).obj I) := by
  simp only [linearHomComplexReplacementMap, Category.assoc,
    ← Adjunction.linearHomComplexIso_naturality_left]
  rw [← Category.assoc, ← linearHomComplexPrecomp_comp,
    ← Category.assoc, ← linearHomComplexPrecomp_comp]
  rw [← (ιInjectiveReplacement D).naturality ((Fℤ).map a), Functor.id_map]

/-- The derived adjunction comparison is natural in the target complex. -/
@[reassoc]
theorem linearHomComplexReplacementMap_naturality_right (K : CochainComplex C ℤ)
    {I I' : CochainComplex D ℤ} (b : I ⟶ I') :
    linearHomComplexPostcomp ℤ ((injectiveReplacement D).obj ((Fℤ).obj K)) b ≫
        adj.linearHomComplexReplacementMap K I' =
      adj.linearHomComplexReplacementMap K I ≫ linearHomComplexPostcomp ℤ K ((Gℤ).map b) := by
  simp only [linearHomComplexReplacementMap, Category.assoc,
    ← Adjunction.linearHomComplexIso_naturality_right]
  rw [← Category.assoc, ← linearHomComplexPrecomp_postcomp_comm, Category.assoc]
  simp only [Functor.id_obj]

/-- The Hom-complex comparison of the derived adjunction is a quasi-isomorphism when
the target complex is K-injective. -/
instance quasiIso_linearHomComplexReplacementMap (K : CochainComplex C ℤ)
    (I : CochainComplex D ℤ) [I.IsKInjective] :
    QuasiIso (adj.linearHomComplexReplacementMap K I) := by
  have := quasiIso_linearHomComplexPrecomp ℤ ((ιInjectiveReplacement D).app ((Fℤ).obj K)) I
  unfold linearHomComplexReplacementMap
  infer_instance

end CategoryTheory.Adjunction
