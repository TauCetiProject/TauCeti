/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.Degree
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Abelian
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The numerical class on the category of coherent sheaves on a curve

`TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.Degree` attaches to a sheaf of modules `M` on an
integral scheme over a field its numerical class `(rk M, deg M)`. This file develops the class for
objects of the abelian category of coherent sheaves on a curve, an integral scheme that is proper
and of dimension one over the field, and possibly singular. The class is additive in short exact
sequences, so rank and degree are homomorphisms on the Grothendieck group of coherent sheaves.

The abelian structure on coherent sheaves needs `[IsLocallyNoetherian X]`. This holds for a curve
over `k` by `AlgebraicGeometry.Scheme.IsCurveOver.isNoetherian`, but typeclass search cannot find it
since `k` is not determined by `X`, so the statements take it as an instance argument.

## Main definitions

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.curveSheafClass`: the class `(rk F, deg F)` of
  a coherent sheaf `F`.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.rankHom`: the rank as a homomorphism on the
  Grothendieck group, for any locally Noetherian integral scheme.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.degreeHom`: the degree as a homomorphism on the
  Grothendieck group.

## Main results

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isNonzeroEffective_curveSheafClass_iff`: the
  class of a coherent sheaf on a curve is nonzero effective exactly when the sheaf is nonzero.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.curveSheafClass_eq_add_of_shortExact`: the
  class is additive in short exact sequences.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.curveSheafClass_toFinitelyPresented_obj`: the class of
  a line bundle `L` is `(1, deg L)`.
* `FiniteLocallyFreeSheaf.FixedRank.curveSheafClass_toFinitelyPresented_obj`, in the namespace
  `TauCeti.AlgebraicGeometry`:
  the class of a vector bundle `E` of constant rank `r` is `(r, deg E)`.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe w u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

section Integral

variable [IsIntegral X] {F G : FinitelyPresentedSheaf X}

/-- The numerical class `(rk F, deg F)` of a coherent sheaf `F` on an integral scheme over `k`, the
class of its underlying sheaf of modules. -/
noncomputable def curveSheafClass (F : FinitelyPresentedSheaf X) : CurveSheafClass :=
  ((toModules X).obj F).curveSheafClass k

/-- The class of a coherent sheaf is the class of its underlying sheaf of modules. -/
lemma curveSheafClass_def (F : FinitelyPresentedSheaf X) :
    curveSheafClass k F = ((toModules X).obj F).curveSheafClass k :=
  (rfl)

/-- The rank of the class of `F` is the generic rank of the underlying sheaf of modules. -/
@[simp]
lemma rank_curveSheafClass (F : FinitelyPresentedSheaf X) :
    (curveSheafClass k F).rank = ((toModules X).obj F).genericRank := by
  rw [curveSheafClass_def, Scheme.Modules.rank_curveSheafClass]

/-- The degree of the class of `F` is the degree of the underlying sheaf of modules. -/
@[simp]
lemma degree_curveSheafClass (F : FinitelyPresentedSheaf X) :
    (curveSheafClass k F).degree = ((toModules X).obj F).eulerDegree k := by
  rw [curveSheafClass_def, Scheme.Modules.degree_curveSheafClass]

/-- Isomorphic coherent sheaves have the same class. -/
theorem curveSheafClass_congr (e : F ≅ G) : curveSheafClass k F = curveSheafClass k G := by
  rw [curveSheafClass_def, curveSheafClass_def]
  exact Scheme.Modules.curveSheafClass_congr k ((toModules X).mapIso e)

variable (X) [IsLocallyNoetherian X] [EssentiallySmall.{w} (FinitelyPresentedSheaf X)]

/-- The generic rank, as a homomorphism on the Grothendieck group of coherent sheaves on a locally
Noetherian integral scheme. -/
noncomputable def rankHom : AbelianK0.{w} (FinitelyPresentedSheaf X) →+ ℤ :=
  AbelianK0.lift
    { obj F := ((toModules X).obj F).genericRank
      map_shortExact S hS := by
        have : Module.Finite X.functionField
            ((S.map (toModules X)).X₂.presheaf.stalk (genericPoint X)) :=
          ((toModules X).obj S.X₂).finite_stalk (genericPoint X)
        exact_mod_cast Scheme.Modules.genericRank_eq_add_of_shortExact
          (hS.map_of_exact (toModules X)) }

variable {X}

/-- The value of `rankHom` on the class of a coherent sheaf is its generic rank. -/
@[simp]
lemma rankHom_of (F : FinitelyPresentedSheaf X) :
    rankHom X (AbelianK0.of F) = ((toModules X).obj F).genericRank :=
  AbelianK0.lift_of _ F

end Integral

section Curve

variable [X.IsCurveOver k] {F : FinitelyPresentedSheaf X}

/-- The class of a coherent sheaf on a curve is nonzero effective exactly when the sheaf is
nonzero. -/
@[simp]
theorem isNonzeroEffective_curveSheafClass_iff :
    (curveSheafClass k F).IsNonzeroEffective ↔ ¬ IsZero F := by
  rw [curveSheafClass_def, Scheme.Modules.isNonzeroEffective_curveSheafClass_iff k
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le, (toModules X).isZero_obj_iff]

/-- The class of a coherent sheaf on a curve is zero exactly when the sheaf is zero. -/
@[simp]
theorem curveSheafClass_eq_zero_iff : curveSheafClass k F = 0 ↔ IsZero F := by
  rw [curveSheafClass_def, Scheme.Modules.curveSheafClass_eq_zero_iff k
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le, (toModules X).isZero_obj_iff]

variable [IsLocallyNoetherian X]

/-- **Additivity of the class** in a short exact sequence of coherent sheaves on a curve. -/
theorem curveSheafClass_eq_add_of_shortExact {S : ShortComplex (FinitelyPresentedSheaf X)}
    (hS : S.ShortExact) :
    curveSheafClass k S.X₂ = curveSheafClass k S.X₁ + curveSheafClass k S.X₃ := by
  have : (S.map (toModules X)).X₁.IsFinitePresentation :=
    inferInstanceAs ((toModules X).obj S.X₁).IsFinitePresentation
  have : (S.map (toModules X)).X₂.IsFinitePresentation :=
    inferInstanceAs ((toModules X).obj S.X₂).IsFinitePresentation
  simp only [curveSheafClass_def]
  exact Scheme.Modules.curveSheafClass_eq_add_of_shortExact k
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le (hS.map_of_exact (toModules X))

section GrothendieckGroup

variable (X) [EssentiallySmall.{w} (FinitelyPresentedSheaf X)]

/-- The degree, as a homomorphism on the Grothendieck group of coherent sheaves on a curve. -/
noncomputable def degreeHom : AbelianK0.{w} (FinitelyPresentedSheaf X) →+ ℤ :=
  AbelianK0.lift
    { obj F := (curveSheafClass k F).degree
      map_shortExact S hS := by rw [curveSheafClass_eq_add_of_shortExact k hS]; simp }

variable {X}

/-- The value of `degreeHom` on the class of a coherent sheaf is its degree. -/
@[simp]
lemma degreeHom_of (F : FinitelyPresentedSheaf X) :
    degreeHom k X (AbelianK0.of F) = (curveSheafClass k F).degree :=
  AbelianK0.lift_of _ F

end GrothendieckGroup

end Curve

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

namespace TauCeti.AlgebraicGeometry

open FinitelyPresentedSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

/-- The class of a line bundle `L`, as a coherent sheaf, is `(1, deg L)`. -/
@[simp]
theorem InvertibleSheaf.curveSheafClass_toFinitelyPresented_obj (L : InvertibleSheaf X) :
    curveSheafClass k ((InvertibleSheaf.toFinitelyPresented X).obj L) = ⟨1, L.eulerDegree k⟩ := by
  rw [curveSheafClass_def, InvertibleSheaf.toModules_obj_toFinitelyPresented_obj,
    L.curveSheafClass_obj k]

/-- The class of a vector bundle `E` of constant rank `r`, as a coherent sheaf, is `(r, deg E)`. -/
@[simp]
theorem FiniteLocallyFreeSheaf.FixedRank.curveSheafClass_toFinitelyPresented_obj {r : ℕ}
    (E : FixedRank X r) :
    curveSheafClass k ((FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E.obj) =
      ⟨r, E.vectorBundleDegree k⟩ := by
  rw [curveSheafClass_def, FiniteLocallyFreeSheaf.toModules_obj_toFinitelyPresented_obj,
    E.curveSheafClass_obj_obj k]

end TauCeti.AlgebraicGeometry
