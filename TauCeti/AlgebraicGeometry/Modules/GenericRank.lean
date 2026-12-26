/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Modules.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.LinearAlgebra.Exact

/-!
# The generic rank of a sheaf of modules

Let `X` be an integral scheme with generic point `η`, so that the local ring `𝒪_{X,η}` is the
function field of `X`. The *generic rank* of an `𝒪_X`-module `M` is the dimension of its stalk
`M_η` over the function field (`AlgebraicGeometry.Scheme.Modules.genericRank`). It is `0` by
convention when `M_η` is infinite-dimensional; for `M` quasi-coherent of finite type, the stalk is
finite-dimensional.

Since taking stalks is exact, the generic rank is additive in short exact sequences whose middle
term has finite-dimensional generic stalk. A quasi-coherent module of finite type has generic rank
zero exactly when its generic stalk vanishes, that is, when it is a torsion sheaf.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.genericRank`: the generic rank.

## Main results

* `AlgebraicGeometry.Scheme.Modules.genericRank_eq_add_of_shortExact`: additivity in short exact
  sequences.
* `AlgebraicGeometry.Scheme.Modules.genericRank_tensorObj`: multiplicativity in tensor products.
* `AlgebraicGeometry.Scheme.Modules.genericRank_eq_zero_iff`: a module with finite-dimensional
  generic stalk has generic rank zero exactly when that stalk is zero.
* `AlgebraicGeometry.Scheme.Modules.finite_setOf_nontrivial_stalk_of_genericRank_eq_zero`: on a
  Noetherian integral scheme of dimension at most one, a quasi-coherent module of finite type and
  generic rank zero has finite support.
* `AlgebraicGeometry.Scheme.genericRank_skyscraperResidueField`: the skyscraper sheaf of the residue
  field at a point other than the generic point has generic rank zero.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.genericRank_obj`: the generic rank of a vector
  bundle is its rank at the generic point. It is `1` for a line bundle
  (`TauCeti.AlgebraicGeometry.InvertibleSheaf.genericRank_obj`).

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

/-- The generic rank of an `𝒪_X`-module `M` on an integral scheme `X`: the dimension over the
function field of the stalk of `M` at the generic point, and `0` when that stalk is
infinite-dimensional. -/
noncomputable def genericRank (M : X.Modules) : ℕ :=
  Module.finrank X.functionField (M.presheaf.stalk (genericPoint X))

/-- The generic rank is the dimension of the generic stalk over the function field. -/
lemma genericRank_def (M : X.Modules) :
    M.genericRank = Module.finrank X.functionField (M.presheaf.stalk (genericPoint X)) :=
  (rfl)

/-- Isomorphic sheaves of modules have the same generic rank. -/
theorem genericRank_congr {M N : X.Modules} (e : M ≅ N) : M.genericRank = N.genericRank :=
  (PresheafOfModules.stalkLinearEquivCommRing (genericPoint X)
    ((toPresheafOfModules X).mapIso e)).finrank_eq

/-- **Additivity of the generic rank.** In a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
`𝒪_X`-modules on an integral scheme in which `M₂` has finite-dimensional generic stalk, the generic
rank of `M₂` is the sum of those of `M₁` and `M₃`. -/
theorem genericRank_eq_add_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [Module.Finite X.functionField (S.X₂.presheaf.stalk (genericPoint X))] :
    S.X₂.genericRank = S.X₁.genericRank + S.X₃.genericRank := by
  have := hS.mono_f
  have := hS.epi_g
  exact (exact_stalkₗ_of_exact hS.exact (genericPoint X)).finrank_eq_add
    (S.f.stalkₗ_injective_of_mono _) (S.g.stalkₗ_surjective_of_epi _)

/-- A module whose generic stalk vanishes has generic rank zero. -/
theorem genericRank_eq_zero_of_subsingleton (M : X.Modules)
    [Subsingleton (M.presheaf.stalk (genericPoint X))] : M.genericRank = 0 :=
  Module.finrank_zero_of_subsingleton

/-- The generic rank of a tensor product is the product of the generic ranks. -/
@[simp]
theorem genericRank_tensorObj (M N : X.Modules) :
    (M ⊗ N).genericRank = M.genericRank * N.genericRank := by
  let e := TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N (genericPoint X)
  rw [genericRank_def, genericRank_def, genericRank_def]
  exact e.finrank_eq.trans (Module.finrank_tensorProduct (R := X.functionField)
    (S := X.functionField) (M := M.presheaf.stalk (genericPoint X))
    (M' := N.presheaf.stalk (genericPoint X)))

/-- The zero module has generic rank zero. -/
theorem genericRank_eq_zero_of_isZero {M : X.Modules} (hM : Limits.IsZero M) :
    M.genericRank = 0 :=
  have := M.isZero_iff_forall_subsingleton_stalk.1 hM (genericPoint X)
  M.genericRank_eq_zero_of_subsingleton

/-- A module with finite-dimensional generic stalk, in particular a quasi-coherent module of finite
type, has generic rank zero exactly when its generic stalk vanishes. -/
theorem genericRank_eq_zero_iff (M : X.Modules)
    [Module.Finite X.functionField (M.presheaf.stalk (genericPoint X))] :
    M.genericRank = 0 ↔ Subsingleton (M.presheaf.stalk (genericPoint X)) :=
  Module.finrank_zero_iff

/-- **Torsion sheaves on a curve have finite support.** On a Noetherian integral scheme of dimension
at most one, a quasi-coherent module of finite type and generic rank zero is supported at finitely
many points. -/
theorem finite_setOf_nontrivial_stalk_of_genericRank_eq_zero [NoetherianSpace X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (hX : topologicalKrullDim X ≤ 1)
    (h : M.genericRank = 0) : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite :=
  have : Module.Finite X.functionField (M.presheaf.stalk (genericPoint X)) :=
    M.finite_stalk (genericPoint X)
  finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint M
    (fun U ↦ finite_sections_of_isAffineOpen M U U.property) hX (M.genericRank_eq_zero_iff.1 h)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- The skyscraper sheaf `κ(x)ₓ` at a point `x` other than the generic point has generic rank
zero. -/
theorem genericRank_skyscraperResidueField {x : X} (hx : x ≠ genericPoint X) :
    (skyscraperResidueField x).genericRank = 0 :=
  have := subsingleton_stalk_skyscraperResidueField (x := x) (y := genericPoint X)
    fun h ↦ hx (h.antisymm (genericPoint_specializes x)).eq
  Modules.genericRank_eq_zero_of_subsingleton _

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X]

/-- The generic rank of a finite locally free sheaf is its rank at the generic point. -/
@[simp]
theorem genericRank_obj (E : FiniteLocallyFreeSheaf X) :
    Scheme.Modules.genericRank E.obj = E.rank (genericPoint X) :=
  E.finrank_stalk (genericPoint X)

/-- The generic rank of a vector bundle of constant rank `r` is `r`. -/
theorem FixedRank.genericRank_obj_obj {r : ℕ} (E : FixedRank X r) :
    Scheme.Modules.genericRank E.obj.obj = r := by
  rw [genericRank_obj, FixedRank.rank_apply]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

/-- The generic rank of a line bundle is `1`. -/
@[simp]
theorem genericRank_obj {X : Scheme.{u}} [IsIntegral X] (L : InvertibleSheaf X) :
    Scheme.Modules.genericRank L.obj = 1 := by
  rw [Scheme.Modules.genericRank_def]
  exact Scheme.Modules.finrank_stalk_of_isInvertible L.obj (genericPoint X)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
