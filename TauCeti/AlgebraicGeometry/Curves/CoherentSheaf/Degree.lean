/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.SheafClass
public import TauCeti.AlgebraicGeometry.Modules.GenericRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-!
# The rank and the degree of a coherent sheaf on a curve

Let `X` be an integral scheme over a field `k`. The degree of an `𝒪_X`-module `M` is

`deg M := χ(X, M) - rk M · χ(X, 𝒪_X)`,

where `rk M` is the generic rank (`AlgebraicGeometry.Scheme.Modules.genericRank`) and
`χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)`. On a proper curve this is the degree of a coherent sheaf.
The curve may be singular, and `k` need not be its field of constants. The formula reads as the
Riemann–Roch theorem `χ(X, M) = deg M + rk M · χ(X, 𝒪_X)`. For a vector bundle this is the degree
`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree`. The pair `(rk M, deg M)` is the numerical
class of `M`, an element of `TauCeti.CurveSheafClass`.

On a proper integral scheme of dimension at most one over `k`, the class is additive in short exact
sequences of coherent sheaves. On an integral scheme of finite type and dimension at most one,
proper or not, a coherent sheaf of rank zero is supported at finitely many points; its degree is
its length weighted by residue degrees,

`deg M = Σ_x [κ(x) : k] · ℓ_{𝒪_{X,x}}(M_x)`,

which is positive unless `M = 0`. So the class of a coherent sheaf is nonzero effective exactly when
the sheaf is nonzero, the hypothesis under which slopes of classes behave as expected.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.eulerDegree`: the degree of an `𝒪_X`-module.
* `AlgebraicGeometry.Scheme.Modules.curveSheafClass`: its class `(rk M, deg M)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.curveSheafClass_eq_add_of_shortExact`: additivity of the class
  in short exact sequences of coherent sheaves.
* `AlgebraicGeometry.Scheme.Modules.eulerDegree_eq_finsum_of_genericRank_eq_zero`: the degree of a
  torsion sheaf is a sum of local lengths.
* `AlgebraicGeometry.Scheme.Modules.isNonzeroEffective_curveSheafClass_iff`: the class of a
  coherent sheaf is nonzero effective exactly when the sheaf is nonzero.
* `AlgebraicGeometry.Scheme.curveSheafClass_skyscraperResidueField`: the skyscraper sheaf of the
  residue field at a point `x` other than the generic point has class `(0, [κ(x) : k])`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.curveSheafClass_obj_obj` and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.curveSheafClass_obj`: the classes of vector bundles and
  of line bundles.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ).
* [The Stacks Project, Lemma 33.33.3](https://stacks.math.columbia.edu/tag/0AYT), for sheaves with
  zero-dimensional support.
* C. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, §2.1.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

/-- The degree `χ(X, M) - rk M · χ(X, 𝒪_X)` of an `𝒪_X`-module `M` on an integral scheme `X` over a
field `k`, where `rk M` is the generic rank and `χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)`.

On a proper scheme of dimension at most one this is the degree of a coherent sheaf `M`. No
hypothesis is needed to form the invariant; elsewhere it has the junk values of
`Scheme.Modules.eulerCharBelow` and `Scheme.Modules.genericRank`. -/
noncomputable def eulerDegree (M : X.Modules) : ℤ :=
  eulerCharBelow k X M 2 - M.genericRank * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2

/-- The defining formula of the degree. -/
lemma eulerDegree_def (M : X.Modules) :
    M.eulerDegree k = eulerCharBelow k X M 2 -
      M.genericRank * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 :=
  (rfl)

/-- **The Riemann–Roch formula** `χ(X, M) = deg M + rk M · χ(X, 𝒪_X)`, with the degree defined by
Euler characteristics. -/
theorem eulerCharBelow_eq_eulerDegree_add (M : X.Modules) :
    eulerCharBelow k X M 2 = M.eulerDegree k +
      M.genericRank * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  rw [eulerDegree_def, sub_add_cancel]

/-- The numerical class `(rk M, deg M)` of an `𝒪_X`-module `M` on an integral scheme over a
field. -/
noncomputable def curveSheafClass (M : X.Modules) : CurveSheafClass :=
  ⟨M.genericRank, M.eulerDegree k⟩

/-- The rank of the class of `M` is the generic rank of `M`. -/
@[simp]
lemma rank_curveSheafClass (M : X.Modules) : (M.curveSheafClass k).rank = M.genericRank :=
  (rfl)

/-- The degree of the class of `M` is the degree of `M`. -/
@[simp]
lemma degree_curveSheafClass (M : X.Modules) : (M.curveSheafClass k).degree = M.eulerDegree k :=
  (rfl)

/-- Isomorphic sheaves of modules have the same degree. -/
theorem eulerDegree_congr {M N : X.Modules} (e : M ≅ N) : M.eulerDegree k = N.eulerDegree k := by
  rw [eulerDegree_def, eulerDegree_def, eulerCharBelow_congr k e, genericRank_congr e]

/-- Isomorphic sheaves of modules have the same numerical class. -/
theorem curveSheafClass_congr {M N : X.Modules} (e : M ≅ N) :
    M.curveSheafClass k = N.curveSheafClass k :=
  CurveSheafClass.ext (genericRank_congr e) (eulerDegree_congr k e)

/-- The degree of a module of generic rank zero is its Euler characteristic. -/
theorem eulerDegree_eq_eulerCharBelow_of_genericRank_eq_zero {M : X.Modules}
    (h : M.genericRank = 0) : M.eulerDegree k = eulerCharBelow k X M 2 := by
  rw [eulerDegree_def, h, Nat.cast_zero, zero_mul, sub_zero]

/-- The zero module has degree zero. -/
theorem eulerDegree_eq_zero_of_isZero {M : X.Modules} (hM : IsZero M) : M.eulerDegree k = 0 := by
  have h (n : ℕ) : Subsingleton (Cohomology M n) := subsingleton_cohomology_of_isZero hM n
  rw [eulerDegree_eq_eulerCharBelow_of_genericRank_eq_zero k (genericRank_eq_zero_of_isZero hM),
    eulerCharBelow_two, Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton,
    sub_self]

/-- The zero module has class zero. -/
theorem curveSheafClass_eq_zero_of_isZero {M : X.Modules} (hM : IsZero M) :
    M.curveSheafClass k = 0 :=
  CurveSheafClass.ext (genericRank_eq_zero_of_isZero hM) (eulerDegree_eq_zero_of_isZero k hM)

section Proper

variable [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1)
include hX

/-- **Additivity of the degree** in a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of sheaves of
modules, with `M₁` and `M₂` coherent, on a proper integral scheme of dimension at most one over
`k`. -/
theorem eulerDegree_eq_add_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] :
    S.X₂.eulerDegree k = S.X₁.eulerDegree k + S.X₃.eulerDegree k := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
  have : Module.Finite X.functionField (S.X₂.presheaf.stalk (genericPoint X)) :=
    S.X₂.finite_stalk (genericPoint X)
  have hχ := eulerCharBelow_eq_add k hS 2
    (fun i _ _ ↦ finite_cohomology_of_isProper k S.X₁ i)
    (fun i _ ↦ finite_cohomology_of_isProper k S.X₂ i)
    (subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one _ hX 2 le_rfl)
  rw [eulerDegree_def, eulerDegree_def, eulerDegree_def, genericRank_eq_add_of_shortExact hS]
  push_cast
  linear_combination hχ

/-- **Additivity of the numerical class** in a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
sheaves of modules, with `M₁` and `M₂` coherent, on a proper integral scheme of dimension at most
one over `k`. -/
theorem curveSheafClass_eq_add_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] :
    S.X₂.curveSheafClass k = S.X₁.curveSheafClass k + S.X₃.curveSheafClass k := by
  have : Module.Finite X.functionField (S.X₂.presheaf.stalk (genericPoint X)) :=
    S.X₂.finite_stalk (genericPoint X)
  exact CurveSheafClass.ext (genericRank_eq_add_of_shortExact hS)
    (eulerDegree_eq_add_of_shortExact k hX hS)

end Proper

section FiniteType

variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
  (hX : topologicalKrullDim X ≤ 1) {M : X.Modules} [M.IsFinitePresentation]
include hX

include k in
/-- A coherent sheaf of generic rank zero on an integral scheme of finite type and dimension at most
one over `k` is supported at finitely many points. -/
theorem finite_setOf_nontrivial_stalk_of_genericRank_eq_zero (h : M.genericRank = 0) :
    {x : X | Nontrivial (M.presheaf.stalk x)}.Finite :=
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint M
    (fun U ↦ finite_sections_of_isAffineOpen M U U.property) hX (M.genericRank_eq_zero_iff.1 h)

/-- **The degree of a torsion sheaf.** On an integral scheme of finite type and dimension at most
one over `k`, a coherent sheaf of generic rank zero has degree
`Σ_x [κ(x) : k] · ℓ_{𝒪_{X,x}}(M_x)`. -/
theorem eulerDegree_eq_finsum_of_genericRank_eq_zero (h : M.genericRank = 0) :
    M.eulerDegree k = ((∑ᶠ x : X, (X ↘ Spec (.of k)).residueDegree x *
      (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat : ℕ) : ℤ) := by
  rw [eulerDegree_eq_eulerCharBelow_of_genericRank_eq_zero k h]
  exact eulerCharBelow_eq_finsum_of_finite_support k M
    (finite_setOf_nontrivial_stalk_of_genericRank_eq_zero k hX h) 1

/-- **Nonzero torsion sheaves have positive degree**, on an integral scheme of finite type and
dimension at most one over `k`. -/
theorem eulerDegree_pos_of_genericRank_eq_zero (h : M.genericRank = 0) (hM : ¬ IsZero M) :
    0 < M.eulerDegree k := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have hfin := finite_setOf_nontrivial_stalk_of_genericRank_eq_zero k hX h
  have := finite_globalSections_of_finite_support k M hfin
  rw [eulerDegree_eq_eulerCharBelow_of_genericRank_eq_zero k h,
    eulerCharBelow_eq_finrank_globalSections_of_finite_support k M hfin 1,
    Nat.cast_pos, Module.finrank_pos_iff_exists_ne_zero]
  by_contra! h0
  have : Subsingleton Γ(M, ⊤) := subsingleton_of_forall_eq 0 h0
  exact hM (isZero_of_subsingleton_globalSections_of_finite_support M hfin)

/-- **The class of a coherent sheaf is nonzero effective exactly when the sheaf is nonzero**, on an
integral scheme of finite type and dimension at most one over `k`: the rank is positive, or it is
zero and the degree is positive. -/
theorem isNonzeroEffective_curveSheafClass_iff :
    (M.curveSheafClass k).IsNonzeroEffective ↔ ¬ IsZero M := by
  refine ⟨fun h hM ↦ h.ne_zero (curveSheafClass_eq_zero_of_isZero k hM), fun hM ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M.genericRank with h | h
  · exact .of_degree_pos (eulerDegree_pos_of_genericRank_eq_zero k hX h hM)
  · exact .of_rank_pos h

/-- A coherent sheaf on an integral scheme of finite type and dimension at most one over `k` has
class zero exactly when it is zero. -/
theorem curveSheafClass_eq_zero_iff : M.curveSheafClass k = 0 ↔ IsZero M :=
  ⟨fun h ↦ by_contra fun hM ↦ ((isNonzeroEffective_curveSheafClass_iff k hX).2 hM).ne_zero h,
    curveSheafClass_eq_zero_of_isZero k⟩

end FiniteType

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

/-- The skyscraper sheaf `κ(x)ₓ` at a point `x` other than the generic point has generic rank
zero. -/
theorem genericRank_skyscraperResidueField {x : X} (hx : x ≠ genericPoint X) :
    (skyscraperResidueField x).genericRank = 0 :=
  have := subsingleton_stalk_skyscraperResidueField (x := x) (y := genericPoint X)
    fun h ↦ hx (h.antisymm (genericPoint_specializes x)).eq
  Modules.genericRank_eq_zero_of_subsingleton _

/-- **The class of a skyscraper sheaf**: the skyscraper sheaf of the residue field at a point `x`
other than the generic point has class `(0, [κ(x) : k])`. In particular its slope is `⊤`. -/
theorem curveSheafClass_skyscraperResidueField {x : X} (hx : x ≠ genericPoint X) :
    (skyscraperResidueField x).curveSheafClass k =
      ⟨0, (X ↘ Spec (.of k)).residueDegree x⟩ := by
  have h := genericRank_skyscraperResidueField hx
  refine CurveSheafClass.ext h ?_
  rw [Modules.degree_curveSheafClass,
    Modules.eulerDegree_eq_eulerCharBelow_of_genericRank_eq_zero k h,
    eulerCharBelow_skyscraperResidueField]

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

/-- The degree of a vector bundle of constant rank as a sheaf of modules is its degree as a vector
bundle. -/
@[simp]
theorem FiniteLocallyFreeSheaf.FixedRank.eulerDegree_obj_obj {r : ℕ} (E : FixedRank X r) :
    Scheme.Modules.eulerDegree k E.obj.obj = E.vectorBundleDegree k := by
  rw [Scheme.Modules.eulerDegree_def, vectorBundleDegree_def, E.genericRank_obj_obj]

/-- **The class of a vector bundle** of constant rank `r` is `(r, deg E)`. -/
@[simp]
theorem FiniteLocallyFreeSheaf.FixedRank.curveSheafClass_obj_obj {r : ℕ} (E : FixedRank X r) :
    Scheme.Modules.curveSheafClass k E.obj.obj = ⟨r, E.vectorBundleDegree k⟩ :=
  CurveSheafClass.ext E.genericRank_obj_obj (E.eulerDegree_obj_obj k)

/-- **The class of a line bundle** `L` is `(1, deg L)`. -/
@[simp]
theorem InvertibleSheaf.curveSheafClass_obj (L : InvertibleSheaf X) :
    Scheme.Modules.curveSheafClass k L.obj = ⟨1, L.eulerDegree k⟩ := by
  have h := ((InvertibleSheaf.toFixedRankOne X).obj L).curveSheafClass_obj_obj k
  rwa [FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_toFixedRankOne_obj,
    InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj] at h

end TauCeti.AlgebraicGeometry
