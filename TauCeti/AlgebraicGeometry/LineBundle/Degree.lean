/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ConstantField
public import TauCeti.AlgebraicGeometry.Cohomology.FieldTower
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Trivial

/-!
# The Euler-characteristic degree of a line bundle

On a proper curve over a field, the degree of a line bundle `L` can be recovered from Euler
characteristics by

`deg L = χ(L) - χ(𝒪_X)`.

This file constructs the right-hand side using the degree-`2` truncation of sheaf cohomology and
shows that it depends only on the isomorphism class of `L`. Thus it descends to a function
`LineBundleClass.eulerDegree k : LineBundleClass X → ℤ`. The normalization by the trivial line
bundle makes its degree zero by construction.

The definition makes sense for any scheme over a field. As with `Scheme.Modules.eulerCharBelow`,
it is the difference of the usual Euler characteristics when the relevant cohomology groups are
finite-dimensional and cohomology above degree one vanishes. On a proper curve with
`H¹(X, 𝒪_X)` finite-dimensional, `TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic`
identifies this invariant with the residue-degree-weighted degree of a divisor of `L` and proves
that it is additive.

## Main declarations

* `InvertibleSheaf.eulerDegree` is `χ(L) - χ(𝒪_X)` for an invertible sheaf;
* `InvertibleSheaf.eulerDegree_def` is its defining formula;
* `InvertibleSheaf.eulerDegree_eq_sub_unit` states it with the structure sheaf `𝒪_X` in place
  of the trivial line bundle;
* `InvertibleSheaf.eulerDegree_eq_finrank_sub` expands it as the difference of the dimensions of
  `H⁰` and `H¹`;
* `InvertibleSheaf.exists_ne_zero_of_finrank_lt_eulerDegree` shows that a line bundle whose
  degree exceeds `dim H¹(X, 𝒪_X)` has a nonzero global section;
* `LineBundleClass.eulerDegree` descends the invariant to isomorphism classes of line bundles;
* `LineBundleClass.eulerDegree_mk` and `LineBundleClass.eulerDegree_one` are its representative
  and normalization formulas;
* `LineBundleClass.eulerDegree_eq_eulerCharBelow_sub` expresses the degree as the difference
  of the truncated Euler characteristics of the class and the tensor-unit class;
* `InvertibleSheaf.eulerDegree_eq_finrank_mul` and `LineBundleClass.eulerDegree_eq_finrank_mul`
  state that, for a scheme over a field `κ` regarded as a scheme over a subfield `k`, the degree
  over `k` is `[κ : k]` times the degree over `κ`;
* `InvertibleSheaf.finrank_cohomology_zero_trivial_dvd_eulerDegree` and
  `LineBundleClass.finrank_cohomology_zero_trivial_dvd_eulerDegree` state that, when the global
  functions of `X` form a field `κ`, its degree `[κ : k] = dim_k H⁰(X, 𝒪_X)` over `k` divides the
  degree of every line bundle.
* `LineBundleClass.bijective_baseRingToGlobalSections_of_eulerDegree_eq_one` shows that a
  degree-one line-bundle class on an integral scheme universally closed over `k` forces every
  global function to be constant.
* `InvertibleSheaf.eulerDegree_mul_finrank_cohomology_zero_trivial` and
  `LineBundleClass.eulerDegree_mul_finrank_cohomology_zero_trivial` compare the degrees for two
  unrelated structures of `X` over fields `k` and `κ`, when the global functions of `X` form a
  field: `deg_k L · dim_κ H⁰(X, 𝒪_X) = dim_k H⁰(X, 𝒪_X) · deg_κ L`.

The formula is the rearrangement of Riemann--Roch for curves; see Hartshorne, *Algebraic
Geometry*, Chapter IV, Section 1.
-/

public section

open AlgebraicGeometry CategoryTheory
open Module (finrank)

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace InvertibleSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The Euler-characteristic degree `χ(L) - χ(𝒪_X)` of an invertible sheaf `L`, using the
degree-`2` truncation `χ(M) = dim H⁰(X, M) - dim H¹(X, M)`.

For a proper curve, finite-dimensionality and vanishing above degree one make this the usual
Euler characteristic degree. No such hypotheses are needed to form the invariant itself; in
their absence it has the same possible junk values as `Scheme.Modules.eulerCharBelow`. -/
def eulerDegree (L : InvertibleSheaf X) : ℤ :=
  Scheme.Modules.eulerCharBelow k X L.obj 2 -
    Scheme.Modules.eulerCharBelow k X (trivial X).obj 2

/-- The defining formula of the Euler-characteristic degree as a difference of truncated Euler
characteristics. -/
lemma eulerDegree_def (L : InvertibleSheaf X) :
    L.eulerDegree k =
      Scheme.Modules.eulerCharBelow k X L.obj 2 -
        Scheme.Modules.eulerCharBelow k X (trivial X).obj 2 :=
  (rfl)

/-- The Euler-characteristic degree is `χ(L) - χ(𝒪_X)` with `𝒪_X` the structure sheaf. -/
lemma eulerDegree_eq_sub_unit (L : InvertibleSheaf X) :
    L.eulerDegree k =
      Scheme.Modules.eulerCharBelow k X L.obj 2 -
        Scheme.Modules.eulerCharBelow k X (SheafOfModules.unit X.ringCatSheaf) 2 := by
  rw [eulerDegree_def]
  congr 1
  rw [trivial_obj]
  exact Scheme.Modules.eulerCharBelow_congr (X := X) k
    (TauCeti.SheafOfModules.freePUnitIsoUnit _) 2

/-- The Euler-characteristic degree is the difference of `dim H⁰ - dim H¹` for the line bundle
and the trivial line bundle. -/
lemma eulerDegree_eq_finrank_sub (L : InvertibleSheaf X) :
    L.eulerDegree k =
      ((finrank k (Scheme.Modules.Cohomology L.obj 0) : ℤ) -
          (finrank k (Scheme.Modules.Cohomology L.obj 1) : ℤ)) -
        ((finrank k (Scheme.Modules.Cohomology (trivial X).obj 0) : ℤ) -
          (finrank k (Scheme.Modules.Cohomology (trivial X).obj 1) : ℤ)) := by
  rw [eulerDegree_def, Scheme.Modules.eulerCharBelow_two,
    Scheme.Modules.eulerCharBelow_two]

private theorem exists_ne_zero_of_finrank_pos (L : InvertibleSheaf X)
    (hpos : 0 < finrank k (Scheme.Modules.Cohomology L.obj 0)) :
    ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : Scheme.Modules.Cohomology L.obj 0)
  exact ⟨Scheme.Modules.cohomologyZeroEquiv L.obj v, (AddEquiv.map_ne_zero_iff _).mpr hv⟩

/-- **Line bundles of large degree have sections.** A line bundle `L` whose degree exceeds
`dim H¹(X, 𝒪_X)` has a nonzero global section, since
`dim H⁰(X, L) ≥ χ(L) = deg L + χ(𝒪_X) ≥ deg L - dim H¹(X, 𝒪_X)`. On a proper curve this is
the usual Riemann inequality; the inequality itself only uses the definition of the
Euler-characteristic degree, so no hypothesis on `X` is needed. -/
theorem exists_ne_zero_of_finrank_lt_eulerDegree (L : InvertibleSheaf X)
    (h : (finrank k (Scheme.Modules.Cohomology (trivial X).obj 1) : ℤ) < L.eulerDegree k) :
    ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  have hpos : 0 < finrank k (Scheme.Modules.Cohomology L.obj 0) := by
    have := L.eulerDegree_eq_finrank_sub k
    omega
  exact exists_ne_zero_of_finrank_pos k L hpos

/-- On a nonempty scheme with finite-dimensional global functions, a line bundle of degree
at least `dim H¹(X, 𝒪_X)` has a nonzero section. The constant section of the structure sheaf
gives the extra dimension needed in the equality case. -/
theorem exists_ne_zero_of_finrank_le_eulerDegree [Nonempty X]
    [FiniteDimensional k (Scheme.Modules.Cohomology (trivial X).obj 0)] (L : InvertibleSheaf X)
    (h : (finrank k (Scheme.Modules.Cohomology (trivial X).obj 1) : ℤ) ≤ L.eulerDegree k) :
    ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  have hpos : 0 < finrank k (Scheme.Modules.Cohomology L.obj 0) := by
    have := L.eulerDegree_eq_finrank_sub k
    have ht := Scheme.Modules.finrank_cohomology_zero_trivial_pos k (X := X)
    omega
  exact exists_ne_zero_of_finrank_pos k L hpos

/-- Isomorphic invertible sheaves have the same Euler-characteristic degree. -/
lemma eulerDegree_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.eulerDegree k = M.eulerDegree k := by
  rw [eulerDegree_def, eulerDegree_def]
  congr 1
  exact Scheme.Modules.eulerCharBelow_congr k e 2

/-- The trivial line bundle has Euler-characteristic degree zero. -/
@[simp]
lemma eulerDegree_trivial : (trivial X).eulerDegree k = 0 := by
  rw [eulerDegree_def, sub_self]

end InvertibleSheaf

namespace LineBundleClass

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The Euler-characteristic degree of an isomorphism class of line bundles.

This is well defined because sheaf cohomology, and hence its truncated Euler characteristic, is
invariant under isomorphism of coefficient sheaves. -/
def eulerDegree (a : LineBundleClass X) : ℤ :=
  lift (InvertibleSheaf.eulerDegree k)
    (fun _ _ h ↦ h.elim (InvertibleSheaf.eulerDegree_congr k)) a

/-- The Euler-characteristic degree of the class represented by `L` is the degree of `L`. -/
@[simp]
lemma eulerDegree_mk (L : InvertibleSheaf X) :
    eulerDegree k (mk L) = L.eulerDegree k :=
  lift_mk L

/-- The tensor-unit class has Euler-characteristic degree zero. -/
@[simp]
lemma eulerDegree_one : eulerDegree k (1 : LineBundleClass X) = 0 := by
  rw [← mk_trivial, eulerDegree_mk, InvertibleSheaf.eulerDegree_trivial]

/-- The Euler-characteristic degree of a line-bundle class is the difference of its truncated
Euler characteristic and that of the tensor-unit class, using the degree-`2` truncation. -/
lemma eulerDegree_eq_eulerCharBelow_sub (a : LineBundleClass X) :
    eulerDegree k a = eulerCharBelow k a 2 - eulerCharBelow k (1 : LineBundleClass X) 2 := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_def, eulerCharBelow_mk, eulerCharBelow_one]

end LineBundleClass

section FieldTower

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.Over (Spec (.of κ))]

namespace InvertibleSheaf

/-- **The degree over a tower of fields.** If the structure morphism of `X` to `Spec k` factors
through `Spec κ`, then the degree over `k` of an invertible sheaf on `X` is `[κ : k]` times its
degree over `κ`. -/
theorem eulerDegree_eq_finrank_mul
    (h : (X ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      (X ↘ Spec (.of k))) (L : InvertibleSheaf X) :
    L.eulerDegree k = finrank k κ * L.eulerDegree κ := by
  rw [eulerDegree_def, eulerDegree_def, Scheme.Modules.eulerCharBelow_eq_finrank_mul h,
    Scheme.Modules.eulerCharBelow_eq_finrank_mul h, mul_sub]

end InvertibleSheaf

namespace LineBundleClass

/-- **The degree over a tower of fields.** If the structure morphism of `X` to `Spec k` factors
through `Spec κ`, then the degree over `k` of a line-bundle class on `X` is `[κ : k]` times its
degree over `κ`. -/
theorem eulerDegree_eq_finrank_mul
    (h : (X ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      (X ↘ Spec (.of k))) (a : LineBundleClass X) :
    eulerDegree k a = finrank k κ * eulerDegree κ a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [eulerDegree_mk, eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_mul h]

end LineBundleClass

end FieldTower

section ConstantField

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- If the global functions of a scheme `X` over a field `k` form a field `κ`, then
`[κ : k] = dim_k H⁰(X, 𝒪_X)` divides the degree over `k` of every invertible sheaf on `X`. -/
theorem InvertibleSheaf.finrank_cohomology_zero_trivial_dvd_eulerDegree (hX : IsField Γ(X, ⊤))
    (L : InvertibleSheaf X) :
    (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) : ℤ) ∣
      L.eulerDegree k := by
  rw [InvertibleSheaf.eulerDegree_def]
  exact (Scheme.Modules.finrank_cohomology_zero_trivial_dvd_eulerCharBelow k hX L.obj 2).sub
    (Scheme.Modules.finrank_cohomology_zero_trivial_dvd_eulerCharBelow k hX _ 2)

/-- If the global functions of a scheme `X` over a field `k` form a field `κ`, then
`[κ : k] = dim_k H⁰(X, 𝒪_X)` divides the degree over `k` of every line-bundle class on `X`. -/
theorem LineBundleClass.finrank_cohomology_zero_trivial_dvd_eulerDegree (hX : IsField Γ(X, ⊤))
    (a : LineBundleClass X) :
    (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) : ℤ) ∣
      eulerDegree k a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [eulerDegree_mk]
  exact L.finrank_cohomology_zero_trivial_dvd_eulerDegree k hX

variable {k} in
/-- A degree-one line-bundle class on an integral scheme universally closed over a field forces
all global functions to be constant: the degree `[Γ(X, 𝒪_X) : k]` of the constant field divides
the degree one. This is the first step of implication (7) in the proof of
[Stacks, Proposition 53.10.4 (Tag 0C6U)](https://stacks.math.columbia.edu/tag/0C6U). -/
theorem LineBundleClass.bijective_baseRingToGlobalSections_of_eulerDegree_eq_one
    [IsIntegral X] [UniversallyClosed (X ↘ Spec (.of k))] (a : LineBundleClass X)
    (ha : a.eulerDegree k = 1) :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X) := by
  have hdvd := LineBundleClass.finrank_cohomology_zero_trivial_dvd_eulerDegree k
    (isField_of_universallyClosed k (X ↘ Spec (.of k))) a
  rw [ha] at hdvd
  refine (finrank_cohomology_zero_trivial_eq_one_iff_bijective k).mp ?_
  exact_mod_cast Int.eq_one_of_dvd_one (Nat.cast_nonneg _) hdvd

variable (κ : Type u) [Field κ] [X.Over (Spec (.of κ))]

/-- **The degree over two base fields.** If the global functions of `X` form a field, then for two
structures of `X` over fields `k` and `κ`, which need not be related, the degrees of an
invertible sheaf satisfy `deg_k L · dim_κ H⁰(X, 𝒪_X) = dim_k H⁰(X, 𝒪_X) · deg_κ L`. Both sides
are `dim_k H⁰(X, 𝒪_X) · dim_κ H⁰(X, 𝒪_X)` times the degree over the constant field
`Γ(X, 𝒪_X)`. -/
theorem InvertibleSheaf.eulerDegree_mul_finrank_cohomology_zero_trivial (hX : IsField Γ(X, ⊤))
    (L : InvertibleSheaf X) :
    L.eulerDegree k * finrank κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) =
      finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) *
        L.eulerDegree κ := by
  rw [eulerDegree_def, eulerDegree_def, sub_mul, mul_sub,
    Scheme.Modules.eulerCharBelow_mul_finrank_cohomology_zero_trivial k κ hX,
    Scheme.Modules.eulerCharBelow_mul_finrank_cohomology_zero_trivial k κ hX]

/-- **The degree over two base fields.** If the global functions of `X` form a field, then for two
structures of `X` over fields `k` and `κ`, which need not be related, the degrees of a line-bundle
class satisfy `deg_k a · dim_κ H⁰(X, 𝒪_X) = dim_k H⁰(X, 𝒪_X) · deg_κ a`. -/
theorem LineBundleClass.eulerDegree_mul_finrank_cohomology_zero_trivial (hX : IsField Γ(X, ⊤))
    (a : LineBundleClass X) :
    eulerDegree k a * finrank κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) =
      finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) *
        eulerDegree κ a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [eulerDegree_mk, eulerDegree_mk]
  exact L.eulerDegree_mul_finrank_cohomology_zero_trivial k κ hX

end ConstantField

end

end AlgebraicGeometry

end TauCeti
