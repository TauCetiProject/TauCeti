/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Space
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-!
# Intersection numbers of line bundles with curves

Let `X` be a scheme, `k` a field and `ι : C ⟶ X` a morphism from a scheme `C` over `k`, typically
the inclusion of a proper curve in `X`, such as an irreducible component of the special fibre of
a model of a curve over a discrete valuation ring with residue field `k`. The intersection number
of a line bundle `L` on `X` with `C` is the degree of its restriction to `C`,

`(L · C) = deg_k (ι^* L) = χ(C, ι^* L) - χ(C, 𝒪_C)`,

where the degree is the Euler-characteristic degree `LineBundleClass.eulerDegree`. For a Cartier
divisor `D` on an integral scheme the intersection number `(D · C)` is that of the class
`D.toLineBundleClass` of `𝒪_X(D)`, and for an effective Cartier divisor with ideal sheaf
`I = 𝒪_X(-D)` it is that of the inverse of the class of `I`. Defining the pairing through line
bundles makes it compatible with pullback and invariant under linear equivalence, with no
hypothesis on `X`: a principal Cartier divisor has trivial class
(`Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor`), and the trivial class has
intersection number zero with every curve (`LineBundleClass.intersectionNumber_one`).

When `D` is an effective Cartier divisor whose inverse image `D ∩ C` on `C` is again an effective
Cartier divisor, that is, when `C` meets `D` properly, the intersection number is computed by the
scheme-theoretic intersection: on a proper curve `C` over `k` with finite-dimensional `H⁰` and
`H¹` of `𝒪_C`, the subscheme `D ∩ C` is finite over `k` and

`(-D · C) = -dim_k Γ(D ∩ C, 𝒪_{D ∩ C})`.

The finite scheme `D ∩ C` has finitely many points, and its degree over `k` is the sum of the local
intersection multiplicities of `D` and `C` at them, the lengths `ℓ(𝒪_{D ∩ C, z})` of the Artinian
local rings of the intersection, weighted by the residue degrees `[κ(z) : k]`:

`(D · C) = Σ_{z ∈ D ∩ C} [κ(z) : k] · ℓ(𝒪_{D ∩ C, z})`.

When `C` is a closed subscheme of `X` with ideal sheaf `I_C`, the local ring of `D ∩ C` at a point
`x` is `𝒪_{X,x} ⧸ (I_D + I_C)_x`, so that the local intersection multiplicity at `x` is the length
of `𝒪_{X,x} ⧸ (I_D + I_C)_x`, as in the classical definition for divisors on a surface.

On such a curve, singular, reducible or nonreduced as it may be, twisting by `D` is additive:
`(L(-D) · C) = (L · C) + (-D · C)` and `(L(D) · C) = (L · C) + (D · C)` for every line bundle `L`
whose restriction to `C` has finite-dimensional `H⁰` and `H¹`, and
`(D · C) = dim_k Γ(D ∩ C, 𝒪_{D ∩ C}) ≥ 0`, with `(D · C) > 0` exactly when `C` meets `D`. On a
regular model, this computes the intersection numbers of a component `C` of the special fibre with
the other components, which are effective Cartier divisors meeting `C` properly. Full additivity
of `L ↦ (L · C)` on `Pic X` holds on every proper integral curve `C` over `k` with
finite-dimensional `H⁰` and `H¹` of `𝒪_C`, possibly singular, such as an irreducible component of
the special fibre with its reduced structure; on a proper integral curve whose codimension-one
local rings are discrete valuation rings the finiteness of `H¹(C, 𝒪_C)` suffices.

Two effective Cartier divisors `D` and `E` on `X` which are proper curves over `k`, and which meet
properly in the sense that each cuts out an effective Cartier divisor on the other, have
`(-D · E) = (-E · D)`, both being `-dim_k Γ(D ∩ E, 𝒪_{D ∩ E})` for the same intersection
`D ∩ E = D ×_X E`, and so also `(D · E) = (E · D)`. The structures of `D` and `E` as schemes over
`k` need only agree on `D ∩ E`, as they do for curves in the special fibre of a scheme over a
discrete valuation ring with residue field `k`. For two distinct components of the special fibre
of a regular model, which are effective Cartier divisors meeting properly, these are the
off-diagonal entries of the intersection matrix.

## Main declarations

* `LineBundleClass.intersectionNumber k ι a`: the intersection number `(a · C)` of a line-bundle
  class `a` on `X` with `ι : C ⟶ X`, equal to `χ(C, ι^* L) - χ(C, ι^* 𝒪_X)` for the class of `L`
  (`LineBundleClass.intersectionNumber_mk_eq_eulerCharBelow_sub`);
* `LineBundleClass.intersectionNumber_pullback`: compatibility with pullback along a morphism
  `g : X ⟶ Y`, `(g^* a · C) = (a · (ι ≫ g))` with `C` mapping to `Y` by `ι ≫ g`; when `C` maps
  finitely and flatly onto a curve, the projection formula with the degree of `C` over that curve
  is `LineBundleClass.intersectionNumber_pullback_of_finrank_eq`;
* `LineBundleClass.intersectionNumber_eq_zero_of_eq_comp`: every class has intersection number
  zero with a curve contracted to a point; combined with `intersectionNumber_pullback` applied to
  `ι ≫ g`, so does every pullback along a morphism `g` contracting the curve;
* `LineBundleClass.intersectionNumber_eq_zero_of_isEmpty`: every class has intersection number
  zero with an empty scheme;
* `LineBundleClass.intersectionNumber_mk_toInvertibleSheaf`: `(-D · C) = -dim_k Γ(D ∩ C)` for an
  effective Cartier divisor `D` meeting a proper curve `C` properly;
* `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum`: `(D · C)` is the sum
  over `y : C` of `[κ(y) : k] · ℓ(𝒪_{C,y} ⧸ I_{ι(y)}𝒪_{C,y})`;
* `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_isClosedImmersion`:
  for a closed curve, the local lengths are computed as `ℓ(𝒪_{X,ι(y)} ⧸ (I_D + I_C)_{ι(y)})`;
* `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_residueDegree_eq`:
  the ambient sum over `x : X` with compatible residue degrees;
* `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf`: `(D · C) = dim_k Γ(D ∩ C)` for
  an effective Cartier divisor `D` meeting a proper curve `C` properly, so that `(D · C) ≥ 0`
  (`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg`), with equality exactly
  when `C` does not meet `D`
  (`LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff`);
* `LineBundleClass.intersectionNumber_mk_mul_mk_toInvertibleSheaf` and
  `LineBundleClass.intersectionNumber_mk_mul_inv_mk_toInvertibleSheaf`: additivity of twisting a
  line bundle by an effective Cartier divisor meeting a proper curve properly;
* `LineBundleClass.intersectionNumber_mul_of_isIntegral` and
  `LineBundleClass.intersectionNumber_inv_of_isIntegral`: additivity on a proper integral curve,
  possibly singular, with `LineBundleClass.intersectionNumber_pow_of_isIntegral`,
  `LineBundleClass.intersectionNumber_zpow_of_isIntegral` and
  `LineBundleClass.intersectionNumber_prod_of_isIntegral` for powers and finite products;
* `LineBundleClass.intersectionNumber_mul_of_topologicalKrullDim_le_one`,
  `LineBundleClass.intersectionNumber_inv_of_topologicalKrullDim_le_one` and
  `LineBundleClass.intersectionNumber_pow_of_topologicalKrullDim_le_one`: additivity on an
  integral scheme, possibly singular, proper over `k` and of dimension at most one;
* `LineBundleClass.intersectionNumber_mul_of_isClosedImmersion`,
  `LineBundleClass.intersectionNumber_inv_of_isClosedImmersion` and
  `LineBundleClass.intersectionNumber_pow_of_isClosedImmersion`: additivity on an integral closed
  curve, possibly singular, of a proper scheme over `k`;
* `LineBundleClass.intersectionNumber_eq_eulerDegree_of_isClosedImmersion`: on an integral scheme
  of dimension at most one, the only integral closed curve is the scheme itself, so the
  intersection number with it is the degree;
* `LineBundleClass.intersectionNumber_mul` and `LineBundleClass.intersectionNumber_inv`:
  additivity on a regular proper integral curve, bundled as
  `LineBundleClass.intersectionNumberHom k ι : Pic X →+ ℤ`; for powers
  `LineBundleClass.intersectionNumber_pow` and `LineBundleClass.intersectionNumber_zpow` give
  `(aⁿ · C) = n (a · C)`;
* `LineBundleClass.intersectionNumber_mk_toInvertibleSheaf_comm` and
  `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_comm`: `(-D · E) = (-E · D)` and
  `(D · E) = (E · D)` for effective Cartier divisors `D` and `E` meeting properly;
* `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_ne`: distinct prime
  divisors on a locally Noetherian scheme with factorial domain stalks have nonnegative
  intersection number when the tested divisor is a proper curve with finite-dimensional `H⁰`
  and `H¹` of its structure sheaf.

## References

* [The Stacks Project, Tag 0AYQ](https://stacks.math.columbia.edu/tag/0AYQ): degrees of invertible
  modules on proper curves, and
  [Section 55.9](https://stacks.math.columbia.edu/tag/0C9U), where the intersection numbers of the
  components of the special fibre of a regular model are the degrees `deg(𝒪_X(Cᵢ)|_{Cⱼ})`.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.1, on intersection numbers of
  divisors with vertical curves on arithmetic surfaces, defined there as sums over closed points of
  local intersection multiplicities weighted by residue degrees and compared with the degrees of
  restrictions of line bundles.
* The statements of `LineBundleClass.intersectionNumber_pow` and
  `LineBundleClass.intersectionNumber_zpow` are adapted from split 11 of the Tau Ceti lookahead
  branch `lookahead/StableReduction/relative-ampleness` of `roed-math/TauCeti-w2-fresh`, at
  commit `efa6fc8`:
  <https://github.com/roed-math/TauCeti-w2-fresh/tree/efa6fc8f3735429eb3c763c1304db4db05ff5394>.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

variable (k : Type u) [Field k] {X Y C : Scheme.{u}} [C.Over (Spec (.of k))] (ι : C ⟶ X)

/-- The **intersection number** `(a · C)` of a line-bundle class `a` on `X` with a scheme `C` over
the field `k` mapping to `X` by `ι`: the Euler-characteristic degree over `k` of the pullback of
`a` to `C`. For a proper curve `C` this is the degree of the restriction of `a` to `C`. -/
def intersectionNumber (a : LineBundleClass X) : ℤ :=
  eulerDegree k (pullback ι a)

/-- The intersection number is the degree of the pulled-back class. -/
lemma intersectionNumber_def (a : LineBundleClass X) :
    intersectionNumber k ι a = eulerDegree k (pullback ι a) :=
  (rfl)

/-- The intersection number of the class of `L` is the degree of the pullback of `L`. -/
lemma intersectionNumber_mk (L : InvertibleSheaf X) :
    intersectionNumber k ι (mk L) = ((InvertibleSheaf.pullback ι).obj L).eulerDegree k := by
  rw [intersectionNumber_def, pullback_mk, eulerDegree_mk]

/-- The trivial class has intersection number zero with every curve. -/
@[simp]
lemma intersectionNumber_one : intersectionNumber k ι (1 : LineBundleClass X) = 0 := by
  rw [intersectionNumber_def, pullback_one, eulerDegree_one]

/-- The intersection number of the class of `L` with `ι : C ⟶ X` is
`χ(C, ι^* L) - χ(C, ι^* 𝒪_X)`, with `χ = dim H⁰ - dim H¹`. -/
lemma intersectionNumber_mk_eq_eulerCharBelow_sub (L : InvertibleSheaf X) :
    intersectionNumber k ι (mk L) =
      Scheme.Modules.eulerCharBelow k C ((InvertibleSheaf.pullback ι).obj L).obj 2 -
        Scheme.Modules.eulerCharBelow k C
          ((InvertibleSheaf.pullback ι).obj (InvertibleSheaf.trivial X)).obj 2 := by
  have h := intersectionNumber_one k ι
  rw [← mk_trivial, intersectionNumber_mk, InvertibleSheaf.eulerDegree_def] at h
  rw [intersectionNumber_mk, InvertibleSheaf.eulerDegree_def]
  linarith

/-- **Compatibility with pullback.** The intersection number of the pullback of a class `a` along
`g : X ⟶ Y` with `ι : C ⟶ X` is the intersection number of `a` with `ι ≫ g`. -/
@[simp]
lemma intersectionNumber_pullback (g : X ⟶ Y) (a : LineBundleClass Y) :
    intersectionNumber k ι (pullback g a) = intersectionNumber k (ι ≫ g) a := by
  rw [intersectionNumber_def, intersectionNumber_def, pullback_comp]

/-- **Contracted curves.** If `ι` factors through a scheme `T` all of whose points specialize to
one point, for instance the spectrum of a local ring or of the residue field of a point of `X`,
then every class has intersection number zero with `C`. -/
theorem intersectionNumber_eq_zero_of_eq_comp {T : Scheme.{u}} (h : C ⟶ T) (j : T ⟶ X)
    (w : ι = h ≫ j) {t : T} (ht : ∀ y : T, y ⤳ t) (a : LineBundleClass X) :
    intersectionNumber k ι a = 0 := by
  rw [intersectionNumber_def, w, ← pullback_comp, eq_one_of_forall_specializes ht (pullback j a),
    pullback_one, eulerDegree_one]

/-- **Empty curves.** Every class has intersection number zero with an empty scheme, on which every
sheaf of modules has trivial cohomology. -/
@[simp]
theorem intersectionNumber_eq_zero_of_isEmpty [IsEmpty C] (a : LineBundleClass X) :
    intersectionNumber k ι a = 0 := by
  have (M : C.Modules) (j : ℕ) := M.subsingleton_cohomology_of_isEmpty j
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [intersectionNumber_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub]
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_self]

section Effective

variable [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]

/-- **Intersecting with an effective Cartier divisor.** Let `D` be an effective Cartier divisor on
`X` with ideal sheaf `I = 𝒪_X(-D)`, and let `C` be a proper curve over `k` with finite-dimensional
`H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)`, on which the inverse image `D ∩ C` of `D` is an effective Cartier
divisor. Then `(-D · C) = -dim_k Γ(D ∩ C, 𝒪_{D ∩ C})`, the dimension being the rank of the finite
morphism `D ∩ C ⟶ Spec k` at the point `s`. -/
theorem intersectionNumber_mk_toInvertibleSheaf {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) (s : Spec (.of k)) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf) =
      -(((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)).finrank s : ℤ) := by
  -- Over a field every effective Cartier divisor is relative, hence finite on a proper curve.
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, hI.pullback_mk_toInvertibleSheaf hI', eulerDegree_mk]
  exact hI'.eulerDegree_toInvertibleSheaf k _ s

/-- **Intersecting with `𝒪_X(D)`.** Let `D` be an effective Cartier divisor on `X` with ideal
sheaf `I = 𝒪_X(-D)`, so that `𝒪_X(D)` has class the inverse of that of `I`. On a proper curve `C`
over `k` with finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)`, if `C` meets `D` properly then
`(D · C) = dim_k Γ(D ∩ C, 𝒪_{D ∩ C})`. In particular `(D · C) ≥ 0`. The curve `C` may be
singular, reducible or nonreduced. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) (s : Spec (.of k)) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ =
      ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)).finrank s := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_inv, hI.pullback_mk_toInvertibleSheaf hI']
  exact hI'.eulerDegree_inv_mk_toInvertibleSheaf k _ s

/-- **The intersection number is a sum of local intersection multiplicities.** For an effective
Cartier divisor `D` with ideal sheaf `I` meeting the proper curve `C` properly, `(D · C)` is
`Σ_y [κ(y) : k] · ℓ(𝒪_{C,y} ⧸ I_{ι(y)}𝒪_{C,y})`. Only the finitely many points of `D ∩ C`
contribute to the sum over `C`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ = ∑ᶠ y : C,
      ((C ↘ Spec (.of k)).residueDegree y : ℤ) *
        (Module.length (C.presheaf.stalk y)
          (C.presheaf.stalk y ⧸ (I.stalkIdeal (ι y)).map (ι.stalkMap y).hom)).toNat := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_inv, hI.pullback_mk_toInvertibleSheaf hI',
    hI'.eulerDegree_inv_mk_toInvertibleSheaf_eq_finsum k _]
  apply finsum_congr
  intro y
  rw [Scheme.IdealSheafData.stalkIdeal_comap]

/-- For a closed curve immersion `ι`, the local intersection multiplicity is the length of
`𝒪_{X,ι(y)} ⧸ (I_{ι(y)} + ker(ι)_{ι(y)})` over the ambient local ring. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_isClosedImmersion
    [IsClosedImmersion ι] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ = ∑ᶠ y : C,
      ((C ↘ Spec (.of k)).residueDegree y : ℤ) *
        (Module.length (X.presheaf.stalk (ι y))
          (X.presheaf.stalk (ι y) ⧸
            (I.stalkIdeal (ι y) ⊔ ι.ker.stalkIdeal (ι y)))).toNat := by
  rw [intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum k ι hI hI']
  apply finsum_congr
  intro y
  rw [← Scheme.Hom.ker_stalkMap_of_isClosedImmersion ι y,
    Ideal.length_quotient_map_of_surjective _ (ι.stalkMap_surjective y)]

/-- The ambient-point formula for a closed curve: if `f` computes its residue degrees over
`k`, the intersection number is the sum over `X` of the ambient local quotient lengths
weighted by `f.residueDegree`. Points outside the curve contribute zero. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_residueDegree_eq
    [IsClosedImmersion ι] {S : Scheme.{u}} (f : X ⟶ S)
    (hf : ∀ y, (C ↘ Spec (.of k)).residueDegree y = f.residueDegree (ι y))
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ = ∑ᶠ x : X,
      (f.residueDegree x : ℤ) * (Module.length (X.presheaf.stalk x)
        (X.presheaf.stalk x ⧸ (I.stalkIdeal x ⊔ ι.ker.stalkIdeal x))).toNat := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default,
    Scheme.Hom.finrank_eq_finsum_of_isClosedImmersion _ ((I.comap ι).subschemeι ≫ ι) f
      (fun z ↦ by
        rw [Scheme.Hom.residueDegree_comp,
          Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (I.comap ι).subschemeι z,
          mul_one, hf,
          Scheme.Hom.comp_apply])]
  rw [← Scheme.IdealSheafData.map, Scheme.IdealSheafData.map_comap_of_isClosedImmersion]
  refine ((Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _).trans ?_
  apply finsum_congr
  intro x
  rw [Scheme.IdealSheafData.stalkIdeal_sup]
  exact Nat.cast_mul _ _

/-- **Effective Cartier divisors meeting a curve properly meet it nonnegatively.** Let `D` be an
effective Cartier divisor on `X` with ideal sheaf `I = 𝒪_X(-D)`, and let `C` be a proper curve
over `k` with finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)` meeting `D` properly. Then
`(D · C) ≥ 0`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_nonneg {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) :
    0 ≤ intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ := by
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default]
  exact Nat.cast_nonneg _

/-- **Effective Cartier divisors meet a curve positively exactly when they meet it.** Let `D` be
an effective Cartier divisor on `X` with ideal sheaf `I = 𝒪_X(-D)`, and let `C` be a proper curve
over `k` with finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)` meeting `D` properly. Then
`(D · C) > 0` if and only if `C` meets `D`, that is, some point of `C` maps into the support of
`D`: the finite scheme `D ∩ C` has positive length exactly when it is nonempty. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) :
    0 < intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ ↔ (ι ⁻¹' I.support).Nonempty := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default, Nat.cast_pos,
    Nat.pos_iff_ne_zero, Ne, Scheme.Hom.finrank_eq_zero_iff_notMem_range, not_not]
  -- `Spec k` has a single point, so it lies in the range exactly when `D ∩ C` is nonempty.
  rw [← TopologicalSpace.Closeds.coe_preimage I.support ι.continuous,
    ← Scheme.IdealSheafData.support_comap, ← Scheme.IdealSheafData.range_subschemeι,
    Set.range_nonempty_iff_nonempty]
  exact ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, Subsingleton.elim _ _⟩⟩

variable {I : X.IdealSheafData} (L : InvertibleSheaf X)
  [FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback ι).obj L).obj 0)]
  [FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback ι).obj L).obj 1)]

/-- **Additivity along an effective Cartier divisor.** Let `D` be an effective Cartier divisor on
`X` with ideal sheaf `I = 𝒪_X(-D)` meeting a proper curve `C` over `k` properly, where `C` has
finite-dimensional `H⁰` and `H¹` of its structure sheaf. For a line bundle `L` on `X` whose
restriction to `C` has finite-dimensional `H⁰` and `H¹`, `(L(-D) · C) = (L · C) + (-D · C)`. The
curve `C` may be singular, reducible or nonreduced. -/
theorem intersectionNumber_mk_mul_mk_toInvertibleSheaf (hI : I.IsEffectiveCartier)
    (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk L * mk hI.toInvertibleSheaf) =
      intersectionNumber k ι (mk L) + intersectionNumber k ι (mk hI.toInvertibleSheaf) := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_mul, pullback_mk, hI.pullback_mk_toInvertibleSheaf hI',
    hI'.eulerDegree_mk_mul_mk_toInvertibleSheaf k, intersectionNumber_mk, intersectionNumber_def,
    hI.pullback_mk_toInvertibleSheaf hI', eulerDegree_mk]

/-- **Additivity along the inverse of an effective Cartier divisor.** Let `D` be an effective
Cartier divisor on `X` with ideal sheaf `I = 𝒪_X(-D)` meeting a proper curve `C` over `k`
properly, where `C` has finite-dimensional `H⁰` and `H¹` of its structure sheaf. For a line
bundle `L` on `X` whose restriction to `C` has finite-dimensional `H⁰` and `H¹`,
`(L(D) · C) = (L · C) + (D · C)`. -/
theorem intersectionNumber_mk_mul_inv_mk_toInvertibleSheaf (hI : I.IsEffectiveCartier)
    (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk L * (mk hI.toInvertibleSheaf)⁻¹) =
      intersectionNumber k ι (mk L) + intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ := by
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_mul, pullback_mk, pullback_inv,
    hI.pullback_mk_toInvertibleSheaf hI', hI'.eulerDegree_mk_mul_inv_mk_toInvertibleSheaf k,
    hI'.eulerDegree_toInvertibleSheaf k _ default, intersectionNumber_mk,
    intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default, sub_neg_eq_add]

end Effective

section Integral

variable [IsIntegral C] [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]

/-- **Additivity of the intersection number** with a proper integral curve `C` over `k` with
finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)`. The curve may be singular; this covers an
irreducible component, with its reduced structure, of the special fibre of a regular model. -/
@[simp]
theorem intersectionNumber_mul_of_isIntegral (a b : LineBundleClass X) :
    intersectionNumber k ι (a * b) = intersectionNumber k ι a + intersectionNumber k ι b := by
  simp only [intersectionNumber_def, pullback_mul]
  exact eulerDegree_mul_of_isIntegral k _ _

/-- The inverse class has the opposite intersection number with a proper integral curve over `k`
with finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)`. -/
@[simp]
theorem intersectionNumber_inv_of_isIntegral (a : LineBundleClass X) :
    intersectionNumber k ι a⁻¹ = -intersectionNumber k ι a := by
  rw [intersectionNumber_def, intersectionNumber_def, pullback_inv]
  exact eulerDegree_inv_of_isIntegral k _

/-- The intersection number of a power of a class with a proper integral curve over `k` with
finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)` is the corresponding multiple. -/
@[simp]
theorem intersectionNumber_pow_of_isIntegral (a : LineBundleClass X) (n : ℕ) :
    intersectionNumber k ι (a ^ n) = n * intersectionNumber k ι a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, intersectionNumber_mul_of_isIntegral, ih]; push_cast; ring

/-- The intersection number of an integer power of a class with a proper integral curve over `k`
with finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)` is the corresponding multiple. -/
@[simp]
theorem intersectionNumber_zpow_of_isIntegral (a : LineBundleClass X) (n : ℤ) :
    intersectionNumber k ι (a ^ n) = n * intersectionNumber k ι a := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, intersectionNumber_inv_of_isIntegral, intersectionNumber_pow_of_isIntegral,
      Int.negSucc_eq]
    push_cast; ring

/-- The intersection number of a finite product of classes with a proper integral curve over `k`
with finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)` is the sum of their intersection
numbers. -/
@[simp]
theorem intersectionNumber_prod_of_isIntegral {α : Type*} (s : Finset α)
    (a : α → LineBundleClass X) :
    intersectionNumber k ι (∏ i ∈ s, a i) = ∑ i ∈ s, intersectionNumber k ι (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, intersectionNumber_mul_of_isIntegral, ih]

end Integral

section ProperCurve

variable [IsIntegral C] [IsProper (C ↘ Spec (.of k))]

/-- **Additivity on proper curves.** The intersection number with an integral scheme `C` proper
over `k` of dimension at most one is additive; `C` may be singular. -/
theorem intersectionNumber_mul_of_topologicalKrullDim_le_one (hC : topologicalKrullDim C ≤ 1)
    (a b : LineBundleClass X) :
    intersectionNumber k ι (a * b) = intersectionNumber k ι a + intersectionNumber k ι b := by
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hC
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (X := C) hC
  exact intersectionNumber_mul_of_isIntegral k ι a b

/-- The intersection number with an integral scheme proper over `k` of dimension at most one
changes sign under inversion. -/
theorem intersectionNumber_inv_of_topologicalKrullDim_le_one (hC : topologicalKrullDim C ≤ 1)
    (a : LineBundleClass X) : intersectionNumber k ι a⁻¹ = -intersectionNumber k ι a := by
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hC
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (X := C) hC
  exact intersectionNumber_inv_of_isIntegral k ι a

/-- The intersection number of a power of a class with an integral scheme proper over `k` of
dimension at most one is the corresponding multiple. -/
theorem intersectionNumber_pow_of_topologicalKrullDim_le_one (hC : topologicalKrullDim C ≤ 1)
    (a : LineBundleClass X) (n : ℕ) :
    intersectionNumber k ι (a ^ n) = n * intersectionNumber k ι a := by
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hC
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    (X := C) hC
  exact intersectionNumber_pow_of_isIntegral k ι a n

end ProperCurve

section ClosedImmersion

variable [IsIntegral C] [IsClosedImmersion ι] {x : X ⟶ Spec (.of k)} [IsProper x]

/-- **Additivity on closed curves.** The intersection number with an integral closed curve `C` of
a proper `k`-scheme is additive; `C` may be singular. -/
theorem intersectionNumber_mul_of_isClosedImmersion (hι : C ↘ Spec (.of k) = ι ≫ x)
    (hC : topologicalKrullDim C = 1) (a b : LineBundleClass X) :
    intersectionNumber k ι (a * b) = intersectionNumber k ι a + intersectionNumber k ι b := by
  have : IsProper (C ↘ Spec (.of k)) := hι ▸ inferInstance
  exact intersectionNumber_mul_of_topologicalKrullDim_le_one k ι hC.le a b

/-- The intersection number with an integral closed curve of a proper `k`-scheme changes sign
under inversion. -/
theorem intersectionNumber_inv_of_isClosedImmersion (hι : C ↘ Spec (.of k) = ι ≫ x)
    (hC : topologicalKrullDim C = 1) (a : LineBundleClass X) :
    intersectionNumber k ι a⁻¹ = -intersectionNumber k ι a := by
  have : IsProper (C ↘ Spec (.of k)) := hι ▸ inferInstance
  exact intersectionNumber_inv_of_topologicalKrullDim_le_one k ι hC.le a

/-- The intersection number of a power of a class with an integral closed curve of a proper
`k`-scheme is the corresponding multiple. -/
theorem intersectionNumber_pow_of_isClosedImmersion (hι : C ↘ Spec (.of k) = ι ≫ x)
    (hC : topologicalKrullDim C = 1) (a : LineBundleClass X) (n : ℕ) :
    intersectionNumber k ι (a ^ n) = n * intersectionNumber k ι a := by
  have : IsProper (C ↘ Spec (.of k)) := hι ▸ inferInstance
  exact intersectionNumber_pow_of_topologicalKrullDim_le_one k ι hC.le a n

end ClosedImmersion

section Curve

variable [IrreducibleSpace C] [IsClosedImmersion ι] [X.Over (Spec (.of k))] [IsIntegral X]

/-- **Curves on a curve.** On an integral `k`-scheme `X` of dimension at most one, the
intersection number of a class with an irreducible closed curve `C` over `k` is the degree of
the class on `X`: the curve is all of `X`. -/
theorem intersectionNumber_eq_eulerDegree_of_isClosedImmersion
    (hX : topologicalKrullDim X ≤ 1) (hι : C ↘ Spec (.of k) = ι ≫ (X ↘ Spec (.of k)))
    (hC : topologicalKrullDim C = 1) (a : LineBundleClass X) :
    intersectionNumber k ι a = eulerDegree k a := by
  have : Nontrivial C := by
    by_contra h
    have : Subsingleton C := not_nontrivial_iff_subsingleton.mp h
    have h₀ := topologicalKrullDim_zero_of_discreteTopology C
    rw [hC] at h₀
    exact absurd h₀ (by decide)
  have := Scheme.surjective_of_isClosedImmersion hX ι
  have := isIso_of_isClosedImmersion_of_surjective ι
  rw [intersectionNumber_def, eulerDegree_pullback_of_isIso ι hι.symm]

end Curve

section Regular

variable [IsIntegral C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
  [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]

/-- **Additivity of the intersection number** with a proper integral curve over `k` whose
codimension-one local rings are discrete valuation rings and whose `H¹(C, 𝒪_C)` is
finite-dimensional. -/
@[simp]
theorem intersectionNumber_mul (a b : LineBundleClass X) :
    intersectionNumber k ι (a * b) = intersectionNumber k ι a + intersectionNumber k ι b := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  simp only [intersectionNumber_def, pullback_mul]
  exact eulerDegree_mul k (coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k)))
    _ _

/-- The inverse class has the opposite intersection number with a proper integral curve whose
codimension-one local rings are discrete valuation rings. -/
@[simp]
theorem intersectionNumber_inv (a : LineBundleClass X) :
    intersectionNumber k ι a⁻¹ = -intersectionNumber k ι a := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  rw [intersectionNumber_def, intersectionNumber_def, pullback_inv]
  exact eulerDegree_inv k (coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k)))
    _

/-- The intersection number with a proper integral curve whose codimension-one local rings are
discrete valuation rings, as a homomorphism `Pic X →+ ℤ` on the additively written Picard
group. -/
def intersectionNumberHom : Additive (LineBundleClass X) →+ ℤ :=
  have : Fact (∀ y : C, Order.coheight y ≤ 1) :=
    ⟨coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k))⟩
  (eulerDegreeHom k C).comp (MonoidHom.toAdditive (pullbackHom ι))

/-- The intersection-number homomorphism evaluates to the intersection number. -/
@[simp]
lemma intersectionNumberHom_apply (a : Additive (LineBundleClass X)) :
    intersectionNumberHom k ι a = intersectionNumber k ι a.toMul := by
  rw [intersectionNumberHom, AddMonoidHom.comp_apply, eulerDegreeHom_apply,
    MonoidHom.toAdditive_apply_apply, pullbackHom_apply, toMul_ofMul, intersectionNumber_def]

/-- The intersection number of a power `aⁿ` with a proper integral curve whose codimension-one
local rings are discrete valuation rings is `n` times that of `a`. -/
@[simp]
theorem intersectionNumber_pow (a : LineBundleClass X) (n : ℕ) :
    intersectionNumber k ι (a ^ n) = n * intersectionNumber k ι a := by
  have := InvertibleSheaf.finiteDimensional_cohomology_zero k
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k)))
    (InvertibleSheaf.trivial C)
  exact intersectionNumber_pow_of_isIntegral k ι a n

/-- The intersection number of an integer power `aⁿ` with a proper integral curve whose
codimension-one local rings are discrete valuation rings is `n` times that of `a`. -/
@[simp]
theorem intersectionNumber_zpow (a : LineBundleClass X) (n : ℤ) :
    intersectionNumber k ι (a ^ n) = n * intersectionNumber k ι a := by
  have := InvertibleSheaf.finiteDimensional_cohomology_zero k
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k)))
    (InvertibleSheaf.trivial C)
  exact intersectionNumber_zpow_of_isIntegral k ι a n

end Regular

section Symmetric

variable {D E : X.IdealSheafData} [D.subscheme.Over (Spec (.of k))]
  [E.subscheme.Over (Spec (.of k))]

section Effective

variable [IsProper (D.subscheme ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (D.subscheme ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial D.subscheme).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial D.subscheme).obj 1)]
  [IsProper (E.subscheme ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (E.subscheme ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial E.subscheme).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial E.subscheme).obj 1)]

/-- **Symmetry of the intersection pairing of effective Cartier divisors.** Let `D` and `E` be
effective Cartier divisors on `X` which are proper curves over `k` with finite-dimensional `H⁰`
and `H¹` of their structure sheaves, whose structure morphisms to `Spec k` agree on `D ×_X E`, and
which meet properly: the inverse image of each on the other is an effective Cartier divisor. Then
`(-D · E) = (-E · D)`, both sides being `-dim_k Γ(D ∩ E, 𝒪_{D ∩ E})`. -/
theorem intersectionNumber_mk_toInvertibleSheaf_comm (hD : D.IsEffectiveCartier)
    (hE : E.IsEffectiveCartier) (hDE : (D.comap E.subschemeι).IsEffectiveCartier)
    (hED : (E.comap D.subschemeι).IsEffectiveCartier)
    (w : pullback.fst E.subschemeι D.subschemeι ≫ E.subscheme ↘ Spec (.of k) =
      pullback.snd E.subschemeι D.subschemeι ≫ D.subscheme ↘ Spec (.of k)) :
    intersectionNumber k E.subschemeι (mk hD.toInvertibleSheaf) =
      intersectionNumber k D.subschemeι (mk hE.toInvertibleSheaf) := by
  -- Over a field every effective Cartier divisor is relative, hence finite on a proper curve.
  have : IsFinite ((E.comap D.subschemeι).subschemeι ≫ D.subscheme ↘ Spec (.of k)) :=
    hED.isFinite_subschemeι_comp
  rw [intersectionNumber_mk_toInvertibleSheaf k _ hD hDE default,
    intersectionNumber_mk_toInvertibleSheaf k _ hE hED default,
    Scheme.IdealSheafData.finrank_comap_subschemeι_comm _ _ w]

/-- **Symmetry of the intersection pairing on curves.** Let `D` and `E` be effective Cartier
divisors on `X` which are proper curves over `k` with finite-dimensional `H⁰` and `H¹` of their
structure sheaves, whose structure morphisms to `Spec k` agree on `D ×_X E`, and which meet
properly. Then `(D · E) = (E · D)`, both sides being `dim_k Γ(D ∩ E, 𝒪_{D ∩ E})`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_comm (hD : D.IsEffectiveCartier)
    (hE : E.IsEffectiveCartier) (hDE : (D.comap E.subschemeι).IsEffectiveCartier)
    (hED : (E.comap D.subschemeι).IsEffectiveCartier)
    (w : pullback.fst E.subschemeι D.subschemeι ≫ E.subscheme ↘ Spec (.of k) =
      pullback.snd E.subschemeι D.subschemeι ≫ D.subscheme ↘ Spec (.of k)) :
    intersectionNumber k E.subschemeι (mk hD.toInvertibleSheaf)⁻¹ =
      intersectionNumber k D.subschemeι (mk hE.toInvertibleSheaf)⁻¹ := by
  have : IsFinite ((E.comap D.subschemeι).subschemeι ≫ D.subscheme ↘ Spec (.of k)) :=
    hED.isFinite_subschemeι_comp
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k _ hD hDE default,
    intersectionNumber_inv_mk_toInvertibleSheaf k _ hE hED default,
    Scheme.IdealSheafData.finrank_comap_subschemeι_comm _ _ w]

end Effective

end Symmetric

section PrimeDivisor

open Order
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal
  isEffectiveCartier_vanishingIdeal_closure_singleton
  isEffectiveCartier_comap_subschemeι_vanishingIdeal_closure_singleton)

/-- **Distinct prime divisors meet nonnegatively.** Let `η ≠ η'` be codimension-one points of a
locally Noetherian scheme `X` with factorial domain stalks, and
suppose that the closure `C` of `η`, with its reduced structure, is a proper curve over a field `k`
with finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)`. Then the intersection number of the prime
divisor `C'`, the closure of `η'`, with `C` is nonnegative: `(C' · C) = dim_k Γ(C' ∩ C) ≥ 0`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_ne
    [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {η η' : CodimensionOnePoint X} (hne : η ≠ η')
    [(vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme.Over (Spec (.of k))]
    [IsProper ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [RelativeDimensionLE 1
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 1)] :
    0 ≤ intersectionNumber k (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subschemeι
      (mk (isEffectiveCartier_vanishingIdeal_closure_singleton
        η'.property).toInvertibleSheaf)⁻¹ :=
  intersectionNumber_inv_mk_toInvertibleSheaf_nonneg k _ _
    (isEffectiveCartier_comap_subschemeι_vanishingIdeal_closure_singleton hne)

end PrimeDivisor

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
