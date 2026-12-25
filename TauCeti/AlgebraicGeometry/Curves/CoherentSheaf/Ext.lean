/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Basic
public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.NumericalClass
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Abelian
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Ext
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.CategoryTheory.Abelian.GlobalDimension
import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Descent
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Degree
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.FreeLocus
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Cohomology
import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Detection

/-!
# Coherent sheaves on a regular curve are hereditary

Let `X` be a regular curve over a field `k`: integral, proper and of dimension one. The abelian
category of coherent sheaves on `X` has global dimension at most one, so `Extⁿ(F, G) = 0` for
`n ≥ 2`, and `Hom(F, G)` and `Ext¹(F, G)` are finite-dimensional. Their dimensions satisfy the
Riemann–Roch formula for pairs

`dim Hom(F, G) - dim Ext¹(F, G) = rk F · deg G - rk G · deg F + rk F · rk G · χ(𝒪_X)`,

so the left side depends only on the numerical classes `(rk, deg)` of `F` and `G`. When the global
functions on `X` are constants, `χ(𝒪_X) = 1 - g` and the right side is the Euler form
`TauCeti.CurveSheafClass.eulerForm`.

Here `Ext` is computed in the category of coherent sheaves, which has neither enough injectives nor
enough projectives. The proof uses vector bundles `P` with `H¹(X, 𝓗om(P, G)) = 0` in place of
projectives: every coherent sheaf is a quotient of such a `P`, since curves are projective. A
coherent subsheaf `K` of `P` is again a vector bundle, because the local rings of `X` are principal
ideal domains. It again satisfies `H¹(X, 𝓗om(K, G)) = 0`, because `𝓗om(P, G) ⟶ 𝓗om(K, G)` is
surjective at the generic point and `H¹` of a curve does not see the torsion cokernel. So
`Ext¹(K, G) = 0` for every such `K`, which bounds the injective dimension of `G` by one. The formula
is additive in both variables, and for a pair of vector bundles with `H¹(X, 𝓗om(P, G)) = 0` it is
the degree formula for `P^∨ ⊗ G`.

Regularity is needed: at a singular point the residue field has nonzero `Ext`-groups with itself in
all degrees.

## Main results

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.globalDimension_le_one`: coherent sheaves on a
  regular curve form a hereditary category.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isExtBoundedBy_two`: `Extⁿ(F, G) = 0` for
  `n ≥ 2`.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isEulerAdmissible`: all `Ext`-groups are
  finite-dimensional and almost all vanish, so that `TauCeti.extEuler` is defined.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.finrank_hom_sub_finrank_ext_one`: the
  Riemann–Roch formula for a pair of coherent sheaves.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.finrank_hom_sub_finrank_ext_one_eq_eulerForm`:
  the same formula in terms of the genus, as the Euler form of the numerical classes.
* `TauCeti.AlgebraicGeometry.projectiveLine.finrank_hom_sub_finrank_ext_one_twistingSheaf`:
  `dim Hom(𝒪(a), 𝒪(b)) - dim Ext¹(𝒪(a), 𝒪(b)) = b - a + 1` on the projective line.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Section 6 and Chapter IV, Section 1.
* J. Le Potier, *Lectures on Vector Bundles*, Cambridge Studies in Advanced Mathematics 54,
  Chapter 2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.Scheme.Modules Module

universe w u

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]

include k in
/-- On a curve over `k`, which may be singular, let `i : K ⟶ P` be a monomorphism of coherent
sheaves. If `H¹(X, 𝓗om(P, G))` vanishes, so does `H¹(X, 𝓗om(K, G))`: the restriction map
`𝓗om(P, G) ⟶ 𝓗om(K, G)` is surjective at the generic point, hence surjective on `H¹`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_one_ihom_of_mono
    {K P G : X.Modules} [K.IsFinitePresentation] [P.IsFinitePresentation]
    [G.IsFinitePresentation] (i : K ⟶ P) [Mono i]
    (h : Subsingleton (Cohomology ((ihom P).obj G) 1)) :
    Subsingleton (Cohomology ((ihom K).obj G) 1) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (K := X.functionField)
    (i.stalkₗ (genericPoint X))
    (LinearMap.ker_eq_bot.2 (Hom.stalkₗ_injective_of_mono i (genericPoint X)))
  exact (cohomologyMap_one_surjective_of_surjective_stalkₗ_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le ((pre i).app G)
    (stalkₗ_pre_app_surjective i G _ r hr)).subsingleton

variable [IsRegular X]

namespace FinitelyPresentedSheaf

include k in
/-- On a regular curve, every coherent sheaf `F` is a quotient of a vector bundle `P` such that
`H¹(X, 𝓗om(K, G))` vanishes for every coherent subsheaf `K` of `P`, including `P` itself. -/
private theorem exists_epi_forall_mono (F G : FinitelyPresentedSheaf X) :
    ∃ (P : FinitelyPresentedSheaf X) (p : P ⟶ F), Epi p ∧
      ∀ (K : FinitelyPresentedSheaf X) (i : K ⟶ P) [Mono i],
        Scheme.Modules.isFiniteLocallyFree X ((toModules X).obj K) ∧
        Subsingleton (Cohomology ((ihom ((toModules X).obj K)).obj ((toModules X).obj G)) 1) := by
  -- The local rings of `X` are principal ideal domains.
  have := isPrincipalIdealRing_stalk_of_topologicalKrullDim_le_one
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  obtain ⟨P, p, _, hP, h⟩ := exists_epi_subsingleton_cohomology_ihom k
    ((toModules X).obj F) ((toModules X).obj G)
  obtain ⟨P, rfl⟩ : ∃ P' : FinitelyPresentedSheaf X, (toModules X).obj P' = P := ⟨⟨P, hP.2⟩, rfl⟩
  obtain ⟨p, rfl⟩ := (toModules X).map_surjective p
  exact ⟨P, p, (toModules X).epi_of_epi_map ‹_›, fun K i _ ↦
    ⟨isFiniteLocallyFree_of_mono hP ((toModules X).map i),
      subsingleton_cohomology_one_ihom_of_mono k ((toModules X).map i) (h 1 one_pos)⟩⟩

include k in
/-- Every coherent sheaf on a regular curve has injective dimension at most one in the category of
coherent sheaves. -/
theorem hasInjectiveDimensionLE_one (G : FinitelyPresentedSheaf X) :
    HasInjectiveDimensionLE G 1 :=
  let := HasExt.standard (FinitelyPresentedSheaf X)
  hasInjectiveDimensionLE_of_forall_exists_epi 1 fun F ↦
    let ⟨P, p, hp, h⟩ := exists_epi_forall_mono k F G
    ⟨P, p, hp, fun K i _ ↦ subsingleton_ext_one (h K i).1 (h K i).2⟩

variable (X) in
include k in
/-- **The category of coherent sheaves on a regular curve is hereditary.** -/
theorem globalDimension_le_one : Abelian.globalDimension (FinitelyPresentedSheaf X) ≤ 1 :=
  (Abelian.globalDimension_le_iff_hasInjectiveDimensionLE _ 1).2 (hasInjectiveDimensionLE_one k)

variable [HasExt.{w} (FinitelyPresentedSheaf X)]

include k in
/-- For coherent sheaves `F` and `G` on a regular curve, `Extⁿ(F, G) = 0` for all `n ≥ 2`. -/
theorem isExtBoundedBy_two (F G : FinitelyPresentedSheaf X) : IsExtBoundedBy.{w} F G 2 where
  subsingleton n hn :=
    have := hasInjectiveDimensionLE_one k G
    HasInjectiveDimensionLT.subsingleton G 2 n hn F

/-- For coherent sheaves `F` and `G` on a regular curve over `k`, all the `Extⁿ(F, G)` are
finite-dimensional over `k` and vanish for `n ≥ 2`. -/
theorem isEulerAdmissible (F G : FinitelyPresentedSheaf X) : IsEulerAdmissible.{w} k F G := by
  refine ⟨?_, (isExtBoundedBy_two k F G).isExtBounded⟩
  obtain ⟨P, p, _, h⟩ := exists_epi_forall_mono k F G
  have hfin (K : FinitelyPresentedSheaf X) (i : K ⟶ P) [Mono i] : IsExtFinite.{w} k K G := by
    refine ⟨fun n ↦ ?_⟩
    match n with
    | 0 =>
      have := finite_hom k K G
      exact Module.Finite.equiv (Abelian.Ext.linearEquiv₀ (R := k)).symm
    | 1 =>
      have := subsingleton_ext_one.{w} (h K i).1 (h K i).2
      infer_instance
    | n + 2 =>
      have := (isExtBoundedBy_two.{w} k K G).subsingleton (Nat.le_add_left 2 n)
      infer_instance
  exact IsExtFinite.of_shortExact₃' (TauCeti.kernelSequence_shortExact p)
    (hfin (kernel p) (kernel.ι p)) (hfin P (𝟙 P))

/-- The Euler characteristic of a pair of coherent sheaves on a regular curve is
`dim Hom(F, G) - dim Ext¹(F, G)`. -/
theorem extEuler_eq_finrank_sub (F G : FinitelyPresentedSheaf X) :
    extEuler.{w} k (isEulerAdmissible k F G) =
      (finrank k (F ⟶ G) : ℤ) - finrank k (Abelian.Ext.{w} F G 1) := by
  rw [extEuler_eq k _ (isExtBoundedBy_two k F G), truncatedExtEuler_succ, truncatedExtEuler_succ,
    truncatedExtEuler_zero, (Abelian.Ext.linearEquiv₀ (R := k)).finrank_eq]
  ring

/-- A vector bundle on an integral scheme has constant rank. -/
private theorem exists_fixedRank {X : Scheme.{u}} [IsIntegral X] (F : FinitelyPresentedSheaf X)
    (hF : Scheme.Modules.isFiniteLocallyFree X ((toModules X).obj F)) :
    ∃ (r : ℕ) (E : FiniteLocallyFreeSheaf.FixedRank X r),
      (FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E.obj = F := by
  let E : FiniteLocallyFreeSheaf X := ⟨_, hF⟩
  exact ⟨E.rank (genericPoint X), ⟨E, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).2 fun x ↦
    E.rank.isLocallyConstant.apply_eq_of_preconnectedSpace x _⟩, rfl⟩

/-- The Riemann–Roch formula for a pair of vector bundles with `H¹(X, 𝓗om(F, G)) = 0`. Both sides
are `χ(X, F^∨ ⊗ G)`. -/
private theorem extEuler_of_isFiniteLocallyFree {F G : FinitelyPresentedSheaf X}
    (hF : Scheme.Modules.isFiniteLocallyFree X ((toModules X).obj F))
    (hG : Scheme.Modules.isFiniteLocallyFree X ((toModules X).obj G))
    (h : Subsingleton (Cohomology ((ihom ((toModules X).obj F)).obj ((toModules X).obj G)) 1)) :
    extEuler.{w} k (isEulerAdmissible k F G) =
      (curveSheafClass k F).rank * (curveSheafClass k G).degree -
        (curveSheafClass k G).rank * (curveSheafClass k F).degree +
        (curveSheafClass k F).rank * (curveSheafClass k G).rank *
          eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  have := subsingleton_ext_one.{w} hF h
  rw [extEuler_eq_finrank_sub, finrank_zero_of_subsingleton (M := Abelian.Ext.{w} _ _ 1),
    (homLinearEquiv k _ _).finrank_eq]
  obtain ⟨r, E, rfl⟩ := exists_fixedRank F hF
  obtain ⟨s, E', rfl⟩ := exists_fixedRank G hG
  have e : (E.dual.tensor E').obj.obj ≅ (ihom E.obj.obj).obj E'.obj.obj := by
    rw [FiniteLocallyFreeSheaf.FixedRank.tensor_obj_obj, FiniteLocallyFreeSheaf.FixedRank.dual_obj,
      FiniteLocallyFreeSheaf.dual_obj]
    have := isIso_dualTensorIhom_of_isLocallyFree E.obj.obj
    exact (asIso (dualTensorIhom (C := X.Modules) E.obj.obj)).app E'.obj.obj
  have hχ := FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_def k (E.dual.tensor E')
  rw [FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor k
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le,
    FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_dual, eulerCharBelow_congr k e,
    eulerCharBelow_two] at hχ
  have h : Subsingleton (Cohomology ((ihom E.obj.obj).obj E'.obj.obj) 1) := h
  rw [finrank_zero_of_subsingleton (M := Cohomology _ 1)] at hχ
  rw [FiniteLocallyFreeSheaf.FixedRank.curveSheafClass_toFinitelyPresented_obj,
    FiniteLocallyFreeSheaf.FixedRank.curveSheafClass_toFinitelyPresented_obj,
    FiniteLocallyFreeSheaf.toModules_obj_toFinitelyPresented_obj,
    FiniteLocallyFreeSheaf.toModules_obj_toFinitelyPresented_obj]
  push_cast at hχ ⊢
  linear_combination -hχ

/-- **Riemann–Roch for a pair of coherent sheaves** on a regular curve: the Euler characteristic
`χ(F, G)` is `rk F · deg G - rk G · deg F + rk F · rk G · χ(𝒪_X)`. -/
theorem extEuler_eq_rank_mul_degree_sub (F G : FinitelyPresentedSheaf X) :
    extEuler.{w} k (isEulerAdmissible k F G) =
      (curveSheafClass k F).rank * (curveSheafClass k G).degree -
        (curveSheafClass k G).rank * (curveSheafClass k F).degree +
        (curveSheafClass k F).rank * (curveSheafClass k G).rank *
          eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  let φ (c c' : CurveSheafClass) : ℤ := c.rank * c'.degree - c'.rank * c.degree +
    c.rank * c'.rank * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2
  have hφ₁ (a b c) : φ (a + b) c = φ a c + φ b c := by
    simp only [φ, CurveSheafClass.rank_add, CurveSheafClass.degree_add]
    push_cast
    ring
  have hφ₂ (a b c) : φ c (a + b) = φ c a + φ c b := by
    simp only [φ, CurveSheafClass.rank_add, CurveSheafClass.degree_add]
    push_cast
    ring
  have hadm (F G : FinitelyPresentedSheaf X) := isEulerAdmissible.{w} k F G
  -- When `G` is a vector bundle, resolve `F` by vector bundles with no `H¹(𝓗om(-, G))`.
  have key (G : FinitelyPresentedSheaf X)
      (hG : Scheme.Modules.isFiniteLocallyFree X ((toModules X).obj G)) :
      extEuler.{w} k (hadm F G) = φ (curveSheafClass k F) (curveSheafClass k G) := by
    obtain ⟨P, p, _, h⟩ := exists_epi_forall_mono k F G
    have hS := TauCeti.kernelSequence_shortExact p
    have h₁ : _ = φ (curveSheafClass k (kernel p)) _ :=
      extEuler_of_isFiniteLocallyFree.{w} k (h _ (kernel.ι p)).1 hG (h _ (kernel.ι p)).2
    have h₂ : _ = φ (curveSheafClass k P) _ :=
      extEuler_of_isFiniteLocallyFree.{w} k (h _ (𝟙 P)).1 hG (h _ (𝟙 P)).2
    have h₃ : extEuler.{w} k (hadm P G) = extEuler.{w} k (hadm (kernel p) G) + _ :=
      extEuler_shortExact₁ hS G _ _ (hadm F G)
    have hc : curveSheafClass k P = curveSheafClass k (kernel p) + curveSheafClass k F :=
      curveSheafClass_eq_add_of_shortExact k hS
    rw [h₁, h₂, hc, hφ₁] at h₃
    exact (add_left_cancel h₃).symm
  -- In general, resolve `G` by vector bundles.
  obtain ⟨P, p, _, h⟩ := exists_epi_forall_mono k G G
  have hS := TauCeti.kernelSequence_shortExact p
  have h₃ : extEuler.{w} k (hadm F P) = extEuler.{w} k (hadm F (kernel p)) + _ :=
    extEuler_shortExact₂ hS F _ _ (hadm F G)
  have hc : curveSheafClass k P = curveSheafClass k (kernel p) + curveSheafClass k G :=
    curveSheafClass_eq_add_of_shortExact k hS
  rw [key _ (h _ (kernel.ι p)).1, key _ (h _ (𝟙 P)).1, hc, hφ₂] at h₃
  exact (add_left_cancel h₃).symm

/-- **`Hom` minus `Ext¹` is a numerical pairing.** For coherent sheaves `F` and `G` on a regular
curve, `dim Hom(F, G) - dim Ext¹(F, G) = rk F · deg G - rk G · deg F + rk F · rk G · χ(𝒪_X)`. -/
theorem finrank_hom_sub_finrank_ext_one (F G : FinitelyPresentedSheaf X) :
    (finrank k (F ⟶ G) : ℤ) - finrank k (Abelian.Ext.{w} F G 1) =
      (curveSheafClass k F).rank * (curveSheafClass k G).degree -
        (curveSheafClass k G).rank * (curveSheafClass k F).degree +
        (curveSheafClass k F).rank * (curveSheafClass k G).rank *
          eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  rw [← extEuler_eq_finrank_sub, extEuler_eq_rank_mul_degree_sub]

/-- On a regular curve of genus `g` whose global functions are constants,
`dim Hom(F, G) - dim Ext¹(F, G)` is the Euler form
`(1 - g) rk F · rk G + rk F · deg G - rk G · deg F` of the numerical classes of `F` and `G`. -/
theorem finrank_hom_sub_finrank_ext_one_eq_eulerForm
    (hX : Function.Surjective (baseRingToGlobalSections k X)) (F G : FinitelyPresentedSheaf X) :
    (finrank k (F ⟶ G) : ℤ) - finrank k (Abelian.Ext.{w} F G 1) =
      CurveSheafClass.eulerForm (X.genus k) (curveSheafClass k F) (curveSheafClass k G) := by
  have := finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  rw [finrank_hom_sub_finrank_ext_one, eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k hX,
    CurveSheafClass.eulerForm_def]
  ring

end FinitelyPresentedSheaf

open FinitelyPresentedSheaf

/-- For line bundles `L` and `M` on a regular curve of genus `g` whose global functions are
constants, `dim Hom(L, M) - dim Ext¹(L, M) = 1 - g + deg M - deg L`. -/
theorem InvertibleSheaf.finrank_hom_sub_finrank_ext_one
    [HasExt.{w} (FinitelyPresentedSheaf X)]
    (hX : Function.Surjective (baseRingToGlobalSections k X)) (L M : InvertibleSheaf X) :
    (finrank k ((toFinitelyPresented X).obj L ⟶ (toFinitelyPresented X).obj M) : ℤ) -
        finrank k (Abelian.Ext.{w} ((toFinitelyPresented X).obj L)
          ((toFinitelyPresented X).obj M) 1) =
      1 - X.genus k + M.eulerDegree k - L.eulerDegree k := by
  simp [finrank_hom_sub_finrank_ext_one_eq_eulerForm k hX, CurveSheafClass.eulerForm_def]

/-- On the projective line, `dim Hom(𝒪(a), 𝒪(b)) - dim Ext¹(𝒪(a), 𝒪(b)) = b - a + 1`. The value is
`1` for `(𝒪, 𝒪)`, `2` for `(𝒪, 𝒪(1))` and `0` for `(𝒪(1), 𝒪)`. -/
theorem projectiveLine.finrank_hom_sub_finrank_ext_one_twistingSheaf
    [HasExt.{w} (FinitelyPresentedSheaf (projectiveLine k))] (a b : ℤ) :
    let O (n : ℤ) := (InvertibleSheaf.toFinitelyPresented (projectiveLine k)).obj
      ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n, inferInstance⟩
    (finrank k (O a ⟶ O b) : ℤ) - finrank k (Abelian.Ext.{w} (O a) (O b) 1) = b - a + 1 := by
  intro O
  rw [InvertibleSheaf.finrank_hom_sub_finrank_ext_one k (bijective_baseRingToGlobalSections k).2,
    genus_eq_zero, eulerDegree_twistingSheaf, eulerDegree_twistingSheaf]
  ring

end TauCeti.AlgebraicGeometry
