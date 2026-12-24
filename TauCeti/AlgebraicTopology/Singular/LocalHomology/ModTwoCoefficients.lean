/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Units
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients

/-!
# Fundamental classes with coefficients in a ring in which two vanishes

Every compact Hausdorff manifold `M` of dimension `n`, orientable or not, has a fundamental class in
`Hₙ(M; Λ)` for every ring `Λ` in which `2 = 0`
(`TauCeti.exists_isFundamentalClass_of_two_eq_zero`). More generally this holds for every ring `Λ`
receiving a homomorphism `φ : K → Λ` from a ring `K` whose only unit is `1`, such as `ZMod 2`
(`TauCeti.exists_isFundamentalClass_of_ringHom`). The fundamental class over `K` itself is
`TauCeti.existsUnique_isFundamentalClass_of_subsingleton_units`; over `Λ` it need not be unique, as
its multiples by units of `Λ` are fundamental classes too.

The proof shows that the restriction `Hₙ(M; Λ) → Hₙ(M, M ∖ {x}; Λ)` is surjective at every point `x`
(`TauCeti.singularHomologyToLocalHomology_surjective_of_ringHom`). By the long exact sequence of the
pair, this says that `Hₙ₋₁(M ∖ {x}; Λ) → Hₙ₋₁(M; Λ)` is injective
(`TauCeti.singularHomologyToLocalHomology_surjective_iff`), a statement about absolute homology
groups which does not change when `Λ` is regarded as a `K`-module, since restriction of scalars
commutes with singular homology (`CategoryTheory.Functor.singularHomologyFunctorObjCompIso`). For
chains over `K` with coefficients in a `K`-module `N`, every class of `Hₙ(M, M ∖ {x}; N) ≅ N` is the
image of the generator of `Hₙ(M, M ∖ {x}; K)` under a map of coefficients `K ⟶ N`, and so it is the
restriction of the image of the fundamental class over `K`.

Hence transport of local homology along loops is trivial, a choice of generator at one point of each
path component extends to a parallel family of generators, and this family is the family of
restrictions of a class of `Hₙ(M; Λ)`.

## Main results

* `TauCeti.singularHomologyToLocalHomology_surjective_iff`: every local class at `x` is the
  restriction of a global one exactly when removing `x` is injective on homology one degree lower.
* `TauCeti.singularHomologyToLocalHomology_surjective_of_ringHom`: this holds in the top degree of a
  compact manifold for coefficients over a ring receiving a homomorphism from a ring whose only
  unit is `1`.
* `TauCeti.exists_isFundamentalClass_of_ringHom` and
  `TauCeti.exists_isFundamentalClass_of_two_eq_zero`: fundamental classes over such rings.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3: every manifold is `R`-orientable when `2 = 0` in `R`, and Theorem 3.26.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set

universe w v u

namespace TauCeti

/-- **Local classes that are restrictions of global classes.** Every class of `Hₙ(M, M ∖ {x}; N)` is
the image of a class of `Hₙ(M; N)` exactly when the map `Hₘ(M ∖ {x}; N) → Hₘ(M; N)`, for
`m + 1 = n`, is injective. -/
theorem singularHomologyToLocalHomology_surjective_iff {Λ : Type u} [Ring Λ] (N : ModuleCat.{w} Λ)
    {M : Type w} [TopologicalSpace M] (x : M) {m n : ℕ} (h : m + 1 = n) :
    Function.Surjective (singularHomologyToLocalHomology N x n) ↔
      Function.Injective (((singularHomologyFunctor (ModuleCat.{w} Λ) m).obj N).map
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).map) := by
  let P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))
  have hπ : ⇑(singularHomologyToLocalHomology N x n) = P.singularHomologyπ N n :=
    funext fun μ ↦ singularHomologyToLocalHomology_eq_singularHomologyπ N x μ
  have h₁ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (P.singularHomology_exact_relative N n m h)
  have h₂ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (P.singularHomology_exact_subspace N n m h)
  rw [hπ, singularHomologyFunctor_obj_map]
  -- Both conditions say that the connecting morphism `Hₙ(M, M ∖ {x}; N) ⟶ Hₘ(M ∖ {x}; N)` is zero.
  constructor
  · refine fun hs ↦ (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨y, rfl⟩ := (h₂ z).1 hz
    exact (h₁ y).2 (hs y)
  · exact fun hi z ↦ (h₁ z).1 (hi (((h₂ _).2 ⟨z, rfl⟩).trans (map_zero _).symm))

variable {M : Type w} [TopologicalSpace M] [T2Space M] [CompactSpace M] {E : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

/-- Over a ring `K` whose only unit is `1`, every top-dimensional local class of a compact manifold,
with coefficients in any `K`-module, is the restriction of a global class. -/
private theorem singularHomologyToLocalHomology_surjective_of_subsingleton_units {K : Type w}
    [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ] (hn : finrank ℝ E = n)
    (N : ModuleCat.{w} K) (x : M) :
    Function.Surjective (singularHomologyToLocalHomology N x n) := fun z ↦ by
  obtain ⟨ν, hν, -⟩ := existsUnique_isFundamentalClass_of_subsingleton_units (M := M) K hn
  let ψ (N : ModuleCat.{w} K) := localHomologyIsoOfChart (M := M) N hn x
  -- The fundamental class over `K` corresponds to the unit `1` of `K` at `x`.
  have hν₁ : (ψ (ModuleCat.of K K)).hom (singularHomologyToLocalHomology _ x n ν) = (1 : K) := by
    have hu := ((ψ (ModuleCat.of K K)).toLinearEquiv.span_singleton_eq_top_iff_isUnit).1
      ((isFundamentalClass_iff ν).1 hν x)
    obtain ⟨u, hu⟩ := hu
    exact hu.symm.trans (congrArg Units.val (Subsingleton.elim u 1))
  let a : N := (ψ N).hom z
  let φ : ModuleCat.of K K ⟶ N := ModuleCat.ofHom (LinearMap.toSpanSingleton K N a)
  refine ⟨((singularHomologyFunctor (ModuleCat.{w} K) n).map φ).app (TopCat.of M) ν, ?_⟩
  apply (ψ N).toLinearEquiv.injective
  have hφ := ConcreteCategory.congr_hom
    (localHomologyIsoOfChart_hom_coefficient_naturality (M := M) φ hn x)
    (singularHomologyToLocalHomology _ x n ν)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hν₁] at hφ
  exact (congrArg _ (singularHomologyToLocalHomology_singularHomologyFunctor_map
    (ModuleCat.of K K) φ x ν)).trans (hφ.trans (one_smul K a))

variable {Λ : Type w} [Ring Λ] {K : Type w} [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]

/-- **Local classes over an algebra over a ring with a single unit are global.** Let `φ : K → Λ` be
a ring homomorphism from a ring `K` whose only unit is `1`, such as `ZMod 2`. On a compact manifold
of dimension `n`, not necessarily orientable, every class of `Hₙ(M, M ∖ {x}; N)`, for a
`Λ`-module `N`, is the restriction of a class of `Hₙ(M; N)`. -/
theorem singularHomologyToLocalHomology_surjective_of_ringHom (φ : K →+* Λ)
    (hn : finrank ℝ E = n) (N : ModuleCat.{w} Λ) (x : M) :
    Function.Surjective (singularHomologyToLocalHomology N x n) := by
  rcases n with _ | m
  · -- In degree zero every relative class comes from an absolute one.
    rw [show ⇑(singularHomologyToLocalHomology N x 0) =
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ N 0 from
        funext fun μ ↦ singularHomologyToLocalHomology_eq_singularHomologyπ N x μ]
    exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  rw [singularHomologyToLocalHomology_surjective_iff N x rfl]
  let F := ModuleCat.restrictScalars.{w} φ
  let i := (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).map
  let η := F.singularHomologyFunctorObjCompIso N m
  have hK : Function.Injective (((singularHomologyFunctor (ModuleCat.{w} K) m).obj (F.obj N)).map
      i) := (singularHomologyToLocalHomology_surjective_iff (F.obj N) x rfl).1
        (singularHomologyToLocalHomology_surjective_of_subsingleton_units hn (F.obj N) x)
  have hη : Function.Injective (F.map (((singularHomologyFunctor (ModuleCat.{w} Λ) m).obj N).map i)
      ≫ η.hom.app _) := by
    have h : F.map (((singularHomologyFunctor (ModuleCat.{w} Λ) m).obj N).map i) ≫ η.hom.app _ =
        η.hom.app _ ≫ ((singularHomologyFunctor (ModuleCat.{w} K) m).obj (F.obj N)).map i :=
      η.hom.naturality i
    rw [h, ConcreteCategory.coe_comp]
    exact hK.comp (ConcreteCategory.bijective_of_isIso (η.hom.app _)).1
  rw [ConcreteCategory.coe_comp] at hη
  -- Restriction of scalars does not change the underlying map.
  exact hη.of_comp

/-- **Fundamental classes over an algebra over a ring with a single unit.** Let `φ : K → Λ` be a
ring homomorphism from a ring `K` whose only unit is `1`, such as `ZMod 2`. Every compact manifold
`M` of dimension `n`, not necessarily orientable or connected, has a fundamental class in
`Hₙ(M; Λ)`. -/
theorem exists_isFundamentalClass_of_ringHom (φ : K →+* Λ) (hn : finrank ℝ E = n) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of Λ Λ) n : ModuleCat.{w} Λ),
      IsFundamentalClass μ := by
  let T {x y : FundamentalGroupoid M} (f : x ⟶ y) :=
    localHomologyTransport (ModuleCat.of Λ Λ) M E n f
  -- Transport along loops is trivial, since every local class is the restriction of a global one.
  have hT (x : FundamentalGroupoid M) (f : x ⟶ x) (z) : T f z = z := by
    obtain ⟨μ, rfl⟩ := singularHomologyToLocalHomology_surjective_of_ringHom φ hn
      (ModuleCat.of Λ Λ) x.as z
    exact localHomologyTransport_singularHomologyToLocalHomology _ hn x.as μ f
  -- Choose a point `b c` and a generator `g c` there for every path component `c` of `M`.
  let b (c : ZerothHomotopy M) : FundamentalGroupoid M := .mk c.out
  let e (c : ZerothHomotopy M) :=
    localHomologySingletonLinearEquiv (ModuleCat.of Λ Λ) hn (LinearEquiv.refl Λ Λ) (b c).as
  let g (c : ZerothHomotopy M) := (e c).symm 1
  let r (y : M) : b (Quotient.mk _ y) ⟶ .mk y :=
    Path.Homotopic.Quotient.mk (Quotient.mk_out (s := pathSetoid M) y).somePath
  have hg (c c' : ZerothHomotopy M) (hc : c = c') {x y : FundamentalGroupoid M} (f : x ⟶ y)
      (p : b c ⟶ x) (p' : b c' ⟶ y) : T f (T p (g c)) = T p' (g c') := by
    subst hc
    have hf : p ≫ f = (p ≫ f ≫ inv p') ≫ p' := by simp
    rw [← ConcreteCategory.comp_apply, ← localHomologyTransport_comp, hf,
      localHomologyTransport_comp, ConcreteCategory.comp_apply, hT]
  obtain ⟨μ, hμ, -⟩ := existsUnique_singularHomology_localHomologyRestriction_eq_of_invariant
    (ModuleCat.of Λ Λ) hn (fun y ↦ T (r y) (g (Quotient.mk _ y))) fun {x y} f ↦
      hg _ _ (Quotient.sound (Quotient.inductionOn f fun q ↦ ⟨q⟩)) f _ _
  refine ⟨μ, (isFundamentalClass_iff μ).2 fun y ↦ ?_⟩
  rw [hμ]
  exact (asIso ((localHomologySystem (ModuleCat.of Λ Λ) M E n).map
    (r y))).toLinearEquiv.span_singleton_apply_eq_top_iff.2
      ((e _).symm.span_singleton_apply_eq_top_iff.2 Ideal.span_singleton_one)

/-- **Every compact manifold has a fundamental class for coefficients in which `2 = 0`.** For a
compact Hausdorff manifold `M` of dimension `n`, not necessarily orientable or connected, and a ring
`Λ` in which `2 = 0`, there is a fundamental class in `Hₙ(M; Λ)`. -/
theorem exists_isFundamentalClass_of_two_eq_zero (h2 : (2 : Λ) = 0) (hn : finrank ℝ E = n) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of Λ Λ) n : ModuleCat.{w} Λ),
      IsFundamentalClass μ :=
  have : Subsingleton (ULift.{w} (ZMod 2))ˣ :=
    (Units.mapEquiv (ULift.ringEquiv (R := ZMod 2)).toMulEquiv).toEquiv.subsingleton
  exists_isFundamentalClass_of_ringHom ((ZMod.castHom
    (ringChar.dvd (x := 2) (R := Λ) (by exact_mod_cast h2)) Λ).comp
      (ULift.ringEquiv (R := ZMod 2)).toRingHom) hn

end TauCeti
