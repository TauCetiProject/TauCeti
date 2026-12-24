/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Cartier.Pencil
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
public import TauCeti.AlgebraicGeometry.IdealSheaf.Product.Reduced

/-!
# Pencils cut out by sums of integral divisors

Let D be a connected sum of integral effective Cartier divisors with pairwise
incomparable ideals. Suppose the divisors are proper curves,
L = 𝒪_X(D) has nonpositive degree on each component, and
H¹(X, 𝒪_X) vanishes. If h⁰(X, 𝒪_X) < h⁰(X, L), a morphism to the projective line
has D as its scheme-theoretic fibre over a rational point.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v
namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Let D be a connected sum of integral effective Cartier divisors with pairwise
incomparable ideals. Suppose the divisors are proper curves,
L = 𝒪_X(D) has nonpositive degree on each component, H¹(X, 𝒪_X) = 0
and h⁰(X, 𝒪_X) < h⁰(X, L). There is a morphism over k from X to the projective line
with D as its scheme-theoretic fibre over a rational point. -/
theorem exists_comap_ker_eq_prod_of_finrank_lt
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : InvertibleSheaf X) {ι : Type v} [Fintype ι] (J : ι → X.IdealSheafData)
    (hJ : ∀ i, (J i).IsEffectiveCartier) (hn : Pairwise fun i j ↦ ¬ J i ≤ J j)
    (hL : LineBundleClass.mk (TauCeti.isEffectiveCartier_prod (s := Finset.univ)
      (I := J) (fun i _ ↦ hJ i)).toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    [PreconnectedSpace (∏ i, J i).subscheme]
    [∀ i, IsIntegral (J i).subscheme]
    [∀ i, IsProper ((J i).subscheme ↘ Spec (.of k))]
    [∀ i, RelativeDimensionLE 1 ((J i).subscheme ↘ Spec (.of k))]
    (hd : ∀ i, ((InvertibleSheaf.pullback
      (inclusion (finset_prod_le_of_mem J (Finset.mem_univ i)))).obj
      ((InvertibleSheaf.pullback (∏ i, J i).subschemeι).obj L)).eulerDegree k ≤ 0)
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1))
    (h : Module.finrank k (Cohomology (𝟙_ X.Modules) 0) < Module.finrank k (Cohomology L.obj 0)) :
    let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) k
    ∃ (g : X ⟶ Proj A) (σ : Spec (.of k) ⟶ Proj A),
      g ≫ Proj.toSpecCoeff A = X ↘ Spec (.of k) ∧ σ ≫ Proj.toSpecCoeff A = 𝟙 _ ∧
        σ.ker.comap g = ∏ i, J i := by
  classical
  let I := ∏ i, J i
  have hD : I.IsEffectiveCartier := TauCeti.isEffectiveCartier_prod (fun i _ ↦ hJ i)
  let : IsReduced I.subscheme :=
    isReduced_subscheme_prod J Finset.univ (fun i _ ↦ inferInstance)
      (fun i _ ↦ (hJ i).locallyPrincipal) (fun _ _ _ _ hij ↦ hn hij)
  have : FiniteDimensional k (Cohomology L.obj 0) :=
    Module.finite_of_finrank_pos (Nat.zero_le _ |>.trans_lt h)
  let f := fun i ↦ inclusion (finset_prod_le_of_mem J (Finset.mem_univ i))
  have he := finrank_cohomology_zero_of_eulerDegree_pullback_nonpos k I L hD hL hvan
    (Y := fun i ↦ (J i).subscheme) f (fun i ↦ (f i).isClosedEmbedding.isClosed_range)
    (locallyFinite_of_finite _) (exists_mem_range_inclusion_prod J) hd
  have ht : LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj L) = 1 := by
    by_contra ht
    rw [ite_eq_right ht, add_zero] at he
    exact h.ne he.symm
  obtain ⟨s, hs, _, hg, σ, hσ, _, heq⟩ :=
    L.exists_projectiveMap_of_mk_pullback_eq_one hD hL hvan ht (X ↘ Spec (.of k))
  exact ⟨_, σ, hg, hσ, heq⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
