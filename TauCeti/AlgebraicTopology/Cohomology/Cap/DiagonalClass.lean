/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Cross
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker

/-!
# Evaluating a class supported near the diagonal on cross products

Let `A` be a path-connected space and `D ∈ Hⁿ(A × A)` a class which does not distinguish the two
factors, in the sense that `pr₁^*α ⌣ D` and `pr₂^*α ⌣ D` have the same evaluations for
`α ∈ Hᵖ(A)`. A class supported in a neighbourhood of the diagonal that retracts onto the diagonal,
such as the tubular extension of a Thom class of the diagonal of a manifold
(`TauCeti.Topology.VectorBundle.Thom.Tube.Diagonal`), has this property. For `c ∈ Hₙ(A)` and
`b ∈ Hₚ(A)`, this file proves

`⟨D, (c ⌢ α) × b⟩ = (-1)ᵖⁿ ⟨α, b⟩ ⟨D, c × [x₀]⟩`

(`TopCat.singularKronecker_singularHomologyCrossBilinear_singularCapLinearMap`), where `x₀` is any
point of `A` and `c × [x₀]` is the image of `c` under `x ↦ (x, x₀)`. When `c` is the fundamental
class of a closed oriented manifold and `⟨D, c × [x₀]⟩ = 1`, this says that `D` evaluated on a cross
product `a × b` of classes of complementary degrees pairs `b` with the Poincaré dual of `a`: it
computes intersection numbers.

The proof only uses the cap product of a cross product, `(x × y) ⌢ pr₁^*α = (x ⌢ α) × y`. Both sides
are evaluations of `D` after capping `c × b` with `α`, on the left through the first factor and on
the right through the second. On the right, `b ⌢ α` has degree zero, so it is `⟨α, b⟩` times the
class of a point.

## Main results

* `TopCat.singularHomology₀ε_singularCapLinearMap`: `ε (b ⌢ α) = ⟨α, b⟩`.
* `TopCat.singularCupPairing_singularCohomologyMap_fst_singularHomologyCrossBilinear`:
  `⟨pr₁^*α ⌣ D, x × y⟩ = ⟨D, (x ⌢ α) × y⟩`.
* `TopCat.singularKronecker_singularHomologyCrossBilinear_singularCapLinearMap`: the evaluation of
  a class not distinguishing the two factors on `(c ⌢ α) × b`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11, Lemma 11.8 and Theorem 11.10 (the diagonal cohomology class).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 and §12.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology TauCeti

universe w

namespace TopCat

variable (k : Type w) [CommRing k] {A : Type w} [TopologicalSpace A]

/-- **The augmentation of a cap product into degree zero**, `ε (b ⌢ α) = ⟨α, b⟩`, with
coefficients in a commutative ring. -/
theorem singularHomology₀ε_singularCapLinearMap (X : TopCat.{w}) {p : ℕ}
    (b : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
    (α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    X.singularHomology₀ε (𝟙_ (ModuleCat.{w} k)) (X.singularCapLinearMap k (add_zero p) b α) =
      (X.singularKronecker k p α).hom b := by
  have h := singularCap_comp_singularHomology₀ε (R := 𝟙_ (ModuleCat.{w} k))
    (M := 𝟙_ (ModuleCat.{w} k)) X k p (add_zero p) α
  rw [← unitors_equal, ← unitors_inv_equal] at h
  rw [singularCapLinearMap_apply]
  exact ConcreteCategory.congr_hom h b

variable {k}

/-- **Evaluating a product with a class of the first factor on a cross product**,
`⟨pr₁^*α ⌣ D, x × y⟩ = ⟨D, (x ⌢ α) × y⟩`: for `x ∈ Hₙ(A)`, `y ∈ H_s(B)`, `α ∈ Hᵖ(A)` and a class `D`
of `A × B` of complementary degree. -/
theorem singularCupPairing_singularCohomologyMap_fst_singularHomologyCrossBilinear {B : Type w}
    [TopologicalSpace B] {p q n s m N : ℕ} (h : p + q = n) (hN : n + s = N) (hm : q + s = m)
    (h' : p + m = N)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj (of A))
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) s).obj (𝟙_ (ModuleCat.{w} k))).obj (of B))
    (α : (of A).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (D : (of (A × B)).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) :
    (of (A × B)).singularCupPairing k h'
        (singularHomologyCrossBilinear k (of A) (of B) n s N hN x y)
        (TopCat.singularCohomologyMap (ofHom (ContinuousMap.fst : C(A × B, A))) p α) D =
      ((of (A × B)).singularKronecker k m D).hom
        (singularHomologyCrossBilinear k (of A) (of B) q s m hm
          ((of A).singularCapLinearMap k h x α) y) :=
  ((of (A × B)).singularCupPairing_eq_singularKronecker_singularCapLinearMap k h'
    (singularHomologyCrossBilinear k (of A) (of B) n s N hN x y)
    (TopCat.singularCohomologyMap (ofHom ContinuousMap.fst) p α) D).trans
      (congrArg _ (singularCapLinearMap_singularHomologyCrossBilinear_fst k h hN hm h' x y α))

/-- A class capped into degree zero is a multiple of the class of a point `x₀`: exchanging the
factors of `(b ⌢ α) × c` gives `⟨α, b⟩` times the image of `c` under `x ↦ (x, x₀)`. -/
private theorem singularHomologyMap_prodSwap_singularHomologyCrossBilinear_singularCapLinearMap
    [PathConnectedSpace A] {n p : ℕ}
    (c : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj (of A))
    (b : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ (ModuleCat.{w} k))).obj (of A))
    (α : (of A).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) (x₀ : A) :
    ContinuousMap.singularHomologyMap k n (.prodSwap : C(A × A, A × A))
        (singularHomologyCrossBilinear k (of A) (of A) 0 n n (zero_add n)
          ((of A).singularCapLinearMap k (add_zero p) b α) c) =
      ((of A).singularKronecker k p α).hom b •
        ContinuousMap.singularHomologyMap k n ⟨fun x ↦ (x, x₀), by fun_prop⟩ c := by
  -- The class `b ⌢ α` of degree zero is `⟨α, b⟩` times the class of `x₀`.
  have h0 : (of A).singularCapLinearMap k (add_zero p) b α =
      singularHomology₀Section (ModuleCat.of k k) (X := of A) x₀
        (((of A).singularKronecker k p α).hom b) :=
    (ConcreteCategory.congr_hom
      (singularHomology₀ε_singularHomology₀Section (ModuleCat.of k k) (X := of A) x₀)
      ((of A).singularCapLinearMap k (add_zero p) b α)).symm.trans
        (congrArg (singularHomology₀Section (ModuleCat.of k k) (X := of A) x₀).hom
          (singularHomology₀ε_singularCapLinearMap k (of A) b α))
  refine (congrArg (fun t ↦ ContinuousMap.singularHomologyMap k n .prodSwap
    (singularHomologyCrossBilinear k (of A) (of A) 0 n n (zero_add n) t c)) h0).trans ?_
  refine (congrArg _
    (singularHomologyCrossBilinear_singularHomology₀Section_left k n x₀ _ c)).trans ?_
  rw [map_smul]
  exact congrArg (_ • ·) (ContinuousMap.singularHomologyMap_comp (k := k)
    (n := n) .prodSwap ⟨fun y ↦ (x₀, y), by fun_prop⟩ c).symm

/-- **Evaluating a class supported near the diagonal on a cross product.** Let `D ∈ Hⁿ(A × A; k)`,
for a path-connected space `A`, and let `α ∈ Hᵖ(A; k)` be a class whose pull-backs along the two
projections have the same products with `D`, up to evaluation. Then, for `c ∈ Hₙ(A; k)`,
`b ∈ Hₚ(A; k)` and any point `x₀`,

`⟨D, (c ⌢ α) × b⟩ = (-1)ᵖⁿ ⟨α, b⟩ ⟨D, c × [x₀]⟩`,

where `c × [x₀]` is the image of `c` under the inclusion `x ↦ (x, x₀)`. -/
theorem singularKronecker_singularHomologyCrossBilinear_singularCapLinearMap [PathConnectedSpace A]
    {n p q : ℕ} (h : p + q = n) (h' : q + p = n)
    (D : (of (A × A)).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
    (α : (of A).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (hD : ∀ z, (of (A × A)).singularCupPairing k (rfl : p + n = p + n) z
        (TopCat.singularCohomologyMap (ofHom ContinuousMap.fst) p α) D =
      (of (A × A)).singularCupPairing k rfl z
        (TopCat.singularCohomologyMap (ofHom ContinuousMap.snd) p α) D)
    (c : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj (of A))
    (b : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ (ModuleCat.{w} k))).obj (of A))
    (x₀ : A) :
    ((of (A × A)).singularKronecker k n D).hom
        (singularHomologyCrossBilinear k (of A) (of A) q p n h'
          ((of A).singularCapLinearMap k h c α) b) =
      (-1) ^ (p * n) * (((of A).singularKronecker k p α).hom b *
        ((of (A × A)).singularKronecker k n D).hom
          (ContinuousMap.singularHomologyMap k n ⟨fun x ↦ (x, x₀), by fun_prop⟩ c)) := by
  have hN : n + p = p + n := add_comm n p
  let s : C(A × A, A × A) := ContinuousMap.prodSwap
  have h1 := singularCupPairing_singularCohomologyMap_fst_singularHomologyCrossBilinear h hN h' rfl
    c b α D
  have h2 := singularCupPairing_singularCohomologyMap_fst_singularHomologyCrossBilinear
    (add_zero p) rfl (zero_add n) rfl b c α (TopCat.singularCohomologyMap (ofHom s) n D)
  -- Exchanging the factors turns `pr₂^*α` into `pr₁^*α`.
  have h3 := singularCupPairing_naturality k (ofHom s) (rfl : p + n = p + n)
    (singularHomologyCrossBilinear k (of A) (of A) p n (p + n) rfl b c)
    (TopCat.singularCohomologyMap (ofHom ContinuousMap.snd) p α) D
  have hs : (TopCat.singularCohomologyMap (ofHom s) p
      (TopCat.singularCohomologyMap (ofHom ContinuousMap.snd) p α)) =
      TopCat.singularCohomologyMap (ofHom ContinuousMap.fst) p α := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    rfl
  have hsw := singularHomologyMap_prodSwap_singularHomologyCrossBilinear k p n (p + n) rfl b c
  have hsw0 := singularHomologyMap_prodSwap_singularHomologyCrossBilinear_singularCapLinearMap c b
    α x₀
  rw [hs] at h3
  rw [singularKronecker_naturality] at h2
  refine h1.symm.trans ((hD _).trans ?_)
  have hsw' : singularHomologyCrossBilinear k (of A) (of A) n p (p + n) hN c b =
      ((-1 : ℤ) ^ (p * n)) • ContinuousMap.singularHomologyMap k (p + n) s
        (singularHomologyCrossBilinear k (of A) (of A) p n (p + n) rfl b c) := by
    refine Eq.trans ?_ (congrArg (_ • ·) hsw).symm
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  refine (congrArg (fun z ↦ (of (A × A)).singularCupPairing k rfl z
    (TopCat.singularCohomologyMap (ofHom ContinuousMap.snd) p α) D) hsw').trans ?_
  refine (singularCupPairing_apply _ _ _ _ _ _).trans ((map_zsmul _ _ _).trans ?_)
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  refine congrArg (_ * ·) ?_
  refine (singularCupPairing_apply _ _ _ _ _ _).symm.trans (h3.symm.trans (h2.trans ?_))
  refine (congrArg ((of (A × A)).singularKronecker k n D).hom hsw0).trans ?_
  exact map_smul _ _ _

end TopCat
