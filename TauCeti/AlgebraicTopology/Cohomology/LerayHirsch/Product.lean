/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.SerreFibration
import TauCeti.LinearAlgebra.LinearIndependent.LinearEquiv

/-!
# The Leray–Hirsch theorem for a product

Let `k` be a commutative ring and `X`, `F` spaces. A finite basis of `Hᵖ(F; k)` in each
degree `p ≤ n` gives the isomorphism `TopCat.lerayHirschProdEquiv` in degree `n`.
The second projection identifies each fibre of the first projection with `F`.
Thus the basis classes pulled back along the second projection satisfy the hypotheses of
`TopCat.lerayHirsch_bijective_of_mem_serreFibrations`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4D.1 (Leray–Hirsch).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped DirectSum

universe w u

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w}) {F : TopCat.{w}} {n : ℕ}
  {ι : ℕ → Type u} [∀ p, DecidableEq (ι p)]
  (b : ∀ p, ι p → F.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
  (hb : ∀ p ≤ n, LinearIndependent k (b p) ∧ ⊤ ≤ Submodule.span k (Set.range (b p)))

include hb in
/-- **The Leray–Hirsch theorem for a product.** If `b p` is a finite basis of `Hᵖ(F; k)` for every
`p ≤ n`, then the Leray–Hirsch map in degree `n`
`⨁_{p + q = n} ⨁_{i : ι p} H^q(X; k) ⟶ Hⁿ(X × F; k)`,
`(a_{p,i}) ↦ ∑ pr₁^* a_{p,i} ⌣ pr₂^* b_{p,i}`, is bijective. -/
theorem lerayHirsch_fst_bijective
    (hfin : ∀ p ≤ n, Finite (ι p)) :
    Function.Bijective
      (lerayHirsch (fst X F) n fun p i ↦ TopCat.singularCohomologyMap (snd X F) p (b p i)) := by
  refine lerayHirsch_bijective_of_mem_serreFibrations TauCeti.TopCat.mem_serreFibrations_fst
    n hfin fun x d hd ↦ ?_
  let e : (fst X F).fiber x ≅ F := isoOfHomeo (TauCeti.TopCat.fstFiberHomeomorph F x)
  have he : (fst X F).fiberι x ≫ snd X F = e.hom := by
    apply TopCat.ext
    intro y
    rw [ConcreteCategory.comp_apply, Hom.fiberι_apply]
    exact (TauCeti.TopCat.fstFiberHomeomorph_apply (F := F) x y).symm
  have h := ((asIso (TopCat.singularCohomologyMap
    (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := 𝟙_ (ModuleCat.{w} k)) e.hom d)).toLinearEquiv
    |>.linearIndependent_and_top_le_span_range_comp_iff (b d)).2 (hb d hd)
  simpa only [Function.comp_def, Iso.toLinearEquiv_apply, asIso_hom, ← he,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply] using h

/-- **The Leray–Hirsch isomorphism for a product**
`⨁_{p + q = n} ⨁_{i : ι p} H^q(X; k) ≃ Hⁿ(X × F; k)`, the linear equivalence given by the
Leray–Hirsch map `TopCat.lerayHirsch` of the projection `X × F ⟶ X`. -/
def lerayHirschProdEquiv
    (hfin : ∀ p ≤ n, Finite (ι p)) :
    (⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1,
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) j.1.val.2) ≃ₗ[k]
      (X ⊗ F).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  LinearEquiv.ofBijective
    (lerayHirsch (fst X F) n fun p i ↦ TopCat.singularCohomologyMap (snd X F) p (b p i))
    (lerayHirsch_fst_bijective X b hb hfin)

@[simp]
lemma lerayHirschProdEquiv_apply
    (hfin : ∀ p ≤ n, Finite (ι p))
    (a : ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1,
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) j.1.val.2) :
    lerayHirschProdEquiv X b hb hfin a =
      lerayHirsch (fst X F) n (fun p i ↦ TopCat.singularCohomologyMap (snd X F) p (b p i)) a :=
  (rfl)

end TopCat
