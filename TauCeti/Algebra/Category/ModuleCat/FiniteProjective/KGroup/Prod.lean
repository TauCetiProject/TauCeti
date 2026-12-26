/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KGroup.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Prod

import TauCeti.Algebra.Category.Ring.FiniteProducts

/-!
# The K-groups of a finite product of rings

The projections of a finite product of rings identify its K-groups with the product of the K-groups
of the factors, in every degree `n ≥ 0`:

```text
K_n(R × S) ≃ K_n(R) × K_n(S),        K_n(Π i, R i) ≃ Π i, K_n(R i).
```

For two factors this follows from the equivalence of finitely generated projective `R × S`-modules
with pairs of modules (`TauCeti.FiniteProjectiveModules.prodExactEquiv`) and the product formula for
the K-groups of exact categories. For a finite family it follows from the case of two factors and
the vanishing of the K-groups of the zero ring, by `TauCeti.bijective_pi_map_evalRingHom`; the index
type may lie in a smaller universe than the rings.

## Main definitions

* `TauCeti.AlgebraicKGroup.prodEquiv R S n`: the isomorphism `K_n(R × S) ≃* K_n(R) × K_n(S)`.
* `TauCeti.AlgebraicKGroup.piEquiv R n`: the isomorphism `K_n(Π i, R i) ≃* Π i, K_n(R i)` for a
  finite family of rings.

## Main results

* `TauCeti.AlgebraicKGroup.prodEquiv_apply`, `TauCeti.AlgebraicKGroup.piEquiv_apply`: the
  components of the isomorphisms are the maps induced by the projections.
* `TauCeti.AlgebraicKGroup.prodEquiv_map_prodMap`, `TauCeti.AlgebraicKGroup.piEquiv_map_piMap`:
  naturality in the factors.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §2.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Elementary properties 6.4,
  pp. IV.55–IV.56.
-/

public section

noncomputable section

open CategoryTheory

universe w u

namespace TauCeti.AlgebraicKGroup

open ExactStructure

/-! ### Two factors -/

section Prod

variable (R S : Type u) [Ring R] [Ring S] (n : ℕ)

-- Instance search does not solve the universe constraint `max ?v ?w = u` of the general instance
-- for products.
local instance : EssentiallySmall.{u}
    ((finiteProjectiveModules R).FullSubcategory × (finiteProjectiveModules S).FullSubcategory) :=
  .mk' ((equivSmallModel.{u} _).prod (equivSmallModel.{u} _))

/-- **The K-groups of a product of two rings.** The two projections identify `K_n(R × S)` with
`K_n(R) × K_n(S)`. -/
def prodEquiv : AlgebraicKGroup (R × S) n ≃* AlgebraicKGroup R n × AlgebraicKGroup S n :=
  (SmallKGroup.mapEquiv.{u} (FiniteProjectiveModules.prodExactEquiv R S) n).trans
    (SmallKGroup.prodEquiv.{u} _ _ n)

/-- The two components of `AlgebraicKGroup.prodEquiv` are the maps induced by the two
projections. -/
@[simp]
theorem prodEquiv_apply (x : AlgebraicKGroup (R × S) n) :
    prodEquiv R S n x = (map (RingHom.fst R S) n x, map (RingHom.snd R S) n x) := by
  have h : (FiniteProjectiveModules.prodExactEquiv R S).equiv.functor =
      FiniteProjectiveModules.prodFunctor R S := by
    rw [FiniteProjectiveModules.prodExactEquiv_equiv, Functor.asEquivalence_functor]
  rw [prodEquiv, MulEquiv.trans_apply, SmallKGroup.prodEquiv_apply, SmallKGroup.mapEquiv_apply,
    map_def, map_def]
  refine Prod.ext (.trans (DFunLike.congr_fun (SmallKGroup.map_comp.{u} _ _ n) x).symm ?_)
    (.trans (DFunLike.congr_fun (SmallKGroup.map_comp.{u} _ _ n) x).symm ?_)
  · exact DFunLike.congr_fun (SmallKGroup.map_eq_of_iso.{u} _ _
      (Functor.isoWhiskerRight (eqToIso h) _ ≪≫ Functor.prod'CompFst _ _) n) x
  · exact DFunLike.congr_fun (SmallKGroup.map_eq_of_iso.{u} _ _
      (Functor.isoWhiskerRight (eqToIso h) _ ≪≫ Functor.prod'CompSnd _ _) n) x

/-- The first projection recovers the first component of `(AlgebraicKGroup.prodEquiv R S n).symm`.
-/
@[simp]
theorem map_fst_prodEquiv_symm (y : AlgebraicKGroup R n × AlgebraicKGroup S n) :
    map (RingHom.fst R S) n ((prodEquiv R S n).symm y) = y.1 :=
  congrArg Prod.fst ((prodEquiv_apply R S n _).symm.trans ((prodEquiv R S n).apply_symm_apply y))

/-- The second projection recovers the second component of
`(AlgebraicKGroup.prodEquiv R S n).symm`. -/
@[simp]
theorem map_snd_prodEquiv_symm (y : AlgebraicKGroup R n × AlgebraicKGroup S n) :
    map (RingHom.snd R S) n ((prodEquiv R S n).symm y) = y.2 :=
  congrArg Prod.snd ((prodEquiv_apply R S n _).symm.trans ((prodEquiv R S n).apply_symm_apply y))

variable {R S}

/-- **Naturality in both factors.** -/
theorem prodEquiv_map_prodMap {R' S' : Type u} [Ring R'] [Ring S'] (f : R →+* R') (g : S →+* S')
    (x : AlgebraicKGroup (R × S) n) :
    prodEquiv R' S' n (map (f.prodMap g) n x) =
      Prod.map (map f n) (map g n) (prodEquiv R S n x) := by
  simp only [prodEquiv_apply, Prod.map_apply, map_map, RingHom.prodMap_def,
    RingHom.fst_comp_prod, RingHom.snd_comp_prod]

end Prod

/-! ### Finite families -/

section Pi

variable {ι : Type w}

variable [Finite ι] (R : ι → Type (max w u)) [∀ i, Ring (R i)] (n : ℕ)

/-- The maps induced by the evaluations identify the K-groups of a finite product with the product
of the K-groups. -/
private theorem bijective_pi_map_evalRingHom :
    Function.Bijective fun (x : AlgebraicKGroup (∀ i, R i) n) i ↦ map (Pi.evalRingHom R i) n x := by
  have : Unique (AlgebraicKGroup PUnit.{max w u + 1} n) := ⟨⟨1⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact TauCeti.bijective_pi_map_evalRingHom.{w, u} (K := (AlgebraicKGroup · n)) (map · n)
    (fun A _ x ↦ by rw [map_id, MonoidHom.id_apply]) (fun g f x ↦ (map_map g f n x).symm)
    (fun A B _ _ ↦ by simpa only [← prodEquiv_apply] using (prodEquiv A B n).bijective) R

/-- **The K-groups of a finite product of rings.** The evaluations identify `K_n(Π i, R i)` with
`Π i, K_n(R i)`. -/
def piEquiv : AlgebraicKGroup (∀ i, R i) n ≃* ∀ i, AlgebraicKGroup (R i) n :=
  .ofBijective (MonoidHom.pi fun i ↦ map (Pi.evalRingHom R i) n) (bijective_pi_map_evalRingHom R n)

/-- The components of `AlgebraicKGroup.piEquiv` are the maps induced by the evaluations. -/
@[simp]
theorem piEquiv_apply (x : AlgebraicKGroup (∀ i, R i) n) (i : ι) :
    piEquiv R n x i = map (Pi.evalRingHom R i) n x :=
  (rfl)

/-- The evaluation at `i` recovers the component at `i` of `(AlgebraicKGroup.piEquiv R n).symm`. -/
@[simp]
theorem map_evalRingHom_piEquiv_symm (y : ∀ i, AlgebraicKGroup (R i) n) (i : ι) :
    map (Pi.evalRingHom R i) n ((piEquiv R n).symm y) = y i := by
  have h := congrFun ((piEquiv R n).apply_symm_apply y) i
  rwa [piEquiv_apply] at h

variable {R} in
/-- **Naturality in the factors.** -/
theorem piEquiv_map_piMap {R' : ι → Type (max w u)} [∀ i, Ring (R' i)] (f : ∀ i, R i →+* R' i)
    (x : AlgebraicKGroup (∀ i, R i) n) (i : ι) :
    piEquiv R' n (map (RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom R i)) n x) i =
      map (f i) n (piEquiv R n x i) := by
  have h : (Pi.evalRingHom R' i).comp (RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom R i)) =
      (f i).comp (Pi.evalRingHom R i) := RingHom.ext fun r ↦ by simp
  rw [piEquiv_apply, piEquiv_apply, map_map, map_map, h]

end Pi

end TauCeti.AlgebraicKGroup
