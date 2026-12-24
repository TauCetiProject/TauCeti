/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.DirectSum
public import TauCeti.RingTheory.Grassmannian.StableLocus

/-!
# The total-lattice embedding of a transition scheme

Let `M` be a module over a commutative ring `R`. A point over an `R`-algebra `A` of the transition
scheme `TauCeti.AlgebraicGeometry.transitionScheme R M q s t α` is a family of submodules
`N j ⊆ A ⊗[R] M`, `j : Fin n`, with finite projective quotients of ranks `q j`, such that `α a`
carries `N (s a)` into `N (t a)` for every transition `a`. The incidence scheme of a periodic
lattice chain is the main example (`TauCeti.AlgebraicGeometry.standardChainScheme`).

Choose a list `e : Fin m → Fin n` of members of the family. The direct sum of the submodules
`N (e i)` is a point of the Grassmannian of `Fin m → M` of quotient rank `∑ i, q (e i)`, which gives
a morphism `TauCeti.AlgebraicGeometry.transitionSchemeTotalHom`

```text
transitionScheme R M q s t α ⟶ G(∑ i, q (e i), Fin m → M).
```

It is a closed immersion if every member of the family occurs in the list. The list may repeat
members: the self-dual segments of a lattice chain used by Kisin and Pappas can be longer than a
period. If a member is omitted, the morphism forgets it, and need not be injective on points.

The image is described by equations on the submodule `T` of `A ⊗[R] (Fin m → M)`
(`TauCeti.AlgebraicGeometry.ker_transitionSchemeTotalHom`). First, `T` is a direct sum of submodules
of quotient ranks `q (e i)`. The other conditions are stability under block operators
`single j ∘ β ∘ proj i`: for `β = α a` whenever `e i = s a` and `e j = t a`, and for `β = 1`
whenever `e i = e j`, which makes the summands of a repeated member agree. Over an affine base these
conditions are the vanishing of the ideal `Module.Grassmannian.totalTransitionLocus`.

## Main definitions

* `Module.Grassmannian.totalTransitionLocus`: the ideal of the conditions above for a point of the
  Grassmannian of `Fin m → M`.
* `TauCeti.AlgebraicGeometry.transitionSchemeTotalHom`: the total-lattice morphism along `e`.
* `TauCeti.AlgebraicGeometry.transitionSchemeTotalLocus`: the ideal sheaf glued from
  `Module.Grassmannian.totalTransitionLocus`.

## Main results

* `Module.Grassmannian.totalTransitionLocus_eq_bot_iff`: for surjective `e`, the ideal vanishes
  exactly on the direct sums of compatible families.
* `TauCeti.AlgebraicGeometry.comp_transitionSchemeTotalHom`: the total-lattice morphism on points.
* `TauCeti.AlgebraicGeometry.isClosedImmersion_transitionSchemeTotalHom`: for surjective `e`, the
  total-lattice morphism is a closed immersion.
* `TauCeti.AlgebraicGeometry.ker_transitionSchemeTotalHom`: for surjective `e`, its image is the
  closed subscheme of `TauCeti.AlgebraicGeometry.transitionSchemeTotalLocus`.

## References

* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.15, for the direct sum of the lattices of a chain segment.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Lemma 2.3.1, for the direct-sum embedding of a product of Grassmannians.
-/

public section

universe u v w

open TensorProduct
open scoped Module.Grassmannian

/-! ### The equations of the direct sums of compatible families -/

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {m n : ℕ}
  (q : Fin n → ℕ) {ι : Type*} (s t : ι → Fin n) (α : ι → Module.End R M) (e : Fin m → Fin n)
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The **total transition locus** of a point `T` of the Grassmannian of `Fin m → M` of quotient
rank `∑ i, q (e i)`: the ideal cutting out the conditions that `T` is a direct sum of submodules of
quotient ranks `q (e i)`, that `α a` carries the `i`th summand into the `j`th one if `e i = s a` and
`e j = t a`, and that the `i`th summand lies in the `j`th one if `e i = e j`. -/
noncomputable def totalTransitionLocus (T : G(∑ i, q (e i), A ⊗[R] (Fin m → M); A)) : Ideal A :=
  T.piLocus (q ∘ e) ⊔
    (⨆ c : {c : ι × Fin m × Fin m // e c.2.1 = s c.1 ∧ e c.2.2 = t c.1},
      T.stableLocus (LinearMap.single R (fun _ ↦ M) c.val.2.2 ∘ₗ α c.val.1 ∘ₗ
        LinearMap.proj c.val.2.1)) ⊔
    ⨆ c : {c : Fin m × Fin m // e c.1 = e c.2},
      T.stableLocus (LinearMap.single R (fun _ ↦ M) c.val.2 ∘ₗ LinearMap.proj c.val.1)

/-- The total transition locus is the sum of the direct-sum locus, of the stable loci of the
transitions and of the stable loci comparing the summands of a repeated member. -/
theorem totalTransitionLocus_def (T : G(∑ i, q (e i), A ⊗[R] (Fin m → M); A)) :
    totalTransitionLocus q s t α e T = T.piLocus (q ∘ e) ⊔
      (⨆ c : {c : ι × Fin m × Fin m // e c.2.1 = s c.1 ∧ e c.2.2 = t c.1},
        T.stableLocus (LinearMap.single R (fun _ ↦ M) c.val.2.2 ∘ₗ α c.val.1 ∘ₗ
          LinearMap.proj c.val.2.1)) ⊔
      ⨆ c : {c : Fin m × Fin m // e c.1 = e c.2},
        T.stableLocus (LinearMap.single R (fun _ ↦ M) c.val.2 ∘ₗ LinearMap.proj c.val.1) :=
  (rfl)

/-- **The formation of the total transition locus commutes with base change.** -/
@[simp]
theorem totalTransitionLocus_map (f : A →ₐ[R] B)
    (T : G(∑ i, q (e i), A ⊗[R] (Fin m → M); A)) :
    totalTransitionLocus q s t α e (map f T) = (totalTransitionLocus q s t α e T).map f := by
  simp only [totalTransitionLocus, piLocus_map, stableLocus_map, Ideal.map_iSup, Ideal.map_sup]

variable {q s t α e}

/-- **The points of the total transition locus.** If every member of the family occurs in the list
`e`, the total transition locus of `T` vanishes exactly when `T` is the direct sum of the submodules
`N (e i)` for a family `N` compatible with the transitions `α`. -/
theorem totalTransitionLocus_eq_bot_iff (he : Function.Surjective e)
    (T : G(∑ i, q (e i), A ⊗[R] (Fin m → M); A)) :
    totalTransitionLocus q s t α e T = ⊥ ↔
      ∃ N : {N : ∀ j, G(q j, A ⊗[R] M; A) //
        ∀ a, (N (s a)).toSubmodule.map ((α a).baseChange A) ≤ (N (t a)).toSubmodule},
        piBaseChange (k := fun i ↦ q (e i)) (fun i ↦ N.val (e i)) = T := by
  -- stability under `single j ∘ proj i` says that the `i`th summand lies in the `j`th one
  have hid (P : ∀ i, G((q ∘ e) i, A ⊗[R] M; A)) (i j : Fin m) :
      (piBaseChange (M := fun _ ↦ M) P).stableLocus
          (LinearMap.single R (fun _ ↦ M) j ∘ₗ LinearMap.proj i) = ⊥ ↔
        (P i).toSubmodule ≤ (P j).toSubmodule := by
    simpa using stableLocus_piBaseChange_eq_bot_iff (M := fun _ ↦ M) P (i := i) (j := j)
      LinearMap.id
  simp only [totalTransitionLocus, sup_eq_bot_iff, iSup_eq_bot, piLocus_eq_bot_iff, Subtype.forall,
    Prod.forall]
  constructor
  · rintro ⟨⟨⟨P, rfl⟩, htrans⟩, hrep⟩
    simp only [hid, stableLocus_piBaseChange_eq_bot_iff] at htrans hrep
    -- summands of the same member of the family agree, so they descend to a family on `Fin n`
    have hdesc (j : Fin n) : ∃ N : G(q j, A ⊗[R] M; A),
        ∀ i, e i = j → (P i).toSubmodule = N.toSubmodule := by
      obtain ⟨i₀, rfl⟩ := he j
      exact ⟨P i₀, fun i hi ↦ le_antisymm (hrep i i₀ hi) (hrep i₀ i hi.symm)⟩
    choose N hN using hdesc
    refine ⟨⟨N, fun a ↦ ?_⟩, congrArg _ (funext fun i ↦ ext (hN _ i rfl).symm)⟩
    obtain ⟨i, hi⟩ := he (s a)
    obtain ⟨j, hj⟩ := he (t a)
    rw [← hN _ i hi, ← hN _ j hj]
    exact htrans a i j ⟨hi, hj⟩
  · rintro ⟨N, rfl⟩
    simp only [hid, stableLocus_piBaseChange_eq_bot_iff]
    have hN {j j' : Fin n} (h : j = j') : (N.val j).toSubmodule = (N.val j').toSubmodule := by
      rw [h]
    exact ⟨⟨⟨_, rfl⟩, fun a i j h ↦ (Submodule.map_mono (hN h.1).le).trans
      ((N.property a).trans (hN h.2).ge)⟩, fun i j h ↦ (hN h).le⟩

end Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

open CategoryTheory Limits _root_.AlgebraicGeometry Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {m n : ℕ}
  {q : Fin n → ℕ} {ι : Type*} {s t : ι → Fin n} {α : ι → Module.End R M} (e : Fin m → Fin n)

/-! ### The total-lattice morphism -/

variable (R M q s t α) in
/-- **The total-lattice morphism of a transition scheme** along a list `e` of members of the
family: it sends a compatible family `N` over an `R`-algebra `A` to the direct sum
`∏ i, N (e i) ⊆ A ⊗[R] (Fin m → M)`
(`TauCeti.AlgebraicGeometry.comp_transitionSchemeTotalHom`). It is the inclusion into the product of
Grassmannians, followed by the reindexing along `e` and by the direct-sum embedding. -/
noncomputable def transitionSchemeTotalHom :
    (transitionScheme R M q s t α).left ⟶ scheme R (Fin m → M) (∑ i, q (e i)) :=
  (transitionSchemeι R M q s t α ≫ flagGrassmannianProductMap R M q e).left ≫
    flagGrassmannianProductPiHom R M (q ∘ e)

/-- The total-lattice morphism is the inclusion into the product of Grassmannians, followed by the
reindexing along `e` and by the direct-sum embedding. -/
theorem transitionSchemeTotalHom_def :
    transitionSchemeTotalHom R M q s t α e =
      (transitionSchemeι R M q s t α ≫ flagGrassmannianProductMap R M q e).left ≫
        flagGrassmannianProductPiHom R M (q ∘ e) :=
  (rfl)

/-- The total-lattice morphism is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem transitionSchemeTotalHom_toSpec :
    transitionSchemeTotalHom R M q s t α e ≫ toSpec R (Fin m → M) (∑ i, q (e i)) =
      (transitionScheme R M q s t α).hom := by
  rw [transitionSchemeTotalHom, Category.assoc]
  -- the ranks `q (e i)` are the values of `q ∘ e`
  exact (congrArg _ (flagGrassmannianProductPiHom_toSpec (q := q ∘ e))).trans (Over.w _)

/-- **The total-lattice morphism on points.** The point `g` of the transition scheme, followed by
the total-lattice morphism, classifies the direct sum of the members `e i` of the family classified
by `g`. -/
theorem comp_transitionSchemeTotalHom {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ transitionScheme R M q s t α) :
    g.left ≫ transitionSchemeTotalHom R M q s t α e =
      toSchemeHom (piBaseChange (k := fun i ↦ q (e i))
        fun i ↦ (transitionSchemeHomEquiv g).val (e i)) := by
  have h : g.left ≫ transitionSchemeTotalHom R M q s t α e =
      (g ≫ transitionSchemeι R M q s t α ≫ flagGrassmannianProductMap R M q e).left ≫
        flagGrassmannianProductPiHom R M (q ∘ e) := by
    rw [transitionSchemeTotalHom, Over.comp_left g, Category.assoc]
  rw [h, comp_flagGrassmannianProductPiHom (A := A) _ (Over.w _), Over.homMk_eta]
  refine congrArg toSchemeHom (congrArg piBaseChange (funext fun i ↦ ?_))
  -- both members are classified by the `e i`th projection of `g`
  apply toSchemeHom_injective
  simp

/-- The morphism classifying a compatible family `N`, followed by the total-lattice morphism,
classifies the direct sum of the `N (e i)`. -/
@[reassoc (attr := simp)]
theorem transitionSchemeHomEquiv_symm_comp_transitionSchemeTotalHom {A : Type u} [CommRing A]
    [Algebra R A] (N : {N : ∀ i, G(q i, A ⊗[R] M; A) //
      ∀ a, (N (s a)).toSubmodule.map ((α a).baseChange A) ≤ (N (t a)).toSubmodule}) :
    (transitionSchemeHomEquiv.symm N).left ≫ transitionSchemeTotalHom R M q s t α e =
      toSchemeHom (piBaseChange (k := fun i ↦ q (e i)) fun i ↦ N.val (e i)) := by
  rw [comp_transitionSchemeTotalHom, Equiv.apply_symm_apply]

variable {e}

/-- **The total-lattice embedding.** If every member of the family occurs in the list `e`, the
total-lattice morphism is a closed immersion. -/
theorem isClosedImmersion_transitionSchemeTotalHom (he : Function.Surjective e) :
    IsClosedImmersion (transitionSchemeTotalHom R M q s t α e) := by
  have := isClosedImmersion_flagGrassmannianProductMap_left R M q he
  rw [transitionSchemeTotalHom, Over.comp_left]
  infer_instance

/-! ### The image of the total-lattice morphism -/

variable (R M q s t α e) in
/-- The ideal sheaf on `G(∑ i, q (e i), Fin m → M)` glued from the total transition loci
`Module.Grassmannian.totalTransitionLocus` of points. For surjective `e` it cuts out the image of
the total-lattice morphism (`TauCeti.AlgebraicGeometry.ker_transitionSchemeTotalHom`). -/
noncomputable def transitionSchemeTotalLocus :
    (scheme R (Fin m → M) (∑ i, q (e i))).IdealSheafData :=
  schemeIdealLocus (R := R) (M := Fin m → M) (k := ∑ i, q (e i))
    (fun T ↦ totalTransitionLocus q s t α e T) fun f T ↦ totalTransitionLocus_map q s t α e f T

/-- **The universal property of the total transition locus.** If every member of the family occurs
in the list `e`, the morphism classifying a point `T` factors through the total transition locus
exactly when `T` is the direct sum of the `N (e i)` for a compatible family `N`. -/
theorem transitionSchemeTotalLocus_le_ker_toSchemeHom_iff (he : Function.Surjective e) {A : Type u}
    [CommRing A] [Algebra R A] (T : G(∑ i, q (e i), A ⊗[R] (Fin m → M); A)) :
    transitionSchemeTotalLocus R M q s t α e ≤ (toSchemeHom T).ker ↔
      ∃ N : {N : ∀ j, G(q j, A ⊗[R] M; A) //
        ∀ a, (N (s a)).toSubmodule.map ((α a).baseChange A) ≤ (N (t a)).toSubmodule},
        piBaseChange (k := fun i ↦ q (e i)) (fun i ↦ N.val (e i)) = T :=
  (schemeIdealLocus_le_ker_toSchemeHom_iff (R := R) (M := Fin m → M) (k := ∑ i, q (e i))
    (fun T ↦ totalTransitionLocus q s t α e T) (fun f T ↦ totalTransitionLocus_map q s t α e f T)
    T).trans (totalTransitionLocus_eq_bot_iff he T)

/-- **The image of the total-lattice embedding.** If every member of the family occurs in the list
`e`, the ideal sheaf of the total-lattice embedding is that of the total transition locus. -/
theorem ker_transitionSchemeTotalHom (he : Function.Surjective e) :
    (transitionSchemeTotalHom R M q s t α e).ker = transitionSchemeTotalLocus R M q s t α e := by
  refine ker_eq_schemeIdealLocus (R := R) (M := Fin m → M) (k := ∑ i, q (e i)) _ _ _
    fun {A} _ _ T ↦ (totalTransitionLocus_eq_bot_iff he T).trans ⟨?_, ?_⟩
  · rintro ⟨N, rfl⟩
    exact ⟨_, transitionSchemeHomEquiv_symm_comp_transitionSchemeTotalHom e N⟩
  · rintro ⟨g, hg⟩
    -- a lift of a point over `Spec R` is a point over `Spec R`
    have hw : g ≫ (transitionScheme R M q s t α).hom =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
      rw [← transitionSchemeTotalHom_toSpec e, reassoc_of% hg, toSchemeHom_toSpec]
    exact ⟨transitionSchemeHomEquiv (Over.homMk g hw),
      toSchemeHom_injective ((comp_transitionSchemeTotalHom e (Over.homMk g hw)).symm.trans hg)⟩

end TauCeti.AlgebraicGeometry
