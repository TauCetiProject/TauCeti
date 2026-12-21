/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.GroupTheory.FreeGroup.MarkedTuple

/-!
# The invariant word algebra as a colimit of invariant functions on crossed cocycles

Let `N` be a group functor on commutative `k`-algebras with an action of an abstract group `Q`, and
let `q : Γ →* Q` be a homomorphism of groups. For a homomorphism `η : Δ →* Q`, the crossed cocycles
of `Δ` with values in `N` form a functor on commutative `k`-algebras, and `N` acts on it by gauge
transformations. This file studies the algebra `cocycleInvariants N φ hφ η` of the natural functions
on this functor that are invariant under gauge transformations.

A marked tuple `X` in `Γ` is a homomorphism from a free group `F_n` to `Γ`, so it gives the algebra
of invariant functions for `F_n → Γ → Q`. These algebras form a diagram on the category of marked
tuples. The main result is that `InvariantWordAlgebra N φ hφ q`, which is defined by generators and
relations, is the colimit of this diagram. Fargues and Scholze define the excursion algebra as such
a colimit. Here a function on crossed cocycles is a function on points that is natural in the
coefficient algebra.

The key step is that an invariant function on the crossed cocycles of `F_n` is the restriction of an
invariant function on all `n`-tuples in `N ⋊ Q`: extend it by zero to the tuples with other
components in `Q`.

## Main definitions

* `TauCeti.InvariantWordAlgebra.cocycleInvariants`: the natural invariant functions on crossed
  cocycles.
* `TauCeti.InvariantWordAlgebra.cocycleInvariantsMap`: the pullback of invariant functions along
  the restriction of crossed cocycles to a homomorphism over `Q`.
* `TauCeti.InvariantWordAlgebra.toCocycleInvariants`: the restriction of invariant functions on
  tuples to crossed cocycles of a free group.
* `TauCeti.InvariantWordAlgebra.ιCocycle`: the structure maps of the colimit.
* `TauCeti.InvariantWordAlgebra.descCocycle`: the map out of the colimit that a compatible family
  induces.
* `TauCeti.InvariantWordAlgebra.cocycleInvariantsFunctor` and
  `TauCeti.InvariantWordAlgebra.cocycleInvariantsCocone`: the diagram and its cocone.

## Main results

* `TauCeti.InvariantWordAlgebra.toCocycleInvariants_surjective`: extension by zero.
* `TauCeti.InvariantWordAlgebra.descCocycle_comp_ιCocycle` and
  `TauCeti.InvariantWordAlgebra.algHom_ext_ιCocycle`: the universal property, for algebras in every
  universe.
* `TauCeti.InvariantWordAlgebra.isColimitCocycleInvariantsCocone`: the cocone is a colimit.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Definition VIII.3.4 and Section VIII.4.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w a b

namespace TauCeti.InvariantWordAlgebra

noncomputable section

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))

section Invariants

variable {Δ Δ' Δ'' : Type*} [Monoid Δ] [Monoid Δ'] [Monoid Δ'']

/-- The algebra of the functions on crossed cocycles of `Δ` with values in `N`, for the action
through `η : Δ →* Q`, that are natural in the coefficient algebra and invariant under gauge
transformations by points of `N`. -/
def cocycleInvariants (η : Δ →* Q) :
    Subalgebra k (∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R) where
  carrier := {f | (∀ {R S : CommAlgCat.{a} k} (a : R ⟶ S) (c : CrossedCocycle ((φ R).comp η)),
    a.hom (f R c) = f S (c.map (N.map a).hom fun δ n ↦ hφ a (η δ) n)) ∧
    ∀ R (g : N.obj R) (c : CrossedCocycle ((φ R).comp η)), f R (g • c) = f R c}
  add_mem' := by
    rintro f h ⟨hf, hf'⟩ ⟨hh, hh'⟩
    exact ⟨fun a c ↦ (map_add a.hom _ _).trans (congrArg₂ (· + ·) (hf a c) (hh a c)),
      fun R g c ↦ congrArg₂ (· + ·) (hf' R g c) (hh' R g c)⟩
  mul_mem' := by
    rintro f h ⟨hf, hf'⟩ ⟨hh, hh'⟩
    exact ⟨fun a c ↦ (map_mul a.hom _ _).trans (congrArg₂ (· * ·) (hf a c) (hh a c)),
      fun R g c ↦ congrArg₂ (· * ·) (hf' R g c) (hh' R g c)⟩
  algebraMap_mem' r := ⟨fun a _ ↦ a.hom.commutes r, fun _ _ _ ↦ rfl⟩

variable {N φ hφ} in
/-- A function on crossed cocycles is in `cocycleInvariants` if it is natural in the algebra and
invariant under gauge transformations. -/
@[simp]
theorem mem_cocycleInvariants {η : Δ →* Q}
    {f : ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R} :
    f ∈ cocycleInvariants N φ hφ η ↔
      (∀ {R S : CommAlgCat.{a} k} (a : R ⟶ S) (c : CrossedCocycle ((φ R).comp η)),
        a.hom (f R c) = f S (c.map (N.map a).hom fun δ n ↦ hφ a (η δ) n)) ∧
      ∀ R (g : N.obj R) (c : CrossedCocycle ((φ R).comp η)), f R (g • c) = f R c :=
  Iff.rfl

variable {η : Δ →* Q} {η' : Δ' →* Q} {η'' : Δ'' →* Q}

/-- The restriction of a crossed cocycle along a homomorphism `f` over `Q`. The actions of `Δ` for
`η` and for `η'.comp f` are equal only by `h`, so this is `CrossedCocycle.comap` up to the change of
the action. -/
private def restrict {R : CommAlgCat.{a} k} (f : Δ →* Δ') (h : η'.comp f = η)
    (c : CrossedCocycle ((φ R).comp η')) : CrossedCocycle ((φ R).comp η) :=
  .ofSemidirectHom (c.toSemidirectHom.comp f)
    (by rw [← MonoidHom.comp_assoc, CrossedCocycle.rightHom_comp_toSemidirectHom, h])

@[simp]
private theorem restrict_apply {R : CommAlgCat.{a} k} (f : Δ →* Δ') (h : η'.comp f = η)
    (c : CrossedCocycle ((φ R).comp η')) (δ : Δ) : restrict N φ f h c δ = c (f δ) := by
  rw [restrict, CrossedCocycle.ofSemidirectHom_apply, MonoidHom.comp_apply,
    CrossedCocycle.left_toSemidirectHom]

private theorem toSemidirectHom_restrict {R : CommAlgCat.{a} k} (f : Δ →* Δ') (h : η'.comp f = η)
    (c : CrossedCocycle ((φ R).comp η')) (δ : Δ) :
    (restrict N φ f h c).toSemidirectHom δ = c.toSemidirectHom (f δ) :=
  SemidirectProduct.ext (by simp) (by simp [← h])

/-- The pullback of invariant functions along the restriction of crossed cocycles to a homomorphism
`f : Δ →* Δ'` over `Q`. -/
def cocycleInvariantsMap (f : Δ →* Δ') (h : η'.comp f = η) :
    cocycleInvariants N φ hφ η →ₐ[k] cocycleInvariants N φ hφ η' where
  toFun F := ⟨fun R c ↦ F.val R (restrict N φ f h c),
    fun a c ↦ (F.property.1 a _).trans <| congrArg (F.val _) <| CrossedCocycle.ext fun δ ↦ by simp,
    fun R g c ↦ Eq.trans (congrArg (F.val R) <| CrossedCocycle.ext fun δ ↦ by simp [← h])
      (F.property.2 R g _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The value of `cocycleInvariantsMap f h F` at `c` is the value of `F` at the crossed cocycle
`c ∘ f`. -/
theorem cocycleInvariantsMap_apply (f : Δ →* Δ') (h : η'.comp f = η)
    (F : cocycleInvariants N φ hφ η) (R : CommAlgCat.{a} k) (c : CrossedCocycle ((φ R).comp η'))
    (c' : CrossedCocycle ((φ R).comp η)) (hc : ∀ δ, c' δ = c (f δ)) :
    (cocycleInvariantsMap N φ hφ f h F).val R c = F.val R c' :=
  congrArg (F.val R) (CrossedCocycle.ext fun δ ↦ by rw [restrict_apply, hc])

/-- The pullback along the identity is the identity. -/
@[simp]
theorem cocycleInvariantsMap_id :
    cocycleInvariantsMap N φ hφ (MonoidHom.id Δ) (MonoidHom.comp_id η) = AlgHom.id k _ :=
  AlgHom.ext fun F ↦ Subtype.ext <| funext fun R ↦ funext fun c ↦
    cocycleInvariantsMap_apply N φ hφ _ _ F R c c fun _ ↦ rfl

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem cocycleInvariantsMap_comp (f : Δ →* Δ') (h : η'.comp f = η) (g : Δ' →* Δ'')
    (h' : η''.comp g = η') :
    cocycleInvariantsMap N φ hφ (g.comp f) (by rw [← MonoidHom.comp_assoc, h', h]) =
      (cocycleInvariantsMap N φ hφ g h').comp (cocycleInvariantsMap N φ hφ f h) :=
  AlgHom.ext fun F ↦ Subtype.ext <| funext fun R ↦ funext fun c ↦
    cocycleInvariantsMap_apply N φ hφ _ _ F R c _ fun δ ↦ by simp

end Invariants

section FreeGroup

variable {m n : ℕ}

private theorem points_map_toSemidirectHom {η : FreeGroup (Fin n) →* Q} {R S : CommAlgCat.{a} k}
    (a : R ⟶ S) (c : CrossedCocycle ((φ R).comp η)) (w : FreeGroup (Fin n)) :
    (points N φ hφ).map a (c.toSemidirectHom w) =
      (c.map (N.map a).hom fun δ n ↦ hφ a (η δ) n).toSemidirectHom w := by
  have h : (⟨N.map a (c.toSemidirectHom w).left, (c.toSemidirectHom w).right⟩ :
      N.obj S ⋊[φ S] Q) = (c.map (N.map a).hom fun δ n ↦ hφ a (η δ) n).toSemidirectHom w :=
    SemidirectProduct.ext (by simp) (by simp)
  -- The points of the semidirect product functor are pairs, on which `a` acts by components.
  exact h

/-- The restriction of an invariant function on `n`-tuples in `N ⋊ Q` to the crossed cocycles of the
free group `F_n`: a crossed cocycle `c` gives the tuple of the elements `(c x, η x)` for the
generators `x`. -/
def toCocycleInvariants (η : FreeGroup (Fin n) →* Q) :
    invariants N φ hφ n →ₐ[k] cocycleInvariants N φ hφ η where
  toFun F := ⟨fun R c ↦ F.val R (c.toSemidirectHom ∘ FreeGroup.of),
    fun a c ↦ ((mem_invariants.mp F.property).1 a _).trans <| congrArg (F.val _) <|
      funext fun i ↦ points_map_toSemidirectHom N φ hφ a c (FreeGroup.of i),
    fun R g c ↦ Eq.trans (congrArg (F.val R) <| funext fun i ↦
      CrossedCocycle.toSemidirectHom_smul g c (FreeGroup.of i))
        ((mem_invariants.mp F.property).2 R g _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The value of the restriction of `F` at a crossed cocycle is the value of `F` at the tuple of
the images of the generators in `N ⋊ Q`. -/
@[simp]
theorem toCocycleInvariants_apply (η : FreeGroup (Fin n) →* Q) (F : invariants N φ hφ n)
    (R : CommAlgCat.{a} k) (c : CrossedCocycle ((φ R).comp η)) :
    (toCocycleInvariants N φ hφ η F).val R c = F.val R (c.toSemidirectHom ∘ FreeGroup.of) :=
  (rfl)

/-- The crossed cocycle of a tuple with the components of `η` in `Q`. -/
private def ofTuple {η : FreeGroup (Fin n) →* Q} {R : CommAlgCat.{a} k}
    (x : Fin n → N.obj R ⋊[φ R] Q) (hx : ∀ i, (x i).right = η (FreeGroup.of i)) :
    CrossedCocycle ((φ R).comp η) :=
  .ofSemidirectHom (FreeGroup.lift x) (FreeGroup.ext_hom _ _ fun i ↦ by simp [hx])

private theorem ofTuple_of {η : FreeGroup (Fin n) →* Q} {R : CommAlgCat.{a} k}
    (x : Fin n → N.obj R ⋊[φ R] Q) (hx : ∀ i, (x i).right = η (FreeGroup.of i)) (i : Fin n) :
    ofTuple N φ x hx (FreeGroup.of i) = (x i).left := by
  simp [ofTuple]

private theorem toSemidirectHom_ofTuple {η : FreeGroup (Fin n) →* Q} {R : CommAlgCat.{a} k}
    (x : Fin n → N.obj R ⋊[φ R] Q) (hx : ∀ i, (x i).right = η (FreeGroup.of i)) :
    (ofTuple N φ x hx).toSemidirectHom ∘ FreeGroup.of = x :=
  funext fun i ↦ SemidirectProduct.ext (by simp [ofTuple_of]) (by simp [hx])

private theorem ofTuple_eq {η : FreeGroup (Fin n) →* Q} {R : CommAlgCat.{a} k}
    (x : Fin n → N.obj R ⋊[φ R] Q) (hx : ∀ i, (x i).right = η (FreeGroup.of i))
    (c : CrossedCocycle ((φ R).comp η)) (hc : ∀ i, (x i).left = c (FreeGroup.of i)) :
    ofTuple N φ x hx = c :=
  CrossedCocycle.ext_of_closure_eq_top (FreeGroup.closure_range_of _) <| by
    rintro _ ⟨i, rfl⟩
    rw [ofTuple_of, hc]

section Extend

variable {N φ hφ} {η : FreeGroup (Fin n) →* Q} (F : cocycleInvariants N φ hφ η)
  {R : CommAlgCat.{a} k}

open scoped Classical in
/-- The extension by zero of an invariant function on crossed cocycles to all tuples. -/
private def extend (R : CommAlgCat.{a} k) (x : Fin n → (points N φ hφ).obj R) : R :=
  if hx : ∀ i, (x i).right = η (FreeGroup.of i) then F.val R (ofTuple N φ x hx) else 0

private theorem extend_eq (x : Fin n → (points N φ hφ).obj R)
    (hx : ∀ i, (x i).right = η (FreeGroup.of i)) (c : CrossedCocycle ((φ R).comp η))
    (hc : ∀ i, (x i).left = c (FreeGroup.of i)) : extend F R x = F.val R c :=
  (dite_eq_left hx).trans (congrArg (F.val R) (ofTuple_eq N φ x hx c hc))

private theorem extend_eq_zero (x : Fin n → (points N φ hφ).obj R)
    (hx : ¬∀ i, (x i).right = η (FreeGroup.of i)) : extend F R x = 0 :=
  dite_eq_right hx

private theorem extend_mem : extend F ∈ invariants N φ hφ n := by
  refine mem_invariants.mpr ⟨fun {R S} a x ↦ ?_, fun R g x ↦ ?_⟩
  · -- The map `a` does not change the components in `Q`.
    by_cases hx : ∀ i, (x i).right = η (FreeGroup.of i)
    · have h (i : Fin n) : N.map a (x i).left =
          (ofTuple N φ x hx).map (α' := (φ S).comp η) (N.map a).hom (fun δ n ↦ hφ a (η δ) n)
            (FreeGroup.of i) :=
        (congrArg (N.map a) (ofTuple_of N φ x hx i)).symm.trans
          (CrossedCocycle.map_apply _ _ _ _).symm
      exact (congrArg a.hom (extend_eq F x hx _ fun i ↦ (ofTuple_of N φ x hx i).symm)).trans <|
        (F.property.1 a _).trans (extend_eq F ((points N φ hφ).map a ∘ x) hx _ h).symm
    · exact (congrArg a.hom (extend_eq_zero F x hx)).trans <|
        (map_zero a.hom).trans (extend_eq_zero F ((points N φ hφ).map a ∘ x) hx).symm
  · have h (y : N.obj R ⋊[φ R] Q) : (MulAut.conj (SemidirectProduct.inl g) y).right = y.right := by
      simp
    by_cases hx : ∀ i, (x i).right = η (FreeGroup.of i)
    · refine (extend_eq F _ (fun i ↦ (h (x i)).trans (hx i)) (g • ofTuple N φ x hx)
        fun i ↦ ?_).trans <| (F.property.2 R g _).trans
          (extend_eq F x hx _ fun i ↦ (ofTuple_of N φ x hx i).symm).symm
      have e := CrossedCocycle.toSemidirectHom_smul g (ofTuple N φ x hx) (FreeGroup.of i)
      have e' : (ofTuple N φ x hx).toSemidirectHom (FreeGroup.of i) = x i :=
        congrFun (toSemidirectHom_ofTuple N φ x hx) i
      rw [e'] at e
      exact (congrArg SemidirectProduct.left e).symm.trans (CrossedCocycle.left_toSemidirectHom _ _)
    · exact (extend_eq_zero F _ fun h' ↦ hx fun i ↦ (h (x i)).symm.trans (h' i)).trans
        (extend_eq_zero F x hx).symm

end Extend

/-- Every invariant function on the crossed cocycles of a free group is the restriction of an
invariant function on tuples: its extension by zero. -/
theorem toCocycleInvariants_surjective (η : FreeGroup (Fin n) →* Q) :
    Function.Surjective (toCocycleInvariants N φ hφ η) := fun F ↦
  ⟨⟨extend F, extend_mem F⟩, Subtype.ext <| funext fun _ ↦ funext fun c ↦
    extend_eq F _ (fun _ ↦ c.right_toSemidirectHom _) c fun _ ↦ c.left_toSemidirectHom _⟩

/-- The pullback of the restriction of `F` along a homomorphism of free groups is the restriction of
the pullback of `F` along the words that this homomorphism assigns to the generators. -/
@[simp]
theorem cocycleInvariantsMap_toCocycleInvariants {η : FreeGroup (Fin m) →* Q}
    {η' : FreeGroup (Fin n) →* Q} (f : FreeGroup (Fin m) →* FreeGroup (Fin n))
    (h : η'.comp f = η) (F : invariants N φ hφ m) :
    cocycleInvariantsMap N φ hφ f h (toCocycleInvariants N φ hφ η F) =
      toCocycleInvariants N φ hφ η' (substitute N φ hφ (f ∘ FreeGroup.of) F) := by
  refine Subtype.ext <| funext fun R ↦ funext fun c ↦ ?_
  have e : FreeGroup.lift (c.toSemidirectHom ∘ FreeGroup.of) = c.toSemidirectHom :=
    FreeGroup.lift.apply_symm_apply _
  rw [toCocycleInvariants_apply, substitute_apply]
  exact congrArg (F.val R) <| funext fun i ↦
    (toSemidirectHom_restrict N φ f h c _).trans (DFunLike.congr_fun e (f (FreeGroup.of i))).symm

end FreeGroup

section Colimit

variable {Γ : Type w} [Group Γ] (q : Γ →* Q) {m n : ℕ}

/-- Two invariant functions on tuples with the same restriction to the crossed cocycles of `F_n`
have the same class at the tuple of the generators. -/
private theorem ι_eq_of_toCocycleInvariants_eq (μ : FreeGroup (Fin n) →* Γ)
    {F F' : invariants N φ hφ n}
    (e : toCocycleInvariants N φ hφ (q.comp μ) F = toCocycleInvariants N φ hφ (q.comp μ) F') :
    ι N φ hφ q (μ ∘ FreeGroup.of) F = ι N φ hφ q (μ ∘ FreeGroup.of) F' :=
  ι_comp_eq (μ ∘ FreeGroup.of) id F F' fun R x hx ↦ by
    have h : F.val R ((ofTuple N φ (η := q.comp μ) x hx).toSemidirectHom ∘ FreeGroup.of) =
        F'.val R ((ofTuple N φ (η := q.comp μ) x hx).toSemidirectHom ∘ FreeGroup.of) :=
      congrArg (fun G : cocycleInvariants N φ hφ (q.comp μ) ↦ G.val R (ofTuple N φ x hx)) e
    have e' := toSemidirectHom_ofTuple N φ (η := q.comp μ) x hx
    exact (congrArg (F.val R) e').symm.trans (h.trans (congrArg (F'.val R) e'))

/-- The structure map of the colimit at a homomorphism `μ` from a free group to `Γ`. It sends the
restriction of an invariant function on tuples to the class of this function at the tuple of the
images of the generators (`ιCocycle_toCocycleInvariants`). -/
def ιCocycle (μ : FreeGroup (Fin n) →* Γ) :
    cocycleInvariants N φ hφ (q.comp μ) →ₐ[k] InvariantWordAlgebra N φ hφ q :=
  AlgHom.liftOfSurjective _ (toCocycleInvariants_surjective N φ hφ (q.comp μ))
    (ι N φ hφ q (μ ∘ FreeGroup.of)) fun F hF ↦ by
      rw [RingHom.mem_ker] at hF ⊢
      exact (ι_eq_of_toCocycleInvariants_eq N φ hφ q μ (hF.trans (map_zero _).symm)).trans
        (map_zero _)

/-- The structure map sends the restriction of `F` to the class of `F`. -/
@[simp]
theorem ιCocycle_toCocycleInvariants (μ : FreeGroup (Fin n) →* Γ) (F : invariants N φ hφ n) :
    ιCocycle N φ hφ q μ (toCocycleInvariants N φ hφ (q.comp μ) F) =
      ι N φ hφ q (μ ∘ FreeGroup.of) F :=
  AlgHom.liftOfSurjective_apply _ _ _ _ F

/-- The structure maps are compatible with homomorphisms of free groups over `Γ`. -/
@[simp]
theorem ιCocycle_cocycleInvariantsMap {μ : FreeGroup (Fin m) →* Γ} {ν : FreeGroup (Fin n) →* Γ}
    (f : FreeGroup (Fin m) →* FreeGroup (Fin n)) (h : ν.comp f = μ)
    (h' : (q.comp ν).comp f = q.comp μ) (F : cocycleInvariants N φ hφ (q.comp μ)) :
    ιCocycle N φ hφ q ν (cocycleInvariantsMap N φ hφ f h' F) = ιCocycle N φ hφ q μ F := by
  obtain ⟨F, rfl⟩ := toCocycleInvariants_surjective N φ hφ (q.comp μ) F
  rw [cocycleInvariantsMap_toCocycleInvariants, ιCocycle_toCocycleInvariants,
    ιCocycle_toCocycleInvariants, ι_substitute]
  refine congrArg (fun γ ↦ ι N φ hφ q γ F) <| funext fun i ↦ ?_
  have e : FreeGroup.lift (ν ∘ FreeGroup.of) = ν := FreeGroup.lift.apply_symm_apply ν
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, e, ← h, MonoidHom.comp_apply]

variable {N φ hφ q} in
/-- Algebra homomorphisms out of the invariant word algebra are equal if their composites with all
structure maps are equal. -/
theorem algHom_ext_ιCocycle {B : Type*} [Semiring B] [Algebra k B]
    {f g : InvariantWordAlgebra N φ hφ q →ₐ[k] B}
    (h : ∀ X : MarkedTuple Γ,
      f.comp (ιCocycle N φ hφ q X.mark) = g.comp (ιCocycle N φ hφ q X.mark)) : f = g :=
  hom_ext fun {n} γ F ↦ by
    have e := DFunLike.congr_fun (h ⟨n, FreeGroup.lift γ⟩) (toCocycleInvariants N φ hφ _ F)
    have e' : FreeGroup.lift γ ∘ FreeGroup.of = γ := FreeGroup.lift.symm_apply_apply γ
    simpa only [AlgHom.comp_apply, ιCocycle_toCocycleInvariants, e'] using e

/-- A morphism of marked tuples in `Γ` is compatible with the homomorphisms to `Q`. -/
theorem comp_mark_comp_toMonoidHom {X Y : MarkedTuple Γ} (u : X ⟶ Y) :
    (q.comp Y.mark).comp u.toMonoidHom = q.comp X.mark := by
  rw [MonoidHom.comp_assoc, u.mark_comp]

section Desc

variable {N φ hφ} {B : Type*} [CommSemiring B] [Algebra k B]
  (G : ∀ X : MarkedTuple Γ, cocycleInvariants N φ hφ (q.comp X.mark) →ₐ[k] B)
  (hG : ∀ {X Y : MarkedTuple Γ} (u : X ⟶ Y),
    (G Y).comp (cocycleInvariantsMap N φ hφ u.toMonoidHom
      (comp_mark_comp_toMonoidHom q u)) = G X)

include hG in
/-- A compatible family on the invariant functions on crossed cocycles gives a family on the
invariant functions on tuples that is compatible with word substitution. -/
private theorem comp_toCocycleInvariants_eq (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
    (F : invariants N φ hφ m) (F' : invariants N φ hφ n)
    (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
      F.val R (FreeGroup.lift x ∘ t) = F'.val R x) :
    (G ⟨m, FreeGroup.lift (FreeGroup.lift γ ∘ t)⟩).comp (toCocycleInvariants N φ hφ _) F =
      (G ⟨n, FreeGroup.lift γ⟩).comp (toCocycleInvariants N φ hφ _) F' := by
  let u : (⟨m, FreeGroup.lift (FreeGroup.lift γ ∘ t)⟩ : MarkedTuple Γ) ⟶ ⟨n, FreeGroup.lift γ⟩ :=
    ⟨FreeGroup.lift t, FreeGroup.ext_hom _ _ fun i ↦ by simp⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hG u, AlgHom.comp_apply,
    cocycleInvariantsMap_toCocycleInvariants]
  refine congrArg _ <| Subtype.ext <| funext fun R ↦ funext fun c ↦ ?_
  have e : (u.toMonoidHom ∘ FreeGroup.of : Fin m → FreeGroup (Fin n)) = t :=
    FreeGroup.lift.symm_apply_apply t
  rw [e]
  exact (substitute_apply N φ hφ t F R _).trans <|
    pull R (c.toSemidirectHom ∘ FreeGroup.of) fun i ↦
      (c.right_toSemidirectHom _).trans (congrArg q FreeGroup.lift_apply_of)

/-- The homomorphism out of the invariant word algebra that a compatible family of homomorphisms on
the algebras of invariant functions induces. -/
def descCocycle : InvariantWordAlgebra N φ hφ q →ₐ[k] B :=
  lift q (fun {n} γ ↦ (G ⟨n, FreeGroup.lift γ⟩).comp (toCocycleInvariants N φ hφ _))
    (comp_toCocycleInvariants_eq q G hG)

/-- The composite of the induced homomorphism with a structure map is the given homomorphism. -/
@[simp]
theorem descCocycle_comp_ιCocycle (X : MarkedTuple Γ) :
    (descCocycle q G hG).comp (ιCocycle N φ hφ q X.mark) = G X := by
  obtain ⟨n, μ⟩ := X
  obtain ⟨γ, rfl⟩ := FreeGroup.lift.surjective μ
  refine AlgHom.ext fun F ↦ ?_
  obtain ⟨F, rfl⟩ := toCocycleInvariants_surjective N φ hφ _ F
  have e : FreeGroup.lift γ ∘ FreeGroup.of = γ := FreeGroup.lift.symm_apply_apply γ
  rw [AlgHom.comp_apply, ιCocycle_toCocycleInvariants, e]
  exact lift_ι _ (comp_toCocycleInvariants_eq q G hG) γ F

end Desc

/-- The diagram of the algebras of invariant functions on the crossed cocycles of finite free groups
over `Γ`, indexed by the marked tuples in `Γ`. -/
@[expose]
def cocycleInvariantsFunctor : MarkedTuple Γ ⥤ CommAlgCat.{max u (a + 1) b} k where
  obj X := .of k (cocycleInvariants N φ hφ (q.comp X.mark))
  map u := CommAlgCat.ofHom <| cocycleInvariantsMap N φ hφ u.toMonoidHom
    (comp_mark_comp_toMonoidHom q u)
  map_id _ := CommAlgCat.hom_ext (cocycleInvariantsMap_id N φ hφ)
  map_comp _ _ := CommAlgCat.hom_ext (cocycleInvariantsMap_comp N φ hφ _ _ _ _)

/-- The diagram has the algebra of invariant functions for `F_n → Γ → Q` at a marked tuple. -/
@[simp]
theorem cocycleInvariantsFunctor_obj (X : MarkedTuple Γ) :
    (cocycleInvariantsFunctor N φ hφ q).obj X =
      .of k (cocycleInvariants N φ hφ (q.comp X.mark)) :=
  (rfl)

/-- The transition maps of the diagram are the pullbacks of invariant functions. -/
@[simp]
theorem cocycleInvariantsFunctor_map {X Y : MarkedTuple Γ} (u : X ⟶ Y) :
    (cocycleInvariantsFunctor N φ hφ q).map u = CommAlgCat.ofHom
      (cocycleInvariantsMap N φ hφ u.toMonoidHom (comp_mark_comp_toMonoidHom q u)) :=
  (rfl)

end Colimit

section Cocone

variable {k : Type u} [CommRing k] {Q Γ : Type u} [Group Q] [Group Γ]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))
variable (q : Γ →* Q)

/-- The cocone of the structure maps on the invariant word algebra. The groups `Γ` and `Q` are in
the universe of `k`, so that the vertex is in the universe of the diagram. For other universes use
`descCocycle` and `algHom_ext_ιCocycle`. -/
@[expose]
def cocycleInvariantsCocone : Cocone (cocycleInvariantsFunctor N φ hφ q) where
  pt := .of k (InvariantWordAlgebra N φ hφ q)
  ι :=
    { app X := CommAlgCat.ofHom (ιCocycle N φ hφ q X.mark)
      naturality _ _ u := CommAlgCat.hom_ext <| AlgHom.ext fun F ↦
        ιCocycle_cocycleInvariantsMap N φ hφ q u.toMonoidHom u.mark_comp
          (comp_mark_comp_toMonoidHom q u) F }

/-- The vertex of the cocone is the invariant word algebra. -/
@[simp]
theorem cocycleInvariantsCocone_pt :
    (cocycleInvariantsCocone N φ hφ q).pt = .of k (InvariantWordAlgebra N φ hφ q) :=
  (rfl)

/-- The components of the cocone are the structure maps `ιCocycle`. -/
@[simp]
theorem cocycleInvariantsCocone_ι_app (X : MarkedTuple Γ) :
    (cocycleInvariantsCocone N φ hφ q).ι.app X = CommAlgCat.ofHom (ιCocycle N φ hφ q X.mark) :=
  (rfl)

section Desc

variable {N φ hφ q} (s : Cocone (cocycleInvariantsFunctor N φ hφ q))

/-- The components of a cocone as homomorphisms of algebras. -/
private def coconeHom (X : MarkedTuple Γ) : cocycleInvariants N φ hφ (q.comp X.mark) →ₐ[k] s.pt :=
  (s.ι.app X).hom

private theorem coconeHom_comp {X Y : MarkedTuple Γ} (u : X ⟶ Y) :
    (coconeHom s Y).comp (cocycleInvariantsMap N φ hφ u.toMonoidHom
      (comp_mark_comp_toMonoidHom q u)) = coconeHom s X :=
  congrArg CommAlgCat.Hom.hom (s.w u)

/-- The morphism from the vertex of `cocycleInvariantsCocone` to the vertex of a cocone. -/
private def coconeDesc : (cocycleInvariantsCocone N φ hφ q).pt ⟶ s.pt :=
  CommAlgCat.ofHom (descCocycle q (coconeHom s) (coconeHom_comp s))

private theorem ι_app_comp_coconeDesc (X : MarkedTuple Γ) :
    (cocycleInvariantsCocone N φ hφ q).ι.app X ≫ coconeDesc s = s.ι.app X :=
  CommAlgCat.hom_ext (descCocycle_comp_ιCocycle q (coconeHom s) (coconeHom_comp s) X)

end Desc

/-- The invariant word algebra is the colimit of the algebras of invariant functions on the crossed
cocycles of finite free groups over `Γ`. -/
def isColimitCocycleInvariantsCocone : IsColimit (cocycleInvariantsCocone N φ hφ q) where
  desc := coconeDesc
  fac := ι_app_comp_coconeDesc
  uniq s _ h := CommAlgCat.hom_ext <| algHom_ext_ιCocycle fun X ↦
    congrArg CommAlgCat.Hom.hom ((h X).trans (ι_app_comp_coconeDesc s X).symm)

end Cocone

end

end TauCeti.InvariantWordAlgebra
