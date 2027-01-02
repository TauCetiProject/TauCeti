/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.TwistedConjClasses
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Conjugacy classes of a semidirect product under its normal factor

The normal factor `N` acts on `N ⋊[φ] Q` by conjugation. This action does not change the coordinate
in `Q`, and on the elements `(a, q)` with fixed `q` it is twisted conjugation
`a ↦ n * a * (φ q n)⁻¹`. This file studies the set of orbits. It maps to `Q`, and its fibre over `q`
is the set of twisted conjugacy classes of the automorphism `φ q` of `N`.

A homomorphism between two semidirect products that maps the normal factor into the normal factor
induces a map on classes. Conjugate homomorphisms induce the same map, and an isomorphism that maps
the normal factors into each other in both directions induces a bijection.

The main example is an L-group `G(K) ⋊ W`, where one considers elements up to conjugation by the
dual group `G(K)` only. For a Frobenius element `w` the classes over `w` contain the Satake
parameters of unramified representations.

## Main definitions

* `SemidirectProduct.InlConjClasses φ`: the classes of `N ⋊[φ] Q` under conjugation by `N`.
* `SemidirectProduct.InlConjClasses.mk`: the class of an element.
* `SemidirectProduct.InlConjClasses.lift`: functions that are invariant under conjugation by `N`
  descend.
* `SemidirectProduct.InlConjClasses.right`: the coordinate of a class in `Q`.
* `SemidirectProduct.InlConjClasses.map`: the map on classes induced by a homomorphism.
* `SemidirectProduct.InlConjClasses.congr`: the bijection on classes induced by an isomorphism.
* `SemidirectProduct.InlConjClasses.twistedConjClassesEquiv`: the classes over `q` are the twisted
  conjugacy classes of `φ q`.

## Main results

* `SemidirectProduct.InlConjClasses.mk_eq_mk_iff`: the characterization of equality of classes.
* `SemidirectProduct.InlConjClasses.mk_eq_mk_iff_twistedConjClasses`: over `q`, equality of
  classes is twisted conjugacy for `φ q`.
* `SemidirectProduct.InlConjClasses.mk_eq_mk_iff_isConj`: over an element that acts trivially, the
  classes are conjugacy classes of the normal factor.
* `SemidirectProduct.InlConjClasses.map_eq_map_of_forall_conj`: homomorphisms that are conjugate
  under the normal factor induce the same map.
-/

public section

namespace SemidirectProduct

open TauCeti
open MonoidHom (TwistedConjClasses)

variable {N N' N'' Q Q' Q'' : Type*} [Group N] [Group N'] [Group N''] [Group Q] [Group Q']
  [Group Q'']

/-- The classes of the semidirect product `N ⋊[φ] Q` under conjugation by the normal factor `N`,
which is the kernel of the projection to `Q`. -/
def InlConjClasses (φ : Q →* MulAut N) : Type _ :=
  MulAction.orbitRel.Quotient (rightHom : N ⋊[φ] Q →* Q).ker (ConjPoint (N ⋊[φ] Q))

namespace InlConjClasses

variable {φ : Q →* MulAut N} {ψ : Q' →* MulAut N'} {χ : Q'' →* MulAut N''}

/-- The class of an element under conjugation by the normal factor. -/
def mk (x : N ⋊[φ] Q) : InlConjClasses φ :=
  Quotient.mk _ (ConjPoint.toPoint x)

/-- Every class is the class of an element. -/
theorem mk_surjective : Function.Surjective (mk : N ⋊[φ] Q → InlConjClasses φ) :=
  Quotient.mk_surjective.comp ConjPoint.toPoint.surjective

/-- Two elements have the same class exactly when they are conjugate by an element of the normal
factor. -/
theorem mk_eq_mk_iff {x y : N ⋊[φ] Q} : mk x = mk y ↔ ∃ n : N, inl n * y * (inl n)⁻¹ = x := by
  -- `InlConjClasses φ` is by definition an orbit space, so equality of classes is `Quotient.eq`.
  refine Quotient.eq.trans ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.exists,
    ← range_inl_eq_ker_rightHom]
  simp [Subgroup.smul_def]

/-- The classes of `(a, q)` and `(b, q)` agree exactly when `a` and `b` are twisted conjugate for
the automorphism `φ q` of `N`. -/
theorem mk_eq_mk_iff_twistedConjClasses {a b : N} {q : Q} :
    (mk ⟨a, q⟩ : InlConjClasses φ) = mk ⟨b, q⟩ ↔
      TwistedConjClasses.mk (φ q : N →* N) a = .mk _ b := by
  rw [mk_eq_mk_iff, TwistedConjClasses.mk_eq_mk_iff]
  simp [SemidirectProduct.ext_iff]

/-- If `q` acts trivially on `N`, then the classes of `(a, q)` and `(b, q)` agree exactly when `a`
and `b` are conjugate in `N`. -/
theorem mk_eq_mk_iff_isConj {a b : N} {q : Q} (hq : φ q = 1) :
    (mk ⟨a, q⟩ : InlConjClasses φ) = mk ⟨b, q⟩ ↔ IsConj a b := by
  rw [mk_eq_mk_iff, isConj_comm, isConj_iff]
  simp [SemidirectProduct.ext_iff, hq]

/-- Conjugation by an element of the normal factor does not change the class. -/
@[simp]
theorem mk_conj_inl (n : N) (x : N ⋊[φ] Q) : mk (inl n * x * (inl n)⁻¹) = mk x :=
  mk_eq_mk_iff.mpr ⟨n, rfl⟩

/-- To prove a statement for all classes, it is enough to prove it for the classes of elements. -/
@[elab_as_elim, induction_eliminator]
theorem ind {p : InlConjClasses φ → Prop} (h : ∀ x, p (mk x)) (c : InlConjClasses φ) : p c :=
  mk_surjective.forall.mpr h c

section Lift

variable {α : Type*}

/-- A function on `N ⋊[φ] Q` that is invariant under conjugation by `N` descends to classes. -/
def lift (f : N ⋊[φ] Q → α) (hf : ∀ n x, f (inl n * x * (inl n)⁻¹) = f x) :
    InlConjClasses φ → α :=
  MulAction.orbitRelQuotientLift (fun p ↦ f (ConjPoint.toPoint.symm p)) fun g p ↦ by
    obtain ⟨x, rfl⟩ := ConjPoint.toPoint.surjective p
    obtain ⟨n, hn⟩ := range_inl_eq_ker_rightHom.ge g.property
    rw [Subgroup.smul_def, ← hn, ConjPoint.smul_toPoint, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, hf]

@[simp]
theorem lift_mk (f : N ⋊[φ] Q → α) (hf : ∀ n x, f (inl n * x * (inl n)⁻¹) = f x)
    (x : N ⋊[φ] Q) : lift f hf (mk x) = f x :=
  (MulAction.orbitRelQuotientLift_mk _).trans (congrArg f (Equiv.symm_apply_apply ..))

/-- A function on classes with the values of `f` on the classes of elements is the function to which
`f` descends. -/
theorem eq_lift (f : N ⋊[φ] Q → α) (hf : ∀ n x, f (inl n * x * (inl n)⁻¹) = f x)
    {g : InlConjClasses φ → α} (hg : ∀ x, g (mk x) = f x) : g = lift f hf :=
  mk_surjective.injective_comp_right <| funext fun x ↦ (hg x).trans (lift_mk f hf x).symm

end Lift

/-- The coordinate in `Q` of a class. -/
def right : InlConjClasses φ → Q :=
  lift SemidirectProduct.right fun n x ↦ by simp

@[simp]
theorem right_mk (x : N ⋊[φ] Q) : (mk x).right = x.right :=
  lift_mk ..

section Map

/-- A homomorphism `f` of semidirect products that maps the normal factor into the normal factor
induces a map on classes. -/
def map (f : N ⋊[φ] Q →* N' ⋊[ψ] Q') (hf : ∀ n, (f (inl n)).right = 1) :
    InlConjClasses φ → InlConjClasses ψ :=
  lift (fun x ↦ mk (f x)) fun n x ↦ by
    rw [map_mul, map_mul, map_inv, ← inl_left_of_right_eq_one (hf n),
      mk_conj_inl]

variable {f : N ⋊[φ] Q →* N' ⋊[ψ] Q'} (hf : ∀ n, (f (inl n)).right = 1)

@[simp]
theorem map_mk (x : N ⋊[φ] Q) : map f hf (mk x) = mk (f x) :=
  lift_mk ..

/-- The identity induces the identity on classes. -/
@[simp]
theorem map_id (c : InlConjClasses φ) :
    map (.id (N ⋊[φ] Q)) (fun n ↦ right_inl n) c = c := by
  induction c with | h x => rw [map_mk, MonoidHom.id_apply]

/-- The map on classes induced by a composite is the composite of the induced maps. -/
theorem map_map {g : N' ⋊[ψ] Q' →* N'' ⋊[χ] Q''} (hg : ∀ n, (g (inl n)).right = 1)
    (c : InlConjClasses φ) :
    map g hg (map f hf c) = map (g.comp f)
      (fun n ↦ by rw [MonoidHom.comp_apply, ← inl_left_of_right_eq_one (hf n), hg]) c := by
  induction c with | h x => simp only [map_mk, MonoidHom.comp_apply]

/-- A surjective homomorphism induces a surjective map on classes. -/
theorem map_surjective (hs : Function.Surjective f) : Function.Surjective (map f hf) :=
  mk_surjective.forall.mpr fun y ↦ (hs y).elim fun x hx ↦ ⟨mk x, by rw [map_mk, hx]⟩

/-- Two homomorphisms that are conjugate by an element of the normal factor induce the same map on
classes. -/
theorem map_eq_map_of_forall_conj {g : N ⋊[φ] Q →* N' ⋊[ψ] Q'} {n : N'}
    (h : ∀ x, g x = inl n * f x * (inl n)⁻¹) :
    map g (fun m ↦ by simp [h, hf]) = map f hf :=
  funext fun c ↦ by induction c with | h x => rw [map_mk, map_mk, h, mk_conj_inl]

/-- If `f` lies over the homomorphism `g : Q →* Q'`, then so does the induced map on classes. -/
theorem right_map {g : Q →* Q'} (h : ∀ x, (f x).right = g x.right) (c : InlConjClasses φ) :
    (map f (fun n ↦ by rw [h, right_inl, map_one]) c).right = g c.right := by
  induction c with | h x => rw [map_mk, right_mk, right_mk, h]

/-- An isomorphism of semidirect products that maps the normal factors into each other in both
directions induces a bijection on classes. -/
def congr (e : N ⋊[φ] Q ≃* N' ⋊[ψ] Q') (he : ∀ n, (e (inl n)).right = 1)
    (he' : ∀ n, (e.symm (inl n)).right = 1) : InlConjClasses φ ≃ InlConjClasses ψ where
  toFun := map e.toMonoidHom he
  invFun := map e.symm.toMonoidHom he'
  left_inv c := by induction c with | h x => simp
  right_inv c := by induction c with | h x => simp

@[simp]
theorem congr_mk (e : N ⋊[φ] Q ≃* N' ⋊[ψ] Q') (he : ∀ n, (e (inl n)).right = 1)
    (he' : ∀ n, (e.symm (inl n)).right = 1) (x : N ⋊[φ] Q) :
    congr e he he' (mk x) = mk (e x) :=
  map_mk (f := e.toMonoidHom) he x

@[simp]
theorem congr_symm_mk (e : N ⋊[φ] Q ≃* N' ⋊[ψ] Q') (he : ∀ n, (e (inl n)).right = 1)
    (he' : ∀ n, (e.symm (inl n)).right = 1) (x : N' ⋊[ψ] Q') :
    (congr e he he').symm (mk x) = mk (e.symm x) :=
  map_mk (f := e.symm.toMonoidHom) he' x

end Map

section Fiber

/-- **The classes over `q` are twisted conjugacy classes.** The class of `a` under twisted
conjugation for the automorphism `φ q` corresponds to the class of `(a, q)` under conjugation by
`N`. -/
noncomputable def twistedConjClassesEquiv (φ : Q →* MulAut N) (q : Q) :
    TwistedConjClasses (φ q : N →* N) ≃ {c : InlConjClasses φ // c.right = q} :=
  .ofBijective
    (TwistedConjClasses.lift (fun a ↦ ⟨mk ⟨a, q⟩, right_mk _⟩) fun n a ↦ Subtype.ext <|
      mk_eq_mk_iff.mpr ⟨n, SemidirectProduct.ext (by simp) (by simp)⟩) <| by
    refine ⟨fun c d h ↦ ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := TwistedConjClasses.mk_surjective _ c
      obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ d
      exact mk_eq_mk_iff_twistedConjClasses.mp (by simpa using h)
    · rintro ⟨c, rfl⟩
      induction c with | h x => exact ⟨.mk _ x.left, by simp⟩

@[simp]
theorem coe_twistedConjClassesEquiv_mk (q : Q) (a : N) :
    (twistedConjClassesEquiv φ q (.mk _ a) : InlConjClasses φ) = mk ⟨a, q⟩ :=
  congrArg Subtype.val (TwistedConjClasses.lift_mk ..)

/-- The twisted conjugacy class of an element `x` over `q` is the class of its coordinate in `N`. -/
@[simp]
theorem twistedConjClassesEquiv_symm_mk {q : Q} (x : N ⋊[φ] Q) (hx : (mk x).right = q) :
    (twistedConjClassesEquiv φ q).symm ⟨mk x, hx⟩ = .mk _ x.left := by
  obtain rfl : x.right = q := (right_mk x).symm.trans hx
  exact (Equiv.symm_apply_eq _).mpr (Subtype.ext (coe_twistedConjClassesEquiv_mk ..).symm)

end Fiber

end InlConjClasses

end SemidirectProduct
