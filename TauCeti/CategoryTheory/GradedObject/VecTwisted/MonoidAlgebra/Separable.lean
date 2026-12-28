/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.MonoidAlgebra

/-!
# The separability section of a finite twisted subgroup algebra

For a finite additive group `K`, a grading `f : K →+ Additive G`, and a gauge `ψ` trivializing
the restricted associator, this file constructs the standard averaging section of multiplication
on the existing twisted monoid algebra.  On a homogeneous basis vector it is

`e_g ↦ |K|⁻¹ ∑ h, ψ(h, -h + g)⁻¹ e_h ⊗ e_{-h + g}`.

The section is proved to split multiplication and to be linear for both algebra actions, with the
actual associator of `Vec^c_G` retained in the two action equations.

## Implementation notes

The componentwise equations below apply, in a fixed degree `n`, a morphism out of `A ⊗ A` for `A`
an object of the full subcategory `Vec^c_G`.  The degree-`n` component of the domain of such a
morphism is spelled `(A ⊗ A).obj n`, which `CategoryTheory.ObjectProperty.tensorObj_obj` rewrites
to `(A.obj ⊗ A.obj) n`.  The first spelling is the one produced by the hom types of the full
subcategory, so neither `μ[A]` nor `monoidAlgebraSection` can state such an equation without it,
and the second can only be reached by pinning the implicit domain of the coercion, which stops
`simp` from using the equation on a goal written in the `μ[A]`/`VecTwisted.tmul` spelling.  The
equations are therefore kept in the spelling of that API and used with `rw`; they are deliberately
not `@[simp]` lemmas.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj

universe u

namespace TauCeti.VecTwisted

variable {k G K : Type u} [Field k] [CharZero k] [Group G] [AddGroup K] [Fintype K]
  [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) k} {f : K →+ Additive G}
  (ψ : GradedObject.TwistingCocycle.Gauge 1 (c.comap f))

/-- The basis vector indexed by `a`, in its natural homogeneous component. -/
def monoidAlgebraSingle (a : K) : (monoidAlgebra c f).obj (f a) :=
  Finsupp.single ⟨a, rfl⟩ 1

/-- The basis vector indexed by an element of the fibre over a fixed degree. -/
def monoidAlgebraFiberSingle {n : Additive G} (a : {a : K // f a = n}) :
    (monoidAlgebra c f).obj n :=
  Finsupp.single a 1

omit [CharZero k] in
/-- Multiplication on two homogeneous basis vectors.

Not a `simp` lemma: see the implementation notes. -/
lemma mul_tmul_monoidAlgebraFiberSingle {i j n : Additive G} (hij : i + j = n)
    (a : {a : K // f a = i}) (b : {b : K // f b = j}) :
    (μ[(monMonoidAlgebra ψ).X].hom n).hom
        (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
          (monoidAlgebraFiberSingle (c := c) a) (monoidAlgebraFiberSingle (c := c) b)) =
      (ψ.u a b : k) • monoidAlgebraFiberSingle (c := c)
        ⟨a.val + b.val, by
          rw [map_add, a.property, b.property]
          exact hij⟩ := by
  change
    (μ[(monMonoidAlgebra ψ).X].hom n).hom
      (tmul (monoidAlgebra c f) (monoidAlgebra c f) hij
        (monoidAlgebraFiberSingle (c := c) a) (monoidAlgebraFiberSingle (c := c) b)) = _
  rw [tmul_def]
  have happ := congrArg
    (fun q ↦ q.hom
      (monoidAlgebraFiberSingle (c := c) a ⊗ₜ[k] monoidAlgebraFiberSingle (c := c) b))
    (ιTensorObj_mul_monMonoidAlgebra ψ i j n hij)
  change
    (μ[(monMonoidAlgebra ψ).X].hom n).hom
        ((CategoryTheory.GradedObject.Monoidal.ιTensorObj (monoidAlgebraObj f)
          (monoidAlgebraObj f) i j n hij).hom
          (monoidAlgebraFiberSingle (c := c) a ⊗ₜ[k]
            monoidAlgebraFiberSingle (c := c) b)) =
      (eqToHom (congrArg (monoidAlgebraObj (R := k) f) hij)).hom
        ((monoidAlgebraMul ψ i j).hom
          (monoidAlgebraFiberSingle (c := c) a ⊗ₜ[k]
            monoidAlgebraFiberSingle (c := c) b)) at happ
  change
    (μ[(monMonoidAlgebra ψ).X].hom n).hom
        ((CategoryTheory.GradedObject.Monoidal.ιTensorObj (monoidAlgebraObj f)
          (monoidAlgebraObj f) i j n hij).hom
          (monoidAlgebraFiberSingle (c := c) a ⊗ₜ[k]
            monoidAlgebraFiberSingle (c := c) b)) = _
  rw [happ]
  simp only [monoidAlgebraFiberSingle]
  rw [monoidAlgebraMul_single_tmul_single, eqToHom_monoidAlgebraObj_single]
  · simp only [_root_.mul_one]
    change Finsupp.single _ (ψ.u a b : k) =
      (ψ.u a b : k) • (Finsupp.single _ 1 : {x : K // f x = n} →₀ k)
    rw [Finsupp.smul_single, smul_eq_mul, _root_.mul_one]
  · exact hij

/-- The inverse of the order of the finite indexing group in the coefficient field. -/
def monoidAlgebraCardInv : k := (Fintype.card K : k)⁻¹

private lemma monoidAlgebra_card_cast_ne_zero : (Fintype.card K : k) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

/-- The averaging section on one homogeneous basis vector. -/
def monoidAlgebraSectionSingle {n : Additive G} (g : {a : K // f a = n}) :
    ((monMonoidAlgebra ψ).X ⊗ (monMonoidAlgebra ψ).X).obj n :=
  ∑ h : K, (monoidAlgebraCardInv (k := k) (K := K) * ((ψ.u h (-h + g.val) : k)⁻¹)) •
    tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X
      (by simp [map_add, map_neg, g.property])
      (monoidAlgebraSingle (c := c) (f := f) h)
      (monoidAlgebraSingle (c := c) (f := f) (-h + g.val))

/-- Multiplying the two factors of the averaging section of a basis vector recovers that vector.

Not a `simp` lemma: see the implementation notes. -/
lemma mul_monoidAlgebraSectionSingle {n : Additive G} (g : {a : K // f a = n}) :
    (μ[(monMonoidAlgebra ψ).X].hom n).hom (monoidAlgebraSectionSingle ψ g) =
      monoidAlgebraFiberSingle (c := c) g := by
  rw [monoidAlgebraSectionSingle, map_sum]
  simp only [map_smul]
  have hm (h : K) :
      (μ[(monMonoidAlgebra ψ).X].hom n).hom
          (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X
            (by simp [map_add, map_neg, g.property])
            (monoidAlgebraSingle (c := c) (f := f) h)
            (monoidAlgebraSingle (c := c) (f := f) (-h + g.val))) =
        (ψ.u h (-h + g.val) : k) • monoidAlgebraFiberSingle (c := c) g := by
    have hdeg : f h + f (-h + g.val) = n := by
      simp [map_add, map_neg, g.property]
    change (ModuleCat.Hom.hom
      (CategoryTheory.GradedObject.Monoidal.mulOfHomogeneous (monoidAlgebraObj f)
        (monoidAlgebraMul ψ) n))
      (tmul (monoidAlgebra c f) (monoidAlgebra c f)
        hdeg
        (monoidAlgebraSingle (c := c) (f := f) h)
        (monoidAlgebraSingle (c := c) (f := f) (-h + g.val))) = _
    rw [tmul_def]
    have happ := congrArg
      (fun q ↦ q.hom
        (monoidAlgebraSingle (c := c) (f := f) h ⊗ₜ[k]
          monoidAlgebraSingle (c := c) (f := f) (-h + g.val)))
      (ιTensorObj_mul_monMonoidAlgebra ψ (f h) (f (-h + g.val)) n
        hdeg)
    change
      (ModuleCat.Hom.hom
        (CategoryTheory.GradedObject.Monoidal.mulOfHomogeneous (monoidAlgebraObj f)
          (monoidAlgebraMul ψ) n))
          ((ModuleCat.Hom.hom
            (CategoryTheory.GradedObject.Monoidal.ιTensorObj (monoidAlgebraObj f)
              (monoidAlgebraObj f) (f h) (f (-h + g.val)) n
              hdeg))
            (monoidAlgebraSingle (c := c) (f := f) h ⊗ₜ[k]
              monoidAlgebraSingle (c := c) (f := f) (-h + g.val))) =
        (ModuleCat.Hom.hom (eqToHom
          (congrArg (monoidAlgebraObj (R := k) f)
            hdeg)))
          ((ModuleCat.Hom.hom (monoidAlgebraMul ψ (f h) (f (-h + g.val))))
            (monoidAlgebraSingle (c := c) (f := f) h ⊗ₜ[k]
              monoidAlgebraSingle (c := c) (f := f) (-h + g.val))) at happ
    change
      (ModuleCat.Hom.hom
        (CategoryTheory.GradedObject.Monoidal.mulOfHomogeneous (monoidAlgebraObj f)
          (monoidAlgebraMul ψ) n))
          ((ModuleCat.Hom.hom
            (CategoryTheory.GradedObject.Monoidal.ιTensorObj (monoidAlgebraObj f)
              (monoidAlgebraObj f) (f h) (f (-h + g.val)) n
              hdeg))
            (monoidAlgebraSingle (c := c) (f := f) h ⊗ₜ[k]
              monoidAlgebraSingle (c := c) (f := f) (-h + g.val))) = _
    rw [happ]
    simp only [monoidAlgebraSingle]
    rw [monoidAlgebraMul_single_tmul_single]
    simp only [monoidAlgebraFiberSingle, _root_.mul_one]
    rw [eqToHom_monoidAlgebraObj_single]
    all_goals try exact hdeg
    change Finsupp.single _ (ψ.u h (-h + g.val) : k) =
      (ψ.u h (-h + g.val) : k) •
        (Finsupp.single g 1 : {a : K // f a = n} →₀ k)
    rw [Finsupp.smul_single]
    simp only [smul_eq_mul, _root_.mul_one]
    apply congrArg (fun a : {a : K // f a = n} ↦
      Finsupp.single a (ψ.u h (-h + g.val) : k))
    exact Subtype.ext (add_neg_cancel_left h g.val)
  calc
    _ = ∑ h : K,
        (monoidAlgebraCardInv (k := k) (K := K) * ((ψ.u h (-h + g.val) : k)⁻¹)) •
          ((ψ.u h (-h + g.val) : k) • monoidAlgebraFiberSingle (c := c) g) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [hm h]
      rfl
    _ = monoidAlgebraFiberSingle (c := c) g := by
      simp only [smul_smul, monoidAlgebraCardInv, _root_.mul_assoc,
        inv_mul_cancel₀ (Units.ne_zero _), _root_.mul_one, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul,
        mul_inv_cancel₀ monoidAlgebra_card_cast_ne_zero, one_smul]

/-- The averaging section, extended linearly on each homogeneous component. -/
def monoidAlgebraSection :
    (monMonoidAlgebra ψ).X ⟶ (monMonoidAlgebra ψ).X ⊗ (monMonoidAlgebra ψ).X :=
  ObjectProperty.homMk fun _ ↦
    ModuleCat.ofHom (Finsupp.linearCombination k (monoidAlgebraSectionSingle ψ))

omit [CharZero k] in
/-- The averaging section sends a scalar basis vector to the corresponding scalar multiple of
`monoidAlgebraSectionSingle`.

Not a `simp` lemma: see the implementation notes. -/
lemma monoidAlgebraSection_single {n : Additive G} (g : {a : K // f a = n}) (r : k) :
    ((monoidAlgebraSection ψ).hom n).hom (Finsupp.single g r) =
      r • monoidAlgebraSectionSingle ψ g := by
  change Finsupp.linearCombination k (monoidAlgebraSectionSingle ψ) (Finsupp.single g r) = _
  exact Finsupp.linearCombination_single k r g

/-- The averaging section is a section of multiplication. -/
@[simp]
lemma monoidAlgebraSection_mul :
    monoidAlgebraSection ψ ≫ μ[(monMonoidAlgebra ψ).X] = 𝟙 _ := by
  classical
  refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun n ↦
    ModuleCat.hom_ext (Finsupp.lhom_ext fun g r ↦ ?_))
  change (μ[(monMonoidAlgebra ψ).X].hom n).hom
    (((monoidAlgebraSection ψ).hom n).hom (Finsupp.single g r)) = Finsupp.single g r
  rw [monoidAlgebraSection_single, map_smul, mul_monoidAlgebraSectionSingle]
  change (r • Finsupp.single g 1 : {a : K // f a = n} →₀ k) = Finsupp.single g r
  have h : r • (Finsupp.single g 1 : {a : K // f a = n} →₀ k) = Finsupp.single g r := by
    rw [Finsupp.smul_single, smul_eq_mul, _root_.mul_one]
  exact h

omit [CharZero k] [Fintype K] [DecidableEq G] in
private lemma left_section_coeff (a h b : K) :
    (ψ.u a b : k) * (ψ.u (a + h) (-h + b) : k)⁻¹ =
      (↑((c.ω (f a) (f h) (f (-h + b)))⁻¹) : k) * (ψ.u a h : k) *
        (ψ.u h (-h + b) : k)⁻¹ := by
  have hcoh :
      ψ.u a h * ψ.u (a + h) (-h + b) =
        c.ω (f a) (f h) (f (-h + b)) * ψ.u h (-h + b) * ψ.u a b := by
    simpa [map_add, map_neg, _root_.mul_assoc] using ψ.coherence a h (-h + b)
  have ht := congrArg
    (fun z : kˣ ↦ (c.ω (f a) (f h) (f (-h + b)) * ψ.u h (-h + b))⁻¹ * z *
      (ψ.u (a + h) (-h + b))⁻¹) hcoh
  have hu :
      ψ.u a b * (ψ.u (a + h) (-h + b))⁻¹ =
        (c.ω (f a) (f h) (f (-h + b)))⁻¹ * ψ.u a h *
          (ψ.u h (-h + b))⁻¹ := by
    simpa [_root_.mul_assoc, _root_.mul_comm, _root_.mul_left_comm] using ht.symm
  simpa using congrArg Units.val hu

omit [CharZero k] [Fintype K] [DecidableEq G] in
private lemma right_section_coeff (a h b : K) :
    (ψ.u a b : k) * (ψ.u h (-h + (a + b)) : k)⁻¹ =
      (c.ω (f h) (f (-h + a)) (f b) : k) * (ψ.u (-h + a) b : k) *
        (ψ.u h (-h + a) : k)⁻¹ := by
  have hcoh :
      ψ.u h (-h + a) * ψ.u a b =
        c.ω (f h) (f (-h + a)) (f b) * ψ.u (-h + a) b *
          ψ.u h ((-h + a) + b) := by
    simpa [map_add, map_neg, _root_.mul_assoc] using ψ.coherence h (-h + a) b
  have ht := congrArg
    (fun z : kˣ ↦ (ψ.u h (-h + a))⁻¹ * z * (ψ.u h ((-h + a) + b))⁻¹) hcoh
  have hu :
      ψ.u a b * (ψ.u h (-h + (a + b)))⁻¹ =
        c.ω (f h) (f (-h + a)) (f b) * ψ.u (-h + a) b *
          (ψ.u h (-h + a))⁻¹ := by
    simpa [add_assoc, _root_.mul_assoc, _root_.mul_comm, _root_.mul_left_comm] using ht
  simpa using congrArg Units.val hu

omit [CharZero k] in
private lemma mul_monoidAlgebraSection_basis {i j n : Additive G} (hij : i + j = n)
    (a : {x : K // f x = i}) (b : {x : K // f x = j}) :
    ((monoidAlgebraSection ψ).hom n).hom
        ((μ[(monMonoidAlgebra ψ).X].hom n).hom
          (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
            (monoidAlgebraFiberSingle (c := c) a)
            (monoidAlgebraFiberSingle (c := c) b))) =
      ((μ[(monMonoidAlgebra ψ).X].hom ▷ (monMonoidAlgebra ψ).X.obj) n).hom
        (((α_ (monMonoidAlgebra ψ).X.obj (monMonoidAlgebra ψ).X.obj
          (monMonoidAlgebra ψ).X.obj).inv n).hom
          ((((monMonoidAlgebra ψ).X.obj ◁ (monoidAlgebraSection ψ).hom) n).hom
            (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
              (monoidAlgebraFiberSingle (c := c) a)
              (monoidAlgebraFiberSingle (c := c) b)))) := by
  rw [mul_tmul_monoidAlgebraFiberSingle]
  refine (((monoidAlgebraSection ψ).hom n).hom.map_smul
    (ψ.u a b : k) (monoidAlgebraFiberSingle (c := c)
      ⟨a.val + b.val, by rw [map_add, a.property, b.property]; exact hij⟩)).trans ?_
  change (ψ.u a b : k) • ((monoidAlgebraSection ψ).hom n).hom
    (Finsupp.single _ 1) = _
  rw [monoidAlgebraSection_single, one_smul]
  have hw := whiskerLeft_hom_tmul (monMonoidAlgebra ψ).X (monoidAlgebraSection ψ) hij
    (monoidAlgebraFiberSingle (c := c) a) (monoidAlgebraFiberSingle (c := c) b)
  refine Eq.trans ?_ (congrArg
    (fun z ↦ ((μ[(monMonoidAlgebra ψ).X].hom ▷ (monMonoidAlgebra ψ).X.obj) n).hom
      (((α_ (monMonoidAlgebra ψ).X.obj (monMonoidAlgebra ψ).X.obj
        (monMonoidAlgebra ψ).X.obj).inv n).hom z)) hw).symm
  change (ψ.u a b : k) • monoidAlgebraSectionSingle ψ _ =
    ((μ[(monMonoidAlgebra ψ).X].hom ▷ (monMonoidAlgebra ψ).X.obj) n).hom
      (((α_ (monMonoidAlgebra ψ).X.obj (monMonoidAlgebra ψ).X.obj
        (monMonoidAlgebra ψ).X.obj).inv n).hom
        (tmul (monMonoidAlgebra ψ).X
          ((monMonoidAlgebra ψ).X ⊗ (monMonoidAlgebra ψ).X) hij
          (monoidAlgebraFiberSingle (c := c) a)
          (((monoidAlgebraSection ψ).hom j).hom (Finsupp.single b 1))))
  rw [monoidAlgebraSection_single, one_smul]
  have hterm (h : K) := congrArg
    (fun z ↦ ((μ[(monMonoidAlgebra ψ).X].hom ▷ (monMonoidAlgebra ψ).X.obj) n).hom z)
    (associator_inv_hom_tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X
      (monMonoidAlgebra ψ).X
      (l := f (a.val + h)) (m := j)
      (by rw [map_add, a.property])
      (by
        rw [map_add, map_add, map_neg, a.property, b.property]
        simpa [add_assoc] using hij)
      (by
        rw [map_add, map_neg, b.property]
        exact add_neg_cancel_left (f h) j) hij
      (monoidAlgebraFiberSingle (c := c) a)
      (monoidAlgebraSingle (c := c) (f := f) h)
      (monoidAlgebraSingle (c := c) (f := f) (-h + b.val)))
  simp only [monoidAlgebraSectionSingle, map_sum, map_smul]
  rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.addLeft a.val)]
  apply Finset.sum_congr rfl
  intro h _
  refine Eq.trans ?_ (congrArg
    (fun z ↦ (monoidAlgebraCardInv (k := k) (K := K) *
      (ψ.u h (-h + b.val) : k)⁻¹) • z) (hterm h)).symm
  have hah : i + f h = f (a.val + h) := by rw [map_add, a.property]
  have hfin : f (a.val + h) + f (-h + b.val) = n := by
    rw [map_add, map_add, map_neg, a.property, b.property]
    simpa [add_assoc] using hij
  have hwr := whiskerRight_hom_tmul μ[(monMonoidAlgebra ψ).X]
    (monMonoidAlgebra ψ).X hfin
    (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hah
      (monoidAlgebraFiberSingle (c := c) a)
      (monoidAlgebraSingle (c := c) (f := f) h))
    (monoidAlgebraSingle (c := c) (f := f) (-h + b.val))
  have hmul :
      (μ[(monMonoidAlgebra ψ).X].hom (f (a.val + h))).hom
          (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hah
            (monoidAlgebraFiberSingle (c := c) a)
            (monoidAlgebraSingle (c := c) (f := f) h)) =
        (ψ.u a h : k) • monoidAlgebraFiberSingle (c := c)
          (⟨a.val + h, rfl⟩ : {x : K // f x = f (a.val + h)}) := by
    exact mul_tmul_monoidAlgebraFiberSingle ψ hah a
      (⟨h, rfl⟩ : {x : K // f x = f h})
  let ωinv : k := ↑((c.ω i (f h) (f (-h + b.val)))⁻¹)
  let triple := tmul ((monMonoidAlgebra ψ).X ⊗ (monMonoidAlgebra ψ).X)
    (monMonoidAlgebra ψ).X hfin
    (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hah
      (monoidAlgebraFiberSingle (c := c) a)
      (monoidAlgebraSingle (c := c) (f := f) h))
    (monoidAlgebraSingle (c := c) (f := f) (-h + b.val))
  have hright :
      ((μ[(monMonoidAlgebra ψ).X].hom ▷ (monMonoidAlgebra ψ).X.obj) n).hom
          (ωinv • triple) =
        (ωinv * (ψ.u a h : k)) •
          tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
            (monoidAlgebraFiberSingle (c := c)
              (⟨a.val + h, rfl⟩ : {x : K // f x = f (a.val + h)}))
            (monoidAlgebraSingle (c := c) (f := f) (-h + b.val)) := by
    calc
      _ = ωinv • ((μ[(monMonoidAlgebra ψ).X].hom ▷
            (monMonoidAlgebra ψ).X.obj) n).hom triple :=
        ((μ[(monMonoidAlgebra ψ).X].hom ▷
          (monMonoidAlgebra ψ).X.obj) n).hom.map_smul ωinv triple
      _ = ωinv • tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
            ((μ[(monMonoidAlgebra ψ).X].hom (f (a.val + h))).hom
              (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hah
                (monoidAlgebraFiberSingle (c := c) a)
                (monoidAlgebraSingle (c := c) (f := f) h)))
            (monoidAlgebraSingle (c := c) (f := f) (-h + b.val)) :=
        congrArg (fun z ↦ ωinv • z) hwr
      _ = ωinv • tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
            ((ψ.u a h : k) • monoidAlgebraFiberSingle (c := c)
              (⟨a.val + h, rfl⟩ : {x : K // f x = f (a.val + h)}))
            (monoidAlgebraSingle (c := c) (f := f) (-h + b.val)) :=
        congrArg (fun z ↦ ωinv • tmul (monMonoidAlgebra ψ).X
          (monMonoidAlgebra ψ).X hfin z
          (monoidAlgebraSingle (c := c) (f := f) (-h + b.val))) hmul
      _ = _ := by
        have ht := congrArg
          (fun L ↦ L (monoidAlgebraSingle (c := c) (f := f) (-h + b.val)))
          ((tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin).map_smul
            (ψ.u a h : k)
            (monoidAlgebraFiberSingle (c := c)
              (⟨a.val + h, rfl⟩ : {x : K // f x = f (a.val + h)})))
        calc
          _ = ωinv • ((ψ.u a h : k) •
              tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
                (monoidAlgebraFiberSingle (c := c)
                  (⟨a.val + h, rfl⟩ : {x : K // f x = f (a.val + h)}))
                (monoidAlgebraSingle (c := c) (f := f) (-h + b.val))) := by
            apply congrArg (fun z ↦ ωinv • z)
            exact ht.trans (LinearMap.smul_apply _ _ _)
          _ = _ := by rw [smul_smul]
  refine Eq.trans ?_ (congrArg
    (fun z ↦ (monoidAlgebraCardInv (k := k) (K := K) *
      (ψ.u h (-h + b.val) : k)⁻¹) • z) hright).symm
  have hx : -(a.val + h) + (a.val + b.val) = -h + b.val := by simp [add_assoc]
  rw [show (Equiv.addLeft a.val) h = a.val + h from rfl]
  have hfin' : f (a.val + h) + f (-(a.val + h) + (a.val + b.val)) = n := by
    simpa only [hx] using hfin
  have tmul_transport (x y : K) (hxy : x = y)
      (px : f (a.val + h) + f x = n) (py : f (a.val + h) + f y = n) :
      tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X px
          (monoidAlgebraSingle (c := c) (f := f) (a.val + h))
          (monoidAlgebraSingle (c := c) (f := f) x) =
        tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X py
          (monoidAlgebraSingle (c := c) (f := f) (a.val + h))
          (monoidAlgebraSingle (c := c) (f := f) y) := by
    subst y
    rw [Subsingleton.elim px py]
  have hv :
      tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin'
          (monoidAlgebraSingle (c := c) (f := f) (a.val + h))
          (monoidAlgebraSingle (c := c) (f := f) (-(a.val + h) + (a.val + b.val))) =
        tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
          (monoidAlgebraFiberSingle (c := c)
            (⟨a.val + h, rfl⟩ : {x : K // f x = f (a.val + h)}))
          (monoidAlgebraSingle (c := c) (f := f) (-h + b.val)) := by
    refine (tmul_transport _ _ hx hfin' hfin).trans ?_
    rfl
  rw [hv, smul_smul, smul_smul]
  apply congrArg (fun z : k ↦ z • _)
  dsimp [ωinv]
  have hω :
      (↑((c.ω i (f h) (f (-h + b.val)))⁻¹) : k) =
        ↑((c.ω (f a.val) (f h) (f (-h + b.val)))⁻¹) := by
    rw [a.property]
  rw [hx, hω]
  calc
    _ = monoidAlgebraCardInv (k := k) (K := K) *
          ((ψ.u a.val b.val : k) * (ψ.u (a.val + h) (-h + b.val) : k)⁻¹) := by ring
    _ = monoidAlgebraCardInv (k := k) (K := K) *
          (↑((c.ω (f a.val) (f h) (f (-h + b.val)))⁻¹) *
            (ψ.u a.val h : k) * (ψ.u h (-h + b.val) : k)⁻¹) :=
      congrArg (fun z : k ↦ monoidAlgebraCardInv (k := k) (K := K) * z)
        (left_section_coeff ψ a.val h b.val)
    _ = _ := by ring

omit [CharZero k] in
/-- The averaging section is linear for the left regular action, with the inverse associator of
`Vec^c_G` appearing explicitly. -/
lemma mul_monoidAlgebraSection :
    μ[(monMonoidAlgebra ψ).X] ≫ monoidAlgebraSection ψ =
      ((monMonoidAlgebra ψ).X ◁ monoidAlgebraSection ψ) ≫
        (α_ (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X
          (monMonoidAlgebra ψ).X).inv ≫
        (μ[(monMonoidAlgebra ψ).X] ▷ (monMonoidAlgebra ψ).X) := by
  apply tensor_hom_ext
  intro i j n hij x y
  have maps_zero {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] [Module k M]
      [Module k N] (L R : M →ₗ[k] N) {z : M} (hz : z = 0) : L z = R z := by
    rw [hz, map_zero, map_zero]
  have maps_add {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] [Module k M]
      [Module k N] (L R : M →ₗ[k] N) {z z₁ z₂ : M} (hz : z = z₁ + z₂)
      (h₁ : L z₁ = R z₁) (h₂ : L z₂ = R z₂) : L z = R z := by
    rw [hz, map_add, map_add, h₁, h₂]
  have maps_smul {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] [Module k M]
      [Module k N] (L R : M →ₗ[k] N) {z z₁ : M} (t : k) (hz : z = t • z₁)
      (h₁ : L z₁ = R z₁) : L z = R z := by
    rw [hz, map_smul, map_smul, h₁]
  induction x using Finsupp.induction_linear with
  | zero =>
    have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij 0 y = 0 := by
      rw [map_zero, LinearMap.zero_apply]
    exact maps_zero _ _ hz
  | add x x' hx hx' =>
    have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij (x + x') y =
        tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij x y +
          tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij x' y := by
      change tmul (monoidAlgebra c f) (monoidAlgebra c f) hij (x + x') y =
        tmul (monoidAlgebra c f) (monoidAlgebra c f) hij x y +
          tmul (monoidAlgebra c f) (monoidAlgebra c f) hij x' y
      exact (congrArg (fun L ↦ L y)
        ((tmul (monoidAlgebra c f) (monoidAlgebra c f) hij).map_add x x')).trans
          (LinearMap.add_apply _ _ y)
    exact maps_add _ _ hz hx hx'
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero =>
      have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
          (Finsupp.single a r) 0 = 0 := by
        rw [map_zero]
      exact maps_zero _ _ hz
    | add y y' hy hy' =>
      have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
          (Finsupp.single a r) (y + y') =
          tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
              (Finsupp.single a r) y +
            tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
              (Finsupp.single a r) y' := by
        change tmul (monoidAlgebra c f) (monoidAlgebra c f) hij
            (Finsupp.single a r) (y + y') =
          tmul (monoidAlgebra c f) (monoidAlgebra c f) hij (Finsupp.single a r) y +
            tmul (monoidAlgebra c f) (monoidAlgebra c f) hij (Finsupp.single a r) y'
        exact (tmul (monoidAlgebra c f) (monoidAlgebra c f) hij
          (Finsupp.single a r)).map_add y y'
      exact maps_add _ _ hz hy hy'
    | single b s =>
      have ha : (Finsupp.single a r : {x : K // f x = i} →₀ k) =
          r • monoidAlgebraFiberSingle (c := c) a := by
        change Finsupp.single a r = r • Finsupp.single a 1
        have h : r • (Finsupp.single a 1 : {x : K // f x = i} →₀ k) =
            Finsupp.single a r := by
          rw [Finsupp.smul_single, smul_eq_mul, _root_.mul_one]
        exact h.symm
      have hb : (Finsupp.single b s : {x : K // f x = j} →₀ k) =
          s • monoidAlgebraFiberSingle (c := c) b := by
        change Finsupp.single b s = s • Finsupp.single b 1
        have h : s • (Finsupp.single b 1 : {x : K // f x = j} →₀ k) =
            Finsupp.single b s := by
          rw [Finsupp.smul_single, smul_eq_mul, _root_.mul_one]
        exact h.symm
      have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
          (Finsupp.single a r) (Finsupp.single b s) =
          (r * s) • tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
            (monoidAlgebraFiberSingle (c := c) a)
            (monoidAlgebraFiberSingle (c := c) b) := by
        change tmul (monoidAlgebra c f) (monoidAlgebra c f) hij
            (Finsupp.single a r) (Finsupp.single b s) = _
        rw [ha, hb]
        let T := tmul (monoidAlgebra c f) (monoidAlgebra c f) hij
        calc
          T (r • monoidAlgebraFiberSingle (c := c) a)
              (s • monoidAlgebraFiberSingle (c := c) b) =
              s • T (r • monoidAlgebraFiberSingle (c := c) a)
                (monoidAlgebraFiberSingle (c := c) b) :=
            (T (r • monoidAlgebraFiberSingle (c := c) a)).map_smul s _
          _ = s • (r • T (monoidAlgebraFiberSingle (c := c) a)
                (monoidAlgebraFiberSingle (c := c) b)) := by
            apply congrArg (fun z ↦ s • z)
            calc
              T (r • monoidAlgebraFiberSingle (c := c) a)
                  (monoidAlgebraFiberSingle (c := c) b) =
                  (r • T (monoidAlgebraFiberSingle (c := c) a))
                    (monoidAlgebraFiberSingle (c := c) b) :=
                congrArg (fun L ↦ L (monoidAlgebraFiberSingle (c := c) b))
                  (T.map_smul r (monoidAlgebraFiberSingle (c := c) a))
              _ = r • T (monoidAlgebraFiberSingle (c := c) a)
                    (monoidAlgebraFiberSingle (c := c) b) :=
                LinearMap.smul_apply _ _ _
          _ = (r * s) • T (monoidAlgebraFiberSingle (c := c) a)
                (monoidAlgebraFiberSingle (c := c) b) := by
            rw [smul_smul, _root_.mul_comm]
      apply maps_smul _ _ (r * s) hz
      exact mul_monoidAlgebraSection_basis ψ hij a b

omit [CharZero k] in
private lemma whiskerLeft_mul_monoidAlgebra_term {i j n : Additive G}
    (a : {x : K // f x = i}) (b : {x : K // f x = j}) (h : K)
    (hx : (-h + a.val) + b.val = -h + (a.val + b.val))
    (hyz : f (-h + a.val) + j = f (-h + (a.val + b.val)))
    (hfin : f h + f (-h + (a.val + b.val)) = n) :
    (((monMonoidAlgebra ψ).X.obj ◁ μ[(monMonoidAlgebra ψ).X].hom) n).hom
        ((c.ω (f h) (f (-h + a.val)) j : k) •
          tmul (monMonoidAlgebra ψ).X
            ((monMonoidAlgebra ψ).X ⊗ (monMonoidAlgebra ψ).X) hfin
            (monoidAlgebraSingle (c := c) (f := f) h)
            (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hyz
              (monoidAlgebraSingle (c := c) (f := f) (-h + a.val))
              (monoidAlgebraFiberSingle (c := c) b))) =
      ((c.ω (f h) (f (-h + a.val)) j : k) * (ψ.u (-h + a.val) b : k)) •
        tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
          (monoidAlgebraSingle (c := c) (f := f) h)
          (monoidAlgebraFiberSingle (c := c)
            (⟨(-h + a.val) + b.val, congrArg f hx⟩ :
              {x : K // f x = f (-h + (a.val + b.val))})) := by
  have hwl := whiskerLeft_hom_tmul (monMonoidAlgebra ψ).X
    μ[(monMonoidAlgebra ψ).X] hfin
    (monoidAlgebraSingle (c := c) (f := f) h)
    (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hyz
      (monoidAlgebraSingle (c := c) (f := f) (-h + a.val))
      (monoidAlgebraFiberSingle (c := c) b))
  have hmul :
      (μ[(monMonoidAlgebra ψ).X].hom (f (-h + (a.val + b.val)))).hom
          (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hyz
            (monoidAlgebraSingle (c := c) (f := f) (-h + a.val))
            (monoidAlgebraFiberSingle (c := c) b)) =
        (ψ.u (-h + a.val) b : k) • monoidAlgebraFiberSingle (c := c)
          (⟨(-h + a.val) + b.val, congrArg f hx⟩ :
            {x : K // f x = f (-h + (a.val + b.val))}) := by
    exact mul_tmul_monoidAlgebraFiberSingle ψ hyz
      (⟨-h + a.val, rfl⟩ : {x : K // f x = f (-h + a.val)}) b
  let ω : k := c.ω (f h) (f (-h + a.val)) j
  let triple := tmul (monMonoidAlgebra ψ).X
    ((monMonoidAlgebra ψ).X ⊗ (monMonoidAlgebra ψ).X) hfin
    (monoidAlgebraSingle (c := c) (f := f) h)
    (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hyz
      (monoidAlgebraSingle (c := c) (f := f) (-h + a.val))
      (monoidAlgebraFiberSingle (c := c) b))
  calc
    _ = ω • (((monMonoidAlgebra ψ).X.obj ◁
          μ[(monMonoidAlgebra ψ).X].hom) n).hom triple :=
      (((monMonoidAlgebra ψ).X.obj ◁
        μ[(monMonoidAlgebra ψ).X].hom) n).hom.map_smul ω triple
    _ = ω • tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
          (monoidAlgebraSingle (c := c) (f := f) h)
          ((μ[(monMonoidAlgebra ψ).X].hom
            (f (-h + (a.val + b.val)))).hom
            (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hyz
              (monoidAlgebraSingle (c := c) (f := f) (-h + a.val))
              (monoidAlgebraFiberSingle (c := c) b))) :=
      congrArg (fun z ↦ ω • z) hwl
    _ = ω • tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
          (monoidAlgebraSingle (c := c) (f := f) h)
          ((ψ.u (-h + a.val) b : k) •
            monoidAlgebraFiberSingle (c := c)
              (⟨(-h + a.val) + b.val, congrArg f hx⟩ :
                {x : K // f x = f (-h + (a.val + b.val))})) :=
      congrArg (fun z ↦ ω • tmul (monMonoidAlgebra ψ).X
        (monMonoidAlgebra ψ).X hfin
        (monoidAlgebraSingle (c := c) (f := f) h) z) hmul
    _ = _ := by
      have ht := (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
        (monoidAlgebraSingle (c := c) (f := f) h)).map_smul
          (ψ.u (-h + a.val) b : k)
          (monoidAlgebraFiberSingle (c := c)
            (⟨(-h + a.val) + b.val, congrArg f hx⟩ :
              {x : K // f x = f (-h + (a.val + b.val))}))
      calc
        _ = ω • ((ψ.u (-h + a.val) b : k) •
              tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
                (monoidAlgebraSingle (c := c) (f := f) h)
                (monoidAlgebraFiberSingle (c := c)
                  (⟨(-h + a.val) + b.val, congrArg f hx⟩ :
                    {x : K // f x = f (-h + (a.val + b.val))}))) :=
          congrArg (fun z ↦ ω • z) ht
        _ = _ := by rw [smul_smul]

omit [CharZero k] in
private lemma monoidAlgebraSection_mul_right_basis {i j n : Additive G} (hij : i + j = n)
    (a : {x : K // f x = i}) (b : {x : K // f x = j}) :
    ((monoidAlgebraSection ψ).hom n).hom
        ((μ[(monMonoidAlgebra ψ).X].hom n).hom
          (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
            (monoidAlgebraFiberSingle (c := c) a)
            (monoidAlgebraFiberSingle (c := c) b))) =
      (((monMonoidAlgebra ψ).X.obj ◁ μ[(monMonoidAlgebra ψ).X].hom) n).hom
        (((α_ (monMonoidAlgebra ψ).X.obj (monMonoidAlgebra ψ).X.obj
          (monMonoidAlgebra ψ).X.obj).hom n).hom
          ((((monoidAlgebraSection ψ).hom ▷ (monMonoidAlgebra ψ).X.obj) n).hom
            (tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
              (monoidAlgebraFiberSingle (c := c) a)
              (monoidAlgebraFiberSingle (c := c) b)))) := by
  rw [mul_tmul_monoidAlgebraFiberSingle]
  refine (((monoidAlgebraSection ψ).hom n).hom.map_smul
    (ψ.u a b : k) (monoidAlgebraFiberSingle (c := c)
      ⟨a.val + b.val, by rw [map_add, a.property, b.property]; exact hij⟩)).trans ?_
  change (ψ.u a b : k) • ((monoidAlgebraSection ψ).hom n).hom
    (Finsupp.single _ 1) = _
  rw [monoidAlgebraSection_single, one_smul]
  have hw := whiskerRight_hom_tmul (monoidAlgebraSection ψ)
    (monMonoidAlgebra ψ).X hij (monoidAlgebraFiberSingle (c := c) a)
    (monoidAlgebraFiberSingle (c := c) b)
  refine Eq.trans ?_ (congrArg
    (fun z ↦ (((monMonoidAlgebra ψ).X.obj ◁ μ[(monMonoidAlgebra ψ).X].hom) n).hom
      (((α_ (monMonoidAlgebra ψ).X.obj (monMonoidAlgebra ψ).X.obj
        (monMonoidAlgebra ψ).X.obj).hom n).hom z)) hw).symm
  change (ψ.u a b : k) • monoidAlgebraSectionSingle ψ _ =
    (((monMonoidAlgebra ψ).X.obj ◁ μ[(monMonoidAlgebra ψ).X].hom) n).hom
      (((α_ (monMonoidAlgebra ψ).X.obj (monMonoidAlgebra ψ).X.obj
        (monMonoidAlgebra ψ).X.obj).hom n).hom
        (tmul ((monMonoidAlgebra ψ).X ⊗ (monMonoidAlgebra ψ).X)
          (monMonoidAlgebra ψ).X hij
          (((monoidAlgebraSection ψ).hom i).hom (Finsupp.single a 1))
          (monoidAlgebraFiberSingle (c := c) b)))
  rw [monoidAlgebraSection_single, one_smul]
  simp only [monoidAlgebraSectionSingle, map_sum, map_smul]
  let T := tmul ((monMonoidAlgebra ψ).X ⊗ (monMonoidAlgebra ψ).X)
    (monMonoidAlgebra ψ).X hij
  let v (h : K) := tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X
    (n := i) (by
      rw [map_add, map_neg, a.property]
      exact add_neg_cancel_left (f h) i)
    (monoidAlgebraSingle (c := c) (f := f) h)
    (monoidAlgebraSingle (c := c) (f := f) (-h + a.val))
  let W (h : K) := (monoidAlgebraCardInv (k := k) (K := K) *
    (ψ.u h (-h + a.val) : k)⁻¹) • T (v h)
  have hsum :
      (∑ h, W h) (monoidAlgebraFiberSingle (c := c) b) =
        ∑ h, W h (monoidAlgebraFiberSingle (c := c) b) :=
    map_sum (LinearMap.applyₗ (R := k)
      (monoidAlgebraFiberSingle (c := c) b)) W Finset.univ
  rw [Finset.smul_sum]
  change _ =
    (((monMonoidAlgebra ψ).X.obj ◁ μ[(monMonoidAlgebra ψ).X].hom) n).hom
      (((α_ (monMonoidAlgebra ψ).X.obj (monMonoidAlgebra ψ).X.obj
        (monMonoidAlgebra ψ).X.obj).hom n).hom
        ((∑ h, W h) (monoidAlgebraFiberSingle (c := c) b)))
  rw [hsum]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro h _
  have hW :
      W h (monoidAlgebraFiberSingle (c := c) b) =
        (monoidAlgebraCardInv (k := k) (K := K) *
          (ψ.u h (-h + a.val) : k)⁻¹) •
            T (v h) (monoidAlgebraFiberSingle (c := c) b) := by
    dsimp [W]
    exact LinearMap.smul_apply _ _ _
  rw [hW, map_smul, map_smul]
  have hxy : f h + f (-h + a.val) = i := by
    rw [map_add, map_neg, a.property]
    exact add_neg_cancel_left (f h) i
  have hx : (-h + a.val) + b.val = -h + (a.val + b.val) := by
    simp [add_assoc]
  have hyz : f (-h + a.val) + j = f (-h + (a.val + b.val)) := by
    calc
      _ = f (-h + a.val) + f b.val := congrArg (fun z ↦ f (-h + a.val) + z)
        b.property.symm
      _ = f ((-h + a.val) + b.val) := (map_add f _ _).symm
      _ = _ := congrArg f hx
  have hfin : f h + f (-h + (a.val + b.val)) = n := by
    rw [map_add, map_add, map_neg, a.property, b.property]
    simpa [add_assoc] using hij
  have hterm := congrArg
    (fun z ↦ (((monMonoidAlgebra ψ).X.obj ◁ μ[(monMonoidAlgebra ψ).X].hom) n).hom z)
    (associator_hom_hom_tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X
      (monMonoidAlgebra ψ).X hxy hij hyz hfin
      (monoidAlgebraSingle (c := c) (f := f) h)
      (monoidAlgebraSingle (c := c) (f := f) (-h + a.val))
      (monoidAlgebraFiberSingle (c := c) b))
  refine Eq.trans ?_ (congrArg
    (fun z ↦ (monoidAlgebraCardInv (k := k) (K := K) *
      (ψ.u h (-h + a.val) : k)⁻¹) • z) hterm).symm
  have hright := whiskerLeft_mul_monoidAlgebra_term ψ a b h hx hyz hfin
  refine Eq.trans ?_ (congrArg
    (fun z ↦ (monoidAlgebraCardInv (k := k) (K := K) *
      (ψ.u h (-h + a.val) : k)⁻¹) • z) hright).symm
  have hv :
      tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
          (monoidAlgebraSingle (c := c) (f := f) h)
          (monoidAlgebraFiberSingle (c := c)
            (⟨(-h + a.val) + b.val, by
              exact congrArg f hx⟩ :
              {x : K // f x = f (-h + (a.val + b.val))})) =
        tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hfin
          (monoidAlgebraSingle (c := c) (f := f) h)
          (monoidAlgebraSingle (c := c) (f := f) (-h + (a.val + b.val))) := by
    apply congrArg (fun z ↦ tmul (monMonoidAlgebra ψ).X
      (monMonoidAlgebra ψ).X hfin
      (monoidAlgebraSingle (c := c) (f := f) h) z)
    apply congrArg (fun z ↦ Finsupp.single z 1)
    exact Subtype.ext hx
  rw [hv, smul_smul, smul_smul]
  apply congrArg (fun z : k ↦ z • _)
  have hω :
      (c.ω (f h) (f (-h + a.val)) j : k) =
        (c.ω (f h) (f (-h + a.val)) (f b.val) : k) := by
    rw [b.property]
  rw [hω]
  calc
    _ = monoidAlgebraCardInv (k := k) (K := K) *
          ((ψ.u a.val b.val : k) *
            (ψ.u h (-h + (a.val + b.val)) : k)⁻¹) := by ring
    _ = monoidAlgebraCardInv (k := k) (K := K) *
          ((c.ω (f h) (f (-h + a.val)) (f b.val) : k) *
            (ψ.u (-h + a.val) b.val : k) *
              (ψ.u h (-h + a.val) : k)⁻¹) :=
      congrArg (fun z : k ↦ monoidAlgebraCardInv (k := k) (K := K) * z)
        (right_section_coeff ψ a.val h b.val)
    _ = _ := by ring

omit [CharZero k] in
/-- The averaging section is linear for the right regular action, with the associator of
`Vec^c_G` appearing explicitly. -/
lemma monoidAlgebraSection_mul_right :
    μ[(monMonoidAlgebra ψ).X] ≫ monoidAlgebraSection ψ =
      (monoidAlgebraSection ψ ▷ (monMonoidAlgebra ψ).X) ≫
        (α_ (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X
          (monMonoidAlgebra ψ).X).hom ≫
        ((monMonoidAlgebra ψ).X ◁ μ[(monMonoidAlgebra ψ).X]) := by
  apply tensor_hom_ext
  intro i j n hij x y
  have maps_zero {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] [Module k M]
      [Module k N] (L R : M →ₗ[k] N) {z : M} (hz : z = 0) : L z = R z := by
    rw [hz, map_zero, map_zero]
  have maps_add {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] [Module k M]
      [Module k N] (L R : M →ₗ[k] N) {z z₁ z₂ : M} (hz : z = z₁ + z₂)
      (h₁ : L z₁ = R z₁) (h₂ : L z₂ = R z₂) : L z = R z := by
    rw [hz, map_add, map_add, h₁, h₂]
  have maps_smul {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] [Module k M]
      [Module k N] (L R : M →ₗ[k] N) {z z₁ : M} (t : k) (hz : z = t • z₁)
      (h₁ : L z₁ = R z₁) : L z = R z := by
    rw [hz, map_smul, map_smul, h₁]
  induction x using Finsupp.induction_linear with
  | zero =>
    have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij 0 y = 0 := by
      rw [map_zero, LinearMap.zero_apply]
    exact maps_zero _ _ hz
  | add x x' hx hx' =>
    have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij (x + x') y =
        tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij x y +
          tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij x' y := by
      change tmul (monoidAlgebra c f) (monoidAlgebra c f) hij (x + x') y =
        tmul (monoidAlgebra c f) (monoidAlgebra c f) hij x y +
          tmul (monoidAlgebra c f) (monoidAlgebra c f) hij x' y
      exact (congrArg (fun L ↦ L y)
        ((tmul (monoidAlgebra c f) (monoidAlgebra c f) hij).map_add x x')).trans
          (LinearMap.add_apply _ _ y)
    exact maps_add _ _ hz hx hx'
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero =>
      have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
          (Finsupp.single a r) 0 = 0 := by
        rw [map_zero]
      exact maps_zero _ _ hz
    | add y y' hy hy' =>
      have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
          (Finsupp.single a r) (y + y') =
          tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
              (Finsupp.single a r) y +
            tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
              (Finsupp.single a r) y' := by
        change tmul (monoidAlgebra c f) (monoidAlgebra c f) hij
            (Finsupp.single a r) (y + y') =
          tmul (monoidAlgebra c f) (monoidAlgebra c f) hij (Finsupp.single a r) y +
            tmul (monoidAlgebra c f) (monoidAlgebra c f) hij (Finsupp.single a r) y'
        exact (tmul (monoidAlgebra c f) (monoidAlgebra c f) hij
          (Finsupp.single a r)).map_add y y'
      exact maps_add _ _ hz hy hy'
    | single b s =>
      have ha : (Finsupp.single a r : {x : K // f x = i} →₀ k) =
          r • monoidAlgebraFiberSingle (c := c) a := by
        change Finsupp.single a r = r • Finsupp.single a 1
        have h : r • (Finsupp.single a 1 : {x : K // f x = i} →₀ k) =
            Finsupp.single a r := by
          rw [Finsupp.smul_single, smul_eq_mul, _root_.mul_one]
        exact h.symm
      have hb : (Finsupp.single b s : {x : K // f x = j} →₀ k) =
          s • monoidAlgebraFiberSingle (c := c) b := by
        change Finsupp.single b s = s • Finsupp.single b 1
        have h : s • (Finsupp.single b 1 : {x : K // f x = j} →₀ k) =
            Finsupp.single b s := by
          rw [Finsupp.smul_single, smul_eq_mul, _root_.mul_one]
        exact h.symm
      have hz : tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
          (Finsupp.single a r) (Finsupp.single b s) =
          (r * s) • tmul (monMonoidAlgebra ψ).X (monMonoidAlgebra ψ).X hij
            (monoidAlgebraFiberSingle (c := c) a)
            (monoidAlgebraFiberSingle (c := c) b) := by
        change tmul (monoidAlgebra c f) (monoidAlgebra c f) hij
            (Finsupp.single a r) (Finsupp.single b s) = _
        rw [ha, hb]
        let T := tmul (monoidAlgebra c f) (monoidAlgebra c f) hij
        calc
          T (r • monoidAlgebraFiberSingle (c := c) a)
              (s • monoidAlgebraFiberSingle (c := c) b) =
              s • T (r • monoidAlgebraFiberSingle (c := c) a)
                (monoidAlgebraFiberSingle (c := c) b) :=
            (T (r • monoidAlgebraFiberSingle (c := c) a)).map_smul s _
          _ = s • (r • T (monoidAlgebraFiberSingle (c := c) a)
                (monoidAlgebraFiberSingle (c := c) b)) := by
            apply congrArg (fun z ↦ s • z)
            calc
              T (r • monoidAlgebraFiberSingle (c := c) a)
                  (monoidAlgebraFiberSingle (c := c) b) =
                  (r • T (monoidAlgebraFiberSingle (c := c) a))
                    (monoidAlgebraFiberSingle (c := c) b) :=
                congrArg (fun L ↦ L (monoidAlgebraFiberSingle (c := c) b))
                  (T.map_smul r (monoidAlgebraFiberSingle (c := c) a))
              _ = r • T (monoidAlgebraFiberSingle (c := c) a)
                    (monoidAlgebraFiberSingle (c := c) b) :=
                LinearMap.smul_apply _ _ _
          _ = (r * s) • T (monoidAlgebraFiberSingle (c := c) a)
                (monoidAlgebraFiberSingle (c := c) b) := by
            rw [smul_smul, _root_.mul_comm]
      apply maps_smul _ _ (r * s) hz
      exact monoidAlgebraSection_mul_right_basis ψ hij a b

/-! ### Ordinary sanity-check consumers -/

/-- The ordinary grading of an additive group, viewed as grading by its multiplicative type tag. -/
def ordinaryMonoidAlgebraGrading (L : Type u) [AddMonoid L] :
    L →+ Additive (Multiplicative L) :=
  (AddEquiv.additiveMultiplicative L).symm.toAddMonoidHom

/-- The constant-one gauge for an ordinary, untwisted graded group algebra. -/
def ordinaryMonoidAlgebraGauge {F L : Type u} [CommMonoid F] [AddMonoid L] :
    GradedObject.TwistingCocycle.Gauge 1
      ((1 : GradedObject.TwistingCocycle (Additive (Multiplicative L)) F).comap
        (ordinaryMonoidAlgebraGrading L)) where
  u _ _ := 1
  u_zero_left _ := rfl
  u_zero_right _ := rfl
  coherence _ _ _ := by simp

/-- The averaging section for the ordinary rational group algebra of the trivial group. -/
abbrev trivialGroupMonoidAlgebraSection :=
  monoidAlgebraSection (ordinaryMonoidAlgebraGauge (F := Rat) (L := ZMod 1))

/-- For the ordinary trivial-group algebra, the displayed averaging section splits multiplication
and satisfies both bimodule equations. -/
theorem trivialGroupMonoidAlgebraSection_equations :
    let ψ := ordinaryMonoidAlgebraGauge (F := Rat) (L := ZMod 1)
    let A := (monMonoidAlgebra ψ).X
    trivialGroupMonoidAlgebraSection ≫ μ[A] = 𝟙 A ∧
      μ[A] ≫ trivialGroupMonoidAlgebraSection =
        (A ◁ trivialGroupMonoidAlgebraSection) ≫ (α_ A A A).inv ≫ (μ[A] ▷ A) ∧
      μ[A] ≫ trivialGroupMonoidAlgebraSection =
        (trivialGroupMonoidAlgebraSection ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ μ[A]) := by
  exact ⟨monoidAlgebraSection_mul _, mul_monoidAlgebraSection _,
    monoidAlgebraSection_mul_right _⟩

/-- The averaging section for the ordinary rational group algebra of the cyclic group `C₂`. -/
abbrev cyclicTwoMonoidAlgebraSection :=
  monoidAlgebraSection (ordinaryMonoidAlgebraGauge (F := Rat) (L := ZMod 2))

/-- For the ordinary `C₂` group algebra, the displayed averaging section splits multiplication
and satisfies both bimodule equations. -/
theorem cyclicTwoMonoidAlgebraSection_equations :
    let ψ := ordinaryMonoidAlgebraGauge (F := Rat) (L := ZMod 2)
    let A := (monMonoidAlgebra ψ).X
    cyclicTwoMonoidAlgebraSection ≫ μ[A] = 𝟙 A ∧
      μ[A] ≫ cyclicTwoMonoidAlgebraSection =
        (A ◁ cyclicTwoMonoidAlgebraSection) ≫ (α_ A A A).inv ≫ (μ[A] ▷ A) ∧
      μ[A] ≫ cyclicTwoMonoidAlgebraSection =
        (cyclicTwoMonoidAlgebraSection ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ μ[A]) := by
  exact ⟨monoidAlgebraSection_mul _, mul_monoidAlgebraSection _,
    monoidAlgebraSection_mul_right _⟩

end TauCeti.VecTwisted
