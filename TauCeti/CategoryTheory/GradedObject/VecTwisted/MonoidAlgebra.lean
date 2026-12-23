/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import TauCeti.CategoryTheory.GradedObject.Twisted.Comap
public import TauCeti.CategoryTheory.GradedObject.Twisted.Equivalence
public import TauCeti.CategoryTheory.GradedObject.Twisted.MonObj
public import TauCeti.CategoryTheory.GradedObject.VecTwisted

/-!
# Twisted monoid algebras as algebra objects of `Vec^ω_G`

Let `ω` be a normalized `3`-cocycle on a monoid `G` with values in the units of a commutative ring
`R`. As for the category `TauCeti.VecTwisted R G ω` itself, the grading is written additively,
in `Additive G`. Let `K` be an additive monoid, `f : K →+ Additive G` a homomorphism, and `ψ` a
normalized two-cochain on `K` trivializing the pulled back cocycle `f^* ω`, in the sense that
`ψ(a, b) ψ(a + b, d) = ω(f a, f b, f d) ψ(b, d) ψ(a, b + d)`.
This file constructs the twisted monoid algebra of `K`, graded by `f`, as a monoid object of the
twisted graded category: its component in degree `g` is the free module on the fibre `f⁻¹(g)`,
the product of the basis vectors `e_a` and `e_b` is `ψ(a, b) e_{a + b}`, and the unit is `e_0`.
The trivialization equation is exactly the associativity law twisted by `ω`. When `K` is finite
the twisted monoid algebra is a monoid object of `Vec^ω_G`.

For a subgroup `H` of a group `G`, `K = Additive H` and `f = H.subtype.toAdditive`, this is the
algebra `A(H, ψ) = ⊕_{h ∈ H} δ_h` of `Vec^ω_G` with multiplication `e_g e_h = ψ(g, h) e_{gh}`,
whose categories of modules are the module categories `M(H, ψ)` over `Vec^ω_G`. The condition on
`ψ` says `dψ = (ω|_H)⁻¹` for the coboundary `(dψ)(a, b, d) = ψ(b, d) ψ(a, bd) / (ψ(ab, d) ψ(a, b))`.
It is recorded as a gauge `TauCeti.GradedObject.TwistingCocycle.Gauge 1 (c.comap f)` from the
trivial cocycle to the pulled back one, that is a monoidal structure on the identity functor from
`K`-graded modules to `K`-graded modules twisted by `f^* ω`.

## Main definitions

* `TauCeti.VecTwisted.monoidAlgebraObj f`: the graded module whose component in degree `g` is the
  free module on `{k // f k = g}`.
* `TauCeti.VecTwisted.monoidAlgebraMul ψ i j` and `TauCeti.VecTwisted.monoidAlgebraOne f`: its
  homogeneous multiplications `e_a ⊗ e_b ↦ ψ(a, b) e_{a + b}` and its unit `1 ↦ e_0`.
* `TauCeti.VecTwisted.monObjMonoidAlgebraObj ψ`: the monoid object structure on
  `monoidAlgebraObj f` in `c`-twisted graded modules.
* `TauCeti.VecTwisted.monoidAlgebra c f` and `TauCeti.VecTwisted.twistedMonoidAlgebra ψ`: for `K`
  finite, `monoidAlgebraObj f` as an object of `Vec^ω_G`, and the resulting monoid object of
  `Vec^ω_G`.

## Main statements

* `TauCeti.VecTwisted.monoidAlgebraMul_assoc`: the twisted associativity law, which is the
  trivialization equation for `ψ`.
* `TauCeti.VecTwisted.ιTensorObj_mul_twistedMonoidAlgebra` and
  `TauCeti.VecTwisted.one_twistedMonoidAlgebra_zero`: the multiplication and unit of
  `twistedMonoidAlgebra ψ` on homogeneous components.

## Implementation notes

The two-cochain `ψ` is a factor set, that is a `2`-cocycle, only when `f^* ω` is trivial; in
general the multiplication `e_a e_b = ψ(a, b) e_{a + b}` is associative only up to the associator
of `Vec^ω_G`. So the underlying module is not the ordinary twisted monoid algebra
`TauCeti.twistedMonoidAlgebra` of a factor set, and the construction is made degree by degree
through `TauCeti.TwistedGradedObject.monObjOfHomogeneous`. The grading is given by a
homomorphism `f` rather than a subgroup, so that the degree of a basis vector is a value of `f`
rather than a membership proof; a subgroup is the case `f = H.subtype.toAdditive`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Example 9.7.2
* S. Natale, *On the equivalence of module categories over a group-theoretical fusion
  category*, SIGMA 13 (2017), 042, arXiv:1608.04435, §1 and §2.1
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj
open CategoryTheory.GradedObject

universe u

namespace TauCeti.VecTwisted

variable {R : Type u} [CommRing R] {G K : Type u} [Monoid G] [AddMonoid K]

section Homogeneous

variable (f : K →+ Additive G)

/-- The graded module whose component in degree `g` is the free module on the fibre of `f`
over `g`, with basis vectors `e_k` for `f k = g`. -/
abbrev monoidAlgebraObj : GradedObject (Additive G) (ModuleCat.{u} R) :=
  fun n ↦ ModuleCat.of R ({k : K // f k = n} →₀ R)

/-- Transport between components of `monoidAlgebraObj f` along an equality of degrees keeps the
basis vectors. -/
@[simp]
lemma eqToHom_single {n m : Additive G} (h : n = m) (k : {k : K // f k = n})
    (r : R) :
    (eqToHom (congrArg (monoidAlgebraObj (R := R) f) h)).hom (Finsupp.single k r) =
      Finsupp.single ⟨k.val, k.property.trans h⟩ r := by
  subst h
  rfl

/-- A component of `monoidAlgebraObj f` over a degree outside the image of `f` is zero. -/
lemma isZero_monoidAlgebraObj {n : Additive G} (hn : n ∉ Set.range f) :
    IsZero (monoidAlgebraObj (R := R) f n) := by
  have : IsEmpty {k : K // f k = n} := ⟨fun k ↦ hn ⟨k.val, k.property⟩⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The unit of the twisted monoid algebra: the linear map `r ↦ r e_0` into the component in
degree `0`. -/
def monoidAlgebraOne : 𝟙_ (ModuleCat.{u} R) ⟶ monoidAlgebraObj (R := R) f 0 :=
  ModuleCat.ofHom (Finsupp.lsingle ⟨0, map_zero _⟩)

/-- The unit of the twisted monoid algebra sends `r` to `r e_0`. -/
@[simp]
lemma monoidAlgebraOne_apply (r : R) :
    (monoidAlgebraOne f).hom r = Finsupp.single ⟨0, map_zero _⟩ r :=
  (rfl)

variable {f} {c : GradedObject.TwistingCocycle (Additive G) R}
  (ψ : GradedObject.TwistingCocycle.Gauge 1 (c.comap f))

/-- The homogeneous multiplication of the twisted monoid algebra, sending `e_a ⊗ e_b` to
`ψ(a, b) e_{a + b}`. -/
def monoidAlgebraMul (i j : Additive G) :
    monoidAlgebraObj (R := R) f i ⊗ monoidAlgebraObj f j ⟶ monoidAlgebraObj f (i + j) :=
  ModuleCat.ofHom <| Finsupp.linearCombination R
    (fun p : {k : K // f k = i} × {k : K // f k = j} ↦
      Finsupp.single ⟨p.1.val + p.2.val, by rw [map_add, p.1.property, p.2.property]⟩
        (ψ.u p.1.val p.2.val : R)) ∘ₗ
    (finsuppTensorFinsupp' R _ _).toLinearMap

/-- The homogeneous multiplication of the twisted monoid algebra sends `r e_a ⊗ s e_b` to
`ψ(a, b) r s e_{a + b}`. -/
@[simp]
lemma monoidAlgebraMul_single_tmul_single {i j : Additive G}
    (a : {k : K // f k = i}) (b : {k : K // f k = j})
    (r s : R) :
    (monoidAlgebraMul ψ i j).hom (Finsupp.single a r ⊗ₜ Finsupp.single b s) =
      Finsupp.single ⟨a.val + b.val, by rw [map_add, a.property, b.property]⟩
        ((ψ.u a b : R) * (r * s)) := by
  -- The underlying linear map of `ModuleCat.ofHom φ` is `φ`.
  change (Finsupp.linearCombination R _ ∘ₗ (finsuppTensorFinsupp' R _ _).toLinearMap)
    (Finsupp.single a r ⊗ₜ Finsupp.single b s) = _
  simp [finsuppTensorFinsupp'_single_tmul_single, mul_comm]

/-- The left unit law of the twisted monoid algebra: `e_0 e_b = e_b`. -/
lemma monoidAlgebraOne_whiskerRight_monoidAlgebraMul (n : Additive G) :
    (monoidAlgebraOne f ▷ monoidAlgebraObj f n) ≫ monoidAlgebraMul ψ 0 n =
      (λ_ (monoidAlgebraObj (R := R) f n)).hom ≫
        eqToHom (congrArg (monoidAlgebraObj f) (zero_add n).symm) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun r x ↦ ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | single k s =>
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, monoidAlgebraOne_apply,
      monoidAlgebraMul_single_tmul_single, Finsupp.smul_single,
      eqToHom_single _ (zero_add n).symm]
    simp

/-- The right unit law of the twisted monoid algebra: `e_a e_0 = e_a`. -/
lemma monoidAlgebraObj_whiskerLeft_monoidAlgebraMul (n : Additive G) :
    (monoidAlgebraObj f n ◁ monoidAlgebraOne f) ≫ monoidAlgebraMul ψ n 0 =
      (ρ_ (monoidAlgebraObj (R := R) f n)).hom ≫
        eqToHom (congrArg (monoidAlgebraObj f) (add_zero n).symm) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x r ↦ ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | single k s =>
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, monoidAlgebraOne_apply,
      monoidAlgebraMul_single_tmul_single, Finsupp.smul_single,
      eqToHom_single _ (add_zero n).symm]
    simp [mul_comm]

/-- The associativity law of the twisted monoid algebra, twisted by `ω`:
`(e_a e_b) e_d = ω(f a, f b, f d) e_a (e_b e_d)`. It is the trivialization equation
`ψ(a, b) ψ(a + b, d) = ω(f a, f b, f d) ψ(b, d) ψ(a, b + d)` recorded by the gauge `ψ`. -/
lemma monoidAlgebraMul_assoc (i j k : Additive G) :
    (monoidAlgebraMul ψ i j ▷ monoidAlgebraObj f k) ≫ monoidAlgebraMul ψ (i + j) k =
      (c.ω i j k : R) • ((α_ _ _ _).hom ≫ (monoidAlgebraObj f i ◁ monoidAlgebraMul ψ j k) ≫
        monoidAlgebraMul ψ i (j + k) ≫
          eqToHom (congrArg (monoidAlgebraObj (R := R) f) (add_assoc i j k).symm)) := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z ↦ ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | single a r =>
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hy, hy']
  | single b s =>
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
  | single d t =>
    have h := ψ.coherence a b d
    obtain ⟨a, rfl⟩ := a
    obtain ⟨b, rfl⟩ := b
    obtain ⟨d, rfl⟩ := d
    have h' : (ψ.u a b : R) * ψ.u (a + b) d = c.ω (f a) (f b) (f d) * ψ.u b d * ψ.u a (b + d) := by
      simpa using congrArg Units.val h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
      LinearMap.smul_apply]
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply, monoidAlgebraMul_single_tmul_single,
      monoidAlgebraMul_single_tmul_single, ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, monoidAlgebraMul_single_tmul_single,
      monoidAlgebraMul_single_tmul_single, eqToHom_single _ (add_assoc _ _ _).symm]
    simp only [Finsupp.smul_single, smul_eq_mul]
    congr 1
    · exact Subtype.ext (add_assoc a b d)
    · linear_combination (r * s * t) * h'

end Homogeneous

section Algebra

variable {c : GradedObject.TwistingCocycle (Additive G) R} {f : K →+ Additive G}
  (ψ : GradedObject.TwistingCocycle.Gauge 1 (c.comap f))

section Finite

variable [Finite K]

variable (c f) in
/-- The graded module `monoidAlgebraObj f` as an object of `Vec^ω_G`, for `K` finite: the direct
sum `⊕_k δ_{f k}`. -/
-- Expose the carrier, so that the components of the object and of its multiplication are
-- available to consumers as those of `monoidAlgebraObj f`.
@[expose]
def monoidAlgebra : VecTwisted R G c :=
  ⟨monoidAlgebraObj f, (objects_iff c _).mpr
    ⟨(CategoryTheory.GradedObject.hasFiniteSupport_iff _).mpr
      ⟨(Set.finite_range f).toFinset, fun _ hn ↦ isZero_monoidAlgebraObj f (by simpa using hn)⟩,
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩⟩

/-- The underlying graded module of `monoidAlgebra c f` is `monoidAlgebraObj f`. -/
@[simp]
lemma monoidAlgebra_obj : (monoidAlgebra c f).obj = monoidAlgebraObj (R := R) f :=
  (rfl)

end Finite

variable [DecidableEq G]

/-- The twisted monoid algebra as a monoid object of `c`-twisted graded modules, with
multiplication `e_a e_b = ψ(a, b) e_{a + b}` and unit `e_0`. -/
abbrev monObjMonoidAlgebraObj :
    MonObj (C := TwistedGradedObject c (ModuleCat.{u} R)) (monoidAlgebraObj (R := R) f) :=
  TwistedGradedObject.monObjOfHomogeneous c _ (monoidAlgebraOne f) (monoidAlgebraMul ψ)
    (monoidAlgebraOne_whiskerRight_monoidAlgebraMul ψ)
    (monoidAlgebraObj_whiskerLeft_monoidAlgebraMul ψ) (monoidAlgebraMul_assoc ψ)

variable [Finite K]

/-- The twisted monoid algebra of a finite additive monoid `K` graded by `f : K →+ Additive G`, as a
monoid object of `Vec^ω_G`: the object `⊕_k δ_{f k}` with multiplication
`e_a e_b = ψ(a, b) e_{a + b}` and unit `e_0`. For a finite subgroup `H` of a group `G`,
`K = Additive H` and `f = H.subtype.toAdditive`, it is the algebra `A(H, ψ)`. -/
-- Expose the underlying object `monoidAlgebra c f`, as for `monoidAlgebra`.
@[expose]
def twistedMonoidAlgebra : Mon (VecTwisted R G c) :=
  letI : MonObj ((forget c).obj (monoidAlgebra c f)) := monObjMonoidAlgebraObj ψ
  { X := monoidAlgebra c f
    mon := (objects R G c).fullyFaithfulι.monObj (monoidAlgebra c f) }

/-- The underlying object of `twistedMonoidAlgebra ψ` is `monoidAlgebra c f`. -/
@[simp]
lemma twistedMonoidAlgebra_X : (twistedMonoidAlgebra ψ).X = monoidAlgebra c f :=
  (rfl)

/-- The multiplication of `twistedMonoidAlgebra ψ` is assembled from the homogeneous
multiplications `monoidAlgebraMul ψ`. -/
lemma mul_twistedMonoidAlgebra_hom :
    μ[(twistedMonoidAlgebra ψ).X].hom =
      Monoidal.mulOfHomogeneous (monoidAlgebraObj f) (monoidAlgebraMul ψ) :=
  -- The multiplication is the preimage under the inclusion of `Vec^ω_G` of its comultiplicator,
  -- which is the identity (`ObjectProperty.ι_δ`), followed by the multiplication of graded modules.
  Category.id_comp _

/-- The unit of `twistedMonoidAlgebra ψ` is `monoidAlgebraOne f` in degree zero. -/
lemma one_twistedMonoidAlgebra_hom :
    η[(twistedMonoidAlgebra ψ).X].hom = Monoidal.oneOfDegreeZero (monoidAlgebraObj f)
      (monoidAlgebraOne f) :=
  -- As for `mul_twistedMonoidAlgebra_hom`, with `ObjectProperty.ι_η`.
  Category.id_comp _

/-- On the summand of bidegree `(i, j)` of the degree `n` component of the tensor square, the
multiplication of `twistedMonoidAlgebra ψ` is `monoidAlgebraMul ψ i j`, transported along
`i + j = n`. -/
@[simp, reassoc]
lemma ιTensorObj_mul_twistedMonoidAlgebra (i j n : Additive G) (h : i + j = n) :
    Monoidal.ιTensorObj (monoidAlgebraObj f) (monoidAlgebraObj f) i j n h ≫
        μ[(twistedMonoidAlgebra ψ).X].hom n =
      monoidAlgebraMul ψ i j ≫ eqToHom (congrArg (monoidAlgebraObj (R := R) f) h) := by
  rw [mul_twistedMonoidAlgebra_hom]
  exact Monoidal.ιTensorObj_mulOfHomogeneous _ _ i j n h

/-- In degree zero, the unit of `twistedMonoidAlgebra ψ` is `monoidAlgebraOne f`, up to the
identification of the degree zero component of the tensor unit with `R`. -/
@[simp]
lemma one_twistedMonoidAlgebra_zero :
    η[(twistedMonoidAlgebra ψ).X].hom 0 = Monoidal.tensorUnit₀.hom ≫ monoidAlgebraOne f := by
  rw [one_twistedMonoidAlgebra_hom]
  exact Monoidal.oneOfDegreeZero_zero _ _

end Algebra

end TauCeti.VecTwisted
