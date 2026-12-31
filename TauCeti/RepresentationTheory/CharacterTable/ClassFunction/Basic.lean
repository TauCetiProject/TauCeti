/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.RepresentationTheory.Character.Basic

/-!
# Class functions

This file defines functions on a group that are constant on conjugacy classes. It identifies
their module with the module of functions on `ConjClasses G`, computes its finite rank when there
are finitely many conjugacy classes, pulls class functions back along a group homomorphism,
twists them by a power map, inverts the group element, multiplies them pointwise (making them a
semiring, and over a commutative `k` a commutative `k`-algebra, on which pullback and inversion are
multiplicative), changes their coefficients along a ring homomorphism, shows that characters of
representations are class functions, the character of a tensor product being the product of the
characters and that of the trivial representation being `1`, and evaluates a sum over a finite
group one conjugacy class at a time. The `simp` lemma `TauCeti.ClassFunction.apply_conj` evaluates
a class function at a conjugate `g * x * g⁻¹`. The restriction of a class function to a normal
subgroup is invariant under ambient conjugation
(`TauCeti.ClassFunction.comap_subtype_apply_conjNormal`). On a normal subgroup that is maximal among
proper subgroups, a class function invariant under conjugation by one outside element is invariant
under all ambient conjugations (`TauCeti.ClassFunction.apply_conjNormal_eq_of_isCoatom`).
Translation by an element `u` takes class functions of the group to class functions of the
centralizer of `u` (`TauCeti.ClassFunction.translateCentralizer`), and summing a class function
against the number of conjugators from a fixed element evaluates it there
(`TauCeti.ClassFunction.sum_mul_natCard_conj`).

Inverting the group element, `TauCeti.ClassFunction.invMap`, is the involution that turns the
character of a representation on a free module into the character of its dual
(`TauCeti.ClassFunction.invMap_ofCharacter`). For finite groups, inversion also conjugates the
values of finite-dimensional complex characters.

The indicator function of a conjugacy class, `TauCeti.ClassFunction.classIndicator`, is the class
function pulled back from the indicator of a single point of `ConjClasses G`; pairing a class
function against it is how a class function is read off an expansion in a basis of class functions.

These are the indexing foundations for character tables.

The class-function module and its conjugacy-class correspondence are defined over any semiring.
The finite-rank formula `TauCeti.ClassFunction.finrank_eq_card_conjClasses` assumes
`StrongRankCondition` on the coefficients; in particular it applies over fields and over `ℤ`.
The character constructions use Mathlib's `Representation.character` and `FDRep.character`.
-/

public section

/-
The definitions below are deliberately not `@[expose]`d: the characteristic lemmas in this file
are the intended interface, so nothing downstream needs to unfold them. Those lemmas are proved
by `(rfl)` rather than `rfl`, since the parentheses stop them from being exported as
definitional equalities, which would in turn require exposing the definitions.
-/

namespace TauCeti

universe u v w w'

/-- The submodule of functions on `G` that are constant under conjugation. -/
def ClassFunction (k : Type u) (G : Type v) [Semiring k] [Group G] : Submodule k (G → k) where
  carrier := {f | ∀ g h : G, f (h * g * h⁻¹) = f g}
  zero_mem' _ _ := rfl
  add_mem' hf₁ hf₂ g h := by rw [Pi.add_apply, Pi.add_apply, hf₁ g h, hf₂ g h]
  smul_mem' c f hf g h := by rw [Pi.smul_apply, Pi.smul_apply, hf g h]

namespace ClassFunction

variable {k : Type u} {G : Type v} [Semiring k] [Group G]

/-- A function is a class function exactly when it is invariant under conjugation. -/
@[simp]
theorem mem_iff {f : G → k} :
    f ∈ ClassFunction k G ↔ ∀ g h : G, f (h * g * h⁻¹) = f g :=
  Iff.rfl

/-- On a commutative group every function is a class function: conjugation is the identity. -/
theorem mem_of_isMulCommutative [IsMulCommutative G] (f : G → k) : f ∈ ClassFunction k G :=
  mem_iff.2 fun g h => by rw [IsMulCommutative.is_comm.comm h g, mul_inv_cancel_right]

/-- A class function takes the same value at `x` and at its conjugate `g * x * g⁻¹`. -/
@[simp]
theorem apply_conj (f : ClassFunction k G) (g x : G) : f.val (g * x * g⁻¹) = f.val x :=
  mem_iff.mp f.property x g

/-- Class functions take the same value on conjugate elements. -/
theorem eq_of_isConj (f : ClassFunction k G) {g h : G} (hgh : IsConj g h) :
    f.val g = f.val h := by
  obtain ⟨x, rfl⟩ := isConj_iff.mp hgh
  exact (apply_conj f x g).symm

/-- A class function is invariant under cyclic permutation of two factors. -/
theorem apply_mul_comm (f : ClassFunction k G) (x y : G) : f.val (x * y) = f.val (y * x) :=
  eq_of_isConj f (isConj_iff.mpr ⟨y, by simp [mul_assoc]⟩)

/-- Evaluate a class function on a conjugacy class. -/
noncomputable def toConjClasses (f : ClassFunction k G) : ConjClasses G → k :=
  Quotient.lift f.val fun _ _ h => eq_of_isConj f h

/-- Evaluating the induced function on the class of `g` gives the value at `g`. -/
@[simp]
theorem toConjClasses_mk (f : ClassFunction k G) (g : G) :
    toConjClasses f (ConjClasses.mk g) = f.val g :=
  (rfl)

/-- Pull a function on conjugacy classes back to a class function on the group. -/
def ofConjClasses (f : ConjClasses G → k) : ClassFunction k G :=
  ⟨fun g => f (ConjClasses.mk g), fun _ h =>
    congrArg f (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨h, rfl⟩).symm)⟩

/-- Pulling back a function on conjugacy classes evaluates it on the class of `g`. -/
@[simp]
theorem ofConjClasses_apply (f : ConjClasses G → k) (g : G) :
    (ofConjClasses f).val g = f (ConjClasses.mk g) :=
  (rfl)

/-- Pulling a function on conjugacy classes back and evaluating it again returns it. -/
@[simp]
theorem toConjClasses_ofConjClasses (f : ConjClasses G → k) :
    toConjClasses (ofConjClasses f) = f :=
  funext <| ConjClasses.forall_isConj.2 fun _ => by simp

/-- Evaluating a class function on conjugacy classes and pulling it back returns the original
class function. -/
@[simp]
theorem ofConjClasses_toConjClasses (f : ClassFunction k G) :
    ofConjClasses (toConjClasses f) = f := by
  ext g
  simp

/-- Pull a class function back along a group homomorphism.  Restriction of a class function to a
subgroup is the case `φ = S.subtype`. -/
def comap {H : Type w} [Group H] (φ : H →* G) :
    ClassFunction k G →ₗ[k] ClassFunction k H where
  toFun f := ⟨fun x => f.val (φ x), fun g h => by
    simp only [map_mul, map_inv]
    exact f.property (φ g) (φ h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A pulled-back class function is the composite with the homomorphism. -/
@[simp]
theorem comap_apply {H : Type w} [Group H] (φ : H →* G) (f : ClassFunction k G) (x : H) :
    (comap φ f).val x = f.val (φ x) :=
  (rfl)

/-- Pullback along a surjection determines the original class function. -/
theorem comap_injective {H : Type*} [Group H] {π : G →* H} (hπ : Function.Surjective π) :
    Function.Injective (comap (k := k) π) := by
  intro f g h
  exact Subtype.ext (funext (hπ.forall.mpr fun x ↦
    by simpa only [comap_apply] using congrArg (fun a : ClassFunction k G ↦ a.val x) h))

/-- Pulling back along the identity homomorphism changes nothing. -/
@[simp]
theorem comap_id : comap (MonoidHom.id G) = LinearMap.id (R := k) (M := ClassFunction k G) :=
  (rfl)

/-- Pullback is contravariantly functorial: pulling back along a composite is pulling back along
each factor in turn. -/
@[simp]
theorem comap_comp {H : Type w} {J : Type w'} [Group H] [Group J] (φ : H →* G) (ψ : J →* H) :
    comap (k := k) (φ.comp ψ) = (comap ψ).comp (comap φ) :=
  (rfl)

/-- The restriction of a class function of `G` to a normal subgroup `N` is invariant under
conjugation by every element of `G`. -/
theorem comap_subtype_apply_conjNormal {N : Subgroup G} [N.Normal] (f : ClassFunction k G) (g : G)
    (n : N) : (comap N.subtype f).val (MulAut.conjNormal g n) = (comap N.subtype f).val n := by
  simp only [comap_apply, Subgroup.subtype_apply, MulAut.conjNormal_apply, apply_conj]

/-- On a normal subgroup that is maximal among proper subgroups, invariance of a class function
under conjugation by one outside element implies invariance under all ambient conjugations. -/
theorem apply_conjNormal_eq_of_isCoatom {N : Subgroup G} [N.Normal] (f : ClassFunction k N)
    (hN : IsCoatom N) {x : G} (hx : x ∉ N)
    (hf : ∀ n : N, f.val (MulAut.conjNormal x n) = f.val n) (g : G) (n : N) :
    f.val (MulAut.conjNormal g n) = f.val n := by
  let : MulAction (ConjAct G) (N → k) := arrowAction
  let S : Subgroup G := (MulAction.stabilizer (ConjAct G) f.val).comap
    (ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom
  have mem_S (a : G) : a ∈ S ↔ ∀ y : N, f.val (MulAut.conjNormal a⁻¹ y) = f.val y := by
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, funext_iff]
    -- The action on functions precomposes by inverse conjugation.
    rfl
  have hle : N ≤ S := by
    intro a ha
    apply (mem_S a).2
    intro y
    let a' : N := ⟨a⁻¹, N.inv_mem ha⟩
    have ha' : (a' : G) = a⁻¹ := rfl
    rw [← ha', MulAut.conjNormal_val]
    exact mem_iff.mp f.property y a'
  have hxS : x⁻¹ ∈ S := (mem_S x⁻¹).2 (by simpa only [inv_inv] using hf)
  have htop : S = ⊤ := (hN.le_iff.mp hle).resolve_right fun h ↦
    hx (N.inv_mem_iff.mp (h ▸ hxS))
  simpa only [inv_inv] using (mem_S g⁻¹).1 (htop ▸ Subgroup.mem_top g⁻¹) n

/-- **Translation by `u` on its centralizer**: for a class function `f` on `G`, the class function
`c ↦ f (u * c)` on `C_G(u)`. -/
def translateCentralizer (u : G) :
    ClassFunction k G →ₗ[k] ClassFunction k (Subgroup.centralizer {u}) where
  toFun f := ⟨fun c ↦ f.val (u * c), mem_iff.2 fun c d ↦ by
    have hu : u * (d : G) = d * u :=
      (Subgroup.mem_centralizer_singleton_iff.1 d.property).eq.symm
    rw [← apply_conj f (d : G) (u * c)]
    simp [← mul_assoc, hu]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The translate by `u` evaluates the class function at the product with `u`. -/
@[simp]
theorem translateCentralizer_apply (u : G) (f : ClassFunction k G) (c : Subgroup.centralizer {u}) :
    (translateCentralizer u f).val c = f.val (u * c) :=
  (rfl)

/-- The linear power-map twist `f ↦ (g ↦ f (g ^ j))` of a class function. For a finite group,
powers coprime to its exponent describe the cyclotomic Galois action on character values. -/
def powMap (j : ℕ) : ClassFunction k G →ₗ[k] ClassFunction k G where
  toFun f := ⟨fun g => f.val (g ^ j),
      fun g h => by simpa only [conj_pow] using f.property (g ^ j) h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The power-map twist evaluates the class function at the power of the group element. -/
@[simp]
theorem powMap_apply (j : ℕ) (f : ClassFunction k G) (g : G) :
    (powMap j f).val g = f.val (g ^ j) :=
  (rfl)

/-- Twisting by the first power changes nothing. -/
@[simp]
theorem powMap_one : powMap 1 = LinearMap.id (R := k) (M := ClassFunction k G) := by
  ext f g
  simp

/-- The power maps compose: twisting by `j` and then by `i` is twisting by `i * j`.  This is what
makes the twists an action of the multiplicative monoid of exponents. -/
@[simp]
theorem powMap_mul (i j : ℕ) :
    powMap (k := k) (G := G) (i * j) = (powMap i).comp (powMap j) := by
  ext f g
  simp [pow_mul]

/-- The linear inversion twist `f ↦ (g ↦ f g⁻¹)` of a class function. For representations on
free modules over a commutative ring, this sends the character to the dual character. -/
def invMap : ClassFunction k G →ₗ[k] ClassFunction k G where
  toFun f := ⟨fun g => f.val g⁻¹, fun g h => by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using f.property g⁻¹ h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inversion twist evaluates the class function at the inverse of the group element. -/
@[simp]
theorem invMap_apply (f : ClassFunction k G) (g : G) : (invMap f).val g = f.val g⁻¹ :=
  (rfl)

/-- Inverting the group element twice changes nothing: `invMap` is an involution. -/
@[simp]
theorem invMap_invMap (f : ClassFunction k G) : invMap (invMap f) = f := by
  ext
  simp

/-- The pointwise product of two class functions is a class function. On characters of
finite-dimensional representations it is the character of their tensor product
(`TauCeti.ClassFunction.ofCharacter_tprod`). -/
instance instMul : Mul (ClassFunction k G) where
  mul f g := ⟨f.val * g.val, mem_iff.2 fun x h => by
    rw [Pi.mul_apply, Pi.mul_apply, f.property x h, g.property x h]⟩

/-- The product of two class functions is evaluated pointwise. -/
@[simp]
theorem mul_apply (f g : ClassFunction k G) (x : G) : (f * g).val x = f.val x * g.val x :=
  (rfl)

/-- The constant class function `1`, the unit for the pointwise product. It is the character of
the trivial one-dimensional representation. -/
instance instOne : One (ClassFunction k G) where
  one := ⟨1, mem_iff.2 fun _ _ => rfl⟩

/-- The unit class function takes the value `1` everywhere. -/
@[simp]
theorem one_apply (x : G) : (1 : ClassFunction k G).val x = 1 :=
  (rfl)

/-- The constant class function with value `n`. -/
instance instNatCast : NatCast (ClassFunction k G) where
  natCast n := ⟨n, mem_iff.2 fun _ _ => rfl⟩

/-- The constant class function `n` takes the value `n` everywhere. -/
@[simp]
theorem natCast_apply (n : ℕ) (x : G) : (n : ClassFunction k G).val x = n :=
  (rfl)

/-- The pointwise power of a class function is a class function. -/
instance instPow : Pow (ClassFunction k G) ℕ where
  pow f n := ⟨f.val ^ n, mem_iff.2 fun x h => by
    rw [Pi.pow_apply, Pi.pow_apply, f.property x h]⟩

/-- The power of a class function is evaluated pointwise. -/
@[simp]
theorem pow_apply (f : ClassFunction k G) (n : ℕ) (x : G) : (f ^ n).val x = f.val x ^ n :=
  (rfl)

/-- Class functions form a semiring under the pointwise operations, a subsemiring of `G → k`. -/
instance instSemiring : Semiring (ClassFunction k G) :=
  Subtype.val_injective.semiring _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl)

/-- Pulling back along a group homomorphism is multiplicative. -/
@[simp]
theorem comap_mul {H : Type w} [Group H] (φ : H →* G) (f g : ClassFunction k G) :
    comap φ (f * g) = comap φ f * comap φ g :=
  (rfl)

/-- Pulling back the unit class function gives the unit class function. -/
@[simp]
theorem comap_one {H : Type w} [Group H] (φ : H →* G) : comap φ (1 : ClassFunction k G) = 1 :=
  (rfl)

/-- The inversion twist is multiplicative. -/
@[simp]
theorem invMap_mul (f g : ClassFunction k G) : invMap (f * g) = invMap f * invMap g :=
  (rfl)

/-- The inversion twist fixes the unit class function. -/
@[simp]
theorem invMap_one : invMap (1 : ClassFunction k G) = 1 :=
  (rfl)

/-- Pulling back a product of functions on conjugacy classes gives the product of the pullbacks. -/
@[simp]
theorem ofConjClasses_mul (f g : ConjClasses G → k) :
    ofConjClasses (f * g) = ofConjClasses f * ofConjClasses g :=
  (rfl)

/-- Pulling back the constant function `1` on conjugacy classes gives the unit class function. -/
@[simp]
theorem ofConjClasses_one : ofConjClasses (1 : ConjClasses G → k) = 1 :=
  (rfl)

/-- Pulling back a pointwise power of a function on conjugacy classes gives the power of the
pullback. -/
@[simp]
theorem ofConjClasses_pow (f : ConjClasses G → k) (n : ℕ) :
    ofConjClasses (f ^ n) = ofConjClasses f ^ n :=
  Subtype.ext <| funext fun _ => by simp

/-- Pulling back the constant function `n` on conjugacy classes gives the class function `n`. -/
@[simp]
theorem ofConjClasses_natCast (n : ℕ) : ofConjClasses (n : ConjClasses G → k) = n :=
  Subtype.ext <| funext fun _ => by simp

/-- On a conjugacy class, the product of two class functions takes the product of their values. -/
@[simp]
theorem toConjClasses_mul (f g : ClassFunction k G) (C : ConjClasses G) :
    toConjClasses (f * g) C = toConjClasses f C * toConjClasses g C := by
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
  simp

/-- On a conjugacy class, the unit class function takes the value `1`. -/
@[simp]
theorem toConjClasses_one (C : ConjClasses G) : toConjClasses (1 : ClassFunction k G) C = 1 := by
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
  simp

/-- On a conjugacy class, the power of a class function takes the power of its value. -/
@[simp]
theorem toConjClasses_pow (f : ClassFunction k G) (n : ℕ) (C : ConjClasses G) :
    toConjClasses (f ^ n) C = toConjClasses f C ^ n := by
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
  simp

/-- On a conjugacy class, the constant class function `n` takes the value `n`. -/
@[simp]
theorem toConjClasses_natCast (n : ℕ) (C : ConjClasses G) :
    toConjClasses (n : ClassFunction k G) C = n := by
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
  simp

/-- Change of coefficients along a ring homomorphism `σ : k →+* k'`: the class function
`g ↦ σ (f g)`. Along `algebraMap K L` it carries the character of a representation over `K` to the
character of its scalar extension to `L` (`TauCeti.ClassFunction.ofFDRep_baseChange`). -/
def map {k' : Type w} [Semiring k'] (σ : k →+* k') :
    ClassFunction k G →ₛₗ[σ] ClassFunction k' G where
  toFun f := ⟨fun g => σ (f.val g), fun g h => congrArg σ (f.property g h)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add σ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_mul σ _ _)

/-- Changing coefficients applies the ring homomorphism to each value. -/
@[simp]
theorem map_apply {k' : Type w} [Semiring k'] (σ : k →+* k') (f : ClassFunction k G) (g : G) :
    (map σ f).val g = σ (f.val g) :=
  (rfl)

/-- Changing coefficients along the identity changes nothing. -/
@[simp]
theorem map_id (f : ClassFunction k G) : map (RingHom.id k) f = f :=
  (rfl)

/-- Changing coefficients along `σ₁` and then along `σ₂` is changing them along `σ₂.comp σ₁`. -/
@[simp]
theorem map_map {k' : Type w} {k'' : Type w'} [Semiring k'] [Semiring k''] (σ₁ : k →+* k')
    (σ₂ : k' →+* k'') (f : ClassFunction k G) : map σ₂ (map σ₁ f) = map (σ₂.comp σ₁) f :=
  (rfl)

/-- Class functions on `G` are linearly equivalent to functions on its conjugacy classes. -/
noncomputable def equivConjClasses : ClassFunction k G ≃ₗ[k] (ConjClasses G → k) where
  toFun := toConjClasses
  invFun := ofConjClasses
  map_add' _ _ := funext <| ConjClasses.forall_isConj.2 fun _ => by simp
  map_smul' _ _ := funext <| ConjClasses.forall_isConj.2 fun _ => by simp
  left_inv := ofConjClasses_toConjClasses
  right_inv := toConjClasses_ofConjClasses

/-- The linear equivalence is given by `toConjClasses`. -/
@[simp]
theorem equivConjClasses_apply (f : ClassFunction k G) :
    equivConjClasses f = toConjClasses f :=
  (rfl)

/-- The inverse linear equivalence is given by `ofConjClasses`. -/
@[simp]
theorem equivConjClasses_symm_apply (f : ConjClasses G → k) :
    equivConjClasses.symm f = ofConjClasses f :=
  (rfl)

/-- The indicator class function of the conjugacy class of `x`: it takes the value `1` on the
conjugates of `x` and `0` elsewhere.

`Set.indicator` rather than `Pi.single` so that the definition carries no decidability instance of
its own, and `TauCeti.ClassFunction.classIndicator_apply` can be stated with whichever instance is
in scope where it is used. -/
noncomputable def classIndicator (x : G) : ClassFunction k G :=
  ofConjClasses (({ConjClasses.mk x} : Set (ConjClasses G)).indicator fun _ => 1)

/-- The defining values of `TauCeti.ClassFunction.classIndicator`. -/
@[simp]
theorem classIndicator_apply [DecidableEq (ConjClasses G)] (x y : G) :
    (classIndicator (k := k) x).val y =
      if ConjClasses.mk y = ConjClasses.mk x then 1 else 0 := by
  simp only [classIndicator, ofConjClasses_apply, Set.indicator_apply, Set.mem_singleton_iff]

/-- The sum of a class function over a finite group is the sum of its values on conjugacy
classes, weighted by the sizes of those classes. This converts group sums into sums over the
columns of a character table. -/
theorem sum_eq_sum_conjClasses [Fintype G] [Fintype (ConjClasses G)] (f : ClassFunction k G) :
    ∑ g : G, f.val g = ∑ C : ConjClasses G, (Nat.card C.carrier : k) * toConjClasses f C := by
  classical
  simp_rw [← toConjClasses_mk f, Finset.sum_comp,
    Finset.image_univ_of_surjective ConjClasses.mk_surjective,
    ConjClasses.carrier_eq_preimage_mk, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- Summing a class function against the number of conjugators from a fixed element `a` gives its
value at `a`, multiplied by the order of the group. -/
theorem sum_mul_natCard_conj [Fintype G] (f : ClassFunction k G) (a : G) :
    ∑ b, f.val b * Nat.card {c : G // c * a * c⁻¹ = b} = Nat.card G * f.val a := by
  classical
  have hcount (b : G) : f.val b * Nat.card {c : G // c * a * c⁻¹ = b} =
      ∑ c : G, if c * a * c⁻¹ = b then f.val b else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_comm]
  simp only [hcount]
  rw [Finset.sum_comm]
  simp [Nat.card_eq_fintype_card]

end ClassFunction

namespace ClassFunction

variable {G : Type v} [Group G]

/-- The constant class function with value `n`. -/
instance instIntCast {k : Type u} [Ring k] : IntCast (ClassFunction k G) where
  intCast n := ⟨n, mem_iff.2 fun _ _ => rfl⟩

/-- The constant class function `n` takes the value `n` everywhere. -/
@[simp]
theorem intCast_apply {k : Type u} [Ring k] (n : ℤ) (x : G) :
    (n : ClassFunction k G).val x = n :=
  (rfl)

/-- On a conjugacy class, the constant class function `n` takes the value `n`, for an integer
`n`. -/
@[simp]
theorem toConjClasses_intCast {k : Type u} [Ring k] (n : ℤ) (C : ConjClasses G) :
    toConjClasses (n : ClassFunction k G) C = n := by
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
  simp

/-- Pulling back the constant function `n` on conjugacy classes gives the class function `n`, for
an integer `n`. -/
@[simp]
theorem ofConjClasses_intCast {k : Type u} [Ring k] (n : ℤ) :
    ofConjClasses (n : ConjClasses G → k) = n :=
  Subtype.ext <| funext fun _ => by simp

/-- Over a ring, class functions form a subring of `G → k`. -/
instance instRing {k : Type u} [Ring k] : Ring (ClassFunction k G) :=
  Subtype.val_injective.ring _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

/-- Over a commutative semiring, the pointwise product of class functions is commutative. -/
instance instCommSemiring {k : Type u} [CommSemiring k] : CommSemiring (ClassFunction k G) :=
  Subtype.val_injective.commSemiring _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl)

/-- Over a commutative ring, class functions form a commutative ring. -/
instance instCommRing {k : Type u} [CommRing k] : CommRing (ClassFunction k G) :=
  Subtype.val_injective.commRing _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

/-- Over a commutative semiring `k`, class functions form a commutative `k`-algebra, a subalgebra
of `G → k`. -/
instance instAlgebra {k : Type u} [CommSemiring k] : Algebra k (ClassFunction k G) :=
  Algebra.ofModule (fun _ _ _ => by ext; simp [mul_assoc])
    (fun _ _ _ => by ext; simp [mul_left_comm])

/-- The scalar `c` is the constant class function with value `c`. -/
@[simp]
theorem algebraMap_apply {k : Type u} [CommSemiring k] (c : k) (x : G) :
    (algebraMap k (ClassFunction k G) c).val x = c := by
  rw [Algebra.algebraMap_eq_smul_one, Submodule.coe_smul, Pi.smul_apply, one_apply, smul_eq_mul,
    mul_one]

end ClassFunction

namespace ClassFunction

variable {k : Type u} {G : Type v} [Semiring k] [StrongRankCondition k] [Group G]

/-- Over a semiring satisfying the strong rank condition, the finite rank of the class-function
module is the number of conjugacy classes, provided there are finitely many. -/
theorem finrank_eq_card_conjClasses [Finite (ConjClasses G)] :
    Module.finrank k (ClassFunction k G) = Nat.card (ConjClasses G) := by
  let := Fintype.ofFinite (ConjClasses G)
  rw [LinearEquiv.finrank_eq equivConjClasses, Module.finrank_pi_fintype]
  simp

end ClassFunction

namespace ClassFunction

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- The character of a representation over a commutative ring is a class function.
The module need not be free or finitely generated. -/
noncomputable def ofCharacter {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : ClassFunction k G :=
  ⟨ρ.character, ρ.char_conj⟩

/-- The class function of a representation evaluates to its character. -/
@[simp]
theorem ofCharacter_apply {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G) : (ofCharacter ρ).val g = ρ.character g :=
  (rfl)

/-- Inverting the group element in a character gives the character of the dual
representation: `χ_{ρ*}(g) = χ_ρ(g⁻¹)`. For a free module of infinite rank both sides are `0`. -/
@[simp]
theorem invMap_ofCharacter {V : Type w} [AddCommGroup V] [Module k V] [Module.Free k V]
    (ρ : Representation k G V) : invMap (ofCharacter ρ) = ofCharacter ρ.dual := by
  ext g
  simp only [invMap_apply, ofCharacter_apply, Representation.character_dual]

end ClassFunction

namespace ClassFunction

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- The character of a finite-dimensional bundled representation is a class function. -/
noncomputable def ofFDRep (V : FDRep k G) : ClassFunction k G :=
  ofCharacter V.ρ

/-- The class function of a bundled finite-dimensional representation evaluates to its character. -/
@[simp]
theorem ofFDRep_apply (V : FDRep k G) (g : G) : (ofFDRep V).val g = V.character g :=
  (rfl)

/-- The class function of a bundled finite-dimensional representation is the class function of the
underlying representation: `FDRep.character` is `Representation.character` of `V.ρ`. -/
theorem ofFDRep_eq_ofCharacter (V : FDRep k G) : ofFDRep V = ofCharacter V.ρ :=
  (rfl)

/-- **The character of a tensor product is the product of the characters**, for
finite-dimensional representations. -/
@[simp]
theorem ofCharacter_tprod {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (ρ : Representation k G V)
    (σ : Representation k G W) : ofCharacter (ρ.tprod σ) = ofCharacter ρ * ofCharacter σ := by
  ext g
  simp

open CategoryTheory MonoidalCategory in
/-- **The character of a tensor product in `FDRep` is the product of the characters.** -/
@[simp]
theorem ofFDRep_tensor (V W : FDRep k G) : ofFDRep (V ⊗ W) = ofFDRep V * ofFDRep W := by
  ext g
  simp

/-- The character of the trivial representation on `k` is the unit class function `1`. -/
theorem ofCharacter_trivial : ofCharacter (Representation.trivial k G k) = 1 :=
  Subtype.ext <| funext fun x => by simp

open CategoryTheory MonoidalCategory in
/-- The character of the tensor unit of `FDRep k G` is the unit class function `1`. -/
@[simp]
theorem ofFDRep_tensorUnit : ofFDRep (𝟙_ (FDRep k G)) = 1 :=
  Subtype.ext <| funext fun x => by simp

end ClassFunction

end TauCeti

namespace MonoidHom

variable {k : Type*} {G : Type*} [Semiring k] [Group G]

/-- A function factoring through a homomorphism into a commutative monoid is a class function,
conjugation being invisible there; for instance a linear character `χ : G →* kˣ`, read in `k`. -/
theorem comp_mem_classFunction {M : Type*} [CommMonoid M] (χ : G →* M) (f : M → k) :
    (fun g => f (χ g)) ∈ TauCeti.ClassFunction k G :=
  TauCeti.ClassFunction.mem_iff.2 fun _ h =>
    congrArg f (isConj_iff_eq.1 (χ.map_isConj (isConj_iff.2 ⟨h, rfl⟩))).symm

/-- Pulling the character of a representation back along a group homomorphism `φ` gives the
character of the representation composed with `φ`. For `φ = S.subtype` this is the character of the
restriction to the subgroup `S`. -/
@[simp]
theorem comap_ofCharacter {k G H V : Type*} [CommRing k] [Group G] [Group H] [AddCommGroup V]
    [Module k V] (φ : H →* G) (ρ : Representation k G V) :
    TauCeti.ClassFunction.comap φ (TauCeti.ClassFunction.ofCharacter ρ) =
      TauCeti.ClassFunction.ofCharacter (ρ.comp φ) := by
  ext h
  simp only [TauCeti.ClassFunction.comap_apply, TauCeti.ClassFunction.ofCharacter_apply,
    Representation.character_comp, Function.comp_apply]

end MonoidHom
