/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Defs
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.Localization
import TauCeti.RingTheory.Perfect.TensorProduct

/-!
# The category of perfect rings of characteristic `p`

Let `p` be a prime. The perfect rings in which `p = 0` form a full subcategory
`TauCeti.isPerfectFpAlgebra p` of commutative rings, which is closed under pushouts because the
tensor product of perfect rings is perfect, and under connected colimits because the `p`-th power
maps of a diagram induce the `p`-th power map of its colimit. The zero ring is included.

## Main declarations

* `TauCeti.isPerfectFpAlgebra p`: the perfect commutative rings in which `p = 0`, including the zero
  ring.
* `TauCeti.isPerfectFpAlgebra.charP_of_nontrivial`: a nonzero perfect ring with `p = 0` has
  characteristic `p`.
* `TauCeti.isPerfectFpAlgebra.tensorProduct`, `TauCeti.isPerfectFpAlgebra.of_isPushout`: such rings
  are closed under tensor products and pushouts, and they are closed under connected colimits (an
  instance of `ObjectProperty.IsClosedUnderColimitsOfShape`).
* `TauCeti.isPerfectFpAlgebra.pi`, `TauCeti.isPerfectFpAlgebra.of_isLocalization`: they are closed
  under products and localization.
* `TauCeti.uliftPerfectFpAlgebra`, `TauCeti.uliftPerfectFpAlgebraHomEquiv`: the universe lift of a
  perfect ring with `p = 0` as an object of the category, and its morphisms.
* `TauCeti.corepresentableByUliftPerfectFpAlgebra`: a functor on the category is corepresented by
  the universe lift of `S` if its values on rings of characteristic `p` are naturally the ring
  homomorphisms from `S`, and its values on zero rings have exactly one element.
* `TauCeti.PerfectFpRingCat p`: the category of these rings, and
  `TauCeti.PerfectFpRingCat.structurePresheaf`, the presheaf `Spec A ↦ A` on its opposite.

## References

* `TauCeti.PerfectFpRingCat` and its presheaf are adapted from `dadaurs/TauCeti`, files
  `TauCeti/Algebra/Category/Ring/PerfAlg.lean` and
  `drafts/W2/final/TauCeti/AlgebraicGeometry/Descent/Perfection/VStack/WittVector/PadicLift.lean`,
  at commit `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

open CategoryTheory Limits TensorProduct

universe w v u

namespace TauCeti

variable (p : ℕ)

/-- The perfect commutative rings in which `p = 0`, that is, `p = 0` and `x ↦ x ^ p` is
bijective. The zero ring is included. -/
def isPerfectFpAlgebra : ObjectProperty CommRingCat.{u} :=
  fun A ↦ PerfectRing A p ∧ (p : A) = 0

variable {p}

/-- Unfolds `TauCeti.isPerfectFpAlgebra`. -/
theorem isPerfectFpAlgebra_iff {A : CommRingCat.{u}} :
    isPerfectFpAlgebra p A ↔ PerfectRing A p ∧ (p : A) = 0 :=
  Iff.rfl

/-- A nonzero perfect ring with `p = 0` has characteristic `p`. -/
theorem isPerfectFpAlgebra.charP_of_nontrivial [Fact p.Prime] {A : CommRingCat.{u}}
    (hA : isPerfectFpAlgebra p A) [Nontrivial A] : CharP A p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (isPerfectFpAlgebra_iff.mp hA).2

/-- The tensor product of two perfect algebras over a perfect ring, with `p = 0`, is perfect. -/
theorem isPerfectFpAlgebra.tensorProduct [Fact p.Prime] {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] (hA : isPerfectFpAlgebra p (.of A))
    (hB : isPerfectFpAlgebra p (.of B)) (hC : isPerfectFpAlgebra p (.of C)) :
    isPerfectFpAlgebra p (.of (B ⊗[A] C)) := by
  obtain ⟨hAp, hA0⟩ := isPerfectFpAlgebra_iff.mp hA
  have : PerfectRing B p := (isPerfectFpAlgebra_iff.mp hB).1
  have : PerfectRing C p := (isPerfectFpAlgebra_iff.mp hC).1
  refine isPerfectFpAlgebra_iff.mpr ⟨?_, by
    rw [← map_natCast (algebraMap A (B ⊗[A] C)), hA0, map_zero]⟩
  rcases subsingleton_or_nontrivial (B ⊗[A] C) with h | h
  · exact .of_subsingleton _ p
  -- `A` maps to the nontrivial ring `B ⊗[A] C`, so it has characteristic `p`.
  have := (algebraMap A (B ⊗[A] C)).domain_nontrivial
  have : CharP A p := hA.charP_of_nontrivial
  exact Algebra.TensorProduct.perfectRing p

/-- A product of perfect rings with `p = 0` is perfect with `p = 0`. -/
theorem isPerfectFpAlgebra.pi {κ : Type v} {B : κ → Type u} [∀ k, CommRing (B k)]
    (hB : ∀ k, isPerfectFpAlgebra p (.of (B k))) : isPerfectFpAlgebra p (.of (∀ k, B k)) := by
  have (k : κ) : PerfectRing (B k) p := (isPerfectFpAlgebra_iff.mp (hB k)).1
  exact isPerfectFpAlgebra_iff.mpr
    ⟨.pi p, funext fun k ↦ (isPerfectFpAlgebra_iff.mp (hB k)).2⟩

/-- A localization of a perfect ring with `p = 0` is perfect. -/
theorem isPerfectFpAlgebra.of_isLocalization [Fact p.Prime] {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (hA : isPerfectFpAlgebra p (.of A)) : isPerfectFpAlgebra p (.of B) := by
  obtain ⟨hAp, hA0⟩ := isPerfectFpAlgebra_iff.mp hA
  refine isPerfectFpAlgebra_iff.mpr ⟨?_, by rw [← map_natCast (algebraMap A B), hA0, map_zero]⟩
  rcases subsingleton_or_nontrivial A with h | h
  · have := (algebraMap A B).codomain_trivial
    exact .of_subsingleton _ p
  have : CharP A p := hA.charP_of_nontrivial
  exact IsLocalization.perfectRing p M B

instance : (isPerfectFpAlgebra.{u} p).IsClosedUnderIsomorphisms where
  of_iso {A B} e h := by
    have := h.1
    exact ⟨e.commRingCatIsoToRingEquiv.toMulEquiv.perfectRing p,
      by rw [← map_natCast e.hom.hom, h.2, map_zero]⟩

section ULift

/-- A universe lift of a perfect ring with `p = 0` is perfect. -/
theorem isPerfectFpAlgebra.ulift {S : Type v} [CommRing S] (hS : isPerfectFpAlgebra p (.of S)) :
    isPerfectFpAlgebra p (.of (ULift.{u} S)) := by
  obtain ⟨hSp, hS0⟩ := isPerfectFpAlgebra_iff.mp hS
  exact isPerfectFpAlgebra_iff.mpr ⟨ULift.ringEquiv.symm.toMulEquiv.perfectRing p, by
    rw [← map_natCast (ULift.ringEquiv (R := S)).symm, hS0, map_zero]⟩

variable (S : Type v) [CommRing S] (hS : isPerfectFpAlgebra p (.of S))

/-- A perfect ring `S` with `p = 0`, lifted to a larger universe, as an object of the category of
perfect rings with `p = 0`. -/
abbrev uliftPerfectFpAlgebra : (isPerfectFpAlgebra.{max u v} p).FullSubcategory :=
  ⟨.of (ULift.{u} S), hS.ulift⟩

/-- The morphisms from the universe lift of `S` to `A` are the ring homomorphisms `S →+* A`. -/
def uliftPerfectFpAlgebraHomEquiv (A : (isPerfectFpAlgebra.{max u v} p).FullSubcategory) :
    (uliftPerfectFpAlgebra.{v, u} S hS ⟶ A) ≃ (S →+* A.obj) where
  toFun f := f.hom.hom.comp ULift.ringEquiv.symm.toRingHom
  invFun g := ObjectProperty.homMk (CommRingCat.ofHom (g.comp ULift.ringEquiv.toRingHom))

variable {S hS}

/-- `uliftPerfectFpAlgebraHomEquiv` forgets the universe lift. -/
@[simp]
theorem uliftPerfectFpAlgebraHomEquiv_apply {A : (isPerfectFpAlgebra.{max u v} p).FullSubcategory}
    (f : uliftPerfectFpAlgebra.{v, u} S hS ⟶ A) (x : S) :
    uliftPerfectFpAlgebraHomEquiv S hS A f x = f.hom.hom (ULift.up x) :=
  (rfl)

/-- The inverse of `uliftPerfectFpAlgebraHomEquiv` precomposes with the universe lift. -/
@[simp]
theorem uliftPerfectFpAlgebraHomEquiv_symm_apply
    {A : (isPerfectFpAlgebra.{max u v} p).FullSubcategory} (g : S →+* A.obj) (x : ULift.{u} S) :
    ((uliftPerfectFpAlgebraHomEquiv S hS A).symm g).hom.hom x = g x.down :=
  (rfl)

/-- `uliftPerfectFpAlgebraHomEquiv` is natural in the target. -/
theorem uliftPerfectFpAlgebraHomEquiv_comp
    {A B : (isPerfectFpAlgebra.{max u v} p).FullSubcategory}
    (f : uliftPerfectFpAlgebra.{v, u} S hS ⟶ A) (g : A ⟶ B) :
    uliftPerfectFpAlgebraHomEquiv S hS B (f ≫ g) =
      g.hom.hom.comp (uliftPerfectFpAlgebraHomEquiv S hS A f) := by
  ext x
  simp

section CorepresentableBy

variable [Fact p.Prime] {F : (isPerfectFpAlgebra.{max u v} p).FullSubcategory ⥤ Type w}
  (hF : ∀ A : (isPerfectFpAlgebra.{max u v} p).FullSubcategory, Subsingleton A.obj →
    Subsingleton (F.obj A) ∧ Nonempty (F.obj A))
  (e : ∀ (A : (isPerfectFpAlgebra.{max u v} p).FullSubcategory) [CharP A.obj p]
    [PerfectRing A.obj p], (S →+* A.obj) ≃ F.obj A)
  (he : ∀ {A B : (isPerfectFpAlgebra.{max u v} p).FullSubcategory} [CharP A.obj p]
    [PerfectRing A.obj p] [CharP B.obj p] [PerfectRing B.obj p] (f : A ⟶ B) (g : S →+* A.obj),
    e B (f.hom.hom.comp g) = F.map f (e A g))

open scoped Classical in
/-- The extension of the bijections `e` to the zero rings. -/
private noncomputable def extendRingHomEquiv
    (A : (isPerfectFpAlgebra.{max u v} p).FullSubcategory) : (S →+* A.obj) ≃ F.obj A :=
  if hA : Subsingleton A.obj then
    have := (hF A hA).1
    have := (hF A hA).2
    .ofBijective (fun _ ↦ Classical.arbitrary _)
      ⟨fun _ _ _ ↦ RingHom.ext fun _ ↦ Subsingleton.elim _ _,
        fun _ ↦ ⟨RingHom.mk' 1 fun _ _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  else
    have : Nontrivial A.obj := not_subsingleton_iff_nontrivial.mp hA
    have := A.property.charP_of_nontrivial
    have := (isPerfectFpAlgebra_iff.mp A.property).1
    e A

private theorem extendRingHomEquiv_eq
    (A : (isPerfectFpAlgebra.{max u v} p).FullSubcategory) [CharP A.obj p] [PerfectRing A.obj p] :
    extendRingHomEquiv hF e A = e A := by
  have := CharP.nontrivial_of_char_ne_one (R := A.obj) (Fact.out : p.Prime).ne_one
  rw [extendRingHomEquiv, dite_eq_right (not_subsingleton _)]

variable (hS) in
/-- Let `F` be a functor on perfect rings with `p = 0` whose value on a zero ring has exactly one
element. If the values of `F` on rings `A` of characteristic `p` are naturally the ring
homomorphisms `S →+* A`, then `F` is corepresented by the universe lift of `S`. -/
noncomputable def corepresentableByUliftPerfectFpAlgebra :
    F.CorepresentableBy (uliftPerfectFpAlgebra.{v, u} S hS) where
  homEquiv {A} := (uliftPerfectFpAlgebraHomEquiv S hS A).trans (extendRingHomEquiv hF e A)
  homEquiv_comp {A B} f g := by
    rw [Equiv.trans_apply, Equiv.trans_apply, uliftPerfectFpAlgebraHomEquiv_comp]
    rcases subsingleton_or_nontrivial B.obj with hB | hB
    · exact (hF B hB).1.elim _ _
    have := f.hom.hom.domain_nontrivial
    have := A.property.charP_of_nontrivial
    have := B.property.charP_of_nontrivial
    have := (isPerfectFpAlgebra_iff.mp A.property).1
    have := (isPerfectFpAlgebra_iff.mp B.property).1
    rw [extendRingHomEquiv_eq, extendRingHomEquiv_eq, he]

/-- On a ring `A` of characteristic `p`, the bijection of `corepresentableByUliftPerfectFpAlgebra`
is the given one. -/
theorem corepresentableByUliftPerfectFpAlgebra_homEquiv
    {A : (isPerfectFpAlgebra.{max u v} p).FullSubcategory} [CharP A.obj p] [PerfectRing A.obj p]
    (f : uliftPerfectFpAlgebra.{v, u} S hS ⟶ A) :
    (corepresentableByUliftPerfectFpAlgebra hS hF e @he).homEquiv f =
      e A (uliftPerfectFpAlgebraHomEquiv S hS A f) := by
  rw [corepresentableByUliftPerfectFpAlgebra, Equiv.trans_apply, extendRingHomEquiv_eq]

end CorepresentableBy

end ULift

/-- A pushout of perfect rings with `p = 0` is perfect. -/
theorem isPerfectFpAlgebra.of_isPushout [Fact p.Prime] {A B C P : CommRingCat.{u}} {f : A ⟶ B}
    {g : A ⟶ C} {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr)
    (hA : isPerfectFpAlgebra p A) (hB : isPerfectFpAlgebra p B) (hC : isPerfectFpAlgebra p C) :
    isPerfectFpAlgebra p P := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  exact (isPerfectFpAlgebra p).prop_of_iso
    ((CommRingCat.isPushout_tensorProduct A B C).isoIsPushout _ _ h) (hA.tensorProduct hB hC)

/-- A connected colimit of perfect rings with `p = 0` is perfect with `p = 0`: the `p`-th power maps
of the diagram form a natural isomorphism, and the map it induces on the colimit is the `p`-th power
map of the colimit. -/
instance [Fact p.Prime] (J : Type*) [Category J] [IsConnected J] :
    (isPerfectFpAlgebra.{u} p).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun A ⟨c⟩ ↦ ?_⟩
  have hc (j : J) := isPerfectFpAlgebra_iff.1 (c.prop_diag_obj j)
  have hD (j : J) : (p : c.diag.obj j) = 0 := (hc j).2
  have hA : (p : A) = 0 := by
    rw [← map_natCast (c.ι.app (Classical.arbitrary J)).hom, hD, map_zero]
  have hpow {B : Type u} [CommRing B] (h : (p : B) = 0) : ⇑(powRingHom B p h) = (· ^ p) :=
    funext (powRingHom_apply h)
  let e : c.diag ≅ c.diag := NatIso.ofComponents (fun j ↦ (RingEquiv.ofBijective
      (powRingHom _ p (hD j)) (hpow (hD j) ▸ (hc j).1.bijective_frobenius)).toCommRingCatIso)
    fun f ↦ by ext x; simp [powRingHom_apply]
  let σ := c.isColimit.coconePointsIsoOfNatIso c.isColimit e
  have hσ : σ.hom = CommRingCat.ofHom (powRingHom A p hA) := c.isColimit.hom_ext fun j ↦ by
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    ext x
    -- `ext` leaves both sides as applications of composites in `CommRingCat`
    change c.ι.app j (powRingHom _ p (hD j) x) = powRingHom A p hA (c.ι.app j x)
    rw [powRingHom_apply, powRingHom_apply]
    exact map_pow (c.ι.app j).hom x p
  have hbij : Function.Bijective σ.hom := σ.commRingCatIsoToRingEquiv.bijective
  rw [hσ] at hbij
  exact isPerfectFpAlgebra_iff.2 ⟨⟨by rw [← hpow hA]; exact hbij⟩, hA⟩

end TauCeti

open Opposite

namespace TauCeti

variable {p : ℕ}

/-- The category of perfect commutative rings in which `p = 0`, including the zero ring. -/
abbrev PerfectFpRingCat (p : ℕ) := (isPerfectFpAlgebra.{u} p).FullSubcategory

namespace PerfectFpRingCat

/-- An object of `TauCeti.PerfectFpRingCat p` is a perfect ring. -/
instance perfectRing (A : PerfectFpRingCat.{u} p) : PerfectRing A.obj p :=
  (isPerfectFpAlgebra_iff.mp A.property).1

/-- In an object of `TauCeti.PerfectFpRingCat p` we have `p = 0`. -/
theorem natCast_eq_zero (A : PerfectFpRingCat.{u} p) : (p : A.obj) = 0 :=
  (isPerfectFpAlgebra_iff.mp A.property).2

variable (p)

/-- The presheaf of rings `Spec A ↦ A` on perfect affine schemes. -/
abbrev structurePresheaf : (PerfectFpRingCat.{u} p)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop _ ⋙ (isPerfectFpAlgebra p).ι

end PerfectFpRingCat

end TauCeti
