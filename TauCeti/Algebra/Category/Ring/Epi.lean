/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import TauCeti.Algebra.Algebra.Epi
public import TauCeti.Algebra.Category.Ring.Coequalizer
public import TauCeti.RingTheory.Congruence.Subsemiring

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Epimorphisms and regular epimorphisms of commutative semirings

This file identifies the epimorphisms and the regular epimorphisms of `CommSemiRingCat`.

* `CommSemiRingCat.epi_iff_isEpi`: an algebra map `R → S` is an epimorphism of commutative
  semirings exactly when `S` is epi over `R` (`Algebra.IsEpi R S`), that is, when the codiagonal
  `S ⊗[R] S → S` is bijective. This generalises Mathlib's `CommRingCat.epi_iff_epi` from rings to
  semirings. Equivalently (`CommSemiRingCat.mono_op_iff_isEpi`), the opposite morphism is a
  monomorphism of affine semiring schemes `CommSemiRingCatᵒᵖ`.
* `CommSemiRingCat.epi_of_isLocalization`: localizations are epimorphisms.
* `CommSemiRingCat.kernelPairCone`, `CommSemiRingCat.kernelPairConeIsLimit`: the kernel pair of
  a morphism `f : A ⟶ B` is the subsemiring `(RingCon.ker f).subsemiring` of `A × A` with its two
  projections.
* `CommSemiRingCat.kernelPairCoforkIsColimit`: a surjective morphism is the coequalizer of its
  kernel pair.
* `CommSemiRingCat.isRegularEpi_iff_surjective`: the regular epimorphisms are exactly the
  surjective morphisms.
* `AlgHom.epi_ofHom_of_comp_injective`: an `R`-algebra map of commutative rings is an epimorphism
  of commutative rings as soon as `R`-algebra maps out of its target are determined by their
  composites with it.

Surjective morphisms are epimorphisms by `ConcreteCategory.epi_of_surjective`, and epimorphisms
are stable under composition and pushout in any category; for algebra maps these are
`Algebra.IsEpi.trans` and `Algebra.IsEpi.baseChange`. Without additive inverses there are many
epimorphisms which are not surjective, such as `ℕ → ℤ`, `ℕ → ℚ≥0` and `ℕ → ℤ[1/2]`
(`Int.isEpi_nat`, `NNRat.isEpi_nat`, `Localization.Away.isEpi_nat_two`), and the map
`ℕ[x] → ℕ[x, y] ⧸ (x + y ~ 0)` (`CommSemiRingCat.epi_ofHom_polynomial_to_quotient_X_add_X`): the
image of `y` under any semiring map is the additive inverse of the image of `x`, and additive
inverses are unique.
-/

public section

open CategoryTheory Limits

universe u

namespace CommSemiRingCat

section Epi

variable {R S : Type u} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- An algebra map of commutative semirings is an epimorphism of `CommSemiRingCat` exactly when
the algebra is epi. This generalises `CommRingCat.epi_iff_epi`. -/
theorem epi_iff_isEpi : Epi (ofHom (algebraMap R S)) ↔ Algebra.IsEpi R S := by
  rw [Algebra.isEpi_iff_ringHom_ext]
  refine ⟨fun _ T _ f g h ↦ ?_, fun H ↦ ⟨fun f g e ↦ hom_ext (H _ _ _ congr(Hom.hom $e))⟩⟩
  have : ofHom (algebraMap R S) ≫ ofHom f = ofHom (algebraMap R S) ≫ ofHom (S := T) g := by
    rw [← ofHom_comp, ← ofHom_comp, h]
  exact congrArg Hom.hom ((cancel_epi _).mp this)

/-- An algebra map of commutative semirings is an epimorphism exactly when the corresponding
morphism of affine semiring schemes, its opposite, is a monomorphism. -/
theorem mono_op_iff_isEpi : Mono (ofHom (algebraMap R S)).op ↔ Algebra.IsEpi R S :=
  (op_mono_iff _).trans epi_iff_isEpi

/-- The algebra map of an epi algebra is an epimorphism of commutative semirings. -/
instance epi_ofHom_algebraMap [Algebra.IsEpi R S] : Epi (ofHom (algebraMap R S)) :=
  epi_iff_isEpi.mpr ‹_›

variable (M : Submonoid R) [IsLocalization M S]

include M in
/-- A localization map is an epimorphism of commutative semirings. -/
theorem epi_of_isLocalization : Epi (ofHom (algebraMap R S)) :=
  epi_iff_isEpi.mpr (IsLocalization.isEpi M S)

end Epi

section KernelPair

variable {A B : CommSemiRingCat.{u}} (f : A ⟶ B)

/-- The kernel pair of `f : A ⟶ B` as a pullback cone: the subsemiring
`(RingCon.ker f).subsemiring` of `A × A`, of pairs with the same image under `f`, with its two
projections. -/
@[expose] def kernelPairCone : PullbackCone f f :=
  PullbackCone.mk (W := of (RingCon.ker f.hom).subsemiring)
    (ofHom ((RingHom.fst A A).comp (RingCon.ker f.hom).subsemiring.subtype))
    (ofHom ((RingHom.snd A A).comp (RingCon.ker f.hom).subsemiring.subtype))
    (by
      ext x
      exact (RingCon.ker_apply f.hom).mp (RingCon.mem_subsemiring.mp x.property))

@[simp]
theorem kernelPairCone_pt : (kernelPairCone f).pt = of (RingCon.ker f.hom).subsemiring :=
  rfl

@[simp]
theorem kernelPairCone_fst : (kernelPairCone f).fst =
    ofHom ((RingHom.fst A A).comp (RingCon.ker f.hom).subsemiring.subtype) :=
  rfl

@[simp]
theorem kernelPairCone_snd : (kernelPairCone f).snd =
    ofHom ((RingHom.snd A A).comp (RingCon.ker f.hom).subsemiring.subtype) :=
  rfl

/-- The subsemiring `(RingCon.ker f).subsemiring` of `A × A` is the kernel pair of `f`. -/
def kernelPairConeIsLimit : IsLimit (kernelPairCone f) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦ ofHom ((s.fst.hom.prod s.snd.hom).codRestrict _ fun x ↦ RingCon.mem_subsemiring.mpr
      ((RingCon.ker_apply f.hom).mpr (ConcreteCategory.congr_hom s.condition x))))
    (fun _ ↦ rfl) (fun _ ↦ rfl) fun s m h₁ h₂ ↦ by
      ext x
      · exact ConcreteCategory.congr_hom h₁ x
      · exact ConcreteCategory.congr_hom h₂ x

/-- The universal map into the kernel pair sends `x` to the pair `(s.fst x, s.snd x)`. -/
theorem kernelPairConeIsLimit_lift_apply (s : PullbackCone f f) (x : s.pt) :
    Subtype.val ((kernelPairConeIsLimit f).lift s x : (RingCon.ker f.hom).subsemiring) =
      (s.fst x, s.snd x) :=
  (rfl)

/-- The two projections from `(RingCon.ker f).subsemiring` form a kernel pair of `f`. -/
theorem isKernelPair_kernelPairCone :
    IsKernelPair f (kernelPairCone f).fst (kernelPairCone f).snd :=
  IsPullback.of_isLimit (kernelPairConeIsLimit f)

variable {f}

/-- Morphisms out of `A` that coequalize the kernel pair of `f` identify the pairs related by
the kernel congruence of `f`. -/
theorem ker_le_ker_of_cofork (s : Cofork (kernelPairCone f).fst (kernelPairCone f).snd) :
    RingCon.ker f.hom ≤ RingCon.ker s.π.hom := fun a b h ↦
  (RingCon.ker_apply _).mpr
    (ConcreteCategory.congr_hom s.condition ⟨(a, b), RingCon.mem_subsemiring.mpr h⟩)

/-- A surjective morphism of commutative semirings is the coequalizer of its kernel pair. The
universal map is induced by `RingCon.lift` through the first isomorphism theorem
`RingCon.quotientKerEquivOfSurjective`. -/
noncomputable def kernelPairCoforkIsColimit (hf : Function.Surjective f) :
    IsColimit (Cofork.ofπ f (kernelPairCone f).condition) :=
  Cofork.IsColimit.mk' _ fun s ↦
    let e := RingCon.quotientKerEquivOfSurjective f.hom hf
    let l : B ⟶ s.pt := ofHom (((RingCon.ker f.hom).lift s.π.hom (ker_le_ker_of_cofork s)).comp
      e.symm.toRingHom)
    have fac : f ≫ l = s.π := by
      ext a
      have : e.symm (f a) = (a : (RingCon.ker f.hom).Quotient) :=
        e.symm_apply_eq.mpr (RingCon.quotientKerEquivOfSurjective_mk f.hom hf a).symm
      simp [l, this]
    let _ : Epi f := ConcreteCategory.epi_of_surjective f hf
    ⟨l, fac, fun hm ↦ (cancel_epi f).mp (hm.trans fac.symm)⟩

/-- The map out of a surjective `f` given by `kernelPairCoforkIsColimit` sends `f a` to `s.π a`. -/
@[simp]
theorem kernelPairCoforkIsColimit_desc_apply (hf : Function.Surjective f)
    (s : Cofork (kernelPairCone f).fst (kernelPairCone f).snd) (a : A) :
    (kernelPairCoforkIsColimit hf).desc s (f a) = s.π a :=
  ConcreteCategory.congr_hom ((kernelPairCoforkIsColimit hf).fac s WalkingParallelPair.one) a

/-- The morphisms of commutative semirings that are coequalizers of some parallel pair are exactly
the surjective ones. -/
theorem isRegularEpi_iff_surjective : IsRegularEpi f ↔ Function.Surjective f := by
  refine ⟨fun _ ↦ ?_, fun hf ↦ ⟨⟨Cofork.IsColimit.regularEpi (kernelPairCoforkIsColimit hf)⟩⟩⟩
  -- `f` and the congruence quotient are both coequalizers of the same parallel pair, so they
  -- differ by an isomorphism.
  let r := IsRegularEpi.getStruct f
  have h := (coequalizerCoforkIsColimit r.left r.right).comp_coconePointUniqueUpToIso_hom
    r.isColimit WalkingParallelPair.one
  have hs := (ConcreteCategory.bijective_of_isIso ((coequalizerCoforkIsColimit r.left
    r.right).coconePointUniqueUpToIso r.isColimit).hom).surjective.comp
    (coequalizerCofork_π_surjective r.left r.right)
  rw [Cofork.app_one_eq_π, Cofork.app_one_eq_π, Cofork.π_ofπ] at h
  rwa [← ConcreteCategory.coe_comp, h] at hs

end KernelPair

section Examples

/-- The map `ℕ[x] → ℕ[x, y] ⧸ (x + y ~ 0)` sending `x` to the class of `x` is an epimorphism of
commutative semirings: a semiring map out of the quotient sends `y` to the additive inverse of the
image of `x`, and additive inverses are unique. -/
theorem epi_ofHom_polynomial_to_quotient_X_add_X :
    Epi (ofHom ((ringConGen fun a b : MvPolynomial (Fin 2) ℕ ↦
        a = .X 0 + .X 1 ∧ b = 0).mk'.comp
      (Polynomial.eval₂RingHom (algebraMap ℕ _) (MvPolynomial.X 0)))) := by
  set c := ringConGen fun a b : MvPolynomial (Fin 2) ℕ ↦ a = .X 0 + .X 1 ∧ b = 0
  refine ⟨fun {T} g h e ↦ hom_ext <| (RingHom.cancel_right c.mk'_surjective).mp ?_⟩
  have hx : g (c.mk' (.X 0)) = h (c.mk' (.X 0)) := by
    simpa using ConcreteCategory.congr_hom e Polynomial.X
  have hsum (k : c.Quotient →+* T) : k (c.mk' (.X 1)) + k (c.mk' (.X 0)) = 0 := by
    have h0 : c.mk' (.X 0 + .X 1) = c.mk' 0 := c.eq.mpr (RingConGen.Rel.of _ _ ⟨rfl, rfl⟩)
    rw [← map_add, ← map_add, add_comm, h0, map_zero, map_zero]
  have hy : g (c.mk' (.X 1)) = h (c.mk' (.X 1)) :=
    left_neg_eq_right_neg (hsum g.hom) (by rw [hx, add_comm]; exact hsum h.hom)
  exact MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

end Examples

end CommSemiRingCat

namespace AlgHom

/-- An `R`-algebra map `f : A → B` is an epimorphism of commutative rings as soon as `R`-algebra
maps out of `B` are determined by their composites with `f`. The ring maps out of `B` are compared
as algebra maps for the `R`-algebra structure that one of them induces on the target. -/
theorem epi_ofHom_of_comp_injective {R : Type*} {A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    (h : ∀ (C : Type u) [CommRing C] [Algebra R C],
      Function.Injective fun g : B →ₐ[R] C ↦ g.comp f) :
    Epi (CommRingCat.ofHom f.toRingHom) := by
  refine ⟨fun {C} a b hab ↦ ?_⟩
  have hab (x : A) : a.hom (f x) = b.hom (f x) := congr($(hab).hom x)
  let : Algebra R C := (a.hom.comp (algebraMap R B)).toAlgebra
  let a₀ : B →ₐ[R] C := { a.hom with commutes' := fun _ ↦ rfl }
  let b₀ : B →ₐ[R] C :=
    { b.hom with
      commutes' := fun r ↦ by
        have hr := hab (algebraMap R A r)
        rw [AlgHom.commutes] at hr
        exact hr.symm }
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom (h C (a₁ := a₀) (a₂ := b₀) (AlgHom.ext hab)))

end AlgHom
