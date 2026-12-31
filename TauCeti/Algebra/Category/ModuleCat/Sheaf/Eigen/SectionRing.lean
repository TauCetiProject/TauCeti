/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Basic
public import TauCeti.RingTheory.GradedAlgebra.EigenspaceRing.Away

/-!
# The graded ring of global eigensections for the powers of an eigenvalue

Let `ι : A ⟶ B` be a morphism of sheaves of commutative rings on a site with terminal object `T`,
let `φ` be an endomorphism of `B` with `ι ≫ φ = ι`, and let `a` be a global section of `A`. The
eigensheaf for the eigenvalue `aⁿ` consists of the sections `s` of `B` with `φ s = aⁿ * s`. The
product of an eigensection for `aᵐ` and one for `aⁿ` is an eigensection for `aᵐ⁺ⁿ`, so the global
sections of these sheaves form a graded ring

`P = ⨁ₙ B(T)^{φ = aⁿ}`.

It is the ring `AlgHom.eigenspaceRing` for the endomorphism of `B(T)` given by `φ`. If `A` is the
subsheaf of `φ`-invariant sections of `B`, then its degree-zero part is `A(T)`, and there are
homomorphisms from its homogeneous localizations: for `f ∈ B(T)^{φ = aᵈ}` and an object `U` over
which `f` is invertible,

`P_(f) → A(U)`, `b / fⁿ ↦ b / fⁿ`,

compatible with restriction in `U` and with the overlap maps `P_(f) → P_(fg)`. More generally a
homogeneous fraction `b / fⁿ` of any degree is a section over `U` of the eigensheaf for the
corresponding eigenvalue. When `d > 0`, the ring `P_(f)` is that of the standard affine open of
`Proj P` given by `f`, so the homomorphisms are called chart homomorphisms. They are defined for
`d = 0` as well, but then the nonvanishing locus of `f` in `Proj P` need not be affine.

In general the eigensheaf for `aⁿ` is not the `n`-th tensor power of the eigensheaf for `a`: over a
point, with `A = B = ℚ`, `φ = 𝟙` and `a = -1`, the eigensheaf for `a` is zero and the one for `a²`
is `ℚ`. If `A` is the subsheaf of `φ`-invariant sections and `a` has local eigenunits
(`TauCeti.SheafOfModules.HasLocalEigenunits`), then the eigensheaf for `a` is invertible, by
`TauCeti.SheafOfModules.isInvertible_eigensheaf`, and multiplication identifies its tensor powers
with the eigensheaves for the powers of `a`, by `TauCeti.SheafOfModules.isIso_eigensheafMul`. Under
these hypotheses `P` is the graded ring of global sections of the powers of a line bundle. This is
the case on the Fargues–Fontaine curve, where the eigensheaves are the twists `𝒪(n)`.

## Main definitions

* `TauCeti.SheafOfModules.SectionAlgebra ι hT U`: the ring `B(U)` as an algebra over `A(T)`.
* `TauCeti.SheafOfModules.IsFixedSubsheaf.sectionsEquiv`: the isomorphism of `A(U)` with the
  invariant elements of `B(U)`.
* `TauCeti.SheafOfModules.eigensectionRing`, `TauCeti.SheafOfModules.eigensectionRingGrade`: the
  graded ring `P`.
* `TauCeti.SheafOfModules.eigensectionRingGradeEquiv`: the global sections of the eigensheaf for
  `aⁿ` are the degree `n` part of `P`.
* `TauCeti.SheafOfModules.eigensectionRingGradeZeroEquiv`: the degree-zero part of `P` is `A(T)`.
* `TauCeti.SheafOfModules.eigensectionRingAwayToSections`: the homomorphism `P_(f) → A(U)`.

## Main results

* `TauCeti.SheafOfModules.coe_eigensectionRingGradeEquiv_mulₗ`: the multiplication of `P` is the
  multiplication of eigensections.
* `TauCeti.SheafOfModules.eigensectionRingAwayToSections_mk_eq_iff`: the image of `b / fⁿ` is
  characterized by the equation `y * fⁿ = b`.
* `TauCeti.SheafOfModules.map_eigensectionRingAwayToSections`,
  `TauCeti.SheafOfModules.eigensectionRingAwayToSections_awayMap`: compatibility with restriction
  and with overlaps.
* `TauCeti.SheafOfModules.existsUnique_eigensheaf_coe_mul_pow_eq`: homogeneous fractions as
  sections of eigensheaves.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2, where this ring is formed for the
  Fargues–Fontaine curve.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Section 8.7.
-/

public section

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization Opposite Polynomial

namespace TauCeti

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {A B : Sheaf J CommRingCat.{u}} {T : C}

/-! ### The sections of `B` as an algebra over the global sections of `A` -/

/-- The ring `B(U)`, regarded as an algebra over the global sections `A(T)` of `A` through
restriction to `U` and `ι : A ⟶ B`: the underlying type of the object of `Under (A(T))` that this
homomorphism defines. -/
def SectionAlgebra (ι : A ⟶ B) (hT : IsTerminal T) (U : Cᵒᵖ) : Type u :=
  (Under.mk (A.obj.map (hT.from U.unop).op ≫ ι.hom.app U)).right

namespace SectionAlgebra

variable (ι : A ⟶ B) (hT : IsTerminal T) (U : Cᵒᵖ)

instance : CommRing (SectionAlgebra ι hT U) := inferInstanceAs (CommRing (B.obj.obj U))

/-- The identification of `B(U)` with `TauCeti.SheafOfModules.SectionAlgebra`. -/
def of : B.obj.obj U ≃+* SectionAlgebra ι hT U := RingEquiv.refl _

instance : Algebra (A.obj.obj (op T)) (SectionAlgebra ι hT U) :=
  inferInstanceAs (Algebra (A.obj.obj (op T))
    (Under.mk (A.obj.map (hT.from U.unop).op ≫ ι.hom.app U)).right)

variable {U}

theorem algebraMap_apply (r : A.obj.obj (op T)) :
    algebraMap _ (SectionAlgebra ι hT U) r =
      of ι hT U (ι.hom.app U (A.obj.map (hT.from U.unop).op r)) :=
  (rfl)

@[simp]
theorem of_symm_smul (r : A.obj.obj (op T)) (s : SectionAlgebra ι hT U) :
    (of ι hT U).symm (r • s) =
      ι.hom.app U (A.obj.map (hT.from U.unop).op r) * (of ι hT U).symm s := by
  rw [Algebra.smul_def, map_mul, algebraMap_apply, RingEquiv.symm_apply_apply]

/-- The restriction map `B(U) → B(V)` as a homomorphism of algebras over the global sections. -/
def restrict {U V : Cᵒᵖ} (i : U ⟶ V) :
    SectionAlgebra ι hT U →ₐ[A.obj.obj (op T)] SectionAlgebra ι hT V where
  __ := (of ι hT V : _ →+* _).comp ((B.obj.map i).hom.comp ((of ι hT U).symm : _ →+* _))
  commutes' r := by
    have h : A.obj.map i (A.obj.map (hT.from U.unop).op r) = A.obj.map (hT.from V.unop).op r := by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp,
        show (hT.from U.unop).op ≫ i = (hT.from V.unop).op from
          Quiver.Hom.unop_inj (hT.hom_ext _ _)]
    simp [algebraMap_apply, ← h, NatTrans.naturality_apply]

@[simp]
theorem restrict_of {U V : Cᵒᵖ} (i : U ⟶ V) (s : B.obj.obj U) :
    restrict ι hT i (of ι hT U s) = of ι hT V (B.obj.map i s) :=
  (rfl)

/-- Restriction along the identity of `U` is the identity. -/
@[simp]
theorem restrict_id (s : SectionAlgebra ι hT U) : restrict ι hT (𝟙 U) s = s := by
  obtain ⟨s, rfl⟩ := (of ι hT U).surjective s
  simp only [restrict_of, CategoryTheory.Functor.map_id, CommRingCat.id_apply]

/-- Restriction from `U` to `V` followed by restriction to `W` is restriction from `U` to `W`. -/
@[simp]
theorem restrict_restrict {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (s : SectionAlgebra ι hT U) :
    restrict ι hT j (restrict ι hT i s) = restrict ι hT (i ≫ j) s := by
  obtain ⟨s, rfl⟩ := (of ι hT U).surjective s
  simp only [restrict_of, Functor.map_comp, CommRingCat.comp_apply]

/-- The ring `B(U)` as an algebra over the ring `B(T)` of global sections, through restriction. It
is not a global instance, as for `U = T` it is not by definition the algebra structure of a ring
over itself. -/
abbrev restrictionAlgebra (U : Cᵒᵖ) :
    Algebra (SectionAlgebra ι hT (op T)) (SectionAlgebra ι hT U) :=
  (restrict ι hT (hT.from U.unop).op).toRingHom.toAlgebra

attribute [local instance] restrictionAlgebra

/-- The algebra map of `TauCeti.SheafOfModules.SectionAlgebra.restrictionAlgebra` is restriction. -/
theorem algebraMap_restrictionAlgebra {U : Cᵒᵖ} (s : SectionAlgebra ι hT (op T)) :
    algebraMap _ (SectionAlgebra ι hT U) s = restrict ι hT (hT.from U.unop).op s :=
  (rfl)

/-- The algebra structures of `B(U)` over `A(T)` and over `B(T)` are compatible. -/
theorem isScalarTower_restrictionAlgebra (U : Cᵒᵖ) :
    IsScalarTower (A.obj.obj (op T)) (SectionAlgebra ι hT (op T)) (SectionAlgebra ι hT U) :=
  .of_algHom (restrict ι hT (hT.from U.unop).op)

variable {ι} {φ : B ⟶ B} (hφ : ι ≫ φ = ι)

/-- The endomorphism of `B(U)` given by `φ`, as a homomorphism of algebras over the global sections
of `A`. -/
def endHom (U : Cᵒᵖ) : SectionAlgebra ι hT U →ₐ[A.obj.obj (op T)] SectionAlgebra ι hT U where
  __ := (of ι hT U : _ →+* _).comp ((φ.hom.app U).hom.comp ((of ι hT U).symm : _ →+* _))
  commutes' r := by
    have h := isEigensection_one_iff.mp (isEigensection_app (hT := hT) hφ r)
    simp [algebraMap_apply, h]

@[simp]
theorem endHom_of (s : B.obj.obj U) :
    endHom hT hφ U (of ι hT U s) = of ι hT U (φ.hom.app U s) :=
  (rfl)

/-- The endomorphisms of the rings `B(U)` commute with restriction. -/
theorem endHom_restrict {U V : Cᵒᵖ} (i : U ⟶ V) (s : SectionAlgebra ι hT U) :
    endHom hT hφ V (restrict ι hT i s) = restrict ι hT i (endHom hT hφ U s) := by
  obtain ⟨s, rfl⟩ := (of ι hT U).surjective s
  simp only [restrict_of, endHom_of, NatTrans.naturality_apply]

/-- The eigenspace of `φ` on `B(U)` for `aⁿ` consists of the eigensections for `aⁿ`. -/
theorem of_mem_powEigenspace_iff {a : A.obj.obj (op T)} {n : ℕ} {s : B.obj.obj U} :
    of ι hT U s ∈ (endHom hT hφ U).powEigenspace a n ↔ IsEigensection ι φ hT (a ^ n) s := by
  rw [AlgHom.mem_powEigenspace_iff, endHom_of, ← (of ι hT U).symm.injective.eq_iff, of_symm_smul,
    RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, isEigensection_iff]

end SectionAlgebra

variable {ι : A ⟶ B} {φ : B ⟶ B}

/-- If `A` is the fixed subsheaf of `φ`, then `ι` identifies `A(U)` with the ring of `φ`-invariant
elements of `B(U)`. -/
def IsFixedSubsheaf.sectionsEquiv (hfix : IsFixedSubsheaf ι φ) (hT : IsTerminal T) (U : Cᵒᵖ) :
    A.obj.obj U ≃+*
      AlgHom.equalizer (SectionAlgebra.endHom hT hfix.comp_eq U) (AlgHom.id _ _) :=
  RingEquiv.ofBijective
    (((SectionAlgebra.of ι hT U : _ →+* _).comp (ι.hom.app U).hom).codRestrict _ fun r ↦
      (AlgHom.mem_equalizer _ _ _).mpr <| by
        have h : φ.hom.app U (ι.hom.app U r) = ι.hom.app U r := (hfix.range_eq U).le ⟨r, rfl⟩
        simp [h])
    ⟨fun _ _ h ↦ hfix.injective U <| by simpa using congrArg Subtype.val h, fun ⟨s, hs⟩ ↦ by
      obtain ⟨s, rfl⟩ := (SectionAlgebra.of ι hT U).surjective s
      obtain ⟨r, rfl⟩ := (hfix.range_eq U).ge (by simpa using hs)
      exact ⟨r, rfl⟩⟩

@[simp]
theorem IsFixedSubsheaf.coe_sectionsEquiv_apply (hfix : IsFixedSubsheaf ι φ) (hT : IsTerminal T)
    {U : Cᵒᵖ} (r : A.obj.obj U) :
    (hfix.sectionsEquiv hT U r : SectionAlgebra ι hT U) =
      SectionAlgebra.of ι hT U (ι.hom.app U r) :=
  (rfl)

/-- The section of `A` attached to an invariant element of `B(U)` is that element. -/
@[simp]
theorem IsFixedSubsheaf.of_hom_app_sectionsEquiv_symm (hfix : IsFixedSubsheaf ι φ)
    (hT : IsTerminal T) {U : Cᵒᵖ}
    (s : AlgHom.equalizer (SectionAlgebra.endHom hT hfix.comp_eq U) (AlgHom.id _ _)) :
    SectionAlgebra.of ι hT U (ι.hom.app U ((hfix.sectionsEquiv hT U).symm s)) = s := by
  rw [← hfix.coe_sectionsEquiv_apply, RingEquiv.apply_symm_apply]

/-! ### The graded ring -/

section Ring

variable (hφ : ι ≫ φ = ι) (hT : IsTerminal T) (a : A.obj.obj (op T))

/-- **The graded ring `⨁ₙ B(T)^{φ = aⁿ}`** of global eigensections for the powers of `a`, realized
as the polynomials `∑ bₙ Xⁿ` with `φ bₙ = aⁿ bₙ`. -/
abbrev eigensectionRing : Subalgebra (A.obj.obj (op T)) (SectionAlgebra ι hT (op T))[X] :=
  (SectionAlgebra.endHom hT hφ (op T)).eigenspaceRing a

/-- The grading of `TauCeti.SheafOfModules.eigensectionRing`: the degree `n` part is
`B(T)^{φ = aⁿ} Xⁿ`. -/
abbrev eigensectionRingGrade (n : ℕ) : Submodule (A.obj.obj (op T)) (eigensectionRing hφ hT a) :=
  (SectionAlgebra.endHom hT hφ (op T)).eigenspaceRingGrade a n

variable {hφ hT a}

namespace eigensectionRing

/-- The `n`-th coefficient of an element of `TauCeti.SheafOfModules.eigensectionRing`, a global
section of `B`. For an element of degree `n` this is the eigensection that it stands for. -/
def coeff (n : ℕ) : eigensectionRing hφ hT a →+ B.obj.obj (op T) where
  toFun f := (SectionAlgebra.of ι hT (op T)).symm ((f : (SectionAlgebra ι hT (op T))[X]).coeff n)
  map_zero' := by simp
  map_add' f g := by simp

/-- `TauCeti.SheafOfModules.eigensectionRing.coeff` is the coefficient of the polynomial. -/
theorem of_coeff (n : ℕ) (f : eigensectionRing hφ hT a) :
    SectionAlgebra.of ι hT (op T) (coeff n f) =
      (f : (SectionAlgebra ι hT (op T))[X]).coeff n :=
  RingEquiv.apply_symm_apply _ _

/-- The `n`-th coefficient is an eigensection for `aⁿ`. -/
theorem isEigensection_coeff (n : ℕ) (f : eigensectionRing hφ hT a) :
    IsEigensection ι φ hT (a ^ n) (coeff n f) := by
  rw [← SectionAlgebra.of_mem_powEigenspace_iff hT hφ, of_coeff]
  exact mem_coeffSubalgebra_iff.mp f.property n

@[simp]
theorem coeff_smul (n : ℕ) (r : A.obj.obj (op T)) (f : eigensectionRing hφ hT a) :
    coeff n (r • f) = ι.hom.app (op T) r * coeff n f := by
  simp [coeff]

@[simp]
theorem coeff_zero_algebraMap (r : A.obj.obj (op T)) :
    coeff 0 (algebraMap _ (eigensectionRing hφ hT a) r) = ι.hom.app (op T) r := by
  simp [coeff, Polynomial.algebraMap_apply, SectionAlgebra.algebraMap_apply]

@[simp]
theorem coeff_zero_one : coeff 0 (1 : eigensectionRing hφ hT a) = 1 := by
  simp [coeff]

/-- Elements are equal if all their coefficients are. -/
theorem ext_coeff {f g : eigensectionRing hφ hT a} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  coeffSubalgebra.ext_coeff fun n ↦ by rw [← of_coeff, ← of_coeff, h]

/-- The coefficients of an element of degree `n` vanish away from `n`. -/
theorem coeff_eq_zero_of_mem {m n : ℕ} {f : eigensectionRing hφ hT a}
    (hf : f ∈ eigensectionRingGrade hφ hT a n) (hmn : m ≠ n) : coeff m f = 0 :=
  (SectionAlgebra.of ι hT (op T)).injective <| by
    rw [of_coeff, coeffSubalgebra.coeff_eq_zero_of_mem_grade hf hmn, map_zero]

/-- Elements of degree `n` are equal if the eigensections that they stand for are. -/
theorem ext_of_mem {n : ℕ} {f g : eigensectionRing hφ hT a}
    (hf : f ∈ eigensectionRingGrade hφ hT a n) (hg : g ∈ eigensectionRingGrade hφ hT a n)
    (h : coeff n f = coeff n g) : f = g :=
  coeffSubalgebra.ext_of_mem_grade hf hg (by rw [← of_coeff, ← of_coeff, h])

/-- The coefficient of degree `m + n` of the product of an element `f` of degree `m` with `g` is the
product of the eigensections given by `f` and by the coefficient of `g` of degree `n`. -/
theorem coeff_mul_of_mem {m : ℕ} {f : eigensectionRing hφ hT a}
    (hf : f ∈ eigensectionRingGrade hφ hT a m) (g : eigensectionRing hφ hT a) (n : ℕ) :
    coeff (m + n) (f * g) = coeff m f * coeff n g :=
  (SectionAlgebra.of ι hT (op T)).injective <| by
    simpa only [map_mul, of_coeff] using coeffSubalgebra.coeff_mul_of_mem_grade hf g n

/-- Powers of an element of degree `d` are powers of the eigensection. -/
theorem coeff_pow_of_mem {d : ℕ} {f : eigensectionRing hφ hT a}
    (hf : f ∈ eigensectionRingGrade hφ hT a d) (n : ℕ) :
    coeff (n • d) (f ^ n) = coeff d f ^ n :=
  (SectionAlgebra.of ι hT (op T)).injective <| by
    simpa only [map_pow, of_coeff] using coeffSubalgebra.coeff_pow_of_mem_grade hf n

end eigensectionRing

/-! ### The graded pieces as global sections of eigensheaves -/

section Grade

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {b c : A.obj.obj (op T)} {m n : ℕ}

variable (hφ hT) in
/-- **The graded pieces are the global sections of the eigensheaves**: for `b = aⁿ` the global
sections of the eigensheaf for `b` are the degree `n` part of
`TauCeti.SheafOfModules.eigensectionRing`. -/
def eigensectionRingGradeEquiv (hb : b = a ^ n) :
    (eigensheaf ι φ hφ hT b).val.obj (op T) ≃ₗ[A.obj.obj (op T)] eigensectionRingGrade hφ hT a n :=
  LinearEquiv.trans
    { toFun s := ⟨SectionAlgebra.of ι hT (op T) (eigensheaf.coe s),
        (SectionAlgebra.of_mem_powEigenspace_iff hT hφ).mpr (hb ▸ eigensheaf.isEigensection_coe s)⟩
      invFun s := eigensheaf.mk ((SectionAlgebra.of ι hT (op T)).symm s.val)
        (hb ▸ (SectionAlgebra.of_mem_powEigenspace_iff hT hφ).mp (by
          rw [RingEquiv.apply_symm_apply]; exact s.property))
      map_add' s t := Subtype.ext (by simp)
      map_smul' r s := Subtype.ext <| (SectionAlgebra.of ι hT (op T)).symm.injective <| by
        simp
      left_inv s := eigensheaf.ext (by simp)
      right_inv s := Subtype.ext (by simp) }
    (coeffSubalgebra.gradeEquiv _ n)

@[simp]
theorem coeff_eigensectionRingGradeEquiv (hb : b = a ^ n)
    (s : (eigensheaf ι φ hφ hT b).val.obj (op T)) :
    eigensectionRing.coeff n (eigensectionRingGradeEquiv hφ hT hb s : eigensectionRing hφ hT a) =
      eigensheaf.coe s := by
  simp [eigensectionRing.coeff, eigensectionRingGradeEquiv]

/-- The global section of the eigensheaf attached to an element of degree `n` is its `n`-th
coefficient. -/
@[simp]
theorem coe_eigensectionRingGradeEquiv_symm (hb : b = a ^ n) (f : eigensectionRingGrade hφ hT a n) :
    eigensheaf.coe ((eigensectionRingGradeEquiv hφ hT hb).symm f) =
      eigensectionRing.coeff n (f : eigensectionRing hφ hT a) := by
  rw [← coeff_eigensectionRingGradeEquiv hb, LinearEquiv.apply_symm_apply]

/-- **The multiplication of the graded ring** is the multiplication of eigensections
`TauCeti.SheafOfModules.eigensheaf.mulₗ`. This is the multiplication that induces the morphism
`TauCeti.SheafOfModules.eigensheafMul` from the tensor product of the eigensheaves for `b` and `c`
to the eigensheaf for `b * c`, an isomorphism if `A` is the fixed subsheaf of `φ` and `b` has local
eigenunits. -/
theorem coe_eigensectionRingGradeEquiv_mulₗ (hb : b = a ^ m) (hc : c = a ^ n)
    (s : (eigensheaf ι φ hφ hT b).val.obj (op T)) (t : (eigensheaf ι φ hφ hT c).val.obj (op T)) :
    (eigensectionRingGradeEquiv hφ hT (a := a) (n := m + n) (by rw [hb, hc, pow_add])
        (eigensheaf.mulₗ ι φ hφ hT b c (op T) s t) : eigensectionRing hφ hT a) =
      eigensectionRingGradeEquiv hφ hT hb s * eigensectionRingGradeEquiv hφ hT hc t := by
  refine eigensectionRing.ext_of_mem (Subtype.property _)
    (SetLike.mul_mem_graded (Subtype.property _) (Subtype.property _)) ?_
  rw [coeff_eigensectionRingGradeEquiv, eigensheaf.coe_mulₗ,
    eigensectionRing.coeff_mul_of_mem (Subtype.property _),
    coeff_eigensectionRingGradeEquiv, coeff_eigensectionRingGradeEquiv]

end Grade

end Ring

/-! ### The degree-zero part and the charts -/

section Chart

-- `B(U)` is an algebra over `B(T)` by restriction
attribute [local instance] SectionAlgebra.restrictionAlgebra
  SectionAlgebra.isScalarTower_restrictionAlgebra

variable (hfix : IsFixedSubsheaf ι φ) (hT : IsTerminal T) (a : A.obj.obj (op T))

/-- If `A` is the fixed subsheaf of `φ`, then the degree-zero part of
`TauCeti.SheafOfModules.eigensectionRing` is the ring `A(T)` of global sections. -/
def eigensectionRingGradeZeroEquiv :
    A.obj.obj (op T) ≃+* eigensectionRingGrade hfix.comp_eq hT a 0 :=
  (hfix.sectionsEquiv hT (op T)).trans
    ((SectionAlgebra.endHom hT hfix.comp_eq (op T)).eigenspaceRingGradeZeroEquiv a).toRingEquiv

@[simp]
theorem coeff_eigensectionRingGradeZeroEquiv (r : A.obj.obj (op T)) :
    eigensectionRing.coeff 0
        (eigensectionRingGradeZeroEquiv hfix hT a r : eigensectionRing hfix.comp_eq hT a) =
      ι.hom.app (op T) r := by
  simp [eigensectionRing.coeff, eigensectionRingGradeZeroEquiv]

/-- The global section of `A` attached to an element of degree zero is its constant coefficient. -/
@[simp]
theorem hom_app_eigensectionRingGradeZeroEquiv_symm
    (f : eigensectionRingGrade hfix.comp_eq hT a 0) :
    ι.hom.app (op T) ((eigensectionRingGradeZeroEquiv hfix hT a).symm f) =
      eigensectionRing.coeff 0 (f : eigensectionRing hfix.comp_eq hT a) := by
  rw [← coeff_eigensectionRingGradeZeroEquiv hfix hT a, RingEquiv.apply_symm_apply]

variable {hT a} {d : ℕ} {f : eigensectionRing hfix.comp_eq hT a}
  (hf : f ∈ eigensectionRingGrade hfix.comp_eq hT a d) {U V : C}

/-- **The chart homomorphisms.** Let `A` be the fixed subsheaf of `φ`, and let
`f ∈ B(T)^{φ = aᵈ}` be invertible over `U`. This is the homomorphism `P_(f) → A(U)` that sends the
homogeneous fraction `b / fⁿ`, with `b ∈ B(T)^{φ = aⁿᵈ}`, to the invariant section `b / fⁿ`. For
`d > 0` the ring `P_(f)` is that of the standard affine open of `Proj P` given by `f`. -/
def eigensectionRingAwayToSections
    (hu : IsUnit (B.obj.map (hT.from U).op (eigensectionRing.coeff d f))) :
    Away (eigensectionRingGrade hfix.comp_eq hT a) f →+* A.obj.obj (op U) :=
  eigenspaceRingAwayToFixed (hfix.sectionsEquiv hT (op U))
    (fun s ↦ by
      simpa only [SectionAlgebra.algebraMap_restrictionAlgebra] using
        SectionAlgebra.endHom_restrict hT hfix.comp_eq _ s) hf
    (by
      rw [SectionAlgebra.algebraMap_restrictionAlgebra, ← eigensectionRing.of_coeff]
      simpa using hu)

/-- The value of `TauCeti.SheafOfModules.eigensectionRingAwayToSections` at `b / fⁿ` is the only
section `r` of `A` over `U` with `r * fⁿ = b`. -/
theorem eigensectionRingAwayToSections_mk_eq_iff
    (hu : IsUnit (B.obj.map (hT.from U).op (eigensectionRing.coeff d f))) {n : ℕ}
    {x : eigensectionRing hfix.comp_eq hT a}
    (hx : x ∈ eigensectionRingGrade hfix.comp_eq hT a (n • d)) {r : A.obj.obj (op U)} :
    eigensectionRingAwayToSections hfix hf hu (Away.mk _ hf n x hx) = r ↔
      ι.hom.app (op U) r * B.obj.map (hT.from U).op (eigensectionRing.coeff d f) ^ n =
        B.obj.map (hT.from U).op (eigensectionRing.coeff (n • d) x) := by
  refine (eigenspaceRingAwayToFixed_mk_eq_iff ..).trans ?_
  simp only [SectionAlgebra.algebraMap_restrictionAlgebra]
  rw [← (SectionAlgebra.of ι hT (op U)).injective.eq_iff, map_mul,
    map_pow, ← eigensectionRing.of_coeff, ← eigensectionRing.of_coeff]
  simp

/-- The image of the fraction `b / fⁿ` in `A(U)`, multiplied by `fⁿ`, is `b`. -/
@[simp]
theorem hom_app_eigensectionRingAwayToSections_mk_mul_pow
    (hu : IsUnit (B.obj.map (hT.from U).op (eigensectionRing.coeff d f))) {n : ℕ}
    {x : eigensectionRing hfix.comp_eq hT a}
    (hx : x ∈ eigensectionRingGrade hfix.comp_eq hT a (n • d)) :
    ι.hom.app (op U) (eigensectionRingAwayToSections hfix hf hu (Away.mk _ hf n x hx)) *
        B.obj.map (hT.from U).op (eigensectionRing.coeff d f) ^ n =
      B.obj.map (hT.from U).op (eigensectionRing.coeff (n • d) x) :=
  (eigensectionRingAwayToSections_mk_eq_iff hfix hf hu hx).mp rfl

/-- On the degree-zero part `A(T)`, the homomorphism `P_(f) → A(U)` is restriction of sections. -/
@[simp]
theorem eigensectionRingAwayToSections_algebraMap_eigensectionRingGradeZeroEquiv
    (hu : IsUnit (B.obj.map (hT.from U).op (eigensectionRing.coeff d f))) (r : A.obj.obj (op T)) :
    eigensectionRingAwayToSections hfix hf hu
        ((algebraMap (eigensectionRingGrade hfix.comp_eq hT a 0)
          (Away (eigensectionRingGrade hfix.comp_eq hT a) f) : _ →+* _)
            (eigensectionRingGradeZeroEquiv hfix hT a r)) =
      A.obj.map (hT.from U).op r := by
  refine (eigenspaceRingAwayToFixed_algebraMap_eq_iff ..).mpr ?_
  rw [SectionAlgebra.algebraMap_restrictionAlgebra, ← eigensectionRing.of_coeff,
    coeff_eigensectionRingGradeZeroEquiv]
  simp [NatTrans.naturality_apply]

/-- The chart homomorphisms `P_(f) → A(U)` are compatible with restriction in `U`. -/
theorem map_eigensectionRingAwayToSections (i : V ⟶ U)
    (hu : IsUnit (B.obj.map (hT.from U).op (eigensectionRing.coeff d f)))
    (hv : IsUnit (B.obj.map (hT.from V).op (eigensectionRing.coeff d f)))
    (z : Away (eigensectionRingGrade hfix.comp_eq hT a) f) :
    A.obj.map i.op (eigensectionRingAwayToSections hfix hf hu z) =
      eigensectionRingAwayToSections hfix hf hv z := by
  refine map_eigenspaceRingAwayToFixed (hfix.sectionsEquiv hT (op U)) (hfix.sectionsEquiv hT (op V))
    _ _ (SectionAlgebra.restrict ι hT i.op).toRingHom (fun s ↦ ?_) (A.obj.map i.op).hom (fun r ↦ ?_)
    hf _ z
  · rw [SectionAlgebra.algebraMap_restrictionAlgebra, SectionAlgebra.algebraMap_restrictionAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, SectionAlgebra.restrict_restrict, ← op_comp,
      hT.hom_ext (i ≫ _) (hT.from V)]
  · simp [NatTrans.naturality_apply]

/-- The chart homomorphisms are compatible with the overlap maps `P_(f) → P_(x)`, for a product
`x = f * g`. -/
theorem eigensectionRingAwayToSections_awayMap {e m : ℕ} {g x : eigensectionRing hfix.comp_eq hT a}
    (hg : g ∈ eigensectionRingGrade hfix.comp_eq hT a e)
    (hxm : x ∈ eigensectionRingGrade hfix.comp_eq hT a m) (hx : x = f * g)
    (hu : IsUnit (B.obj.map (hT.from U).op (eigensectionRing.coeff d f)))
    (hux : IsUnit (B.obj.map (hT.from U).op (eigensectionRing.coeff m x)))
    (z : Away (eigensectionRingGrade hfix.comp_eq hT a) f) :
    eigensectionRingAwayToSections hfix hxm hux
        (awayMap (eigensectionRingGrade hfix.comp_eq hT a) hg hx z) =
      eigensectionRingAwayToSections hfix hf hu z := by
  exact eigenspaceRingAwayToFixed_awayMap _ _ hf hg hxm hx _ _ z

end Chart

/-! ### Fractions as sections of eigensheaves -/

/-- **Homogeneous fractions are sections of eigensheaves.** Let `f ∈ B(T)^{φ = aᵈ}` be invertible
over `U` and let `x ∈ B(T)^{φ = aᵏ}`. If `aⁿᵈ * b = aᵏ`, then there is exactly one section `s` over
`U` of the eigensheaf for `b` with `s * fⁿ = x`. For a unit `a` one can take `b = aᵏ⁻ⁿᵈ`, where the
exponent can be negative. -/
theorem existsUnique_eigensheaf_coe_mul_pow_eq [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    {hφ : ι ≫ φ = ι} {hT : IsTerminal T} {a b : A.obj.obj (op T)} {d n k : ℕ} {U : C}
    (f x : eigensectionRing hφ hT a)
    (hu : IsUnit (B.obj.map (hT.from U).op (eigensectionRing.coeff d f)))
    (hb : a ^ (n * d) * b = a ^ k) :
    ∃! s : (eigensheaf ι φ hφ hT b).val.obj (op U),
      eigensheaf.coe s * B.obj.map (hT.from U).op (eigensectionRing.coeff d f) ^ n =
        B.obj.map (hT.from U).op (eigensectionRing.coeff k x) := by
  have hf := ((eigensectionRing.isEigensection_coeff d f).map (hT.from U).op).pow n
  rw [← pow_mul, mul_comm d] at hf
  obtain ⟨r, hr, hrx⟩ := hf.exists_mul_eq (hu.pow n)
    (hb ▸ (eigensectionRing.isEigensection_coeff k x).map (hT.from U).op)
  refine ⟨eigensheaf.mk r hr, ?_, fun s hs ↦ eigensheaf.ext ((hu.pow n).mul_left_inj.mp ?_)⟩
  · simpa only [eigensheaf.coe_mk, mul_comm r] using hrx
  · rw [eigensheaf.coe_mk, mul_comm r, hrx, hs]

end SheafOfModules

end

end TauCeti
