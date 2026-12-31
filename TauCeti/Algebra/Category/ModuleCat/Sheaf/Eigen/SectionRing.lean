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
* `TauCeti.SheafOfModules.eigenSectionRing`, `TauCeti.SheafOfModules.eigenSectionRingGrade`: the
  graded ring `P`.
* `TauCeti.SheafOfModules.eigenSectionRingGradeEquiv`: the global sections of the eigensheaf for
  `aⁿ` are the degree `n` part of `P`.
* `TauCeti.SheafOfModules.eigenSectionRingGradeZeroEquiv`: the degree-zero part of `P` is `A(T)`.
* `TauCeti.SheafOfModules.eigenSectionRingAwayToSections`: the homomorphism `P_(f) → A(U)`.

## Main results

* `TauCeti.SheafOfModules.coe_eigenSectionRingGradeEquiv_mulₗ`: the multiplication of `P` is the
  multiplication of eigensections.
* `TauCeti.SheafOfModules.eigenSectionRingAwayToSections_mk_eq_iff`: the image of `b / fⁿ` is
  characterized by the equation `y * fⁿ = b`.
* `TauCeti.SheafOfModules.map_eigenSectionRingAwayToSections`,
  `TauCeti.SheafOfModules.eigenSectionRingAwayToSections_awayMap`: compatibility with restriction
  and with overlaps.
* `TauCeti.SheafOfModules.existsUnique_coe_mul_pow_eq`: homogeneous fractions as sections of
  eigensheaves.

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

variable {ι} {φ : B ⟶ B} (hφ : ι ≫ φ = ι)

/-- The endomorphism of `B(U)` given by `φ`, as a homomorphism of algebras over the global sections
of `A`. -/
def endHom (U : Cᵒᵖ) : SectionAlgebra ι hT U →ₐ[A.obj.obj (op T)] SectionAlgebra ι hT U where
  __ := (of ι hT U : _ →+* _).comp ((φ.hom.app U).hom.comp ((of ι hT U).symm : _ →+* _))
  commutes' r := congrArg (of ι hT U) (isEigensection_one_iff.mp (isEigensection_app (hT := hT) hφ
    (A.obj.map (hT.from U.unop).op r)))

@[simp]
theorem endHom_of (s : B.obj.obj U) :
    endHom hT hφ U (of ι hT U s) = of ι hT U (φ.hom.app U s) :=
  (rfl)

/-- The endomorphisms of the rings `B(U)` commute with restriction. -/
theorem endHom_restrict {U V : Cᵒᵖ} (i : U ⟶ V) (s : SectionAlgebra ι hT U) :
    endHom hT hφ V (restrict ι hT i s) = restrict ι hT i (endHom hT hφ U s) :=
  congrArg (of ι hT V) (NatTrans.naturality_apply φ.hom i ((of ι hT U).symm s))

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
      (AlgHom.mem_equalizer _ _ _).mpr
        (congrArg (SectionAlgebra.of ι hT U) ((hfix.range_eq U).le ⟨r, rfl⟩)))
    ⟨fun _ _ h ↦ hfix.injective U
        ((SectionAlgebra.of ι hT U).injective (congrArg Subtype.val h)), fun s ↦ by
      obtain ⟨r, hr⟩ := (hfix.range_eq U).ge
        ((SectionAlgebra.of ι hT U).injective ((AlgHom.mem_equalizer _ _ _).mp s.property))
      exact ⟨r, Subtype.ext (congrArg (SectionAlgebra.of ι hT U) hr)⟩⟩

@[simp]
theorem IsFixedSubsheaf.coe_sectionsEquiv_apply (hfix : IsFixedSubsheaf ι φ) (hT : IsTerminal T)
    {U : Cᵒᵖ} (r : A.obj.obj U) :
    (hfix.sectionsEquiv hT U r : SectionAlgebra ι hT U) =
      SectionAlgebra.of ι hT U (ι.hom.app U r) :=
  (rfl)

/-! ### The graded ring -/

section Ring

variable (hφ : ι ≫ φ = ι) (hT : IsTerminal T) (a : A.obj.obj (op T))

/-- **The graded ring `⨁ₙ B(T)^{φ = aⁿ}`** of global eigensections for the powers of `a`, realized
as the polynomials `∑ bₙ Xⁿ` with `φ bₙ = aⁿ bₙ`. -/
abbrev eigenSectionRing : Subalgebra (A.obj.obj (op T)) (SectionAlgebra ι hT (op T))[X] :=
  (SectionAlgebra.endHom hT hφ (op T)).eigenspaceRing a

/-- The grading of `TauCeti.SheafOfModules.eigenSectionRing`: the degree `n` part is
`B(T)^{φ = aⁿ} Xⁿ`. -/
abbrev eigenSectionRingGrade (n : ℕ) : Submodule (A.obj.obj (op T)) (eigenSectionRing hφ hT a) :=
  (SectionAlgebra.endHom hT hφ (op T)).eigenspaceRingGrade a n

variable {hφ hT a}

namespace eigenSectionRing

/-- The `n`-th coefficient of an element of `TauCeti.SheafOfModules.eigenSectionRing`, a global
section of `B`. For an element of degree `n` this is the eigensection that it stands for. -/
def coeff (n : ℕ) : eigenSectionRing hφ hT a →+ B.obj.obj (op T) where
  toFun f := (SectionAlgebra.of ι hT (op T)).symm ((f : (SectionAlgebra ι hT (op T))[X]).coeff n)
  map_zero' := by simp
  map_add' f g := by simp

/-- `TauCeti.SheafOfModules.eigenSectionRing.coeff` is the coefficient of the polynomial. -/
theorem of_coeff (n : ℕ) (f : eigenSectionRing hφ hT a) :
    SectionAlgebra.of ι hT (op T) (coeff n f) =
      (f : (SectionAlgebra ι hT (op T))[X]).coeff n :=
  RingEquiv.apply_symm_apply _ _

/-- The `n`-th coefficient is an eigensection for `aⁿ`. -/
theorem isEigensection_coeff (n : ℕ) (f : eigenSectionRing hφ hT a) :
    IsEigensection ι φ hT (a ^ n) (coeff n f) := by
  rw [← SectionAlgebra.of_mem_powEigenspace_iff hT hφ, of_coeff]
  exact mem_coeffSubalgebra_iff.mp f.property n

@[simp]
theorem coeff_smul (n : ℕ) (r : A.obj.obj (op T)) (f : eigenSectionRing hφ hT a) :
    coeff n (r • f) = ι.hom.app (op T) r * coeff n f := by
  simp [coeff, SectionAlgebra.of_symm_smul]

@[simp]
theorem coeff_zero_algebraMap (r : A.obj.obj (op T)) :
    coeff 0 (algebraMap _ (eigenSectionRing hφ hT a) r) = ι.hom.app (op T) r := by
  simp [coeff, Polynomial.algebraMap_apply, SectionAlgebra.algebraMap_apply]

/-- Elements of degree `n` are equal if the eigensections that they stand for are. -/
theorem ext_of_mem {n : ℕ} {f g : eigenSectionRing hφ hT a}
    (hf : f ∈ eigenSectionRingGrade hφ hT a n) (hg : g ∈ eigenSectionRingGrade hφ hT a n)
    (h : coeff n f = coeff n g) : f = g :=
  coeffSubalgebra.ext_of_mem_grade hf hg ((SectionAlgebra.of ι hT (op T)).symm.injective h)

/-- The product of elements of degrees `m` and `n` is the product of eigensections. -/
theorem coeff_mul_of_mem {m n : ℕ} {f g : eigenSectionRing hφ hT a}
    (hf : f ∈ eigenSectionRingGrade hφ hT a m) (hg : g ∈ eigenSectionRingGrade hφ hT a n) :
    coeff (m + n) (f * g) = coeff m f * coeff n g :=
  (SectionAlgebra.of ι hT (op T)).injective <| by
    simpa only [map_mul, of_coeff] using coeffSubalgebra.coeff_mul_of_mem_grade hf hg

/-- Powers of an element of degree `d` are powers of the eigensection. -/
theorem coeff_pow_of_mem {d : ℕ} {f : eigenSectionRing hφ hT a}
    (hf : f ∈ eigenSectionRingGrade hφ hT a d) (n : ℕ) :
    coeff (n • d) (f ^ n) = coeff d f ^ n :=
  (SectionAlgebra.of ι hT (op T)).injective <| by
    simpa only [map_pow, of_coeff] using coeffSubalgebra.coeff_pow_of_mem_grade hf n

end eigenSectionRing

/-! ### The graded pieces as global sections of eigensheaves -/

section Grade

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {b c : A.obj.obj (op T)} {m n : ℕ}

variable (hφ hT) in
/-- **The graded pieces are the global sections of the eigensheaves**: for `b = aⁿ` the global
sections of the eigensheaf for `b` are the degree `n` part of
`TauCeti.SheafOfModules.eigenSectionRing`. -/
def eigenSectionRingGradeEquiv (hb : b = a ^ n) :
    (eigensheaf ι φ hφ hT b).val.obj (op T) ≃ₗ[A.obj.obj (op T)] eigenSectionRingGrade hφ hT a n :=
  LinearEquiv.trans
    { toFun s := ⟨SectionAlgebra.of ι hT (op T) (eigensheaf.coe s),
        (SectionAlgebra.of_mem_powEigenspace_iff hT hφ).mpr (hb ▸ eigensheaf.isEigensection_coe s)⟩
      invFun s := eigensheaf.mk ((SectionAlgebra.of ι hT (op T)).symm s.val)
        (hb ▸ (SectionAlgebra.of_mem_powEigenspace_iff hT hφ).mp (by
          rw [RingEquiv.apply_symm_apply]; exact s.property))
      map_add' s t := Subtype.ext (by simp)
      map_smul' r s := Subtype.ext <| (SectionAlgebra.of ι hT (op T)).symm.injective <| by
        simp [SectionAlgebra.of_symm_smul]
      left_inv s := eigensheaf.ext (by simp)
      right_inv s := Subtype.ext (by simp) }
    (coeffSubalgebra.gradeEquiv _ n)

@[simp]
theorem coeff_eigenSectionRingGradeEquiv (hb : b = a ^ n)
    (s : (eigensheaf ι φ hφ hT b).val.obj (op T)) :
    eigenSectionRing.coeff n (eigenSectionRingGradeEquiv hφ hT hb s : eigenSectionRing hφ hT a) =
      eigensheaf.coe s := by
  simp [eigenSectionRing.coeff, eigenSectionRingGradeEquiv]

/-- The global section of the eigensheaf attached to an element of degree `n` is its `n`-th
coefficient. -/
theorem coe_eigenSectionRingGradeEquiv_symm (hb : b = a ^ n) (f : eigenSectionRingGrade hφ hT a n) :
    eigensheaf.coe ((eigenSectionRingGradeEquiv hφ hT hb).symm f) =
      eigenSectionRing.coeff n (f : eigenSectionRing hφ hT a) := by
  rw [← coeff_eigenSectionRingGradeEquiv hb, LinearEquiv.apply_symm_apply]

/-- **The multiplication of the graded ring** is the multiplication of eigensections
`TauCeti.SheafOfModules.eigensheaf.mulₗ`. This is the multiplication that induces the morphism
`TauCeti.SheafOfModules.eigensheafMul` from the tensor product of the eigensheaves for `b` and `c`
to the eigensheaf for `b * c`, an isomorphism if `A` is the fixed subsheaf of `φ` and `b` has local
eigenunits. -/
theorem coe_eigenSectionRingGradeEquiv_mulₗ (hb : b = a ^ m) (hc : c = a ^ n)
    (s : (eigensheaf ι φ hφ hT b).val.obj (op T)) (t : (eigensheaf ι φ hφ hT c).val.obj (op T)) :
    (eigenSectionRingGradeEquiv hφ hT (a := a) (n := m + n) (by rw [hb, hc, pow_add])
        (eigensheaf.mulₗ ι φ hφ hT b c (op T) s t) : eigenSectionRing hφ hT a) =
      eigenSectionRingGradeEquiv hφ hT hb s * eigenSectionRingGradeEquiv hφ hT hc t := by
  refine eigenSectionRing.ext_of_mem (Subtype.property _)
    (SetLike.mul_mem_graded (Subtype.property _) (Subtype.property _)) ?_
  rw [coeff_eigenSectionRingGradeEquiv, eigensheaf.coe_mulₗ,
    eigenSectionRing.coeff_mul_of_mem (Subtype.property _) (Subtype.property _),
    coeff_eigenSectionRingGradeEquiv, coeff_eigenSectionRingGradeEquiv]

end Grade

end Ring

/-! ### The degree-zero part and the charts -/

section Chart

variable (hfix : IsFixedSubsheaf ι φ) (hT : IsTerminal T) (a : A.obj.obj (op T))

/-- If `A` is the fixed subsheaf of `φ`, then the degree-zero part of
`TauCeti.SheafOfModules.eigenSectionRing` is the ring `A(T)` of global sections. -/
def eigenSectionRingGradeZeroEquiv :
    A.obj.obj (op T) ≃+* eigenSectionRingGrade hfix.comp_eq hT a 0 :=
  (hfix.sectionsEquiv hT (op T)).trans
    ((SectionAlgebra.endHom hT hfix.comp_eq (op T)).eigenspaceRingGradeZeroEquiv a).toRingEquiv

@[simp]
theorem coeff_eigenSectionRingGradeZeroEquiv (r : A.obj.obj (op T)) :
    eigenSectionRing.coeff 0
        (eigenSectionRingGradeZeroEquiv hfix hT a r : eigenSectionRing hfix.comp_eq hT a) =
      ι.hom.app (op T) r := by
  simp [eigenSectionRing.coeff, eigenSectionRingGradeZeroEquiv]

/-- The global section of `A` attached to an element of degree zero is its constant coefficient. -/
@[simp]
theorem hom_app_eigenSectionRingGradeZeroEquiv_symm
    (f : eigenSectionRingGrade hfix.comp_eq hT a 0) :
    ι.hom.app (op T) ((eigenSectionRingGradeZeroEquiv hfix hT a).symm f) =
      eigenSectionRing.coeff 0 (f : eigenSectionRing hfix.comp_eq hT a) := by
  rw [← coeff_eigenSectionRingGradeZeroEquiv hfix hT a, RingEquiv.apply_symm_apply]

variable {hT a} {d : ℕ} {f : eigenSectionRing hfix.comp_eq hT a}
  (hf : f ∈ eigenSectionRingGrade hfix.comp_eq hT a d) {U V : C}

/-- **The chart homomorphisms.** Let `A` be the fixed subsheaf of `φ`, and let
`f ∈ B(T)^{φ = aᵈ}` be invertible over `U`. This is the homomorphism `P_(f) → A(U)` that sends the
homogeneous fraction `b / fⁿ`, with `b ∈ B(T)^{φ = aⁿᵈ}`, to the invariant section `b / fⁿ`. For
`d > 0` the ring `P_(f)` is that of the standard affine open of `Proj P` given by `f`. -/
def eigenSectionRingAwayToSections
    (hu : IsUnit (B.obj.map (hT.from U).op (eigenSectionRing.coeff d f))) :
    Away (eigenSectionRingGrade hfix.comp_eq hT a) f →+* A.obj.obj (op U) :=
  -- `B(U)` is an algebra over `B(T)` by restriction
  letI := (SectionAlgebra.restrict ι hT (hT.from U).op).toRingHom.toAlgebra
  haveI : IsScalarTower (A.obj.obj (op T)) (SectionAlgebra ι hT (op T))
      (SectionAlgebra ι hT (op U)) := .of_algHom (SectionAlgebra.restrict ι hT (hT.from U).op)
  eigenspaceRingAwayToFixed (hfix.sectionsEquiv hT (op U))
    (fun s ↦ SectionAlgebra.endHom_restrict hT hfix.comp_eq _ s) hf
    (hu.map (SectionAlgebra.of ι hT (op U)))

/-- The value of `TauCeti.SheafOfModules.eigenSectionRingAwayToSections` at `b / fⁿ` is the only
section `r` of `A` over `U` with `r * fⁿ = b`. -/
theorem eigenSectionRingAwayToSections_mk_eq_iff
    (hu : IsUnit (B.obj.map (hT.from U).op (eigenSectionRing.coeff d f))) {n : ℕ}
    {x : eigenSectionRing hfix.comp_eq hT a}
    (hx : x ∈ eigenSectionRingGrade hfix.comp_eq hT a (n • d)) {r : A.obj.obj (op U)} :
    eigenSectionRingAwayToSections hfix hf hu (Away.mk _ hf n x hx) = r ↔
      ι.hom.app (op U) r * B.obj.map (hT.from U).op (eigenSectionRing.coeff d f) ^ n =
        B.obj.map (hT.from U).op (eigenSectionRing.coeff (n • d) x) := by
  let := (SectionAlgebra.restrict ι hT (hT.from U).op).toRingHom.toAlgebra
  have : IsScalarTower (A.obj.obj (op T)) (SectionAlgebra ι hT (op T))
      (SectionAlgebra ι hT (op U)) := .of_algHom (SectionAlgebra.restrict ι hT (hT.from U).op)
  refine (eigenspaceRingAwayToFixed_mk_eq_iff ..).trans ?_
  rw [RingHom.algebraMap_toAlgebra, ← (SectionAlgebra.of ι hT (op U)).injective.eq_iff, map_mul,
    map_pow, ← eigenSectionRing.of_coeff, ← eigenSectionRing.of_coeff]
  exact Iff.rfl

/-- The image of the fraction `b / fⁿ` in `A(U)`, multiplied by `fⁿ`, is `b`. -/
@[simp]
theorem hom_app_eigenSectionRingAwayToSections_mk_mul_pow
    (hu : IsUnit (B.obj.map (hT.from U).op (eigenSectionRing.coeff d f))) {n : ℕ}
    {x : eigenSectionRing hfix.comp_eq hT a}
    (hx : x ∈ eigenSectionRingGrade hfix.comp_eq hT a (n • d)) :
    ι.hom.app (op U) (eigenSectionRingAwayToSections hfix hf hu (Away.mk _ hf n x hx)) *
        B.obj.map (hT.from U).op (eigenSectionRing.coeff d f) ^ n =
      B.obj.map (hT.from U).op (eigenSectionRing.coeff (n • d) x) :=
  (eigenSectionRingAwayToSections_mk_eq_iff hfix hf hu hx).mp rfl

/-- On the degree-zero part `A(T)`, the homomorphism `P_(f) → A(U)` is restriction of sections. -/
@[simp]
theorem eigenSectionRingAwayToSections_algebraMap_gradeZeroEquiv
    (hu : IsUnit (B.obj.map (hT.from U).op (eigenSectionRing.coeff d f))) (r : A.obj.obj (op T)) :
    eigenSectionRingAwayToSections hfix hf hu
        ((algebraMap (eigenSectionRingGrade hfix.comp_eq hT a 0)
          (Away (eigenSectionRingGrade hfix.comp_eq hT a) f) : _ →+* _)
            (eigenSectionRingGradeZeroEquiv hfix hT a r)) =
      A.obj.map (hT.from U).op r := by
  let := (SectionAlgebra.restrict ι hT (hT.from U).op).toRingHom.toAlgebra
  have : IsScalarTower (A.obj.obj (op T)) (SectionAlgebra ι hT (op T))
      (SectionAlgebra ι hT (op U)) := .of_algHom (SectionAlgebra.restrict ι hT (hT.from U).op)
  refine (eigenspaceRingAwayToFixed_algebraMap_eq_iff ..).mpr ?_
  rw [RingHom.algebraMap_toAlgebra, ← eigenSectionRing.of_coeff,
    coeff_eigenSectionRingGradeZeroEquiv]
  exact congrArg (SectionAlgebra.of ι hT (op U)) (NatTrans.naturality_apply ι.hom _ r)

/-- The chart homomorphisms `P_(f) → A(U)` are compatible with restriction in `U`. -/
theorem map_eigenSectionRingAwayToSections (i : V ⟶ U)
    (hu : IsUnit (B.obj.map (hT.from U).op (eigenSectionRing.coeff d f)))
    (hv : IsUnit (B.obj.map (hT.from V).op (eigenSectionRing.coeff d f)))
    (z : Away (eigenSectionRingGrade hfix.comp_eq hT a) f) :
    A.obj.map i.op (eigenSectionRingAwayToSections hfix hf hu z) =
      eigenSectionRingAwayToSections hfix hf hv z := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective _ hf z
  refine ((eigenSectionRingAwayToSections_mk_eq_iff hfix hf hv hx).mpr ?_).symm
  have hi (s : B.obj.obj (op T)) :
      B.obj.map (hT.from V).op s = B.obj.map i.op (B.obj.map (hT.from U).op s) := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, hT.hom_ext (i ≫ _) (hT.from V)]
  rw [hi, hi, NatTrans.naturality_apply, ← map_pow, ← map_mul,
    hom_app_eigenSectionRingAwayToSections_mk_mul_pow]

/-- The chart homomorphisms are compatible with the overlap maps `P_(f) → P_(x)`, for a product
`x = f * g`. -/
theorem eigenSectionRingAwayToSections_awayMap {e m : ℕ} {g x : eigenSectionRing hfix.comp_eq hT a}
    (hg : g ∈ eigenSectionRingGrade hfix.comp_eq hT a e)
    (hxm : x ∈ eigenSectionRingGrade hfix.comp_eq hT a m) (hx : x = f * g)
    (hu : IsUnit (B.obj.map (hT.from U).op (eigenSectionRing.coeff d f)))
    (hux : IsUnit (B.obj.map (hT.from U).op (eigenSectionRing.coeff m x)))
    (z : Away (eigenSectionRingGrade hfix.comp_eq hT a) f) :
    eigenSectionRingAwayToSections hfix hxm hux
        (awayMap (eigenSectionRingGrade hfix.comp_eq hT a) hg hx z) =
      eigenSectionRingAwayToSections hfix hf hu z := by
  let := (SectionAlgebra.restrict ι hT (hT.from U).op).toRingHom.toAlgebra
  have : IsScalarTower (A.obj.obj (op T)) (SectionAlgebra ι hT (op T))
      (SectionAlgebra ι hT (op U)) := .of_algHom (SectionAlgebra.restrict ι hT (hT.from U).op)
  exact eigenspaceRingAwayToFixed_awayMap _ _ hf hg hxm hx _ _ z

end Chart

/-! ### Fractions as sections of eigensheaves -/

/-- **Homogeneous fractions are sections of eigensheaves.** Let `f ∈ B(T)^{φ = aᵈ}` be invertible
over `U` and let `x ∈ B(T)^{φ = aᵏ}`. If `aⁿᵈ * b = aᵏ`, then there is exactly one section `s` over
`U` of the eigensheaf for `b` with `s * fⁿ = x`. For a unit `a` one can take `b = aᵏ⁻ⁿᵈ`, where the
exponent can be negative. -/
theorem existsUnique_coe_mul_pow_eq [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    {hφ : ι ≫ φ = ι} {hT : IsTerminal T} {a b : A.obj.obj (op T)} {d n k : ℕ} {U : C}
    (f x : eigenSectionRing hφ hT a)
    (hu : IsUnit (B.obj.map (hT.from U).op (eigenSectionRing.coeff d f)))
    (hb : a ^ (n * d) * b = a ^ k) :
    ∃! s : (eigensheaf ι φ hφ hT b).val.obj (op U),
      eigensheaf.coe s * B.obj.map (hT.from U).op (eigenSectionRing.coeff d f) ^ n =
        B.obj.map (hT.from U).op (eigenSectionRing.coeff k x) := by
  have hf := ((eigenSectionRing.isEigensection_coeff d f).map (hT.from U).op).pow n
  rw [← pow_mul, mul_comm d] at hf
  obtain ⟨r, hr, hrx⟩ := hf.exists_mul_eq (hu.pow n)
    (hb ▸ (eigenSectionRing.isEigensection_coeff k x).map (hT.from U).op)
  refine ⟨eigensheaf.mk r hr, ?_, fun s hs ↦ eigensheaf.ext ((hu.pow n).mul_left_inj.mp ?_)⟩
  · simpa only [eigensheaf.coe_mk, mul_comm r] using hrx
  · rw [eigensheaf.coe_mk, mul_comm r, hrx, hs]

end SheafOfModules

end

end TauCeti
