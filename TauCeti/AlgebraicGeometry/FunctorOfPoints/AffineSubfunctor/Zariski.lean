/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The affine subfunctors `V(I)` and `D(I)` and the Zariski topology

This file proves the statements about the affine subfunctors `V(I)` and `D(I)` of `h_A` that
involve the algebraic Zariski topology on `(CommAlgCat R)ᵒᵖ`.

## Main results

* `sieveOfSection_iSup_openSubfunctor_mem_zariskiTopology`: `D(I)` is covered by the principal
  opens `D(f)`, `f ∈ I`: for a point of `D(I)`, the sieve of arrows along which it lands in some
  `D(f)` is a Zariski covering sieve. Hence `D(I)` lies in the Zariski sheafification of the
  presheaf union of the `D(f)` (`openSubfunctor_le_sheafify_iSup`).
* `eq_top_of_isRepresentable_openSubfunctor_pair`: if `A` glues along the cover of `D(f, g)` by
  `D(f)` and `D(g)` (an element of `A[1/f]` and one of `A[1/g]` that agree in `A[1/(f g)]` come
  from `A`), and `D(f, g)` is representable, then `(f, g)` is the unit ideal.
* `not_isRepresentable_openSubfunctor_two_X`: `D(2, x) ⊆ h_{ℤ[x]}` is not representable.
* `not_exists_closedSubfunctor_eq_sheafify_sup`: on `k[x, y]` for a domain `k`, the Zariski
  sheafification of the presheaf union `V(x) ⊔ V(y)` is not a closed subfunctor: after localizing
  at the origin neither `x` nor `y` becomes zero on `k[x, y] ⧸ ((x) ⊓ (y))`.

The statement that `D(I ⊔ J)` is the Zariski-sheaf union of `D(I)` and `D(J)` is not treated here.
-/

public section

open CategoryTheory Opposite CommAlgCat Subfunctor TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- The point `φ` of `h_A` restricted along `v : B ⟶ C` is `φ ≫ v`. -/
private theorem yoneda_obj_map_op_op {A B C : CommAlgCat.{u} R} (φ : A ⟶ B) (v : B ⟶ C) :
    (yoneda.obj (op A)).map v.op.op φ.op = (φ ≫ v).op :=
  Quiver.Hom.unop_inj (unop_yoneda_obj_op_map _ _)

/-! ### The cover of `D(I)` by principal opens -/

section Cover

variable {A : CommAlgCat.{u} R}

/-- A point lies in the presheaf union of the principal opens `D(f)`, `f ∈ I`, exactly when it
sends some `f ∈ I` to a unit. -/
theorem mem_iSup_openSubfunctor_span_singleton_iff {I : Ideal A} {B : CommAlgCat.{u} R}
    (φ : A ⟶ B) :
    φ.op ∈ (⨆ f : I, openSubfunctor A (Ideal.span {(f : A)})).obj (op (op B)) ↔
      ∃ f ∈ I, IsUnit (φ.hom f) := by
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨fun ⟨f, h⟩ ↦ ⟨f, f.property, (mem_openSubfunctor_span_singleton_iff φ).1 h⟩,
    fun ⟨f, hf, h⟩ ↦ ⟨⟨f, hf⟩, (mem_openSubfunctor_span_singleton_iff φ).2 h⟩⟩

/-- `D(I)` is covered by the principal opens `D(f)`, `f ∈ I`: for a point `φ` of `D(I)`, the
sieve of arrows `B ⟶ C` along which `φ` lands in some `D(f)` is a Zariski covering sieve. -/
theorem sieveOfSection_iSup_openSubfunctor_mem_zariskiTopology {I : Ideal A}
    {B : CommAlgCat.{u} R} {φ : A ⟶ B} (hφ : φ.op ∈ (openSubfunctor A I).obj (op (op B))) :
    (⨆ f : I, openSubfunctor A (Ideal.span {(f : A)})).sieveOfSection
        (show (yoneda.obj (op A)).obj (op (op B)) from φ.op) ∈
      zariskiTopology R (op B) := by
  classical
  obtain ⟨s, hs, hspan⟩ := exists_finset_of_mem_openSubfunctor hφ
  refine mem_zariskiTopology_of_away_mem (fun i ↦ φ.hom (s.equivFin.symm i)) ?_ fun i ↦ ?_
  · rw [← hspan]
    congr 1
    ext b
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, (s.equivFin.symm i).property, hi⟩,
      fun ⟨a, ha, hab⟩ ↦ ⟨s.equivFin ⟨a, ha⟩, by simpa using hab⟩⟩
  · change (yoneda.obj (op A)).map _ φ.op ∈ _
    rw [yoneda_obj_map_op_op, mem_iSup_openSubfunctor_span_singleton_iff]
    refine ⟨_, hs (s.equivFin.symm i).property, ?_⟩
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply]
    exact isUnit_principalLocalizationMap_comp_apply (φ.hom (s.equivFin.symm i)) (𝟙 _)

/-- `D(I)` lies in the Zariski sheafification of the presheaf union of the principal opens
`D(f)`, `f ∈ I`. -/
theorem openSubfunctor_le_sheafify_iSup (I : Ideal A) :
    openSubfunctor A I ≤
      (⨆ f : I, openSubfunctor A (Ideal.span {(f : A)})).sheafify (zariskiTopology R) :=
  le_iff_forall_op_mem.2 fun _ _ hφ ↦ sieveOfSection_iSup_openSubfunctor_mem_zariskiTopology hφ

end Cover

/-! ### Non-representability of `D(f, g)` -/

section Representable

variable {A : CommAlgCat.{u} R}

/-- A map `α : C ⟶ A[1/f]` whose values come from `A`, for `A ⟶ A[1/f]` injective, factors
through `A ⟶ A[1/f]`. -/
theorem exists_comp_principalLocalizationMap_eq {f : A}
    (hinj : Function.Injective (algebraMap A (Localization.Away f))) {C : CommAlgCat.{u} R}
    (α : C ⟶ of R (Localization.Away f))
    (hα : ∀ c, ∃ a : A, algebraMap A (Localization.Away f) a = α c) :
    ∃ γ : C ⟶ A, γ ≫ principalLocalizationMap A f = α := by
  let ι := (principalLocalizationMap A f).hom
  have hιapp (a : A) : ι a = algebraMap A (Localization.Away f) a :=
    principalLocalizationMap_apply A f a
  have hι : Function.Injective ι := fun a b hab ↦ hinj (by rwa [hιapp, hιapp] at hab)
  have hrange (c : C) : α.hom c ∈ ι.range := by
    obtain ⟨a, ha⟩ := hα c
    exact ⟨a, show ι a = _ by rw [hιapp, ha]⟩
  refine ⟨ofHom ((AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp
    (α.hom.codRestrict ι.range hrange)), ?_⟩
  ext c
  have := AlgEquiv.ofInjective_apply ι hι ((AlgEquiv.ofInjective ι hι).symm ⟨α.hom c, hrange c⟩)
  rw [AlgEquiv.apply_symm_apply] at this
  rw [CommAlgCat.hom_comp, AlgHom.comp_apply]
  exact this.symm

/-- If `A` glues along the cover of `D(f, g)` by `D(f)` and `D(g)`, so that elements of `A[1/f]`
and of `A[1/g]` agreeing in `A[1/(f g)]` come from `A`, and `A ⟶ A[1/f]` is injective, then
`D(f, g)` is representable only if `(f, g)` is the unit ideal.

A representing algebra `C` with universal point `ψ : A ⟶ C` receives the points `A ⟶ A[1/f]` and
`A ⟶ A[1/g]` as maps `C ⟶ A[1/f]` and `C ⟶ A[1/g]`; these agree in `A[1/(f g)]`, so they glue to
`γ : C ⟶ A` with `ψ ≫ γ = 𝟙 A`. Then the identity point of `h_A` lies in `D(f, g)`. -/
theorem eq_top_of_isRepresentable_openSubfunctor_pair {f g : A}
    (hinj : Function.Injective (algebraMap A (Localization.Away f)))
    (hglue : ∀ (a : Localization.Away f) (b : Localization.Away g),
      awayToAwayRight f g a = awayToAwayLeft g f b → ∃ c : A, algebraMap A _ c = a)
    (h : (openSubfunctor A (Ideal.span {f, g})).toFunctor.IsRepresentable) :
    Ideal.span {f, g} = ⊤ := by
  obtain ⟨Y, ⟨e⟩⟩ := h.has_representation
  set ψ := e.homEquiv (𝟙 Y)
  set ψ₀ : A ⟶ Y.unop := ψ.val.unop
  have key {B : CommAlgCat.{u} R} (v : Y.unop ⟶ B) : (e.homEquiv v.op).val = (ψ₀ ≫ v).op := by
    have := e.homEquiv_comp_val v.op (𝟙 Y)
    rw [Category.comp_id] at this
    rw [this]
    exact Quiver.Hom.unop_inj (unop_yoneda_obj_op_map _ _)
  have uniq {B : CommAlgCat.{u} R} (v w : Y.unop ⟶ B) (hvw : ψ₀ ≫ v = ψ₀ ≫ w) : v = w :=
    Quiver.Hom.op_inj (e.homEquiv.injective (Subtype.ext (by rw [key, key, hvw])))
  have lift {B : CommAlgCat.{u} R} (φ : A ⟶ B)
      (hφ : φ.op ∈ (openSubfunctor A (Ideal.span {f, g})).obj (op (op B))) :
      ∃ v : Y.unop ⟶ B, ψ₀ ≫ v = φ :=
    ⟨(e.homEquiv.symm ⟨φ.op, hφ⟩).unop, Quiver.Hom.op_inj (by
      rw [← key]
      exact congrArg Subtype.val (e.homEquiv.apply_symm_apply _))⟩
  have hp (x : A) (hx : x ∈ Ideal.span {f, g}) :
      (principalLocalizationMap A x).op ∈ (openSubfunctor A (Ideal.span {f, g})).obj _ :=
    le_iff_forall_op_mem.1 (openSubfunctor_mono ((Ideal.span_singleton_le_iff_mem _).2 hx)) _ _
      ((mem_openSubfunctor_span_singleton_iff _).2
        (isUnit_principalLocalizationMap_comp_apply x (𝟙 _)))
  obtain ⟨α, hα⟩ := lift _ (hp f (Ideal.subset_span (by simp)))
  obtain ⟨β, hβ⟩ := lift _ (hp g (Ideal.subset_span (by simp)))
  have hαβ : α ≫ awayToAwayRight f g = β ≫ awayToAwayLeft g f := uniq _ _ (by
    rw [← Category.assoc, hα, ← Category.assoc, hβ, principalLocalizationMap_awayToAwayRight,
      principalLocalizationMap_awayToAwayLeft])
  obtain ⟨γ, hγ⟩ := exists_comp_principalLocalizationMap_eq hinj α fun c ↦
    hglue (α c) (β c) (ConcreteCategory.congr_hom hαβ c)
  have hid : ψ₀ ≫ γ = 𝟙 A := by
    ext a
    apply hinj
    rw [← principalLocalizationMap_apply, ← principalLocalizationMap_apply]
    exact ConcreteCategory.congr_hom
      (show ψ₀ ≫ γ ≫ principalLocalizationMap A f = 𝟙 A ≫ principalLocalizationMap A f by
        rw [hγ, hα, Category.id_comp]) a
  have hmem := (e.homEquiv γ.op).property
  rw [key, hid, mem_openSubfunctor_iff, CommAlgCat.hom_id] at hmem
  simpa using hmem

/-- In a domain, if `f` is prime and does not divide `g ≠ 0`, then elements of `A[1/f]` and
`A[1/g]` that agree in `A[1/(f g)]` come from `A`. -/
theorem exists_algebraMap_eq_of_awayToAwayRight_eq [IsDomain A] {f g : A} (hf : Prime f)
    (hfg : ¬ f ∣ g) (hg : g ≠ 0) (a : Localization.Away f) (b : Localization.Away g)
    (hab : awayToAwayRight f g a = awayToAwayLeft g f b) :
    ∃ c : A, algebraMap A (Localization.Away f) c = a := by
  obtain ⟨⟨a₀, _, m, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f) a
  obtain ⟨⟨b₀, _, n, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) b
  dsimp only at ha hb
  have ha' := congrArg (awayToAwayRight f g) ha
  have hb' := congrArg (awayToAwayLeft g f) hb
  rw [map_mul, awayToAwayRight_algebraMap, awayToAwayRight_algebraMap] at ha'
  rw [map_mul, awayToAwayLeft_algebraMap, awayToAwayLeft_algebraMap] at hb'
  have hinj := IsLocalization.injective (Localization.Away (f * g))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hf.ne_zero hg))
  have heq : a₀ * g ^ n = b₀ * f ^ m := hinj (by
    rw [map_mul, map_mul, ← ha', ← hb', hab]
    ring)
  obtain ⟨c, rfl⟩ := hf.pow_dvd_of_dvd_mul_right m (fun h ↦ hfg (hf.dvd_of_dvd_pow h))
    ⟨b₀, by rw [heq, mul_comm]⟩
  refine ⟨c, ?_⟩
  have hu : IsUnit (algebraMap A (Localization.Away f) (f ^ m)) :=
    IsLocalization.map_units _ (⟨f ^ m, m, rfl⟩ : Submonoid.powers f)
  apply hu.mul_left_cancel
  rw [← map_mul, ← ha, mul_comm]

/-- The ideal `(2, x)` of `ℤ[x]` is proper: it is killed by `ℤ[x] → 𝔽₂`, `x ↦ 0`. -/
private theorem span_two_X_ne_top : Ideal.span {(2 : Polynomial ℤ), Polynomial.X} ≠ ⊤ := by
  let ε : Polynomial ℤ →+* ZMod 2 := Polynomial.eval₂RingHom (Int.castRingHom (ZMod 2)) 0
  have hle : Ideal.span {(2 : Polynomial ℤ), Polynomial.X} ≤ RingHom.ker ε := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, by simp [ε]⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_ofNat, ε]
    decide
  intro h
  have h1 : (1 : Polynomial ℤ) ∈ RingHom.ker ε := hle (h ▸ Submodule.mem_top)
  simp [ε] at h1

/-- `D(2, x) ⊆ h_{ℤ[x]}` is not representable: `ℤ[x]` glues along its cover by `D(2)` and `D(x)`,
but `(2, x)` is a proper ideal. -/
theorem not_isRepresentable_openSubfunctor_two_X :
    ¬ (openSubfunctor (of ℤ (Polynomial ℤ))
      (Ideal.span {(2 : Polynomial ℤ), Polynomial.X})).toFunctor.IsRepresentable := fun h ↦ by
  have : IsDomain (of ℤ (Polynomial ℤ)) := inferInstanceAs (IsDomain (Polynomial ℤ))
  have h2 : Prime (2 : Polynomial ℤ) := by
    simpa using Polynomial.prime_C_iff.2 Int.prime_two
  have h2X : ¬ (2 : Polynomial ℤ) ∣ Polynomial.X := by
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.C_dvd_iff_dvd_coeff]
    intro h
    simpa using h 1
  exact span_two_X_ne_top <| eq_top_of_isRepresentable_openSubfunctor_pair
    (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors h2.ne_zero))
    (exists_algebraMap_eq_of_awayToAwayRight_eq h2 h2X Polynomial.X_ne_zero) h

end Representable

/-! ### `V(x) ⊔ V(y)` is not closed after Zariski sheafification -/

section Union

variable {k : Type u} [CommRing k] [IsDomain k]

/-- If `s ^ n * x_i` is divisible by `x_j` for `i ≠ j`, then `s` vanishes at the origin. -/
private theorem eval_zero_eq_zero_of_mem_span {i j : Fin 2} (hij : i ≠ j)
    {s : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : s ^ n * MvPolynomial.X i ∈ Ideal.span {MvPolynomial.X j}) :
    MvPolynomial.eval 0 s = 0 := by
  rw [Ideal.mem_span_singleton] at h
  have hp : Prime (MvPolynomial.X j : MvPolynomial (Fin 2) k) := MvPolynomial.prime_X
  obtain ⟨t, rfl⟩ := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h).resolve_right
    (MvPolynomial.X_dvd_X.not.2 (Ne.symm hij)))
  simp

/-- On `k[x, y]` for a domain `k`, the Zariski sheafification of the presheaf union
`V(x) ⊔ V(y)` is not a closed subfunctor. If it were `V(K)`, then `K ≤ (x) ⊓ (y)`, so the quotient
point `k[x, y] ⟶ B = k[x, y] ⧸ ((x) ⊓ (y))` would lie in it, and `x` or `y` would vanish on
`B[1/g]` for some `g` not vanishing at the origin, which is impossible. -/
theorem not_exists_closedSubfunctor_eq_sheafify_sup :
    let A := of k (MvPolynomial (Fin 2) k)
    ¬ ∃ K : Ideal A, closedSubfunctor A K =
      (closedSubfunctor A (Ideal.span {MvPolynomial.X 0}) ⊔
        closedSubfunctor A (Ideal.span {MvPolynomial.X 1})).sheafify (zariskiTopology k) := by
  intro A ⟨K, hK⟩
  set G := closedSubfunctor A (Ideal.span {MvPolynomial.X 0}) ⊔
    closedSubfunctor A (Ideal.span {MvPolynomial.X 1})
  set I : Ideal A := Ideal.span {MvPolynomial.X 0} ⊓ Ideal.span {MvPolynomial.X 1}
  have hle : G ≤ closedSubfunctor A K := hK ▸ G.le_sheafify _
  have hKI : K ≤ I := le_inf (closedSubfunctor_le_iff.1 (le_sup_left.trans hle))
    (closedSubfunctor_le_iff.1 (le_sup_right.trans hle))
  have hq : (quotientMk I).op ∈ (G.sheafify (zariskiTopology k)).obj _ :=
    hK ▸ quotientMk_mem_closedSubfunctor_iff.2 hKI
  obtain ⟨n, g, hspan, hS⟩ := mem_zariskiTopology_iff.1 hq
  let ε : A ⧸ I →+* k := Ideal.Quotient.lift I (MvPolynomial.eval 0) fun a ha ↦ by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_inf.1 ha).1
    rw [map_mul, MvPolynomial.eval_X, Pi.zero_apply, zero_mul]
  obtain ⟨i, hi⟩ : ∃ i, ε (g i) ≠ 0 := by
    by_contra! hall
    have h1 : (1 : A ⧸ I) ∈ RingHom.ker ε := (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact hall i)) (hspan ▸ Submodule.mem_top)
    simp at h1
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (g i)
  have hεs : MvPolynomial.eval 0 s ≠ 0 := by rwa [← hs] at hi
  have hSi := hS i
  change (yoneda.obj (op A)).map _ (quotientMk I).op ∈ G.obj _ at hSi
  rw [yoneda_obj_map_op_op, Subfunctor.max_obj, Set.mem_union,
    mem_closedSubfunctor_span_singleton_iff, mem_closedSubfunctor_span_singleton_iff] at hSi
  rcases hSi with h | h <;>
  · rw [CommAlgCat.hom_comp, AlgHom.comp_apply, quotientMk_apply, principalLocalizationMap_apply,
      IsLocalization.map_eq_zero_iff (Submonoid.powers (g i))] at h
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := h
    dsimp only at hm
    rw [← hs, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hm
    first
    | exact hεs (eval_zero_eq_zero_of_mem_span (i := 0) (j := 1) (by decide)
        (Ideal.mem_inf.1 hm).2)
    | exact hεs (eval_zero_eq_zero_of_mem_span (i := 1) (j := 0) (by decide)
        (Ideal.mem_inf.1 hm).1)

end Union

end TauCeti.FunctorOfPoints
