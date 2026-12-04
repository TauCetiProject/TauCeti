/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
public import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.RingTheory.Regular.PrimePair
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
* `eq_top_of_isRepresentable_openSubfunctor_pair`: if `[f, g]` is a weakly `A`-regular sequence,
  so that `A` glues along the cover of `D(f, g)` by `D(f)` and `D(g)`
  (`RingTheory.Sequence.IsWeaklyRegular.existsUnique_algebraMap_eq`), and `D(f, g)` is
  representable, then `(f, g)` is the unit ideal.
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
  · rw [mem_sieveOfSection_op_iff, mem_iSup_openSubfunctor_span_singleton_iff]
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

/-- For a weakly regular sequence `[f, g]` on `A`, maps `α : C ⟶ A[1/f]` and `β : C ⟶ A[1/g]` that
agree in `A[1/(f g)]` glue to a map `γ : C ⟶ A`; moreover `A ⟶ A[1/f]` is injective. -/
private theorem exists_comp_principalLocalizationMap_eq_of_isWeaklyRegular {f g : A}
    (hfg : RingTheory.Sequence.IsWeaklyRegular A [f, g]) {C : CommAlgCat.{u} R}
    (α : C ⟶ of R (Localization.Away f)) (β : C ⟶ of R (Localization.Away g))
    (hαβ : α ≫ awayToAwayRight f g = β ≫ awayToAwayLeft g f) :
    ∃ γ : C ⟶ A, γ ≫ principalLocalizationMap A f = α ∧
      Function.Injective (principalLocalizationMap A f).hom := by
  -- `A ⟶ A[1/f]` is injective since `f` is a non-zero-divisor.
  have hf : IsSMulRegular A f :=
    ((RingTheory.Sequence.isWeaklyRegular_cons_iff A f [g]).1 hfg).1
  have hinj : Function.Injective (principalLocalizationMap A f).hom := fun a b hab ↦ by
    rw [principalLocalizationMap_apply, principalLocalizationMap_apply, ← sub_eq_zero, ← map_sub,
      IsLocalization.map_eq_zero_iff (Submonoid.powers f)] at hab
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := hab
    exact sub_eq_zero.1 ((hf.pow n) (show f ^ n • (a - b) = f ^ n • 0 by
      rw [smul_eq_mul, smul_zero]
      exact hn))
  -- The `CommAlgCat` overlap maps are the ring-level ones used by the gluing theorem.
  have hR : (awayToAwayRight f g).hom.toRingHom =
      IsLocalization.Away.awayToAwayRight f g (P := Localization.Away (f * g)) :=
    IsLocalization.ringHom_ext (Submonoid.powers f) <| RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
      exact awayToAwayRight_algebraMap f g a
  have hL : (awayToAwayLeft g f).hom.toRingHom =
      IsLocalization.Away.awayToAwayLeft g f (P := Localization.Away (f * g)) :=
    IsLocalization.ringHom_ext (Submonoid.powers g) <| RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq]
      exact awayToAwayLeft_algebraMap g f a
  refine (exists_comp_eq_of_injective _ hinj α fun c ↦ ?_).imp fun _ h ↦ ⟨h, hinj⟩
  obtain ⟨r, ⟨hr, -⟩, -⟩ := hfg.existsUnique_algebraMap_eq (α c) (β c)
    (by rw [← hR, ← hL]; exact ConcreteCategory.congr_hom hαβ c)
  exact ⟨r, (principalLocalizationMap_apply A f r).trans hr⟩

/-- If `[f, g]` is a weakly `A`-regular sequence, then `D(f, g)` is representable only if `(f, g)`
is the unit ideal. -/
theorem eq_top_of_isRepresentable_openSubfunctor_pair {f g : A}
    (hfg : RingTheory.Sequence.IsWeaklyRegular A [f, g])
    (h : (openSubfunctor A (Ideal.span {f, g})).toFunctor.IsRepresentable) :
    Ideal.span {f, g} = ⊤ := by
  -- A representing algebra `C` with universal point `ψ₀ : A ⟶ C` receives the points
  -- `A ⟶ A[1/f]` and `A ⟶ A[1/g]` as maps `α`, `β`; these agree in `A[1/(f g)]`, so they glue to
  -- `γ : C ⟶ A` with `ψ₀ ≫ γ = 𝟙 A`. Then the identity point of `h_A` lies in `D(f, g)`.
  obtain ⟨Y, ⟨e⟩⟩ := h.has_representation
  set ψ := e.homEquiv (𝟙 Y)
  set ψ₀ : A ⟶ Y.unop := ψ.val.unop
  have key {B : CommAlgCat.{u} R} (v : Y.unop ⟶ B) : (e.homEquiv v.op).val = (ψ₀ ≫ v).op := by
    have := e.homEquiv_comp_val v.op (𝟙 Y)
    rw [Category.comp_id] at this
    rw [this]
    exact yoneda_obj_map_op_op ψ₀ v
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
  obtain ⟨γ, hγ, hinj⟩ := exists_comp_principalLocalizationMap_eq_of_isWeaklyRegular hfg α β hαβ
  have hid : ψ₀ ≫ γ = 𝟙 A := by
    ext a
    apply hinj
    exact ConcreteCategory.congr_hom
      (show ψ₀ ≫ γ ≫ principalLocalizationMap A f = 𝟙 A ≫ principalLocalizationMap A f by
        rw [hγ, hα, Category.id_comp]) a
  have hmem := (e.homEquiv γ.op).property
  rw [key, hid, mem_openSubfunctor_iff, CommAlgCat.hom_id] at hmem
  simpa using hmem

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

/-- `D(2, x) ⊆ h_{ℤ[x]}` is not representable: `[2, x]` is a weakly regular sequence on `ℤ[x]`, so
`ℤ[x]` glues along the cover of `D(2, x)` by `D(2)` and `D(x)`, but `(2, x)` is a proper ideal. -/
theorem not_isRepresentable_openSubfunctor_two_X :
    ¬ (openSubfunctor (of ℤ (Polynomial ℤ))
      (Ideal.span {(2 : Polynomial ℤ), Polynomial.X})).toFunctor.IsRepresentable := fun h ↦ by
  have h2 : Prime (2 : Polynomial ℤ) := by
    simpa using Polynomial.prime_C_iff.2 Int.prime_two
  have h2X : ¬ (2 : Polynomial ℤ) ∣ Polynomial.X := by
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.C_dvd_iff_dvd_coeff]
    intro h
    simpa using h 1
  exact span_two_X_ne_top <| eq_top_of_isRepresentable_openSubfunctor_pair
    (RingTheory.Sequence.isWeaklyRegular_pair_of_prime h2 h2X) h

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
`V(x) ⊔ V(y)` is not a closed subfunctor. -/
theorem not_exists_closedSubfunctor_eq_sheafify_sup :
    let A := of k (MvPolynomial (Fin 2) k)
    ¬ ∃ K : Ideal A, closedSubfunctor A K =
      (closedSubfunctor A (Ideal.span {MvPolynomial.X 0}) ⊔
        closedSubfunctor A (Ideal.span {MvPolynomial.X 1})).sheafify (zariskiTopology k) := by
  -- If it were `V(K)`, then `K ≤ (x) ⊓ (y)`, so the quotient point
  -- `k[x, y] ⟶ B = k[x, y] ⧸ ((x) ⊓ (y))` would lie in it, and `x` or `y` would vanish on `B[1/g]`
  -- for some `g` not vanishing at the origin, which is impossible.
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
  obtain ⟨i', hi⟩ : ∃ i, ε (g i) ≠ 0 := by
    by_contra! hall
    have h1 : (1 : A ⧸ I) ∈ RingHom.ker ε := (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact hall i)) (hspan ▸ Submodule.mem_top)
    simp at h1
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (g i')
  have hεs : MvPolynomial.eval 0 s ≠ 0 := by rwa [← hs] at hi
  have hSi := hS i'
  rw [mem_sieveOfSection_op_iff, Subfunctor.max_obj, Set.mem_union,
    mem_closedSubfunctor_span_singleton_iff, mem_closedSubfunctor_span_singleton_iff] at hSi
  -- In either case some power of `s` times `x` (resp. `y`) lies in `(x) ⊓ (y)`.
  have key {i j : Fin 2} (hij : i ≠ j)
      (h : (principalLocalizationMap _ (g i')).hom ((quotientMk I).hom (MvPolynomial.X i)) = 0)
      (hj : ∀ {a : MvPolynomial (Fin 2) k}, a ∈ I → a ∈ Ideal.span {MvPolynomial.X j}) : False := by
    rw [quotientMk_apply, principalLocalizationMap_apply,
      IsLocalization.map_eq_zero_iff (Submonoid.powers (g i'))] at h
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := h
    dsimp only at hm
    rw [← hs, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact hεs (eval_zero_eq_zero_of_mem_span hij (hj hm))
  rcases hSi with h | h
  · rw [CommAlgCat.hom_comp, AlgHom.comp_apply] at h
    exact key (i := 0) (j := 1) (by decide) h fun ha ↦ (Ideal.mem_inf.1 ha).2
  · rw [CommAlgCat.hom_comp, AlgHom.comp_apply] at h
    exact key (i := 1) (j := 0) (by decide) h fun ha ↦ (Ideal.mem_inf.1 ha).1

end Union

end TauCeti.FunctorOfPoints
