/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Away.Regular
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.RingTheory.Regular.PrimePair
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
* `not_exists_closedSubfunctor_eq_sheafify_sup_x_y`: on `k[x, y]` for a nontrivial ring `k`, the
  Zariski sheafification of the presheaf union `V(x) ⊔ V(y)` is not a closed subfunctor: after
  localizing at the origin neither `x` nor `y` becomes zero on `k[x, y] ⧸ ((x) ⊓ (y))`.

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

/-- `D(I)` is covered by the principal opens `D(f)`, `f ∈ I`: for a point `φ` of `D(I)`, the
sieve of arrows `B ⟶ C` along which `φ` lands in some `D(f)` is a Zariski covering sieve. -/
theorem sieveOfSection_iSup_openSubfunctor_mem_zariskiTopology {I : Ideal A}
    {B : CommAlgCat.{u} R} {φ : A ⟶ B} (hφ : φ.op ∈ (openSubfunctor A I).obj (op (op B))) :
    (⨆ f : I, openSubfunctor A (Ideal.span {(f : A)})).sieveOfSection
        (U := op (op B)) φ.op ∈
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
  set ψ₀ := e.universalPoint
  have hp (x : A) (hx : x ∈ Ideal.span {f, g}) :
      (principalLocalizationMap A x).op ∈ (openSubfunctor A (Ideal.span {f, g})).obj _ :=
    le_iff_forall_op_mem.1 (openSubfunctor_mono ((Ideal.span_singleton_le_iff_mem _).2 hx)) _ _
      ((mem_openSubfunctor_span_singleton_iff _).2
        (isUnit_principalLocalizationMap_comp_apply x (𝟙 _)))
  obtain ⟨α, hα⟩ := e.exists_universalPoint_comp_eq _ (hp f (Ideal.subset_span (by simp)))
  obtain ⟨β, hβ⟩ := e.exists_universalPoint_comp_eq _ (hp g (Ideal.subset_span (by simp)))
  have hαβ : α ≫ awayToAwayRight f g = β ≫ awayToAwayLeft g f :=
    e.ext_of_universalPoint_comp (by
    rw [← Category.assoc, hα, ← Category.assoc, hβ, principalLocalizationMap_awayToAwayRight,
      principalLocalizationMap_awayToAwayLeft])
  obtain ⟨γ, ⟨hγ, hγ'⟩, -⟩ :=
    existsUnique_comp_principalLocalizationMap_eq_of_isWeaklyRegular hfg α β hαβ
  -- `ψ₀ ≫ γ` and `𝟙 A` both glue the localization maps of `A`, so they agree.
  have hid : ψ₀ ≫ γ = 𝟙 A :=
    (existsUnique_comp_principalLocalizationMap_eq_of_isWeaklyRegular hfg
      (principalLocalizationMap A f) (principalLocalizationMap A g)
      (by rw [principalLocalizationMap_awayToAwayRight,
        principalLocalizationMap_awayToAwayLeft])).unique
      ⟨by rw [Category.assoc, hγ, hα], by rw [Category.assoc, hγ', hβ]⟩
      ⟨Category.id_comp _, Category.id_comp _⟩
  have hmem := e.universalPoint_comp_mem γ
  rw [hid, mem_openSubfunctor_iff, CommAlgCat.hom_id] at hmem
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
    have h2C : (2 : Polynomial ℤ) = Polynomial.C 2 := by simp
    rw [h2C, Polynomial.C_dvd_iff_dvd_coeff]
    intro h
    simpa using h 1
  exact span_two_X_ne_top <| eq_top_of_isRepresentable_openSubfunctor_pair
    (RingTheory.Sequence.isWeaklyRegular_pair_of_prime h2 h2X) h

end Representable

/-! ### `V(x) ⊔ V(y)` is not closed after Zariski sheafification -/

section Union

variable {k : Type u} [CommRing k] [Nontrivial k]

/-- On `k[x, y]` for a nontrivial ring `k`, the Zariski sheafification of the presheaf union
`V(x) ⊔ V(y)` is not a closed subfunctor. -/
theorem not_exists_closedSubfunctor_eq_sheafify_sup_x_y :
    let A := of k (MvPolynomial (Fin 2) k)
    ¬ ∃ K : Ideal A, closedSubfunctor A K =
      (closedSubfunctor A (Ideal.span {MvPolynomial.X 0}) ⊔
        closedSubfunctor A (Ideal.span {MvPolynomial.X 1})).sheafify (zariskiTopology k) := by
  -- If it were `V(K)`, then `K ≤ (x) ⊓ (y)`, so the quotient point
  -- `k[x, y] ⟶ B = k[x, y] ⧸ ((x) ⊓ (y))` would lie in it, and `x` or `y` would vanish on `B[1/g]`
  -- for some `g` whose value at the origin is not nilpotent, which is impossible.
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
  -- Some `g i` has a non-nilpotent value at the origin, as the `g i` generate the unit ideal.
  obtain ⟨i', hi⟩ : ∃ i, ¬ IsNilpotent (ε (g i)) := by
    by_contra! hall
    have h1 : (1 : A ⧸ I) ∈ (nilradical k).comap ε := (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact mem_nilradical.2 (hall i))) (hspan ▸ Submodule.mem_top)
    rw [Ideal.mem_comap, map_one, mem_nilradical] at h1
    exact not_isNilpotent_one h1
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (g i')
  have hεs : ¬ IsNilpotent (MvPolynomial.eval 0 s) := by rwa [← hs] at hi
  have hSi := hS i'
  rw [mem_sieveOfSection_op_iff, Subfunctor.max_obj, Set.mem_union,
    mem_closedSubfunctor_span_singleton_iff, mem_closedSubfunctor_span_singleton_iff,
    CommAlgCat.hom_comp, AlgHom.comp_apply, AlgHom.comp_apply] at hSi
  -- In either case some power of `s` times `x` (resp. `y`) lies in `(x) ⊓ (y)`.
  have key {i j : Fin 2} (hij : i ≠ j)
      (h : (principalLocalizationMap _ (g i')).hom ((quotientMk I).hom (MvPolynomial.X i)) = 0)
      (hj : ∀ {a : MvPolynomial (Fin 2) k}, a ∈ I → a ∈ Ideal.span {MvPolynomial.X j}) : False := by
    rw [quotientMk_apply, principalLocalizationMap_apply,
      IsLocalization.map_eq_zero_iff (Submonoid.powers (g i'))] at h
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := h
    dsimp only at hm
    rw [← hs, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hm
    -- `x_j ∣ sᵐ x_i` with `i ≠ j` gives `x_j ∣ sᵐ`, so `sᵐ` vanishes at `0`.
    have hdvd : MvPolynomial.X j ^ 1 ∣ MvPolynomial.X i ^ 1 * s ^ m := by
      rw [pow_one, pow_one, mul_comm]
      exact Ideal.mem_span_singleton.1 (hj hm)
    obtain ⟨t, ht⟩ := (MvPolynomial.X_pow_dvd_X_pow_mul_iff hij.symm).1 hdvd
    exact hεs ⟨m, by rw [← map_pow, ht, pow_one, map_mul, MvPolynomial.eval_X, Pi.zero_apply,
      zero_mul]⟩
  rcases hSi with h | h
  · exact key (i := 0) (j := 1) (by decide) h fun ha ↦ (Ideal.mem_inf.1 ha).2
  · exact key (i := 1) (j := 0) (by decide) h fun ha ↦ (Ideal.mem_inf.1 ha).1

end Union

end TauCeti.FunctorOfPoints
