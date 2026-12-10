/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri
public import TauCeti.AlgebraicGeometry.LineBundle.Ample

import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# The rational and real Néron–Severi spaces, the ample cone and the Picard number

For an abelian variety `A` over a field `K`, the Néron–Severi group `NS(A) = Pic(A) / Pic⁰(A)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri`) is written multiplicatively. This file
extends its scalars:

* `AbelianVariety.RationalNeronSeveri A` is the `ℚ`-vector space `ℚ ⊗_ℤ NS(A)`, and
  `AbelianVariety.RealNeronSeveri A` is the real vector space `ℝ ⊗_ℤ NS(A)`. The class maps
  `NeronSeveri.toRational` and `NeronSeveri.toReal` send `x` to `1 ⊗ x`. The kernel of
  `NeronSeveri.toRational` is the torsion subgroup (`NeronSeveri.toRational_eq_zero_iff`), so two
  line-bundle classes have the same rational class exactly when some positive power of their
  quotient lies in `Pic⁰(A)` (`NeronSeveri.toRational_mk_eq_toRational_mk_iff`).
* `NeronSeveri.ampleCone A` is the **ample cone**: the convex cone in `NS(A)_ℝ` spanned by the
  classes of ample line bundles, that is, the set of their positive real linear combinations
  (`NeronSeveri.mem_ampleCone_iff`).
* `NeronSeveri.realPullback f` is pullback `NS(B)_ℝ → NS(A)_ℝ` along a homomorphism
  `f : A ⟶ B`, contravariantly functorial. Since ampleness pulls back along affine morphisms, it
  maps the ample cone of `B` into that of `A` when `f` is affine, in particular when `f` is an
  isogeny (`AbelianVariety.IsIsogeny.realPullback_mem_ampleCone`).
* `AbelianVariety.picardNumber A` is the **geometric Picard number**
  `ρ(A) = dim_ℚ NS(A_{K^alg})_ℚ`, computed over the algebraic closure `AlgebraicClosure K`. It is a
  `Module.finrank`, so it is `0` when the space is infinite-dimensional; finite generation of the
  Néron–Severi group is a separate theorem, not part of the definition. An abelian variety of
  dimension zero has `NS(A) = 0` and `ρ(A) = 0` (`NeronSeveri.subsingleton_of_dim_eq_zero`,
  `AbelianVariety.picardNumber_eq_zero_of_dim_eq_zero`).

The geometric group `NS(A_{K^alg})` used by `ρ(A)` is different from `NS(A)` and from the Galois
invariants of `NS(A_{K^alg})`, so the rank of `NS(A)` is a different invariant from `ρ(A)`.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, §1.4, for the ample cone in the real
  Néron–Severi space.
* M. Lipnowski and J. Tsimerman, *How large is A_g(F_q)?*, §4.2, for the rational Néron–Severi
  space and the ample cone of an abelian variety.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- The **rational Néron–Severi space** `NS(A)_ℚ = ℚ ⊗_ℤ NS(A)` of an abelian variety `A`, a
`ℚ`-vector space. The multiplicative group `NS(A)` enters through `Additive`. -/
abbrev RationalNeronSeveri (A : AbelianVariety K) : Type (u + 1) :=
  ℚ ⊗[ℤ] Additive (NeronSeveri A)

/-- The **real Néron–Severi space** `NS(A)_ℝ = ℝ ⊗_ℤ NS(A)` of an abelian variety `A`, the real
vector space containing the ample cone. -/
abbrev RealNeronSeveri (A : AbelianVariety K) : Type (u + 1) :=
  ℝ ⊗[ℤ] Additive (NeronSeveri A)

namespace NeronSeveri

open GroupScheme

/-- For a division ring `R` of characteristic zero, two line-bundle classes have the same image
in `R ⊗_ℤ NS(A)` exactly when some positive power of their quotient lies in `Pic⁰(A)`. -/
private theorem one_tmul_mk_eq_one_tmul_mk_iff {A : AbelianVariety K} {R : Type*} [DivisionRing R]
    [CharZero R] {c d : LineBundleClass A.toScheme} :
    (1 : R) ⊗ₜ[ℤ] (Additive.ofMul (MumfordQuotient.mk c) : Additive (NeronSeveri A)) =
        (1 : R) ⊗ₜ[ℤ] Additive.ofMul (MumfordQuotient.mk d) ↔
      ∃ n : ℕ, 0 < n ∧ (c / d) ^ n ∈ A.picZero := by
  rw [← sub_eq_zero, ← TensorProduct.tmul_sub, ← ofMul_div, ← map_div,
    one_tmul_eq_zero_iff_isOfFinAddOrder, isOfFinAddOrder_ofMul_iff, isOfFinOrder_iff_pow_eq_one]
  simp_rw [← map_pow, MumfordQuotient.mk_eq_one_iff]

section Rational

variable (A : AbelianVariety K)

/-- The class map `NS(A) → NS(A)_ℚ`, `x ↦ 1 ⊗ x`. -/
noncomputable def toRational : Additive (NeronSeveri A) →+ RationalNeronSeveri A :=
  (TensorProduct.mk ℤ ℚ (Additive (NeronSeveri A)) 1).toAddMonoidHom

/-- The rational class of `x` is `1 ⊗ x`. -/
theorem toRational_apply (x : Additive (NeronSeveri A)) : toRational A x = (1 : ℚ) ⊗ₜ x :=
  (rfl)

variable {A}

/-- **The kernel of `NS(A) → NS(A)_ℚ` is the torsion subgroup.** -/
theorem toRational_eq_zero_iff {x : Additive (NeronSeveri A)} :
    toRational A x = 0 ↔ IsOfFinAddOrder x := by
  rw [toRational_apply]
  exact one_tmul_eq_zero_iff_isOfFinAddOrder

/-- Two line-bundle classes on `A` have the same image in `NS(A)_ℚ` exactly when some positive
power of their quotient lies in `Pic⁰(A)`. -/
theorem toRational_mk_eq_toRational_mk_iff {c d : LineBundleClass A.toScheme} :
    toRational A (.ofMul (MumfordQuotient.mk c)) = toRational A (.ofMul (MumfordQuotient.mk d)) ↔
      ∃ n : ℕ, 0 < n ∧ (c / d) ^ n ∈ A.picZero := by
  rw [toRational_apply, toRational_apply]
  exact one_tmul_mk_eq_one_tmul_mk_iff

end Rational

section Real

variable (A : AbelianVariety K)

/-- The class map `NS(A) → NS(A)_ℝ`, `x ↦ 1 ⊗ x`. -/
noncomputable def toReal : Additive (NeronSeveri A) →+ RealNeronSeveri A :=
  (TensorProduct.mk ℤ ℝ (Additive (NeronSeveri A)) 1).toAddMonoidHom

/-- The real class of `x` is `1 ⊗ x`. -/
theorem toReal_apply (x : Additive (NeronSeveri A)) : toReal A x = (1 : ℝ) ⊗ₜ x :=
  (rfl)

variable {A} in
/-- **The kernel of `NS(A) → NS(A)_ℝ` is the torsion subgroup.** -/
theorem toReal_eq_zero_iff {x : Additive (NeronSeveri A)} :
    toReal A x = 0 ↔ IsOfFinAddOrder x := by
  rw [toReal_apply]
  exact one_tmul_eq_zero_iff_isOfFinAddOrder

variable {A} in
/-- Two line-bundle classes on `A` have the same image in `NS(A)_ℝ` exactly when some positive
power of their quotient lies in `Pic⁰(A)`. -/
theorem toReal_mk_eq_toReal_mk_iff {c d : LineBundleClass A.toScheme} :
    toReal A (.ofMul (MumfordQuotient.mk c)) = toReal A (.ofMul (MumfordQuotient.mk d)) ↔
      ∃ n : ℕ, 0 < n ∧ (c / d) ^ n ∈ A.picZero := by
  rw [toReal_apply, toReal_apply]
  exact one_tmul_mk_eq_one_tmul_mk_iff

/-- The **ample cone** of `A`: the convex cone in `NS(A)_ℝ` spanned by the classes of ample line
bundles on `A`. Its elements are the positive real linear combinations of ample classes
(`NeronSeveri.mem_ampleCone_iff`). -/
noncomputable def ampleCone : ConvexCone ℝ (RealNeronSeveri A) :=
  ConvexCone.hull ℝ
    {v | ∃ c : LineBundleClass A.toScheme, c.IsAmple ∧ toReal A (.ofMul (MumfordQuotient.mk c)) = v}

variable {A}

/-- The class of an ample line bundle lies in the ample cone. -/
theorem toReal_mem_ampleCone {c : LineBundleClass A.toScheme} (hc : c.IsAmple) :
    toReal A (.ofMul (MumfordQuotient.mk c)) ∈ ampleCone A :=
  ConvexCone.subset_hull ⟨c, hc, rfl⟩

/-- **Universal property of the ample cone.** The ample cone is contained in a convex cone `C` of
`NS(A)_ℝ` exactly when `C` contains the class of every ample line bundle. -/
theorem ampleCone_le_iff {C : ConvexCone ℝ (RealNeronSeveri A)} :
    ampleCone A ≤ C ↔ ∀ c : LineBundleClass A.toScheme, c.IsAmple →
      toReal A (.ofMul (MumfordQuotient.mk c)) ∈ C := by
  rw [ampleCone, ConvexCone.hull_le_iff]
  constructor
  · exact fun h c hc ↦ h ⟨c, hc, rfl⟩
  · rintro h _ ⟨c, hc, rfl⟩
    exact h c hc

/-- **The ample cone consists of the positive real combinations of ample classes.** An element of
`NS(A)_ℝ` lies in the ample cone exactly when it is `∑ w(c) [c]` for a nonzero finitely supported
weight `w ≥ 0` on line-bundle classes, supported on ample classes. -/
theorem mem_ampleCone_iff {v : RealNeronSeveri A} :
    v ∈ ampleCone A ↔ ∃ w : LineBundleClass A.toScheme →₀ ℝ, w ≠ 0 ∧ 0 ≤ w ∧
      (∀ c ∈ w.support, c.IsAmple) ∧
      v = w.sum fun c r ↦ r • toReal A (.ofMul (MumfordQuotient.mk c)) := by
  classical
  set g : LineBundleClass A.toScheme → RealNeronSeveri A :=
    fun c ↦ toReal A (.ofMul (MumfordQuotient.mk c))
  constructor
  · -- The positive combinations form a convex cone containing every ample class.
    let C : ConvexCone ℝ (RealNeronSeveri A) :=
      { carrier := {v | ∃ w : LineBundleClass A.toScheme →₀ ℝ, w ≠ 0 ∧ 0 ≤ w ∧
          (∀ c ∈ w.support, c.IsAmple) ∧ v = w.sum fun c r ↦ r • g c}
        smul_mem' := by
          rintro r hr _ ⟨w, hw0, hwpos, hwamp, rfl⟩
          refine ⟨r • w, smul_ne_zero hr.ne' hw0, smul_nonneg hr.le hwpos, ?_, ?_⟩
          · intro c hc
            exact hwamp c (Finsupp.support_smul hc)
          · rw [Finsupp.sum_smul_index' (h := fun c r ↦ r • g c) fun _ ↦ zero_smul ℝ _,
              Finsupp.smul_sum]
            exact Finsupp.sum_congr fun c _ ↦ (mul_smul r (w c) (g c)).symm
        add_mem' := by
          rintro _ ⟨w, hw0, hwpos, hwamp, rfl⟩ _ ⟨w', -, hwpos', hwamp', rfl⟩
          refine ⟨w + w', ?_, add_nonneg hwpos hwpos', ?_, ?_⟩
          · obtain ⟨c, hc⟩ := Finsupp.ne_iff.mp hw0
            refine Finsupp.ne_iff.mpr ⟨c, (add_pos_of_pos_of_nonneg ?_ (hwpos' c)).ne'⟩
            exact (hwpos c).lt_of_ne' hc
          · intro c hc
            rcases Finset.mem_union.mp (Finsupp.support_add hc) with hc | hc
            exacts [hwamp c hc, hwamp' c hc]
          · exact (Finsupp.sum_add_index' (h := fun c r ↦ r • g c) (fun _ ↦ zero_smul ℝ _)
              fun _ _ _ ↦ add_smul _ _ _).symm }
    refine fun hv ↦ (ConvexCone.hull_min (C := C) ?_) hv
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨Finsupp.single c 1, by simp, by simp, fun d hd ↦ ?_, by simp [g]⟩
    rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hd)]
  · rintro ⟨w, hw0, hwpos, hwamp, rfl⟩
    refine Finset.sum_induction_nonempty _ (· ∈ ampleCone A) (fun _ _ ↦ add_mem)
      (Finsupp.support_nonempty_iff.mpr hw0) fun c hc ↦ ?_
    exact (ampleCone A).smul_mem ((hwpos c).lt_of_ne' (Finsupp.mem_support_iff.mp hc))
      (toReal_mem_ampleCone (hwamp c hc))

/-- Pullback `NS(B)_ℝ → NS(A)_ℝ` along a homomorphism `f : A ⟶ B` of abelian varieties: the real
extension of pullback of line-bundle classes. -/
noncomputable def realPullback {A B : AbelianVariety K} (f : A ⟶ B) :
    RealNeronSeveri B →ₗ[ℝ] RealNeronSeveri A :=
  LinearMap.baseChange ℝ (MumfordQuotient.pullback (Hom.toOverHom f)).toAdditive.toIntLinearMap

/-- Pullback on `NS(A)_ℝ` is induced by pullback of line-bundle classes. -/
@[simp]
theorem realPullback_toReal {A B : AbelianVariety K} (f : A ⟶ B) (x : NeronSeveri B) :
    realPullback f (toReal B (.ofMul x)) =
      toReal A (.ofMul (MumfordQuotient.pullback (Hom.toOverHom f) x)) := by
  simp [realPullback, toReal_apply]

/-- Pullback along the identity is the identity of `NS(A)_ℝ`. -/
@[simp]
theorem realPullback_id : realPullback (𝟙 A) = LinearMap.id := by
  -- `MumfordQuotient.pullback` carries an `IsMonHom` instance depending on the morphism, so the
  -- morphism is rewritten through a generalized statement rather than by `rw` in place.
  have key (φ : A.toOver ⟶ A.toOver) [IsMonHom φ] (hφ : φ = 𝟙 _) :
      MumfordQuotient.pullback φ = MonoidHom.id _ := by
    subst hφ
    exact MumfordQuotient.pullback_id
  rw [realPullback, key _ (Hom.toOverHom_id A), MonoidHom.toAdditive_id]
  -- `AddMonoidHom.toIntLinearMap` sends the identity to the identity by definition.
  exact LinearMap.baseChange_id

/-- Pullback on `NS(-)_ℝ` is contravariantly functorial. -/
theorem realPullback_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    realPullback (f ≫ g) = realPullback f ∘ₗ realPullback g := by
  -- As in `realPullback_id`, the morphism is rewritten through a generalized statement.
  have key (φ : A.toOver ⟶ C.toOver) [IsMonHom φ] (hφ : φ = Hom.toOverHom f ≫ Hom.toOverHom g) :
      MumfordQuotient.pullback φ =
        (MumfordQuotient.pullback (Hom.toOverHom f)).comp
          (MumfordQuotient.pullback (Hom.toOverHom g)) := by
    subst hφ
    exact MumfordQuotient.pullback_comp _ _
  rw [realPullback, realPullback, realPullback, key _ (Hom.toOverHom_comp f g),
    ← LinearMap.baseChange_comp]
  -- `MonoidHom.toAdditive` and `AddMonoidHom.toIntLinearMap` commute with composition by
  -- definition; Mathlib states no lemma for either.
  rfl

/-- **Pullback along an affine homomorphism preserves the ample cone.** If the underlying morphism
of `f : A ⟶ B` is affine, then pullback maps the ample cone of `B` into the ample cone of `A`. -/
theorem realPullback_mem_ampleCone {A B : AbelianVariety K} (f : A ⟶ B)
    [IsAffineHom (Hom.toSchemeHom f)] {v : RealNeronSeveri B} (hv : v ∈ ampleCone B) :
    realPullback f v ∈ ampleCone A := by
  suffices ampleCone B ≤ (ampleCone A).comap (realPullback f) from this hv
  refine ampleCone_le_iff.mpr fun c hc ↦ ?_
  rw [ConvexCone.mem_comap, realPullback_toReal, MumfordQuotient.pullback_mk]
  exact toReal_mem_ampleCone (hc.pullback (Hom.toSchemeHom f))

end Real

section DimensionZero

variable {A : AbelianVariety K}

/-- If the underlying space of `A` has at most one point, every line bundle on `A` is trivial, so
`NS(A) = 0`. -/
instance subsingleton_of_subsingleton [Subsingleton A.toScheme] : Subsingleton (NeronSeveri A) :=
  MumfordQuotient.mk_surjective.subsingleton

/-- **An abelian variety of dimension zero has `NS(A) = 0`.** -/
theorem subsingleton_of_dim_eq_zero (h : A.dim = 0) : Subsingleton (NeronSeveri A) :=
  have := (topologicalKrullDim_eq_zero_iff_subsingleton (X := A.toScheme)).mp h
  subsingleton_of_subsingleton

end DimensionZero

end NeronSeveri

open NeronSeveri in
/-- **Pullback along an isogeny preserves the ample cone**, since an isogeny is finite. -/
theorem IsIsogeny.realPullback_mem_ampleCone {A B : AbelianVariety K} {f : A ⟶ B}
    (hf : IsIsogeny f) {v : RealNeronSeveri B} (hv : v ∈ ampleCone B) :
    realPullback f v ∈ ampleCone A :=
  have := hf.isFinite
  NeronSeveri.realPullback_mem_ampleCone f hv

/-- The **geometric Picard number** `ρ(A) = dim_ℚ NS(A_{K^alg})_ℚ` of an abelian variety `A` over
`K`, computed over the algebraic closure `K^alg = AlgebraicClosure K`. It is a `Module.finrank`,
hence `0` if the space is infinite-dimensional; that `NS(A_{K^alg})` is finitely generated is a
theorem, not part of this definition. -/
noncomputable def picardNumber (A : AbelianVariety K) : ℕ :=
  Module.finrank ℚ (RationalNeronSeveri (A.baseChange (AlgebraicClosure K)))

/-- The Picard number is the `ℚ`-dimension of `NS(A_{K^alg})_ℚ` for `K^alg = AlgebraicClosure K`. -/
theorem picardNumber_def (A : AbelianVariety K) :
    picardNumber A = Module.finrank ℚ (RationalNeronSeveri (A.baseChange (AlgebraicClosure K))) :=
  (rfl)

/-- **An abelian variety of dimension zero has Picard number zero.** -/
theorem picardNumber_eq_zero_of_dim_eq_zero {A : AbelianVariety K} (h : A.dim = 0) :
    picardNumber A = 0 := by
  -- The structure morphism `A ⟶ Spec K` is an isomorphism, hence so is its base change
  -- `A_{K^alg} ⟶ Spec K^alg`; so `A_{K^alg}` has a single point and `NS(A_{K^alg}) = 0`.
  have := (isIso_toOver_hom_iff A).mpr h
  have : IsIso (A.baseChange (AlgebraicClosure K)).toOver.hom := by
    rw [baseChange_toOver]
    exact inferInstanceAs (IsIso (Limits.pullback.snd A.toOver.hom _))
  have : Subsingleton (A.baseChange (AlgebraicClosure K)).toScheme :=
    (A.baseChange (AlgebraicClosure K)).toOver.hom.isOpenEmbedding.injective.subsingleton
  rw [picardNumber_def, Module.finrank_zero_of_subsingleton]

end TauCeti.AlgebraicGeometry.AbelianVariety
