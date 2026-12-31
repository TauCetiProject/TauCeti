/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Isogenous
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Complement
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility
import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The decomposition of an abelian variety into simple factors

Every abelian variety `A` over a field `K` is isogenous over `K` to a product
`A₁^{n₁} × ⋯ × A_r^{n_r}` of powers of pairwise non-isogenous simple abelian varieties
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isIsogenous_piObj_piObj_const`), and the isogeny
classes of the `A_i` and the multiplicities `n_i` are uniquely determined by `A`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_equiv_of_isIsogenous_piObj_piObj_const`). The
field `K` is arbitrary, in particular it need not be perfect.

Existence follows from Poincaré's reducibility theorem by induction on the dimension. For
uniqueness, let `B` be simple. By the reducibility theorem a nonzero homomorphism between simple
abelian varieties is an isogeny (`TauCeti.AlgebraicGeometry.AbelianVariety.IsSimple.isIsogeny`). So
if `A` is isogenous to a finite product `∏ S_i` of simple abelian varieties, then `Hom(B, A)` is a
free `ℤ`-module of rank `m · rank End(B)`, where `m` is the number of the `S_i` isogenous to `B`
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsSimple.finrank_hom_piObj`), and `m` depends only on `A`
and `B`.

The simple isogeny factors of a product of simple abelian varieties are, up to isogeny, the
factors of the product
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsSimple.isIsogenyFactor_piObj_iff`). The abelian
subvarieties of a product `S × T` of two simple abelian varieties that are not isogenous are `0`,
`S × 0`, `0 × T` and `S × T`
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsSimple.subvariety_prod_cases`).

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §10, Proposition 10.1 and the discussion
  after it.
* D. Mumford, *Abelian Varieties*, §19, Theorem 1 and its corollaries.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-! ### Homomorphisms between simple abelian varieties -/

/-- **A nonzero homomorphism between simple abelian varieties is an isogeny.** The zero
homomorphism is written `1`. No assumption is made on the dimensions. -/
theorem IsSimple.isIsogeny (hA : IsSimple A) (hB : IsSimple B) {f : A ⟶ B} (hf : f ≠ 1) :
    IsIsogeny f := by
  have := hB.surjective_of_ne_one hf
  obtain ⟨s, n, hn, hs⟩ := exists_comp_eq_mulBy_of_surjective f
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact mulBy_ne_one hB.dim_ne_zero hn (hs.symm.trans (Hom.one_comp f))
  exact (hB.isIsogeny_iff_ne_one (hA.dim_le_of_ne_one hs1)).mpr hf

/-- Every homomorphism between simple abelian varieties that are not isogenous is zero. The zero
homomorphism is written `1`. -/
theorem IsSimple.eq_one_of_not_isIsogenous (hA : IsSimple A) (hB : IsSimple B)
    (h : ¬ IsIsogenous A B) (f : A ⟶ B) : f = 1 :=
  not_not.mp fun hf ↦ h (hA.isIsogeny hB hf).isIsogenous

/-- If every homomorphism `A ⟶ B` is zero, then so is every homomorphism `B ⟶ A`. -/
private theorem eq_one_of_forall_eq_one (h : ∀ f : A ⟶ B, f = 1) (g : B ⟶ A) : g = 1 := by
  -- The image `I` of `g` has a retraction `r : A ⟶ I` and a section `s : I ⟶ B` up to isogeny.
  obtain ⟨r, n, hn, hr⟩ := exists_comp_eq_mulBy_of_isFinite (imageι g) inferInstance
  obtain ⟨s, m, hm, hs⟩ := exists_comp_eq_mulBy_of_surjective (toImage g)
  have hI : (image g).dim = 0 := by
    by_contra hI
    refine mulBy_ne_one hI (mul_ne_zero hm hn) ?_
    rw [mulBy_mul, ← hr, ← hs, Category.assoc, ← Category.assoc r, h (r ≫ s), Hom.one_comp,
      Hom.comp_one]
  have hι : imageι g = 1 := ((isZero_iff_dim_eq_zero _).mpr hI).eq_of_src _ _
  exact (toImage_imageι g).symm.trans (by rw [hι, Hom.comp_one])

/-- There is no nonzero homomorphism `A ⟶ B` exactly when there is none `B ⟶ A`. -/
theorem forall_eq_one_comm : (∀ f : A ⟶ B, f = 1) ↔ ∀ g : B ⟶ A, g = 1 :=
  ⟨eq_one_of_forall_eq_one, eq_one_of_forall_eq_one⟩

/-! ### Ranks of homomorphism groups -/

/-- Composition with an isogeny `B ⟶ B'` does not decrease the rank of `Hom(A, B)`. -/
private theorem finrank_hom_le_of_isIsogeny (A : AbelianVariety K) {B B' : AbelianVariety K}
    {f : B ⟶ B'} (hf : IsIsogeny f) :
    Module.finrank ℤ (Additive (A ⟶ B)) ≤ Module.finrank ℤ (Additive (A ⟶ B')) := by
  obtain ⟨g, hg, -⟩ := hf.exists_comp_eq_mulBy_deg
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (MonoidHom.toAdditive (Hom.rightComp A f)).toIntLinearMap) fun x y hxy ↦ ?_
  have h : x.toMul ≫ f = y.toMul ≫ f := by simpa using hxy
  have h' := congrArg (· ≫ g) h
  simp only [Category.assoc, hg, mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id] at h'
  exact Additive.toMul.injective
    (_root_.zpow_left_injective (Int.natCast_ne_zero.mpr (deg_pos hf).ne') h')

/-- Composition with an isogeny `A' ⟶ A` does not decrease the rank of `Hom(A, B)`. -/
private theorem finrank_hom_le_of_isIsogeny' (B : AbelianVariety K) {A A' : AbelianVariety K}
    {f : A' ⟶ A} (hf : IsIsogeny f) :
    Module.finrank ℤ (Additive (A ⟶ B)) ≤ Module.finrank ℤ (Additive (A' ⟶ B)) := by
  obtain ⟨g, -, hg⟩ := hf.exists_comp_eq_mulBy_deg
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (MonoidHom.toAdditive (Hom.leftComp B f)).toIntLinearMap) fun x y hxy ↦ ?_
  have h : f ≫ x.toMul = f ≫ y.toMul := by simpa using hxy
  have h' := congrArg (g ≫ ·) h
  rw [reassoc_of% hg, reassoc_of% hg, mulBy_comp, mulBy_comp] at h'
  simp only [mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id] at h'
  exact Additive.toMul.injective
    (_root_.zpow_left_injective (Int.natCast_ne_zero.mpr (deg_pos hf).ne') h')

/-- The rank of `Hom(A, B)` depends only on the isogeny classes of `A` and `B`. -/
theorem IsIsogenous.finrank_hom_eq {A' B' : AbelianVariety K} (hA : IsIsogenous A A')
    (hB : IsIsogenous B B') :
    Module.finrank ℤ (Additive (A ⟶ B)) = Module.finrank ℤ (Additive (A' ⟶ B')) := by
  obtain ⟨_, hf⟩ := isIsogenous_def.mp hA
  obtain ⟨_, hf'⟩ := isIsogenous_def.mp hA.symm
  obtain ⟨_, hg⟩ := isIsogenous_def.mp hB
  obtain ⟨_, hg'⟩ := isIsogenous_def.mp hB.symm
  exact ((finrank_hom_le_of_isIsogeny A hg).trans (finrank_hom_le_of_isIsogeny' B' hf')).antisymm
    ((finrank_hom_le_of_isIsogeny A' hg').trans (finrank_hom_le_of_isIsogeny' B hf))

/-- The rank of the group of homomorphisms into a finite product is the sum of the ranks. -/
theorem finrank_hom_piObj (A : AbelianVariety K) {J : Type*} [Fintype J]
    (S : J → AbelianVariety K) :
    Module.finrank ℤ (Additive (A ⟶ ∏ᶜ S)) =
      ∑ j, Module.finrank ℤ (Additive (A ⟶ S j)) := by
  let e : Additive (A ⟶ ∏ᶜ S) ≃+ ∀ j, Additive (A ⟶ S j) :=
    { toFun f j := .ofMul (f.toMul ≫ Pi.π S j)
      invFun g := .ofMul (Pi.lift fun j ↦ (g j).toMul)
      left_inv f := Additive.toMul.injective (Pi.hom_ext _ _ fun j ↦ by simp)
      right_inv g := funext fun j ↦ Additive.toMul.injective (by simp)
      map_add' f g := funext fun j ↦ Additive.toMul.injective (by simp) }
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_pi_fintype]

/-- The endomorphism ring of a simple abelian variety has positive rank. -/
private theorem IsSimple.finrank_hom_self_pos (hB : IsSimple B) :
    0 < Module.finrank ℤ (Additive (B ⟶ B)) := by
  have : Nontrivial (Additive (B ⟶ B)) := by
    refine ⟨.ofMul (𝟙 B), 0, fun h ↦ mulBy_ne_one hB.dim_ne_zero one_ne_zero ?_⟩
    rw [mulBy_eq_zpow, zpow_one]
    exact congrArg Additive.toMul h
  exact Module.finrank_pos

/-- **Multiplicities as ranks.** For a simple abelian variety `B` and a finite family `S` of simple
abelian varieties, `Hom(B, ∏ S_j)` has rank `m · rank End(B)`, where `m` is the number of the `S_j`
isogenous to `B`. -/
theorem IsSimple.finrank_hom_piObj (hB : IsSimple B) {J : Type*} [Finite J]
    {S : J → AbelianVariety K} (hS : ∀ j, IsSimple (S j)) :
    Module.finrank ℤ (Additive (B ⟶ ∏ᶜ S)) =
      Nat.card {j // IsIsogenous B (S j)} * Module.finrank ℤ (Additive (B ⟶ B)) := by
  classical
  have := Fintype.ofFinite J
  have h (j : J) : Module.finrank ℤ (Additive (B ⟶ S j)) =
      if IsIsogenous B (S j) then Module.finrank ℤ (Additive (B ⟶ B)) else 0 := by
    split_ifs with hj
    · exact ((IsIsogenous.refl B).finrank_hom_eq hj).symm
    · have : Subsingleton (Additive (B ⟶ S j)) := ⟨fun x y ↦ Additive.toMul.injective
        ((hB.eq_one_of_not_isIsogenous (hS j) hj _).trans
          (hB.eq_one_of_not_isIsogenous (hS j) hj _).symm)⟩
      exact Module.finrank_zero_of_subsingleton
  simp only [AbelianVariety.finrank_hom_piObj, h]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-! ### Existence -/

/-- An abelian variety of nonzero dimension that is not simple is isogenous to a product of two
abelian varieties of nonzero dimension. -/
theorem exists_isIsogenous_prod_of_not_isSimple (hA : A.dim ≠ 0) (h : ¬ IsSimple A) :
    ∃ B C : AbelianVariety K, B.dim ≠ 0 ∧ C.dim ≠ 0 ∧ IsIsogenous (B.prod C) A := by
  obtain ⟨B, i, hi, hB, hiso⟩ : ∃ (B : AbelianVariety K) (i : B ⟶ A),
      IsClosedImmersion (Hom.toSchemeHom i) ∧ B.dim ≠ 0 ∧ ¬ IsIso i := by
    by_contra! H
    exact h ⟨hA, fun {B} i hi ↦ or_iff_not_imp_left.mpr (H B i hi)⟩
  obtain ⟨C, j, -, hφ⟩ := exists_isClosedImmersion_isIsogeny_prod i inferInstance
  refine ⟨B, C, hB, fun hC ↦ ?_, hφ.isIsogenous⟩
  have hdim := hφ.dim_eq
  rw [dim_prod, hC, add_zero] at hdim
  exact (dim_lt_of_isClosedImmersion_of_not_isIso i hiso).ne hdim

/-- The product of the products of two finite families is the product of the joint family. -/
private noncomputable def piObjSumIso {I J : Type} [Finite I] [Finite J]
    (S : I → AbelianVariety K) (T : J → AbelianVariety K) :
    (∏ᶜ S).prod (∏ᶜ T) ≅ ∏ᶜ Sum.elim S T :=
  (Fan.combPairIsLimit (limit.isLimit _) (limit.isLimit _)
    (prod.binaryFanIsLimit (∏ᶜ S) (∏ᶜ T))).conePointUniqueUpToIso (limit.isLimit _)

/-- The decomposition into simple factors, with factors indexed by some finite type. -/
private theorem exists_finite_isIsogenous_piObj (A : AbelianVariety K) :
    ∃ (J : Type) (_ : Finite J) (S : J → AbelianVariety K),
      (∀ j, IsSimple (S j)) ∧ IsIsogenous A (∏ᶜ S) := by
  induction hd : Module.finrank K A.TangentSpace using Nat.strong_induction_on generalizing A with
  | _ d ih =>
  by_cases hA : A.dim = 0
  · -- Both `A` and the empty product are zero-dimensional.
    refine ⟨Empty, inferInstance, Empty.elim, nofun, isIsogenous_of_iso ?_⟩
    exact ((isZero_iff_dim_eq_zero A).mpr hA).iso
      ((isZero_iff_dim_eq_zero _).mpr (by simp [dim_piObj]))
  by_cases hs : IsSimple A
  · exact ⟨Unit, inferInstance, fun _ ↦ A, fun _ ↦ hs,
      isIsogenous_of_iso (productUniqueIso fun _ : Unit ↦ A).symm⟩
  obtain ⟨B, C, hB, hC, h⟩ := exists_isIsogenous_prod_of_not_isSimple hA hs
  have hdim := h.dim_eq
  rw [dim_prod, ← finrank_tangentSpace_eq_dim B, ← finrank_tangentSpace_eq_dim C,
    ← finrank_tangentSpace_eq_dim A] at hdim
  rw [← finrank_tangentSpace_eq_dim] at hB hC
  norm_cast at hdim hB hC
  obtain ⟨I, _, S, hS, hBS⟩ := ih _ (by lia) B rfl
  obtain ⟨J, _, T, hT, hCT⟩ := ih _ (by lia) C rfl
  exact ⟨I ⊕ J, inferInstance, Sum.elim S T, Sum.rec hS hT,
    (h.symm.trans (hBS.prod hCT)).trans (isIsogenous_of_iso (piObjSumIso S T))⟩

/-- Every abelian variety over a field is isogenous to a finite product of simple abelian
varieties. The product is empty exactly when the abelian variety is zero-dimensional. -/
theorem exists_isIsogenous_piObj (A : AbelianVariety K) :
    ∃ (n : ℕ) (S : Fin n → AbelianVariety K), (∀ j, IsSimple (S j)) ∧ IsIsogenous A (∏ᶜ S) := by
  obtain ⟨J, _, S, hS, h⟩ := exists_finite_isIsogenous_piObj A
  let e := Finite.equivFin J
  exact ⟨Nat.card J, S ∘ e.symm, fun j ↦ hS _, h.trans
    (isIsogenous_of_iso (Pi.whiskerEquiv e fun j ↦ eqToIso (by simp)))⟩

/-- **The decomposition of an abelian variety up to isogeny.** Every abelian variety over a field
is isogenous to a product `S₁^{n₁} × ⋯ × S_r^{n_r}` of positive powers of pairwise non-isogenous
simple abelian varieties. The case `r = 0` is that of dimension zero. For uniqueness see
`exists_equiv_of_isIsogenous_piObj_piObj_const`. -/
theorem exists_isIsogenous_piObj_piObj_const (A : AbelianVariety K) :
    ∃ (r : ℕ) (S : Fin r → AbelianVariety K) (n : Fin r → ℕ), (∀ i, IsSimple (S i)) ∧
      (Pairwise fun i j ↦ ¬ IsIsogenous (S i) (S j)) ∧ (∀ i, 0 < n i) ∧
        IsIsogenous A (∏ᶜ fun i ↦ ∏ᶜ fun _ : Fin (n i) ↦ S i) := by
  obtain ⟨m, S, hS, h⟩ := exists_isIsogenous_piObj A
  -- Group the factors by their isogeny class `q j`, and choose one factor `S (out c)` in each.
  let s : Setoid (Fin m) :=
    ⟨fun i j ↦ IsIsogenous (S i) (S j), equivalence_isIsogenous.comap S⟩
  let q : Fin m → Quotient s := Quotient.mk s
  let e := Finite.equivFin (Quotient s)
  let n (i : Fin (Nat.card (Quotient s))) : ℕ := Nat.card {j // q j = e.symm i}
  let σ : (Σ i, Fin (n i)) ≃ Fin m :=
    ((Equiv.sigmaCongrRight fun i ↦ (Finite.equivFin {j // q j = e.symm i}).symm).trans
      (Equiv.sigmaCongrLeft (β := fun c ↦ {j // q j = c}) e.symm)).trans (Equiv.sigmaFiberEquiv q)
  have hσ (p : Σ i, Fin (n i)) : q (σ p) = e.symm p.1 :=
    ((Finite.equivFin {j // q j = e.symm p.1}).symm p.2).property
  refine ⟨_, fun i ↦ S (e.symm i).out, n, fun i ↦ hS _, fun i j hij hS ↦ hij ?_, fun i ↦ ?_, ?_⟩
  · exact e.symm.injective (Quotient.out_equiv_out.mp hS)
  · have : Nonempty {j // q j = e.symm i} := ⟨⟨_, Quotient.out_eq _⟩⟩
    exact Nat.card_pos
  · refine (h.trans (isIsogenous_of_iso (Pi.whiskerEquiv σ fun p ↦ Iso.refl _).symm)).trans
      ((IsIsogenous.piObj fun p ↦ ?_).trans (isIsogenous_of_iso
        (piPiIso (fun i ↦ Fin (n i)) fun i _ ↦ S (e.symm i).out).symm))
    exact Quotient.exact ((hσ p).trans (Quotient.out_eq _).symm)

/-! ### Uniqueness -/

section Uniqueness

variable {I J : Type*} [Finite I] [Finite J] {S : I → AbelianVariety K} {T : J → AbelianVariety K}

/-- If two finite products of simple abelian varieties are isogenous, then every simple abelian
variety is isogenous to equally many factors of each. -/
theorem IsIsogenous.natCard_isIsogenous_eq (h : IsIsogenous (∏ᶜ S) (∏ᶜ T))
    (hS : ∀ i, IsSimple (S i)) (hT : ∀ j, IsSimple (T j)) (hB : IsSimple B) :
    Nat.card {i // IsIsogenous B (S i)} = Nat.card {j // IsIsogenous B (T j)} := by
  have hrank := (IsIsogenous.refl B).finrank_hom_eq h
  rw [hB.finrank_hom_piObj hS, hB.finrank_hom_piObj hT] at hrank
  exact Nat.eq_of_mul_eq_mul_right hB.finrank_hom_self_pos hrank

/-- **Uniqueness of the simple factors.** Two finite products of simple abelian varieties are
isogenous exactly when their factors can be matched so that corresponding factors are
isogenous. -/
theorem isIsogenous_piObj_iff (hS : ∀ i, IsSimple (S i)) (hT : ∀ j, IsSimple (T j)) :
    IsIsogenous (∏ᶜ S) (∏ᶜ T) ↔ ∃ e : I ≃ J, ∀ i, IsIsogenous (S i) (T (e i)) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ (IsIsogenous.piObj he).trans
    (isIsogenous_of_iso (Pi.whiskerEquiv e fun i ↦ Iso.refl _))⟩
  let s : Setoid (AbelianVariety K) := ⟨IsIsogenous, equivalence_isIsogenous⟩
  -- The fibres of the two maps to isogeny classes have the same cardinality.
  have hcard (c : Quotient s) :
      Nat.card {i // Quotient.mk s (S i) = c} = Nat.card {j // Quotient.mk s (T j) = c} := by
    obtain ⟨B, rfl⟩ := Quotient.exists_rep c
    have hq (X : AbelianVariety K) : Quotient.mk s X = Quotient.mk s B ↔ IsIsogenous B X :=
      Quotient.eq.trans isIsogenous_comm
    simp only [hq]
    by_cases hB : IsSimple B
    · exact h.natCard_isIsogenous_eq hS hT hB
    · have : IsEmpty {i // IsIsogenous B (S i)} := ⟨fun i ↦ hB (i.property.isSimple_iff.mpr (hS _))⟩
      have : IsEmpty {j // IsIsogenous B (T j)} := ⟨fun j ↦ hB (j.property.isSimple_iff.mpr (hT _))⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  let e := Equiv.ofFiberEquiv fun c ↦ (Finite.card_eq.mp (hcard c)).some
  have he (i : I) : Quotient.mk s (T (e i)) = Quotient.mk s (S i) :=
    Equiv.ofFiberEquiv_map (f := fun i ↦ Quotient.mk s (S i)) (g := fun j ↦ Quotient.mk s (T j)) _ i
  exact ⟨e, fun i ↦ Quotient.exact (he i).symm⟩

/-- **Uniqueness of the decomposition up to isogeny.** Suppose that `S₁^{n₁} × ⋯ × S_r^{n_r}` and
`T₁^{m₁} × ⋯ × T_s^{m_s}` are isogenous, where the exponents are positive, the `S_i` are simple and
pairwise non-isogenous, and so are the `T_j`. Then the `S_i` and the `T_j` can be matched so that
corresponding factors are isogenous and have the same exponent. -/
theorem exists_equiv_of_isIsogenous_piObj_piObj_const {n : I → ℕ} {m : J → ℕ}
    (hS : ∀ i, IsSimple (S i)) (hS' : Pairwise fun i j ↦ ¬ IsIsogenous (S i) (S j))
    (hn : ∀ i, 0 < n i) (hT : ∀ j, IsSimple (T j))
    (hT' : Pairwise fun i j ↦ ¬ IsIsogenous (T i) (T j)) (hm : ∀ j, 0 < m j)
    (h : IsIsogenous (∏ᶜ fun i ↦ ∏ᶜ fun _ : Fin (n i) ↦ S i)
      (∏ᶜ fun j ↦ ∏ᶜ fun _ : Fin (m j) ↦ T j)) :
    ∃ e : I ≃ J, ∀ i, IsIsogenous (S i) (T (e i)) ∧ n i = m (e i) := by
  have h' : IsIsogenous (∏ᶜ fun p : Σ i, Fin (n i) ↦ S p.1) (∏ᶜ fun p : Σ j, Fin (m j) ↦ T p.1) :=
    ((isIsogenous_of_iso (piPiIso (fun i ↦ Fin (n i)) fun i _ ↦ S i).symm).trans h).trans
      (isIsogenous_of_iso (piPiIso (fun j ↦ Fin (m j)) fun j _ ↦ T j))
  obtain ⟨σ, hσ⟩ := (isIsogenous_piObj_iff (fun _ ↦ hS _) fun _ ↦ hT _).mp h'
  have hinj {i i' : I} (hi : IsIsogenous (S i) (S i')) : i = i' := not_not.mp fun hne ↦ hS' hne hi
  have hinj' {j j' : J} (hj : IsIsogenous (T j) (T j')) : j = j' :=
    not_not.mp fun hne ↦ hT' hne hj
  let f (i : I) : J := (σ ⟨i, ⟨0, hn i⟩⟩).1
  have hf (i : I) : IsIsogenous (S i) (T (f i)) := hσ ⟨i, ⟨0, hn i⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i i' hii' ↦ hinj ((hf i).trans (hii' ▸ (hf i').symm)), fun j ↦ ?_⟩
    have hj := hσ (σ.symm ⟨j, ⟨0, hm j⟩⟩)
    rw [σ.apply_symm_apply] at hj
    exact ⟨_, hinj' ((hf _).symm.trans hj)⟩
  refine ⟨Equiv.ofBijective f hbij, fun i ↦ ⟨hf i, ?_⟩⟩
  -- The exponents are the numbers of factors isogenous to `S i`.
  have hcard := h'.natCard_isIsogenous_eq (fun p ↦ hS p.1) (fun p ↦ hT p.1) (hS i)
  have e₁ : Fin (n i) ≃ {p : Σ i, Fin (n i) // IsIsogenous (S i) (S p.1)} :=
    (Equiv.sigmaSubtype (β := fun i ↦ Fin (n i)) i).symm.trans
      (Equiv.subtypeEquivRight fun p ↦ ⟨fun hp ↦ hp ▸ .refl _, fun hp ↦ (hinj hp).symm⟩)
  have e₂ : Fin (m (f i)) ≃ {p : Σ j, Fin (m j) // IsIsogenous (S i) (T p.1)} :=
    (Equiv.sigmaSubtype (β := fun j ↦ Fin (m j)) (f i)).symm.trans
      (Equiv.subtypeEquivRight fun p ↦
        ⟨fun hp ↦ hp ▸ hf i, fun hp ↦ (hinj' ((hf i).symm.trans hp)).symm⟩)
  rw [← Nat.card_congr e₁, ← Nat.card_congr e₂, Nat.card_fin, Nat.card_fin] at hcard
  exact hcard

end Uniqueness

/-! ### Simple isogeny factors and subvarieties of products -/

/-- The simple isogeny factors of a finite product of simple abelian varieties are the abelian
varieties isogenous to a factor of the product. -/
theorem IsSimple.isIsogenyFactor_piObj_iff (hB : IsSimple B) {J : Type*} [Finite J]
    {S : J → AbelianVariety K} (hS : ∀ j, IsSimple (S j)) :
    IsIsogenyFactor B (∏ᶜ S) ↔ ∃ j, IsIsogenous B (S j) := by
  classical
  constructor
  · intro h
    obtain ⟨C, φ, hφ⟩ := isIsogenyFactor_def.mp h
    have : IsFinite (Hom.toSchemeHom φ) := hφ.isFinite
    -- The inclusion of `B` in `B × C`, followed by `φ`, is a nonzero homomorphism.
    let f : B ⟶ ∏ᶜ S := prod.lift (𝟙 B) 1 ≫ φ
    by_contra! H
    have hf : f = 1 := Pi.hom_ext _ _ fun j ↦ by
      rw [hB.eq_one_of_not_isIsogenous (hS j) (H j) (f ≫ Pi.π S j), Hom.one_comp]
    obtain ⟨ψ, hψ, -⟩ := hφ.exists_comp_eq_mulBy_deg
    refine mulBy_ne_one hB.dim_ne_zero (Int.natCast_ne_zero.mpr (deg_pos hφ).ne') ?_
    calc mulBy B (deg φ) = (prod.lift (𝟙 B) 1 ≫ mulBy _ (deg φ)) ≫ prod.fst B C := by
          rw [Category.assoc, mulBy_comp, ← Category.assoc, prod.lift_fst, Category.id_comp]
      _ = (f ≫ ψ) ≫ prod.fst B C := by simp only [f, ← hψ, Category.assoc]
      _ = 1 := by rw [hf, Hom.one_comp, Hom.one_comp]
  · rintro ⟨j, hj⟩
    have hπ : piι S j ≫ Pi.π S j = mulBy (S j) 1 := by
      rw [piι_π_self, mulBy_eq_zpow, zpow_one]
    obtain ⟨C, k, -, hk⟩ :=
      exists_isClosedImmersion_isIsogeny_prod_of_comp_eq_mulBy one_ne_zero hπ
    exact hj.isIsogenyFactor.trans hk.isIsogenyFactor_of_prod

/-- If every homomorphism `S ⟶ T` is zero, then a homomorphism to `S × T` that is surjective onto
both factors is surjective. -/
theorem surjective_toSchemeHom_of_forall_eq_one {S T : AbelianVariety K} (hST : ∀ f : S ⟶ T, f = 1)
    (i : B ⟶ S.prod T) [Surjective (Hom.toSchemeHom (i ≫ prod.fst S T))]
    [Surjective (Hom.toSchemeHom (i ≫ prod.snd S T))] : Surjective (Hom.toSchemeHom i) := by
  have hTS : ∀ f : T ⟶ S, f = 1 := forall_eq_one_comm.mp hST
  -- Sections `s` and `t` up to isogeny of the two components give a homomorphism `S × T ⟶ B`
  -- whose composition with `i` is `[m] × [n]`.
  obtain ⟨s, m, hm, hs⟩ := exists_comp_eq_mulBy_of_surjective (i ≫ prod.fst S T)
  obtain ⟨t, n, hn, ht⟩ := exists_comp_eq_mulBy_of_surjective (i ≫ prod.snd S T)
  have hcomp : ((prod.fst S T ≫ s) * (prod.snd S T ≫ t)) ≫ i =
      prod.lift (prod.fst S T ≫ mulBy S m) (prod.snd S T ≫ mulBy T n) := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.lift_fst, Category.assoc, Hom.mul_comp, Category.assoc, Category.assoc, hs,
        hTS (t ≫ _), Hom.comp_one, mul_one]
    · rw [prod.lift_snd, Category.assoc, Hom.mul_comp, Category.assoc, Category.assoc, ht,
        hST (s ≫ _), Hom.comp_one, one_mul]
  have hiso : IsIsogeny (((prod.fst S T ≫ s) * (prod.snd S T ≫ t)) ≫ i) :=
    hcomp ▸ cartesianMonoidalCategory_tensorHom (mulBy S m) (mulBy T n) ▸
      (isIsogeny_mulBy S hm).tensorHom (isIsogeny_mulBy T hn)
  have := hiso.surjective
  rw [Hom.toSchemeHom_comp] at this
  exact Surjective.of_comp (Hom.toSchemeHom ((prod.fst S T ≫ s) * (prod.snd S T ≫ t))) _

/-- **Abelian subvarieties of a product of two non-isogenous simple abelian varieties.** If `S` and
`T` are simple and not isogenous, for instance non-isogenous elliptic curves, then an abelian
subvariety of `S × T` is zero-dimensional, `S × 0`, `0 × T` or `S × T`. -/
theorem IsSimple.subvariety_prod_cases {S T : AbelianVariety K} (hS : IsSimple S)
    (hT : IsSimple T) (hST : ¬ IsIsogenous S T) (i : B ⟶ S.prod T)
    [IsClosedImmersion (Hom.toSchemeHom i)] :
    B.dim = 0 ∨ (∃ e : B ≅ S, i = e.hom ≫ prod.lift (𝟙 S) 1) ∨
      (∃ e : B ≅ T, i = e.hom ≫ prod.lift 1 (𝟙 T)) ∨ IsIso i := by
  have hi := prod.lift_comp_fst_snd i
  by_cases hp : i ≫ prod.fst S T = 1
  · -- `B` is contained in `0 × T`.
    have h : i = (i ≫ prod.snd S T) ≫ prod.lift 1 (𝟙 T) := by
      rw [prod.comp_lift, Hom.comp_one, Category.comp_id, ← hp, hi]
    exact (hT.dim_eq_zero_or_exists_iso_of_eq_comp h).imp_right fun h ↦ .inr (.inl h)
  by_cases hq : i ≫ prod.snd S T = 1
  · -- `B` is contained in `S × 0`.
    have h : i = (i ≫ prod.fst S T) ≫ prod.lift (𝟙 S) 1 := by
      rw [prod.comp_lift, Hom.comp_one, Category.comp_id, ← hq, hi]
    exact (hS.dim_eq_zero_or_exists_iso_of_eq_comp h).imp_right .inl
  -- Otherwise `B` maps onto `S` and onto `T`.
  have := hS.surjective_of_ne_one hp
  have := hT.surjective_of_ne_one hq
  have := surjective_toSchemeHom_of_forall_eq_one (hS.eq_one_of_not_isIsogenous hT hST) i
  have := isIso_of_isClosedImmersion_of_surjective (Hom.toSchemeHom i)
  exact .inr (.inr (.inr (isIso_of_isIso_toSchemeHom i)))

end TauCeti.AlgebraicGeometry.AbelianVariety
