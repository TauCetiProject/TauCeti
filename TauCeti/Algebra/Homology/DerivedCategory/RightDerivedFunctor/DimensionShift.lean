/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence

/-!
# Dimension shifting along an exact complex

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough
injectives, and let `0 ⟶ K_{n+1} ⟶ K_n ⟶ ⋯ ⟶ K_1 ⟶ K_0 ⟶ 0` be an exact complex in `C`. If the
right derived functors of `F` vanish on the middle terms `K_1, …, K_n`, then

`R^q F (K_0) ≅ R^{q+n} F (K_{n+1})`

(`CategoryTheory.Functor.rightDerivedShiftIso`). Only two degrees matter for each middle term:
`R^{q+i-1} F` and `R^{q+i} F` have to vanish on `K_i`. For `q ≥ 1` this holds when the middle terms
are acyclic for `F`. For `q = 0` and `n ≥ 1` it asks in addition that `R^0 F (K_1) = 0`.

The complex is cut into the short exact sequences `0 ⟶ Z_{i+1} ⟶ K_{i+1} ⟶ Z_i ⟶ 0` of its cycles,
and the isomorphism `R^q F (Z_0) ≅ R^{q+n} F (Z_n)`
(`CategoryTheory.Functor.rightDerivedCyclesShiftIso`) is the composite of their connecting
morphisms, with no extra sign. Both isomorphisms are natural in the complex.

For example, let `π : P(E) ⟶ S` be the projective bundle of a vector bundle of rank `n + 1`. All
direct images of the middle terms `π^*(⋀ⁱ E) ⊗ 𝒪(-i)`, `1 ≤ i ≤ n`, of the Koszul complex vanish, so
`π_* 𝒪 ≅ R^n π_* (π^*(⋀^{n+1} E) ⊗ 𝒪(-n-1))`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Exercise 2.4.3 (dimension shifting, for left derived functors).
-/

public section

noncomputable section

open CategoryTheory Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

namespace CategoryTheory.Functor

section Cycles

variable {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)

/-- Let `i` and `j` be consecutive degrees of a complex `K` which is exact in degree `j`. If `RⁿF`
and `Rⁿ⁺¹F` vanish on `K.X i`, the connecting morphism of the short exact sequence
`0 ⟶ Zᵢ ⟶ Kᵢ ⟶ Zⱼ ⟶ 0` is an isomorphism `RⁿF(Zⱼ) ≅ Rⁿ⁺¹F(Zᵢ)`. -/
def rightDerivedCyclesIso {i j : ι} (hij : c.Rel i j) (hK : K.ExactAt j) (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁) (h₀ : IsZero ((F.rightDerived n₀).obj (K.X i)))
    (h₁ : IsZero ((F.rightDerived n₁).obj (K.X i))) :
    (F.rightDerived n₀).obj (K.cycles j) ≅ (F.rightDerived n₁).obj (K.cycles i) :=
  F.rightDerivedδIso (K.shortExact_mk_iCycles_toCycles i j hij hK) n₀ n₁ h h₀ h₁

/-- The forward map of `CategoryTheory.Functor.rightDerivedCyclesIso` is the connecting morphism of
`0 ⟶ Zᵢ ⟶ Kᵢ ⟶ Zⱼ ⟶ 0`. -/
@[simp]
lemma rightDerivedCyclesIso_hom {i j : ι} (hij : c.Rel i j) (hK : K.ExactAt j) (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁) (h₀ : IsZero ((F.rightDerived n₀).obj (K.X i)))
    (h₁ : IsZero ((F.rightDerived n₁).obj (K.X i))) :
    (F.rightDerivedCyclesIso K hij hK n₀ n₁ h h₀ h₁).hom =
      F.rightDerivedδ (K.shortExact_mk_iCycles_toCycles i j hij hK) n₀ n₁ h :=
  F.rightDerivedδIso_hom _ n₀ n₁ h h₀ h₁

/-- The connecting morphism of `0 ⟶ Zᵢ ⟶ Kᵢ ⟶ Zⱼ ⟶ 0` followed by the inverse of
`CategoryTheory.Functor.rightDerivedCyclesIso` is the identity. -/
@[reassoc (attr := simp)]
lemma rightDerivedCyclesIso_hom_inv_id {i j : ι} (hij : c.Rel i j) (hK : K.ExactAt j) (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁) (h₀ : IsZero ((F.rightDerived n₀).obj (K.X i)))
    (h₁ : IsZero ((F.rightDerived n₁).obj (K.X i))) :
    F.rightDerivedδ (K.shortExact_mk_iCycles_toCycles i j hij hK) n₀ n₁ h ≫
        (F.rightDerivedCyclesIso K hij hK n₀ n₁ h h₀ h₁).inv = 𝟙 _ :=
  F.rightDerivedδIso_hom_inv_id _ n₀ n₁ h h₀ h₁

/-- The inverse of `CategoryTheory.Functor.rightDerivedCyclesIso` followed by the connecting
morphism of `0 ⟶ Zᵢ ⟶ Kᵢ ⟶ Zⱼ ⟶ 0` is the identity. -/
@[reassoc (attr := simp)]
lemma rightDerivedCyclesIso_inv_hom_id {i j : ι} (hij : c.Rel i j) (hK : K.ExactAt j) (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁) (h₀ : IsZero ((F.rightDerived n₀).obj (K.X i)))
    (h₁ : IsZero ((F.rightDerived n₁).obj (K.X i))) :
    (F.rightDerivedCyclesIso K hij hK n₀ n₁ h h₀ h₁).inv ≫
        F.rightDerivedδ (K.shortExact_mk_iCycles_toCycles i j hij hK) n₀ n₁ h = 𝟙 _ :=
  F.rightDerivedδIso_inv_hom_id _ n₀ n₁ h h₀ h₁

variable {K} in
/-- `CategoryTheory.Functor.rightDerivedCyclesIso` is natural in the complex. -/
@[reassoc]
lemma rightDerivedCyclesIso_hom_naturality {L : HomologicalComplex C c} (φ : K ⟶ L) {i j : ι}
    (hij : c.Rel i j) (hK : K.ExactAt j) (hL : L.ExactAt j) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (hK₀ : IsZero ((F.rightDerived n₀).obj (K.X i)))
    (hK₁ : IsZero ((F.rightDerived n₁).obj (K.X i)))
    (hL₀ : IsZero ((F.rightDerived n₀).obj (L.X i)))
    (hL₁ : IsZero ((F.rightDerived n₁).obj (L.X i))) :
    (F.rightDerived n₀).map (HomologicalComplex.cyclesMap φ j) ≫
        (F.rightDerivedCyclesIso L hij hL n₀ n₁ h hL₀ hL₁).hom =
      (F.rightDerivedCyclesIso K hij hK n₀ n₁ h hK₀ hK₁).hom ≫
        (F.rightDerived n₁).map (HomologicalComplex.cyclesMap φ i) := by
  simpa only [rightDerivedCyclesIso_hom, HomologicalComplex.cyclesShortComplexMap_τ₁,
    HomologicalComplex.cyclesShortComplexMap_τ₃] using
    F.rightDerivedδ_naturality (HomologicalComplex.cyclesShortComplexMap φ i j)
      (K.shortExact_mk_iCycles_toCycles i j hij hK) (L.shortExact_mk_iCycles_toCycles i j hij hL)
      n₀ n₁ h

end Cycles

variable (K : ChainComplex C ℕ) (q : ℕ)

/-- **Dimension shifting for cycles.** Let `K` be a chain complex exact in the degrees `i < n`. If
`R^{q+i} F` and `R^{q+i+1} F` vanish on `K_{i+1}` for `i < n`, then the connecting morphisms of the
sequences `0 ⟶ Z_{i+1} ⟶ K_{i+1} ⟶ Z_i ⟶ 0` compose to an isomorphism `R^q F (Z_0) ≅ R^m F (Z_n)`,
where `m = q + n`. -/
def rightDerivedCyclesShiftIso : (n m : ℕ) → q + n = m → (∀ i < n, K.ExactAt i) →
    (∀ i < n, IsZero ((F.rightDerived (q + i)).obj (K.X (i + 1)))) →
    (∀ i < n, IsZero ((F.rightDerived (q + i + 1)).obj (K.X (i + 1)))) →
    ((F.rightDerived q).obj (K.cycles 0) ≅ (F.rightDerived m).obj (K.cycles n))
  | 0, _, hm, _, _, _ => eqToIso (congrArg (fun k ↦ (F.rightDerived k).obj (K.cycles 0)) hm)
  | n + 1, m, hm, hK, h₀, h₁ =>
    rightDerivedCyclesShiftIso n (q + n) rfl (fun i hi ↦ hK i (by lia))
        (fun i hi ↦ h₀ i (by lia)) (fun i hi ↦ h₁ i (by lia)) ≪≫
      F.rightDerivedCyclesIso K (by simp) (hK n n.lt_succ_self) (q + n) m hm
        (h₀ n n.lt_succ_self) (hm ▸ h₁ n n.lt_succ_self)

/-- Shifting by zero steps is the identity. -/
@[simp]
lemma rightDerivedCyclesShiftIso_zero (hK : ∀ i < 0, K.ExactAt i)
    (h₀ : ∀ i < 0, IsZero ((F.rightDerived (q + i)).obj (K.X (i + 1))))
    (h₁ : ∀ i < 0, IsZero ((F.rightDerived (q + i + 1)).obj (K.X (i + 1)))) :
    F.rightDerivedCyclesShiftIso K q 0 q rfl hK h₀ h₁ = Iso.refl _ := (rfl)

/-- Shifting by `n + 1` steps is shifting by `n` steps, followed by the connecting isomorphism of
`0 ⟶ Z_{n+1} ⟶ K_{n+1} ⟶ Z_n ⟶ 0`. -/
lemma rightDerivedCyclesShiftIso_succ (n m : ℕ) (hm : q + (n + 1) = m)
    (hK : ∀ i < n + 1, K.ExactAt i)
    (h₀ : ∀ i < n + 1, IsZero ((F.rightDerived (q + i)).obj (K.X (i + 1))))
    (h₁ : ∀ i < n + 1, IsZero ((F.rightDerived (q + i + 1)).obj (K.X (i + 1)))) :
    F.rightDerivedCyclesShiftIso K q (n + 1) m hm hK h₀ h₁ =
      F.rightDerivedCyclesShiftIso K q n (q + n) rfl (fun i hi ↦ hK i (by lia))
          (fun i hi ↦ h₀ i (by lia)) (fun i hi ↦ h₁ i (by lia)) ≪≫
        F.rightDerivedCyclesIso K (by simp) (hK n n.lt_succ_self) (q + n) m hm
          (h₀ n n.lt_succ_self) (hm ▸ h₁ n n.lt_succ_self) := (rfl)

variable {K} in
/-- `CategoryTheory.Functor.rightDerivedCyclesShiftIso` is natural in the complex. -/
@[reassoc]
lemma rightDerivedCyclesShiftIso_hom_naturality {L : ChainComplex C ℕ} (φ : K ⟶ L) (n m : ℕ)
    (hm : q + n = m) (hK : ∀ i < n, K.ExactAt i) (hL : ∀ i < n, L.ExactAt i)
    (hK₀ : ∀ i < n, IsZero ((F.rightDerived (q + i)).obj (K.X (i + 1))))
    (hK₁ : ∀ i < n, IsZero ((F.rightDerived (q + i + 1)).obj (K.X (i + 1))))
    (hL₀ : ∀ i < n, IsZero ((F.rightDerived (q + i)).obj (L.X (i + 1))))
    (hL₁ : ∀ i < n, IsZero ((F.rightDerived (q + i + 1)).obj (L.X (i + 1)))) :
    (F.rightDerived q).map (HomologicalComplex.cyclesMap φ 0) ≫
        (F.rightDerivedCyclesShiftIso L q n m hm hL hL₀ hL₁).hom =
      (F.rightDerivedCyclesShiftIso K q n m hm hK hK₀ hK₁).hom ≫
        (F.rightDerived m).map (HomologicalComplex.cyclesMap φ n) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : q = m := (Nat.add_zero q).symm.trans hm
    simp
  | succ n ih =>
    simp only [rightDerivedCyclesShiftIso_succ, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% ih (q + n) rfl (fun i hi ↦ hK i (by lia)) (fun i hi ↦ hL i (by lia))
      (fun i hi ↦ hK₀ i (by lia)) (fun i hi ↦ hK₁ i (by lia)) (fun i hi ↦ hL₀ i (by lia))
      (fun i hi ↦ hL₁ i (by lia)), rightDerivedCyclesIso_hom_naturality]

variable (n m : ℕ) (hm : q + n = m)

/-- **Dimension shifting along an exact complex.** Let `0 ⟶ K_{n+1} ⟶ K_n ⟶ ⋯ ⟶ K_0 ⟶ 0` be exact:
`K` is exact in the degrees `i ≤ n` and `K_{n+1} ⟶ K_n` is a monomorphism. If `R^{q+i} F` and
`R^{q+i+1} F` vanish on `K_{i+1}` for `i < n`, then `R^q F (K_0) ≅ R^m F (K_{n+1})`, where
`m = q + n`. -/
def rightDerivedShiftIso (hK : ∀ i ≤ n, K.ExactAt i) [Mono (K.d (n + 1) n)]
    (h₀ : ∀ i < n, IsZero ((F.rightDerived (q + i)).obj (K.X (i + 1))))
    (h₁ : ∀ i < n, IsZero ((F.rightDerived (q + i + 1)).obj (K.X (i + 1)))) :
    (F.rightDerived q).obj (K.X 0) ≅ (F.rightDerived m).obj (K.X (n + 1)) :=
  have : IsIso (K.toCycles (n + 1) n) :=
    HomologicalComplex.isIso_toCycles_of_mono_d (hK n le_rfl) (by simp)
  (F.rightDerived q).mapIso (asIso (K.iCycles 0)).symm ≪≫
    F.rightDerivedCyclesShiftIso K q n m hm (fun i hi ↦ hK i hi.le) h₀ h₁ ≪≫
    (F.rightDerived m).mapIso (asIso (K.toCycles (n + 1) n)).symm

/-- Through the isomorphisms `Z_0 ≅ K_0` and `K_{n+1} ≅ Z_n`, the isomorphism
`CategoryTheory.Functor.rightDerivedShiftIso` is the composite of connecting morphisms
`CategoryTheory.Functor.rightDerivedCyclesShiftIso`. -/
@[reassoc]
lemma map_iCycles_comp_rightDerivedShiftIso_hom_comp_map_toCycles
    (hK : ∀ i ≤ n, K.ExactAt i) [Mono (K.d (n + 1) n)]
    (h₀ : ∀ i < n, IsZero ((F.rightDerived (q + i)).obj (K.X (i + 1))))
    (h₁ : ∀ i < n, IsZero ((F.rightDerived (q + i + 1)).obj (K.X (i + 1)))) :
    (F.rightDerived q).map (K.iCycles 0) ≫ (F.rightDerivedShiftIso K q n m hm hK h₀ h₁).hom ≫
        (F.rightDerived m).map (K.toCycles (n + 1) n) =
      (F.rightDerivedCyclesShiftIso K q n m hm (fun i hi ↦ hK i hi.le) h₀ h₁).hom := by
  simp [rightDerivedShiftIso]

variable {K} in
/-- `CategoryTheory.Functor.rightDerivedShiftIso` is natural in the complex. -/
@[reassoc]
lemma rightDerivedShiftIso_hom_naturality {L : ChainComplex C ℕ} (φ : K ⟶ L)
    (hK : ∀ i ≤ n, K.ExactAt i) (hL : ∀ i ≤ n, L.ExactAt i)
    [Mono (K.d (n + 1) n)] [Mono (L.d (n + 1) n)]
    (hK₀ : ∀ i < n, IsZero ((F.rightDerived (q + i)).obj (K.X (i + 1))))
    (hK₁ : ∀ i < n, IsZero ((F.rightDerived (q + i + 1)).obj (K.X (i + 1))))
    (hL₀ : ∀ i < n, IsZero ((F.rightDerived (q + i)).obj (L.X (i + 1))))
    (hL₁ : ∀ i < n, IsZero ((F.rightDerived (q + i + 1)).obj (L.X (i + 1)))) :
    (F.rightDerived q).map (φ.f 0) ≫ (F.rightDerivedShiftIso L q n m hm hL hL₀ hL₁).hom =
      (F.rightDerivedShiftIso K q n m hm hK hK₀ hK₁).hom ≫
        (F.rightDerived m).map (φ.f (n + 1)) := by
  have : IsIso (L.toCycles (n + 1) n) :=
    HomologicalComplex.isIso_toCycles_of_mono_d (hL n le_rfl) (by simp)
  -- both sides agree between `Z_0(K)` and `Z_n(L)`, where the shift is that of the cycles
  rw [← cancel_epi ((F.rightDerived q).map (K.iCycles 0)),
    ← cancel_mono ((F.rightDerived m).map (L.toCycles (n + 1) n))]
  calc
    _ = (F.rightDerived q).map (HomologicalComplex.cyclesMap φ 0) ≫
          (F.rightDerived q).map (L.iCycles 0) ≫
            (F.rightDerivedShiftIso L q n m hm hL hL₀ hL₁).hom ≫
              (F.rightDerived m).map (L.toCycles (n + 1) n) := by
      simp only [Category.assoc, ← Functor.map_comp_assoc, HomologicalComplex.cyclesMap_i]
    _ = (F.rightDerivedCyclesShiftIso K q n m hm (fun i hi ↦ hK i hi.le) hK₀ hK₁).hom ≫
          (F.rightDerived m).map (HomologicalComplex.cyclesMap φ n) := by
      rw [map_iCycles_comp_rightDerivedShiftIso_hom_comp_map_toCycles,
        rightDerivedCyclesShiftIso_hom_naturality]
    _ = _ := by
      rw [← map_iCycles_comp_rightDerivedShiftIso_hom_comp_map_toCycles F K q n m hm hK hK₀ hK₁]
      simp only [Category.assoc, ← Functor.map_comp, HomologicalComplex.toCycles_cyclesMap]

end CategoryTheory.Functor
