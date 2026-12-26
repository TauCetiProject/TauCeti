/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.BasicClass

/-!
# Basic straight classes: tori, `GL₂` and quasi-split groups

For a torus, all of the Iwahori–Weyl group has length zero and there are no roots, so every
`σ`-conjugacy class is basic and straight. The Kottwitz class is therefore a bijection from all
`σ`-conjugacy classes onto the coinvariants of the cocharacter lattice.

For split `GL₂`, with cocharacter lattice `ℤ²`, let `s` be the reflection exchanging the two
coordinates and `t` the translation by `(0, 1)`. The element `s t` sends `(x₁, x₂)` to
`(x₂ + 1, x₁)`. It has length zero, so its class is basic and straight.

For a quasi-split group, Frobenius acts on the Iwahori–Weyl group through a based automorphism of
finite order of the root datum. This action preserves the length-zero subgroup, so the basic
straight classes are classified by the Kottwitz class.
-/

public section

open Module MonoidHom Representation RootPairing Set TensorProduct

namespace TauCeti.Examples.BasicClass

section Torus

variable {ι M N Γ : Type*} [IsEmpty ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Free ℤ M] [Module.Finite ℤ M] [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] [P.flip.IsReduced]
  [Monoid Γ] {μ : Γ →* P.Aut} {φ : Γ}
  {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} {F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N}

/-- The `σ`-conjugacy classes of a torus are classified by the Kottwitz class. -/
example (b : P.Base) (h : P.IsInnerFrobenius (μ φ) σ F) (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) :
    Function.Bijective (twistedConjClassesToCoinvariants fun f ↦
      extendedAffineWeylGroupToCoinvariants_map_of_sub_mem
        (h.map_apply_zero_sub_mem_corootSpan f)) := by
  classical
  have := Fintype.ofFinite P.rationalRootSystem.Component
  have hΩ (f : P.extendedAffineWeylGroup) : f.val ∈ P.componentAlcoveStabilizer b := by
    rw [componentAlcoveStabilizer_eq_of_isEmpty]
    exact f.property
  have hbij := h.bijOn_twistedConjClassesToCoinvariants (fun f _ ↦ hΩ (σ f)) hφ
  have huniv : {c | c.IsStraight b.iwahoriWeylLength ∧ b.twistedConjClassesNewtonPoint
      h.mem_periodicPts c ∈ (P.flip.baseChange ℚ).corootKer} = univ := eq_univ_of_forall fun c ↦ by
    obtain ⟨w, rfl⟩ := TwistedConjClasses.mk_surjective σ c
    exact (h.isStraight_and_mem_corootKer_iff (fun f _ ↦ hΩ (σ f)) _).mpr ⟨w, rfl, hΩ w⟩
  rwa [huniv, bijOn_univ] at hbij

end Torus

section GL₂

open TauCeti.GeneralLinear

variable [DecidableEq (diagonalRootDatum.{0} 2).rationalRootSystem.Component]

/-- The element `s t` of `GL₂`, for `s` the reflection and `t` the translation by `(0, 1)`, has
length zero, so its class is straight. -/
example (x : ULift.{0} (Fin 2) → ℤ) (hx : x = fun i ↦ ![0, 1] i.down)
    (p : DiagonalRootIndex.{0} 2) (hp : p = ⟨(.up 0, .up 1), by simp⟩) :
    let b := diagonalRootBase.{0} 1
    let w := (diagonalRootDatum.{0} 2).weylGroupToExtendedAffine (weylGroup.ofIdx _ p) *
      (diagonalRootDatum 2).cocharacterTranslation (.ofAdd x)
    b.iwahoriWeylLength w = 0 ∧
      (TwistedConjClasses.mk (MonoidHom.id _) w).IsStraight b.iwahoriWeylLength := by
  intro b w
  suffices h : b.iwahoriWeylLength w = 0 from
    ⟨h, (isStraight_of_length_eq_zero b.iwahoriWeylLength_one b.iwahoriWeylLength_mul_le
      (fun _ ↦ le_rfl) h).mk⟩
  have hsupp : p ∈ b.support :=
    (mem_diagonalRootBase_support 1 p).mpr ⟨0, by simp [hp, Subtype.ext_iff, Prod.ext_iff]⟩
  have hinv : inversions _ b (weylGroup.ofIdx _ p) = {p} := inversions_ofIdx _ _ hsupp
  -- The root `e₁ - e₂` is the only root which is negative on `(0, 1)`.
  have hneg : {i | b.IsPos i ∧ (diagonalRootDatum.{0} 2).root' i x < 0} = {p} := by
    ext i
    refine ⟨fun ⟨_, hi⟩ ↦ ?_, ?_⟩
    · obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, hij⟩ := i
      rw [diagonalRootDatum_root'_apply] at hi
      fin_cases i <;> fin_cases j <;> simp_all
    · rintro rfl
      refine ⟨b.isPos_of_mem_support hsupp, ?_⟩
      rw [diagonalRootDatum_root'_apply]
      simp [hp, hx]
  have h :=
    b.iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_add_ncard_inversions
      (hinv.trans hneg.symm) (weylGroup.ofIdx _ p)
  rw [iwahoriWeylLength_diagonalRootBase_one_cocharacterTranslation, hinv, mul_inv_cancel] at h
  simpa [w, hx] using h

end GL₂

section QuasiSplit

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Finite ι]
  [Free ℤ M] [Module.Finite ℤ M] [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] [P.flip.IsReduced]
  [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] [Monoid Γ] {μ : Γ →* P.Aut} {φ : Γ}

/-- The basic straight classes for a quasi-split group are classified by the Kottwitz class. -/
example (b : P.Base) (hb : μ φ ∈ b.basedAut) (hfin : IsOfFinOrder (μ φ))
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) :
    BijOn (twistedConjClassesToCoinvariants
        (σ := (P.conjExtendedAffineWeylGroup (μ φ) : _ →* _))
        (extendedAffineWeylGroupToCoinvariants_conj μ φ))
      {c | c.IsStraight b.iwahoriWeylLength ∧ b.twistedConjClassesNewtonPoint
        (IsInnerFrobenius.of_eq_conjExtendedAffineWeylGroup hfin fun _ ↦ rfl).mem_periodicPts c ∈
          (P.flip.baseChange ℚ).corootKer} univ :=
  (IsInnerFrobenius.of_eq_conjExtendedAffineWeylGroup hfin
    fun _ ↦ rfl).bijOn_twistedConjClassesToCoinvariants
      (fun _ ↦ b.conjExtendedAffineWeylGroup_mem_componentAlcoveStabilizer hb) hφ

end QuasiSplit

end TauCeti.Examples.BasicClass
