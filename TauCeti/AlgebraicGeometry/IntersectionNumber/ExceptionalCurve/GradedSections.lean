/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Conormal
public import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.Power

/-!
# Products in the vanishing filtration of an exceptional curve

Let `I` be the ideal sheaf of an exceptional curve of the first kind, and let `Jₙ = Γ(X, Iⁿ)`
be the ideal of global functions vanishing to order at least `n` along the curve. If sections
lift from the conormal powers in degrees `m` and `n`, then `Jₘ Jₙ + Jₘ₊ₙ₊₁ = Jₘ₊ₙ`.
In particular, when sections of the conormal bundle lift, `J₁ⁿ` generates the
image of `Jₙ` on each finite thickening. This is the multiplication step in identifying
the filtration of a contracted exceptional curve with the powers of the maximal ideal.

The multiplication argument is adapted from
[QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/GradedSections.lean)
(Apache-2.0). See [Stacks Project, Lemma 54.16.3](https://stacks.math.columbia.edu/tag/0C2K).
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

variable {X : Scheme.{u}} {I : X.IdealSheafData}

private noncomputable abbrev conormalMul (I : X.IdealSheafData) (m n : ℕ) :=
  μ (sectionsFunctor ⊤) ((pullback I.subschemeι).obj (I ^ m).sheaf)
    ((pullback I.subschemeι).obj (I ^ n).sheaf) ≫
  (sectionsFunctor ⊤).map
    (μ (pullback I.subschemeι) (I ^ m).sheaf (I ^ n).sheaf ≫
      (pullback I.subschemeι).map (I.reesMul m n))

private lemma exists_section_of_conormalMul {m n : ℕ}
    (hm : Function.Surjective (I.subschemeι.pullbackSections (I ^ m).sheaf ⊤))
    (hn : Function.Surjective (I.subschemeι.pullbackSections (I ^ n).sheaf ⊤))
    (w : TensorProduct Γ(I.subscheme, ⊤) Γ((pullback I.subschemeι).obj (I ^ m).sheaf, ⊤)
      Γ((pullback I.subschemeι).obj (I ^ n).sheaf, ⊤)) :
    ∃ s : Γ((I ^ (m + n)).sheaf, ⊤),
      (I ^ (m + n)).sheafι.app ⊤ s ∈ (I ^ m).sections ⊤ * (I ^ n).sections ⊤ ∧
      (I.subschemeι.pullbackSections (I ^ (m + n)).sheaf ⊤) s = conormalMul I m n w := by
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨s, rfl⟩ := hm a
    obtain ⟨t, rfl⟩ := hn b
    let z := μ (sectionsFunctor ⊤) (I ^ m).sheaf (I ^ n).sheaf (s ⊗ₜ t)
    refine ⟨(I.reesMul m n).app ⊤ z, ?_, ?_⟩
    · have hι := ConcreteCategory.congr_hom
        (congrArg (Scheme.Modules.Hom.app · ⊤) (I.reesMul_sheafι m n)) z
      have hμ := ConcreteCategory.congr_hom (μ_natural (sectionsFunctor ⊤)
        (I ^ m).sheafι (I ^ n).sheafι) (s ⊗ₜ t)
      have hprod :
          (I ^ (m + n)).sheafι.app ⊤ ((I.reesMul m n).app ⊤ z) =
            HMul.hMul (α := Γ(X, ⊤)) (β := Γ(X, ⊤))
              ((I ^ m).sheafι.app ⊤ s) ((I ^ n).sheafι.app ⊤ t) :=
        hι.trans ((congrArg ((λ_ (𝟙_ X.Modules)).hom.app ⊤) hμ.symm).trans
          (Scheme.leftUnitor_hom_app_μ_tmul ⊤ _ _))
      rw [hprod]
      exact Ideal.mul_mem_mul (R := Γ(X, ⊤))
        ((I ^ m).sheafι_app_mem ⊤ s) ((I ^ n).sheafι_app_mem ⊤ t)
    · let i := I.subschemeι
      let F := pullback i
      let u := i.pullbackSections ((I ^ m).sheaf ⊗ (I ^ n).sheaf) ⊤ z
      have hδ := i.δ_app_pullbackSections_μ (I ^ m).sheaf ⊤ (I ^ n).sheaf s t
      have hμ : (μ F (I ^ m).sheaf (I ^ n).sheaf).app ⊤
          (μ (sectionsFunctor ⊤) _ _
            (i.pullbackSections (I ^ m).sheaf ⊤ s ⊗ₜ i.pullbackSections (I ^ n).sheaf ⊤ t)) = u :=
        (congrArg ((μ F (I ^ m).sheaf (I ^ n).sheaf).app ⊤) hδ.symm).trans
          (ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · ⊤)
            (Functor.Monoidal.δ_μ F (I ^ m).sheaf (I ^ n).sheaf)) u)
      exact (i.pullbackSections_naturality _ ⊤ (I.reesMul m n) z).symm.trans
        (congrArg ((F.map (I.reesMul m n)).app ⊤) hμ.symm)
  | add a b ha hb =>
    obtain ⟨s, hs, hs'⟩ := ha
    obtain ⟨t, ht, ht'⟩ := hb
    refine ⟨s + t, ?_, ?_⟩
    · rw [map_add]
      exact add_mem hs ht
    · rw [map_add, hs', ht']
      exact (map_add (conormalMul I m n).hom a b).symm

variable (hE : I.IsExceptionalCurveOfFirstKind)
include hE

/-- Products of global functions vanishing to orders `m` and `n` on an exceptional curve
of the first kind generate the layer of order `m + n`, provided that conormal sections in
degrees `m` and `n` lift to global sections of the respective ideal powers. -/
theorem sections_mul_sup_sections_pow_succ (m n : ℕ)
    (hm : Function.Surjective (I.subschemeι.pullbackSections (I ^ m).sheaf ⊤))
    (hn : Function.Surjective (I.subschemeι.pullbackSections (I ^ n).sheaf ⊤)) :
    (I ^ m).sections ⊤ * (I ^ n).sections ⊤ ⊔ (I ^ (m + n + 1)).sections ⊤ =
      (I ^ (m + n)).sections ⊤ := by
  refine le_antisymm (sup_le ?_ (sections_mono (I.pow_le_pow_right (Nat.le_succ _)) ⊤)) ?_
  · rw [pow_add]
    exact Ideal.mul_le.mpr fun _ hs _ ht ↦ mul_mem_sections_mul hs ht
  · intro a ha
    let s := (I ^ (m + n)).sectionMk a ha
    obtain ⟨w, hw⟩ := hE.surjective_sectionsFunctor_μ_comp_map_pullback_reesMul m n
      ((I.subschemeι.pullbackSections (I ^ (m + n)).sheaf ⊤) s)
    obtain ⟨t, ht, he⟩ := exists_section_of_conormalMul hm hn w
    have hz : (I.subschemeι.pullbackSections (I ^ (m + n)).sheaf ⊤) (s - t) = 0 := by
      rw [map_sub, he, hw, sub_self]
    have hdiff := (I.pullbackSections_sheaf_eq_zero_iff (I ^ (m + n)) (s - t)).mp hz
    rw [← pow_succ', map_sub, sheafι_app_sectionMk] at hdiff
    exact Submodule.mem_sup.mpr ⟨_, ht, _, hdiff, (add_comm _ _).trans (sub_add_cancel _ _)⟩

/-- If every conormal section of an exceptional curve of the first kind lifts to the
ambient ideal, sections of every positive conormal power lift to the respective ideal power. -/
theorem surjective_pullbackSections_pow_succ
    (hlift : Function.Surjective (I.subschemeι.pullbackSections I.sheaf ⊤)) (j : ℕ) :
    Function.Surjective (I.subschemeι.pullbackSections (I ^ (j + 1)).sheaf ⊤) := by
  have h₁ : Function.Surjective (I.subschemeι.pullbackSections (I ^ 1).sheaf ⊤) :=
    (congrArg (fun J : X.IdealSheafData ↦
      Function.Surjective (I.subschemeι.pullbackSections J.sheaf ⊤)) (pow_one I)).mpr hlift
  induction j with
  | zero => exact h₁
  | succ j ih =>
    intro s
    obtain ⟨w, hw⟩ := hE.surjective_sectionsFunctor_μ_comp_map_pullback_reesMul (j + 1) 1 s
    obtain ⟨t, _, he⟩ := exists_section_of_conormalMul ih h₁ w
    exact ⟨t, he.trans hw⟩

/-- The powers of the ideal of global functions vanishing on an exceptional curve generate the
vanishing filtration modulo every later layer, if conormal sections lift to the ambient ideal.
The equality for `k ≥ n` compares the two ideals after restriction to the `k`-th thickening. -/
theorem sections_pow_sup_sections_pow {n k : ℕ} (hnk : n ≤ k)
    (hlift : Function.Surjective (I.subschemeι.pullbackSections I.sheaf ⊤)) :
    (I.sections ⊤) ^ n ⊔ (I ^ k).sections ⊤ = (I ^ n).sections ⊤ := by
  have adj (j : ℕ) : (I.sections ⊤) ^ j ⊔ (I ^ (j + 1)).sections ⊤ = (I ^ j).sections ⊤ := by
    induction j with
    | zero => simp [one_eq_top]
    | succ j ih =>
      cases j with
      | zero => simpa only [Nat.zero_add, pow_one] using
          sup_eq_left.mpr (sections_mono (I.pow_le_pow_right (Nat.le_succ 1)) ⊤)
      | succ j =>
        have hliftPow := hE.surjective_pullbackSections_pow_succ hlift
        have hmul := hE.sections_mul_sup_sections_pow_succ (j + 1) 1 (hliftPow j) (hliftPow 0)
        rw [pow_one] at hmul
        have hle : (I ^ (j + 1 + 1)).sections ⊤ * I.sections ⊤ ≤
            (I ^ (j + 1 + 1 + 1)).sections ⊤ := by
          rw [pow_succ I (j + 1 + 1)]
          exact Ideal.mul_le.mpr fun _ hs _ ht ↦ mul_mem_sections_mul hs ht
        rw [← hmul, ← ih, Ideal.sup_mul, sup_assoc, sup_eq_right.mpr hle, ← pow_succ]
  induction k, hnk using Nat.le_induction with
  | base => exact sup_eq_right.mpr (le_sup_left.trans_eq (adj n))
  | succ k hnk ih =>
    have hpow : (I.sections ⊤) ^ k ≤ (I.sections ⊤) ^ n := Ideal.pow_le_pow_right hnk
    rw [← ih, ← adj k, ← sup_assoc, sup_eq_left.mpr hpow]

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
