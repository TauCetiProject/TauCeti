/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Basic
public import TauCeti.NumberTheory.HeckeRing.Multiplicity.Basic

/-!
# Hecke rings: the support of the multiplicity

Shimura's multiplicity `m(g, h; d)` is nonzero exactly when `d` lies in the product set
`Γ₁gΓ₂hΓ₃` of the two double cosets. For a Hecke triple this identifies the support
of the structure constants of the Hecke product with the image of `HeckeCoset.mulMap`, which is
a finite set; this is what makes the convolution product of Hecke coset modules well-defined in
the next file.

Vendored from mathlib4 PR
[#41256](https://github.com/leanprover-community/mathlib4/pull/41256) (Chris Birkbeck).

## Main results

* `DoubleCoset.nonempty_multiplicity_fiber_iff`: the fibre counted by `m(g, h; d)` is nonempty
  exactly when `d ∈ Γ₁gΓ₂hΓ₃`, without finiteness assumptions.
* `DoubleCoset.multiplicity_ne_zero_iff`: `m(g, h; d) ≠ 0 ↔ d ∈ Γ₁gΓ₂hΓ₃`.
* `DoubleCoset.multiplicity_mul_eq_one`: a criterion for `m(x, y; x y) = 1`.
* `HeckeCoset.mem_image_mulMap_iff`: the support of the structure constants at `(g₁, g₂)` is
  the image of `mulMap`.
* `HeckeCoset.multiplicity_rep_mk_mul_ne_zero`: the double coset of `g₁ * g₂` occurs in the product
  of the double cosets of `g₁` and `g₂`.
-/

public section

open Subgroup
open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G] {Γ₁ Γ₂ Γ₃ : Subgroup G}

/-- The fibre whose cardinality is Shimura's multiplicity `m(g, h; d)` is nonempty exactly when `d`
lies in the product set `Γ₁gΓ₂hΓ₃` of the double cosets of `g` and `h`. The double cosets may
consist of infinitely many left cosets. -/
theorem nonempty_multiplicity_fiber_iff {g h d : G} :
    Nonempty {p : DecompQuotient Γ₁ Γ₂ g × DecompQuotient Γ₂ Γ₃ h |
        ((p.1.out : G) * g * ((p.2.out : G) * h) : G ⧸ Γ₃) = (d : G ⧸ Γ₃)} ↔
      d ∈ doubleCoset h (doubleCoset g Γ₁ Γ₂) Γ₃ := by
  constructor
  · rintro ⟨p, hp⟩
    have hp' : _ = (d : G ⧸ Γ₃) := hp
    rw [QuotientGroup.eq] at hp'
    refine mem_doubleCoset.mpr ⟨(p.1.out : G) * g * p.2.out,
      mem_doubleCoset.mpr ⟨p.1.out, p.1.out.property, p.2.out, p.2.out.property, rfl⟩, _, hp', ?_⟩
    simp [mul_assoc]
  · intro hd
    obtain ⟨w, hw, k, hk, rfl⟩ := mem_doubleCoset.mp hd
    rw [doubleCoset_eq_iUnion_leftCosets, Set.mem_iUnion] at hw
    obtain ⟨i, hi⟩ := hw
    rw [mem_leftCoset_iff] at hi
    have hch : (((i.out : G) * g)⁻¹ * w) * h ∈ doubleCoset h Γ₂ Γ₃ :=
      mem_doubleCoset.mpr ⟨_, hi, 1, Γ₃.one_mem, by rw [mul_one]⟩
    rw [doubleCoset_eq_iUnion_leftCosets, Set.mem_iUnion] at hch
    obtain ⟨j, hj⟩ := hch
    rw [mem_leftCoset_iff] at hj
    refine ⟨⟨(i, j), ?_⟩⟩
    rw [Set.mem_ofPred_eq, QuotientGroup.eq]
    have : ((i.out : G) * g * ((j.out : G) * h))⁻¹ * (w * h * k) =
        (((j.out : G) * h)⁻¹ * ((((i.out : G) * g)⁻¹ * w) * h)) * k := by
      simp [mul_assoc]
    rw [this]
    exact Γ₃.mul_mem hj hk

/-- Shimura's multiplicity `m(g, h; d)` is nonzero exactly when `d` lies in the product set
`Γ₁gΓ₂hΓ₃` of the double cosets of `g` and `h`, if `Γ₁gΓ₂` consists of finitely many left cosets
of `Γ₂`. -/
theorem multiplicity_ne_zero_iff {g h d : G} [Finite (DecompQuotient Γ₁ Γ₂ g)] :
    multiplicity Γ₁ Γ₂ Γ₃ g h d ≠ 0 ↔ d ∈ doubleCoset h (doubleCoset g Γ₁ Γ₂) Γ₃ := by
  rw [multiplicity_def, Nat.card_ne_zero, nonempty_multiplicity_fiber_iff]
  -- A pair of cosets counted by the multiplicity is determined by its first component.
  exact and_iff_left (Finite.of_injective (fun p ↦ p.val.1) (by
    rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨_, j'⟩, hp'⟩ rfl
    exact Subtype.ext (Prod.ext rfl (snd_eq_of_fst_eq hp hp'))))

/-- **The double coset of a product occurs once** if the first factor is rigid: suppose that every
equation `σ x τ y = x y γ` with `σ ∈ Γ₁`, `τ ∈ Γ₂` and `γ ∈ Γ₃` forces `x⁻¹ σ x ∈ Γ₂`. Then
Shimura's multiplicity `m(x, y; x y)` is one. The double cosets may consist of infinitely many left
cosets. -/
theorem multiplicity_mul_eq_one {x y : G} (h : ∀ σ ∈ Γ₁, ∀ τ ∈ Γ₂, ∀ γ ∈ Γ₃,
    σ * x * τ * y = x * y * γ → x⁻¹ * σ * x ∈ Γ₂) : multiplicity Γ₁ Γ₂ Γ₃ x y (x * y) = 1 := by
  rw [multiplicity_def]
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, nonempty_multiplicity_fiber_iff.2 <|
    mem_doubleCoset.2 ⟨x, mem_doubleCoset_self _ _ x, 1, one_mem _, (mul_one _).symm⟩⟩
  -- the first component of a pair in the fibre is the class of `1`
  have key {i : DecompQuotient Γ₁ Γ₂ x} {j : DecompQuotient Γ₂ Γ₃ y}
      (hij : ((i.out : G) * x * ((j.out : G) * y) : G ⧸ Γ₃) = (x * y : G)) :
      ((i.out : G) * x : G ⧸ Γ₂) = x := by
    refine (QuotientGroup.eq.2 ?_).symm
    rw [← mul_assoc]
    exact h _ i.out.property _ j.out.property _ (inv_mem (QuotientGroup.eq.1 hij))
      (by simp [mul_assoc])
  rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩
  obtain rfl : i₁ = i₂ := mk_out_mul_injective _ _ _ ((key h₁).trans (key h₂).symm)
  obtain rfl : j₁ = j₂ := snd_eq_of_fst_eq h₁ h₂
  rfl

end DoubleCoset

namespace HeckeCoset

open DoubleCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ H₃ : Subgroup G}

open Classical in
/-- The support of the structure constants of the Hecke product at `(g₁, g₂)` is the image
of `HeckeCoset.mulMap`: the multiplicity of a double coset `D` in the product `H₁g₁H₂ * H₂g₂H₃`
is nonzero exactly when `D` is the double coset of `σᵢ g₁ τⱼ g₂` for some pair of coset
representatives. -/
theorem mem_image_mulMap_iff [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ H₂ H₃]
    (g₁ g₂ : Δ) (D : HeckeCoset Δ H₁ H₃) :
    D ∈ Finset.univ.image (mulMap H₁ H₂ H₃ g₁ g₂) ↔
      multiplicity H₁ H₂ H₃ (g₁ : G) (g₂ : G) (D.rep : G) ≠ 0 := by
  rw [multiplicity_ne_zero_iff]
  constructor
  · intro hD
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hD
    obtain ⟨p, hp⟩ := hD
    have hcoset : doubleCoset ((p.1.out : G) * g₁ * ((p.2.out : G) * g₂)) H₁ H₃ =
        doubleCoset (D.rep : G) H₁ H₃ :=
      HeckeCoset.eq_iff.mp
        ((HeckeCoset.mulMap_eq_mk _ _ _ _ _ _).symm.trans (hp.trans D.mk_rep.symm))
    have hrep : (D.rep : G) ∈
        doubleCoset ((p.1.out : G) * g₁ * ((p.2.out : G) * g₂)) H₁ H₃ := by
      rw [hcoset]
      exact mem_doubleCoset_self H₁ H₃ _
    obtain ⟨h₁, hh₁, h₂, hh₂, hrep_eq⟩ := mem_doubleCoset.mp hrep
    rw [hrep_eq]
    refine mem_doubleCoset.mpr ⟨h₁ * p.1.out * g₁ * p.2.out,
      mem_doubleCoset.mpr ⟨h₁ * p.1.out, H₁.mul_mem hh₁ p.1.out.property, p.2.out, p.2.out.property,
          rfl⟩,
      h₂, hh₂, by simp [mul_assoc]⟩
  · intro hD
    obtain ⟨w, hw, k, hk, hd⟩ := mem_doubleCoset.mp hD
    rw [doubleCoset_eq_iUnion_leftCosets, Set.mem_iUnion] at hw
    obtain ⟨i, hi⟩ := hw
    rw [mem_leftCoset_iff] at hi
    have hch : (((i.out : G) * g₁)⁻¹ * w) * g₂ ∈ doubleCoset (g₂ : G) H₂ H₃ :=
      mem_doubleCoset.mpr ⟨_, hi, 1, H₃.one_mem, by rw [mul_one]⟩
    rw [doubleCoset_eq_iUnion_leftCosets, Set.mem_iUnion] at hch
    obtain ⟨j, hj⟩ := hch
    rw [mem_leftCoset_iff] at hj
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
    rw [← D.mk_rep]
    refine mulMap_eq_of_mk_eq ?_
    rw [QuotientGroup.eq, hd]
    have : ((i.out : G) * g₁ * ((j.out : G) * g₂))⁻¹ * (w * g₂ * k) =
        (((j.out : G) * g₂)⁻¹ * ((((i.out : G) * g₁)⁻¹ * w) * g₂)) * k := by
      simp [mul_assoc]
    rw [this]
    exact H₃.mul_mem hj hk

/-- The double coset of `g₁ * g₂` occurs in the product of the double cosets of `g₁` and `g₂`:
its multiplicity there is nonzero, if `H₁g₁H₂` consists of finitely many left cosets of `H₂`. -/
theorem multiplicity_rep_mk_mul_ne_zero (g₁ g₂ : Δ)
    [Finite (DecompQuotient H₁ H₂ ((mk H₁ H₂ g₁).rep : G))] :
    multiplicity H₁ H₂ H₃ ((mk H₁ H₂ g₁).rep : G) ((mk H₂ H₃ g₂).rep : G)
      ((mk H₁ H₃ (g₁ * g₂)).rep : G) ≠ 0 := by
  rw [multiplicity_ne_zero_iff, doubleCoset_rep_mk]
  obtain ⟨a, ha, b, hb, h⟩ := mem_doubleCoset.mp (rep_mk_mem_doubleCoset (g₁ * g₂))
  obtain ⟨c, hc, d, hd, h₂⟩ := mem_doubleCoset.mp (mem_doubleCoset_rep_mk (H₁ := H₂) (H₂ := H₃) g₂)
  refine mem_doubleCoset.mpr ⟨a * g₁ * c, mem_doubleCoset.mpr ⟨a, ha, c, hc, rfl⟩, d * b,
    mul_mem hd hb, ?_⟩
  rw [h, Submonoid.coe_mul, h₂]
  simp only [_root_.mul_assoc]

end HeckeCoset
